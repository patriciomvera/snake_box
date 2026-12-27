import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2613013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (lf 128655344124076) (lf 1794253) (lf 1941709)) (node (lf 112710479093893) (lf 1532083) (lf 6107603027) (lf 136905573990584)) (node (lf 1476558856) (lf 68723570810925) (lf 14967070875) (lf 3309861)) (node (lf 10773096719422698307588) (lf 869299194305118384) (lf 140202699612375) (lf 9664552976))) (node (node (node (lf 2483200005) (lf 1597547) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 7315628109) (lf 16040911055)) (node (lf 12013707411) (lf 9002839869819446395028) (lf 121510599237843) (lf 2072701)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 68725718556701) (lf 3178813)) (node (lf 10847144907794593103878) (lf 14295867589) (lf 123710025212065) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 126458199326806) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 7449731143) (lf 15839396016)) (node (lf 5704425477) (lf 12953526441) (lf 51682885648406) (lf 69826438225983)) (node (lf 4362346525) (lf 8523358271) (lf 139103322218653) (lf 3260747)) (node (lf 216195324652584968) (lf 14430101703) (lf 134155586797732) (lf 16912449571))) (node (node (node (lf 1140924423) (lf 139653412798566) (lf 1140924423) (lf 1140924423)) (lf 11879686313) (lf 15101206735) (lf 1859763)) (node (lf 1237015) (lf 12550824091) (lf 136904298930391) (lf 3260675)) (node (lf 6510092321) (lf 35738221944865) (lf 6510338135) (lf 3342703)) (node (lf 828759099802173576) (lf 14564237449) (lf 130857387475110) (lf 12080144436)))) (node (node (node (node (lf 9518817198302440767492) (lf 138551351017536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 1925327) (lf 15906480301)) (node (lf 113261375774854) (lf 32988906012708) (lf 14430150867) (lf 8523849851)) (node (lf 102814874558611) (lf 95509714830349899919622172) (lf 53332555817045) (lf 3260711)) (node (lf 11611218085) (lf 869298094524989600) (lf 1144037465621479630) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 3288719375) (lf 14832738501) (lf 16040714415)) (node (lf 14161207443) (lf 12819308695) (lf 121510599237781) (lf 68727664902204)) (node (lf 4228128795) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 127004935774343) (lf 14295801989) (lf 8302034753247350751392) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 16040730831) (lf 811091)) (node (lf 83418980840616371454885892) (lf 136902151184553) (lf 122610110881943) (lf 69826371108926)) (node (lf 794657) (lf 12953575611) (lf 139103053652125) (lf 3293521)) (node (lf 468400752277356552) (lf 14430036103) (lf 61029942616135) (lf 11274838056))) (node (node (node (lf 2751602697) (lf 16913358972) (lf 2751602697) (lf 2751602697)) (lf 106114751733905) (lf 15101206733) (lf 2040053)) (node (lf 712727) (lf 35738222026805) (lf 16711885013) (lf 3178761)) (node (lf 123708011454621) (lf 35738289045536) (lf 69825364451415) (lf 3309947)) (node (lf 876589) (lf 114362498449544) (lf 893035) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 1679437) (lf 139104127393965)) (node (lf 7674638256168252850312) (lf 103916265447589) (lf 14430134419) (lf 8523833403)) (node (lf 119859250954395) (lf 139101174472891) (lf 68725718605853) (lf 3260715)) (node (lf 12148121765) (lf 680003) (lf 53332690051153) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 15906480269) (lf 16040960209)) (node (lf 1946329107) (lf 104465954128038) (lf 9003002018649834406036) (lf 139104127525053)) (node (lf 6375563287) (lf 9298023808194401697948) (lf 139103053766869) (lf 3342661)) (node (lf 15503515783) (lf 13758931077) (lf 1013430876934635680) (lf 1597475))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 13893165199) (lf 2056437)) (node (lf 99516339626117) (lf 4094124083) (lf 999917878962176150) (lf 140204511576254)) (node (lf 2214830097) (lf 140200686117039) (lf 9298154428528259072156) (lf 3318163)) (node (lf 101716168335497) (lf 8486466157489704943750) (lf 468430992672604198) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 139654620758136) (lf 92918464454789) (lf 92918464454789)) (lf 7084346957107568115856) (lf 123709085556881) (lf 16980549845)) (node (lf 14429642887) (lf 68723570860061) (lf 6376104027) (lf 3277077)) (node (lf 123158188531856) (lf 106115691389105) (lf 6376054863) (lf 98965710602256)) (node (lf 876603) (lf 647245) (lf 1941739) (lf 136351522422836)))) (node (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 5436448781) (lf 69826438094895)) (node (lf 1812111379) (lf 134702322458773) (lf 50583239802948) (lf 16980598971)) (node (lf 3394345040695296950284) (lf 106115557138605) (lf 68725987057741) (lf 3211569)) (node (lf 1368103) (lf 1728707) (lf 436900847076114464) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 6376005711) (lf 15973843120)) (node (lf 1946329093) (lf 104465551376534) (lf 1761367) (lf 1139548160517701820)) (node (lf 423372451980984334) (lf 4362592315) (lf 139103322218709) (lf 3342663)) (node (lf 57727112241161) (lf 56630151012359) (lf 15906414757) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 15435915366) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 1712209) (lf 2056419)) (node (lf 810733704834072708) (lf 12685107379) (lf 123709622509781) (lf 3187075)) (node (lf 53328528777233) (lf 1581121) (lf 69825498701915) (lf 3211631)) (node (lf 6789194545579406164104) (lf 14564335815) (lf 131407143297191) (lf 136350717116456))) (node (node (lf 756683911430455428) (lf 11289668610479358230546) (lf 1712273) (lf 16443416757)) (node (lf 2214780937) (lf 35738221912093) (lf 4501428942933745877018) (lf 3178789)) (node (lf 811043) (lf 106115557171361) (lf 140202833862875) (lf 116557896908816)) (node (lf 1925293) (lf 876623) (lf 1941613) (lf 13087801408))))) (node (node (node (node (node (lf 155655) (lf 12885778496) (lf 155655) (lf 155655)) (lf 1417261) (lf 1925325) (lf 1941677)) (node (lf 112711552835717) (lf 1466515) (lf 5704933395) (lf 136905573990584)) (node (lf 2147663880) (lf 68723570810909) (lf 14698569883) (lf 3326245)) (node (lf 10773132750418740527108) (lf 869299194305118368) (lf 140202699579599) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 16643981379) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 14027432133) (lf 16040911023)) (node (lf 14161191059) (lf 9002857884217955877012) (lf 119311307530389) (lf 68727731888189)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 68725718491165) (lf 3277117)) (node (lf 11745435815) (lf 1679557) (lf 123710025113761) (lf 136349911810076))) (node (node (node (lf 4764803079) (lf 14362173526) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 7449862223) (lf 1007715)) (node (lf 5704687637) (lf 16711688377) (lf 47834259308566) (lf 69827176546398)) (node (lf 6509830173) (lf 8523341883) (lf 139103053717709) (lf 3293515)) (node (lf 468400752277372964) (lf 15503843527) (lf 1099008066618687652) (lf 17046683683))) (node (node (node (lf 2751537159) (lf 16643981419) (lf 2751537159) (lf 2751537159)) (lf 106114751766673) (lf 1712335) (lf 1728691)) (node (lf 188435) (lf 16845856923) (lf 16711885015) (lf 3293443)) (node (lf 53330676293649) (lf 292768064666468384) (lf 69825498701903) (lf 3252619)) (node (lf 828759099802157192) (lf 14564335753) (lf 1071983720075411622) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 1794243) (lf 16980484301)) (node (lf 44531361898505) (lf 32988906012692) (lf 14698586323) (lf 8389615707)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 68725987057755) (lf 3162411)) (node (lf 99517145063557) (lf 1597507) (lf 1144037465621446862) (lf 10469269532))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 15906480325) (lf 140203773452495)) (node (lf 14161240211) (lf 12416508055) (lf 121510330671253) (lf 68727664771132)) (node (lf 4228128791) (lf 139100905906333) (lf 123709890978005) (lf 3178821)) (node (lf 11745419399) (lf 1613957) (lf 1013431976714764448) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 139652339056726) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 14027448463) (lf 811059)) (node (lf 99516339626131) (lf 1116998273120764072) (lf 118211661586583) (lf 140203773386943)) (node (lf 4362346513) (lf 140200686117051) (lf 8265136760400524181660) (lf 3178845)) (node (lf 97318121824421) (lf 15503777927) (lf 56631493189671) (lf 13087604776))) (node (node (node (lf 9740061023700435124228) (lf 17046683755) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12953460905) (lf 1712333) (lf 16712114389)) (node (lf 5838659591) (lf 35738222026781) (lf 16711950553) (lf 3244303)) (node (lf 123708011454609) (lf 35738154827808) (lf 6376087639) (lf 3342715)) (node (lf 385059) (lf 118760544960648) (lf 909419) (lf 126455917625396)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 5436448837) (lf 1957999)) (node (lf 7674638256168252833928) (lf 103916265447573) (lf 14698569875) (lf 114248139091603012690067514)) (node (lf 119859250946194) (lf 103916399665309) (lf 53332555767885) (lf 3309867)) (node (lf 11611185285) (lf 811075) (lf 53332690051105) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 8707854109071898083468) (lf 16040960177)) (node (lf 3556941843) (lf 104465954128022) (lf 9002984002601856041108) (lf 1139548161054703836)) (node (lf 6375858199) (lf 9298010295745849426076) (lf 121510733455517) (lf 3227975)) (node (lf 1035923583082487942) (lf 14295801989) (lf 1859683) (lf 14227767331))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 16040845519) (lf 2007267)) (node (lf 117108525670533) (lf 4094124059) (lf 972895731106496662) (lf 140203706269886)) (node (lf 4362346525) (lf 17114325179) (lf 9298167940976408625308) (lf 3178861)) (node (lf 101716705222821) (lf 14027382981) (lf 495453140528185382) (lf 126455112319016))) (node (node (node (lf 9731907717) (lf 139654889193596) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 14027432081) (lf 16980549813)) (node (lf 117657878806662) (lf 35738221977645) (lf 6241869907) (lf 3293461)) (node (lf 303139) (lf 106115691389089) (lf 8523604055) (lf 105562780467216)) (node (lf 10994736881380318609442) (lf 745549) (lf 1958123) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 6241755205) (lf 13503516619794991923246)) (node (lf 3422724115) (lf 6936804533563976614036) (lf 50583239802900) (lf 17114816731)) (node (lf 3394471143134332092428) (lf 106115557138589) (lf 68725987057693) (lf 3227955)) (node (lf 56628003282983) (lf 1859779) (lf 53332622934048) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 138552693194836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 7449747535) (lf 130857723101360)) (node (lf 3557007381) (lf 12953526453) (lf 52232641470535) (lf 9335178535360133824700)) (node (lf 423372451980951566) (lf 69823350956091) (lf 123709890928797) (lf 3162443)) (node (lf 26940786647049) (lf 56630687883271) (lf 134156258132164) (lf 876579))) (node (node (node (lf 13355901063) (lf 15772467302) (lf 13355901063) (lf 13355901063)) (lf 12953460911) (lf 53331750412305) (lf 2056403)) (node (lf 954848892909928580) (lf 12685107355) (lf 14564384981) (lf 3195139)) (node (lf 53330676293661) (lf 35738356260913) (lf 6510338139) (lf 3244399)) (node (lf 828759099802173604) (lf 14564253833) (lf 130857387704518) (lf 138549740404776))) (node (node (lf 86321394720901) (lf 1482931) (lf 15101206673) (lf 2039929)) (node (lf 2214764553) (lf 68723839311917) (lf 14967087323) (lf 3195173)) (node (lf 1351717) (lf 106115557105825) (lf 123710025162959) (lf 117657408552976)) (node (lf 1532079) (lf 12175328519692063703106) (lf 68726792233005) (lf 116561118134336))))) (node (node (node (node (node (lf 286727) (lf 15772155968) (lf 286727) (lf 286727)) (lf 3288703013) (lf 1695939) (lf 16980484301)) (node (lf 918828891648401540) (lf 1482805) (lf 6107619411) (lf 16711876792)) (node (lf 2147647496) (lf 68723570745373) (lf 9224371956933029675162) (lf 3211559)) (node (lf 99517413531813) (lf 869299194305052832) (lf 1008928926708973774) (lf 136349106503696))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 14832771277) (lf 17114718415)) (node (lf 10403111059) (lf 9002857885867424645268) (lf 121510330785989) (lf 68726792364093)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 105180088500219139439820828) (lf 3309885)) (node (lf 11342766215) (lf 13758931077) (lf 123709890961569) (lf 138548935098396))) (node (node (node (lf 2617434119) (lf 15772336214) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 14027448519) (lf 1007699)) (node (lf 46732801187861) (lf 16711622825) (lf 51682885550102) (lf 69827176546366)) (node (lf 270353) (lf 8523341871) (lf 121510330736797) (lf 3342667)) (node (lf 468396903785332744) (lf 13893165191) (lf 134156257886372) (lf 98967321215016))) (node (node (node (lf 1140924421) (lf 16644923512) (lf 1140924421) (lf 1140924421)) (lf 12953460909) (lf 15101206735) (lf 1126034062429536434)) (node (lf 5838659603) (lf 9224227824150620029082) (lf 15101272277) (lf 3326211)) (node (lf 106113677893777) (lf 35738289143856) (lf 6510338127) (lf 3187075)) (node (lf 368675) (lf 118761216065732) (lf 66527500754985) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 1925339) (lf 16980484269)) (node (lf 97317584773257) (lf 29140413874196) (lf 14295916691) (lf 8389615675)) (node (lf 120409073885339) (lf 106115557187765) (lf 53332555816989) (lf 3195179)) (node (lf 12148088997) (lf 565315) (lf 1144036915530088654) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 13758931085) (lf 140203773452463)) (node (lf 7748434236364146507923) (lf 12819259543) (lf 9003002018649834406084) (lf 68726725247036)) (node (lf 6375612439) (lf 7084401006900703232156) (lf 139103322218715) (lf 3227973)) (node (lf 15503581351) (lf 14295867589) (lf 1013431976714698912) (lf 12885426211))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 14966972615) (lf 679987)) (node (lf 117108525670547) (lf 1531963) (lf 122609976533143) (lf 140204511707358)) (node (lf 6509830161) (lf 12953575599) (lf 9298167940976811344028) (lf 3277149)) (node (lf 101716168335525) (lf 127008023109831) (lf 495453140528414790) (lf 116559507521576))) (node (node (node (lf 9731907719) (lf 17047576702) (lf 9731907719) (lf 9731907719)) (lf 11879653521) (lf 14027432081) (lf 16712114357)) (node (lf 5838659603) (lf 68723839311931) (lf 1117015867454570708) (lf 3293455)) (node (lf 105563922071696) (lf 106115691421873) (lf 8523604059) (lf 85771570872336)) (node (lf 876591) (lf 118761216065672) (lf 876643) (lf 12080472116)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 6241787981) (lf 69826438291535)) (node (lf 1204243) (lf 101716973625493) (lf 8043744303020015894674) (lf 17114833147)) (node (lf 1286173) (lf 139100906021045) (lf 68725987057749) (lf 3326251)) (node (lf 12148056197) (lf 1614019) (lf 53332689952801) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 1695823) (lf 15906513073)) (node (lf 5704425491) (lf 101167016493206) (lf 9003002017000365523092) (lf 1139548161054703804)) (node (lf 279240770828025870) (lf 9298023808193998979228) (lf 139103053766813) (lf 3260743)) (node (lf 1384489) (lf 1630279) (lf 1892579) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 16040714383) (lf 2007251)) (node (lf 117110136348821) (lf 4228341811) (lf 999917878962077846) (lf 1148555359906676926)) (node (lf 6509830173) (lf 17114325167) (lf 1826911) (lf 3309933)) (node (lf 97318121808009) (lf 14564253893) (lf 495452590436827174) (lf 11275165736))) (node (node (lf 11342520453) (lf 3959857203) (lf 1843409) (lf 2007253)) (node (lf 2214780949) (lf 35738221977629) (lf 6376087635) (lf 3244315)) (node (lf 319523) (lf 106115691323553) (lf 8523604047) (lf 9664225296)) (node (lf 1433773) (lf 876621) (lf 1925347) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 876611) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 7315497029) (lf 13503584176538449985582)) (node (lf 5570224147) (lf 9002857885867424759972) (lf 46734747664404) (lf 17114816699)) (node (lf 103914654638229) (lf 139101174472885) (lf 68725718556749) (lf 3277107)) (node (lf 56627600613383) (lf 1613893) (lf 53332622835744) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 5436465167) (lf 130857723101360)) (node (lf 5704491029) (lf 12416622761) (lf 52232641372183) (lf 1139544861982818492)) (node (lf 1318945) (lf 4362592303) (lf 139103322218701) (lf 3195211)) (node (lf 57727649128485) (lf 12027664488512300269574) (lf 134156258132132) (lf 1925155))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 53331750395921) (lf 2056371)) (node (lf 954862087519248530) (lf 16845873339) (lf 136903762043093) (lf 3227907)) (node (lf 4362346513) (lf 35738356260897) (lf 53332690001999) (lf 3285391)) (node (lf 792726454291169416) (lf 14564335813) (lf 130857387704486) (lf 139649252048936))) (node (node (lf 95118293082253) (lf 12550840499) (lf 1728595) (lf 16712106200)) (node (lf 17593662603272) (lf 68723839311901) (lf 16846135515) (lf 3227941)) (node (lf 29140078370853) (lf 106115288670369) (lf 140202833862871) (lf 123154966773776)) (node (lf 1925295) (lf 1695949) (lf 1639370194860736556) (lf 117660629778496))))) (node (node (node (node (node (lf 548883) (lf 136352327729216) (lf 548883) (lf 548883)) (lf 4094042157) (lf 1794255) (lf 16980484269)) (node (lf 9961593105863934074886) (lf 33538661720085) (lf 5839151123) (lf 2056315)) (node (lf 10404369013426366930962) (lf 95507501207548606221221916) (lf 1810525) (lf 3227943)) (node (lf 95119098552453) (lf 869299194036617376) (lf 1144037465621479638) (lf 138548129792016))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 15906513101) (lf 17114718383)) (node (lf 12013723795) (lf 12819308711) (lf 121510599237829) (lf 68727664902236)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 105181121531399715726917660) (lf 3211583)) (node (lf 15503532199) (lf 1745093) (lf 1013431976714764496) (lf 139648446742556))) (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 14966989007) (lf 1007667)) (node (lf 46732801122309) (lf 106115288703145) (lf 122610110881991) (lf 69827176415294)) (node (lf 532513) (lf 11732696719620923932718) (lf 139103053717661) (lf 3178833)) (node (lf 468400752277372936) (lf 15503909063) (lf 1892455) (lf 105564391079976))) (node (node (node (lf 2751537157) (lf 16912449643) (lf 2751537157) (lf 2751537157)) (lf 11879686289) (lf 14027448465) (lf 16980582645)) (node (lf 188423) (lf 1548349) (lf 136904298930389) (lf 3350935)) (node (lf 123705863938193) (lf 35738289143840) (lf 8523620447) (lf 3219847)) (node (lf 483373) (lf 972891882010476680) (lf 1925227) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 1053962173398220994) (lf 15906480301)) (node (lf 6493974569610265067656) (lf 32988905898004) (lf 14698602707) (lf 8523833435)) (node (lf 119857237680274) (lf 106115557187741) (lf 68725718605909) (lf 3244331)) (node (lf 11342749829) (lf 581699) (lf 1843297) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 15906611405) (lf 9372022478413690945710)) (node (lf 1220629) (lf 12819161239) (lf 8117540287063797563540) (lf 139105067180253)) (node (lf 6375858209) (lf 9298023808194401697964) (lf 123709890977949) (lf 3293509)) (node (lf 127005338427527) (lf 117111747289221) (lf 1013431976446263456) (lf 548899))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 16040714439) (lf 67076786634802)) (node (lf 117110136283283) (lf 4228358203) (lf 999917878962176198) (lf 140204511707326)) (node (lf 6510092321) (lf 17114341567) (lf 9298167940976811278492) (lf 3293533)) (node (lf 97318121824393) (lf 127008023044231) (lf 495453140528414758) (lf 117659019165736))) (node (node (node (lf 11342520455) (lf 138555109113976) (lf 11342520455) (lf 11342520455)) (lf 12953460881) (lf 15101206733) (lf 2072821)) (node (lf 14429642899) (lf 68723570860085) (lf 1794139) (lf 3178773)) (node (lf 123156108116112) (lf 106115691421857) (lf 69825364418639) (lf 9663963152)) (node (lf 483363) (lf 118761216049288) (lf 1007723) (lf 15772057652)))) (node (node (node (node (lf 106662426886276) (lf 15033983072) (lf 106662426886276) (lf 106662426886276)) (lf 12684992677) (lf 7315529805) (lf 69826438291503)) (node (lf 1543675923) (lf 103915996881045) (lf 1744981) (lf 16980599003)) (node (lf 51131384569877) (lf 139100906021021) (lf 53332555767837) (lf 3178801)) (node (lf 810742502202318980) (lf 1630403) (lf 53332622934096) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 5436465223) (lf 15973843152)) (node (lf 46732801122323) (lf 104465954029718) (lf 9003002018649834291348) (lf 1139548161054572732)) (node (lf 423372451980984342) (lf 1564735) (lf 123709890928845) (lf 3293511)) (node (lf 22542605918217) (lf 56630687948871) (lf 15906660517) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 8781650092566125265038) (lf 2007219)) (node (lf 117110136283269) (lf 12819341499) (lf 999917328870719638) (lf 3162371)) (node (lf 35736342732817) (lf 1144019871287689390) (lf 53332690034775) (lf 3342701)) (node (lf 101716168319113) (lf 13356277897) (lf 127008828350631) (lf 15771959336))) (node (node (lf 11342585993) (lf 3557187603) (lf 15101206673) (lf 2007221)) (node (lf 1543675913) (lf 68723839311925) (lf 8255168603) (lf 3293467)) (node (lf 417827) (lf 106115557171377) (lf 123710025195735) (lf 13087408144)) (node (lf 1532077) (lf 745551) (lf 2056427) (lf 12885450816)))) (node (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 5167947789) (lf 17114718439)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 50583239688212) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 51132995575837) (lf 3309875)) (node (lf 10846892702916925472774) (lf 1459208065340948484) (lf 53332488618016) (lf 10469859356))) (node (node (node (lf 1006706695) (lf 123159664394326) (lf 1006706695) (lf 1006706695)) (lf 16040452239) (lf 6375989319) (lf 15973613744)) (node (lf 3556941829) (lf 16711622837) (lf 51682885648454) (lf 2089087)) (node (lf 270365) (lf 69823350956079) (lf 123709890863261) (lf 3244363)) (node (lf 57727649128457) (lf 12027736546106338197510) (lf 129757540286628) (lf 16643981347))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 1513254010252525584) (lf 1859795)) (node (lf 954862087519248516) (lf 16845889723) (lf 15101272279) (lf 3252619)) (node (lf 6509830161) (lf 35738356162593) (lf 69825498701911) (lf 3309935)) (node (lf 828755251310133384) (lf 14027366537) (lf 127008761233574) (lf 105565196386356))) (node (node (lf 112710479126669) (lf 12148170899) (lf 5839167571) (lf 16712106168)) (node (lf 2147663892) (lf 33538661785629) (lf 14832853147) (lf 3260709)) (node (lf 29139809902597) (lf 7121298999747529801888) (lf 140202833862863) (lf 126453501706256)) (node (lf 1925307) (lf 1679555) (lf 2072813) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa349c5ef0d25 0x3fa43ac3b70aba 0x195c15248778186 0x9ec159429b8536) (w 0x3440c5829a854b 0x21ee34486c690f3 0x47a43ec47f0981 0x126243fc2170432)) (q (w 0x802440c6a70c8a 0x1b1a1a5c34b06a2 0x10b404248838c8a 0x1af432886b8910b) (w 0x1af62b084c48d73 0x133a443c0c30515 0x10a409248898b06 0x8ec15c442d885a))) (q (q (w 0x16fc32985c49117 0x171633085dc8b7f 0x1b32446c18d0545 0xb6c089488f8cb6) (w 0x1302090c121024e 0x195425742db8c9a 0x1a5435944af896e 0x11fc24d44b78ce2)) (q (w 0x224e34486aa9123 0x22562bd83c109a9 0x35c44bc3a90965 0x226e05d828a9133) (w 0x1c2235ec0e90d79 0x17fc3f947098eba 0x227e2ff883a913b 0x22863f884e90fc9)))) (q (q (q (w 0x201c451c4e90ff5 0x229e34a86b6914b 0x202c454c5ff096d 0x1f6a455c7fb1012) (w 0x22a63e687dd1152 0x229a456c7670e79 0x19f2457c31d0ce6 0x19ac33e48b18cce)) (q (w 0x1a5419386b69167 0x22de2ff85ba916b 0x134a45cc1a70bbd 0x191436148bb878e) (w 0x12b245fc4bf117b 0x1a5435a48c18742 0x231612f82009187 0x1fca463c3a1095d))) (q (q (w 0x1ae2464c66d0cce 0x19c43f248cb8bfe 0x1d443a148cd8ce6 0x233e0f983fb0e26) (w 0x17cc468c6270401 0x23560d282b491a7 0x235e067827f053d 0x5a46cc26b0701)) (q (w 0x61414d48db8792 0x237e313863891bb 0x1ada470c6710d6d 0x1b9c38a48e3863a) (w 0x19cc35b471583e6 0x1a6410048e58652 0x151c33884b091cf 0x23ae108820091d3))))) (q (q (q (q (w 0x1ae2412c825002d 0x23be2a488ed8c0a 0x5a478c55f0b39 0xca414f48f38506) (w 0x23de0d182b691eb 0x236a47cc3530401 0x11fc24e48db872e 0x23f634786c691f7)) (q (w 0xad247fc5ff0c6d 0x14f42d349018cc6 0x24162ff86389207 0x7ca483c64d0939) (w 0x113c31747138e26 0xf2c47982b49213 0x195c35948f3834e 0x124c08585049217))) (q (q (w 0x243e1358386921b 0x23d613d867311e9 0x1aaa488c26b03c1 0x151446349138606) (w 0x245e1d384b2922b 0x246622c805f07dd 0x16ea48dc5070d55 0x1702211c423084e)) (q (w 0x1a7c332491d874e 0x248623583ee923f 0x193414549238742 0x249e2af84be924b) (w 0x166a494c561097d 0xbdc355492b829e 0xfec4568758925b 0x16f2497c61b115b)))) (q (q (q (w 0xda2498c1c302f6 0x24d60a789338682 0x1b3249bc2a70da5 0x1d8c36e49398d2a) (w 0x24f6004870f1277 0x80249fc39d0b75 0xa7c4a0c315064e 0x25161a0887a9287)) (q (w 0xfec004893b0e7d 0x251e2fc86a89277 0x16724a4c5f90b75 0x182c2dd494b8ace) (w 0x253e0c8829c929b 0x254618b832b0401 0x2224a9c18d0b79 0x53c4a549558472))) (q (q (w 0x1b9637386e492af 0x1992373c27f0159 0x53c1b449598502 0x24fe49f849892b7) (w 0x1cae36c872b073d 0x8024aec3fb0e76 0x15544a2495f8502 0x258e34486a692c3)) (q (w 0x126a4b2c6970cc9 0x25a628b8967818a 0xdaa4b5c9490d4d 0xd241c1496d8486) (w 0x131c153868492df 0x25c632886cd0d9e 0x19f433f84c7126d 0x19a433e44c792e2)))))) (q (q (q (q (q (w 0x1114304840e926f 0x25c61cb863f0c72 0x19f41ea851512d5 0xa9c36786510d0e) (w 0x18fc10a863692d7 0x25d6334867e92e7 0x25ae2eb85d912d6 0x19ac4bbc4e90cf9)) (q (w 0x131c4bdc82f12f3 0x19ac26e867c898f 0x113434d858492fb 0x18fa4bfc6d30d9e) (w 0xf644b9498187b2 0x1a1433588370402 0x25fc15383530cfe 0x17642c784b9035a))) (q (q (w 0x1a74100468592d6 0x25ac34284c692ff 0xbdc1b544c78bb2 0x52407481028d0b) (w 0x228e451867c92d7 0x228417b896d1301 0x228c0b085d90cf6 0x19a433e82c3057e)) (q (w 0x2f43c748a392ea 0x260622c859e92db 0x16f44c1c5f90d4d 0x261e322849a930b) (w 0x1b7636f86dd0011 0x1b7e0bd86691309 0xbdc145828f0c8e 0xb0c4ba49858a2a)))) (q (q (q (w 0x262e33485ba9313 0x175c4c289891015 0x131e45180c3098e 0x14544c2c64d0935) (w 0x263436f828c931b 0x131c28a86890bae 0xe02263c8a30186 0xa3236fc2370462)) (q (w 0x8c41c248a3930a 0xafc33f4985846e 0x159c2cd498d8cda 0xf1c35e87e6931f) (w 0x1a40814991876a 0x19fc15f89909327 0x247a263c4c70cd2 0x1c543b04991891e))) (q (q (w 0x265e20e86a6932b 0x17f24ccc1cb0b7d 0xfec39d86d90ea6 0x6b44af82b29337) (w 0x267e057849e933b 0x1b124d0c27b0539 0x9a41bf49a3866e 0x24f649e81f284d3)) (q (w 0xa2a4d2c1911341 0x24b417b80c30c8e 0x269e3e387c5125b 0x1a9a387c70f03e5) (w 0xfea4d4c49b0c8a 0xc34100473f8e7e 0xc9418982009357 0x26b640287910627))))) (q (q (q (q (w 0x12644d7c6450d55 0x26ce2ff85bc9363 0xa7a4dac9070519 0x30c14649b7842e) (w 0x25b6061896c9373 0x252a4ddc1490b39 0xafc152494b8292 0x26fe30685bc937b)) (q (w 0x27060b081550f21 0x1b6636c86d70011 0x4124e1c0c30209 0x145c24d49c58292) (w 0x2439586d6938f 0x21241da86bc8daf 0x145c2cd472b878e 0x272e0aa859a9393))) (q (q (w 0x13124e6c34f0d9d 0x17dc4bf49cf81c2 0x274628a859a92ff 0x274e0b981771371) (w 0x1caa4eac5550b35 0xe7424c44c7898e 0x275e14082e48e57 0x1b3a4ecc0af01fd)) (q (w 0x176447f49db8d2a 0x131c333867d07b2 0x131e16187fc87b3 0x4f44eec0e901fd) (w 0x186c19d899493bf 0x265636186c7045e 0x212a4f0c34106cd 0x9ec4a149e38ac2)))) (q (q (q (w 0x279627486829287 0x4124f3c3b30b81 0xbdc4a349e9817e 0x27b62b0859c93d7) (w 0xa2c4f7c6470d55 0x27ce139828a93e3 0x249a4fac1cb0b79 0xecc25749f78c9a)) (q (w 0x27ee1d383ee93f3 0x18ea4fec3a70959 0x38407f49ff8486 0x1f3c2af87dc9403) (w 0x123414186649407 0x31428b8890940b 0x2826062828a940f 0x1992505c48909a1))) (q (q (w 0x24aa170c2e305c2 0x9441b542e38ac2 0x283e32284be941b 0x28460a7856113a1) (w 0xa824d5c3191355 0x7dc19a4a13832a 0x183c4c543318662 0x113433e840f07aa)) (q (w 0x17dc328869b12fe 0x6b415386cf0da6 0x25d42ec85d7072e 0x175e0bd828e866b) (w 0x19a4307c4eb0cf9 0xf6419a8857142b 0x285e0a38102866b 0x286617e815306d5))))))) (q (q (q (q (q (q (w 0x15cc50dc3410d8d 0x279633589e4943b 0x18e250fc5211121 0x26aa510c63f084e) (w 0x288e1c3838304b2 0x1a0250fc0bd143d 0x148424d468189c2 0x289e2da85de944b)) (q (w 0x28a6006800b01e5 0x20c089831f0249 0x15dc267408383ee 0x12442694125891e) (w 0x2092516c0ef1457 0x15f43684a2f81de 0x19dc14f4a31869e 0x21a44d54a33813e))) (q (q (w 0xc7c1004a35863a 0x17415a430f861e 0xd4412431f80b6 0x9ec14f89a1013e) (w 0x185430b88ce946f 0x28ee2da85dc9473 0x240415982370365 0x96c1c34a3d8cc6)) (q (w 0xe241a6830e947f 0xc3c4b74a41870e 0x2904132825b0402 0x290e23485b092df) (w 0x15ec2d74a458a7a 0x14bc2d54a4788ca 0x141c2574a498aee 0x26ac13183889497)))) (q (q (q (w 0x5ac51183510696 0x1adc32e829e9447 0x126424e8507015e 0xd341328200949b) (w 0x293e1c183890692 0x224a528c1ad0561 0x11d431f4a538a42 0x295e1a4820094ab)) (q (w 0x269252cc34f0561 0x16942684a5b8cee 0x297e26c8a0a94bb 0x170a530c6130bb5) (w 0x17fc35a4a638bf2 0x299e2b9887a94cb 0x21f2475c23311d5 0x19841504a698ae6))) (q (q (w 0x1b940044a6b8ca6 0x29b62be84d48dcb 0x2732537c25b1355 0xd344d549cd8ca2) (w 0x284a538c389070e 0xb5c1ab4a138cee 0x29ce23a864086af 0xac247cc35511f1)) (q (w 0xd543678a758476 0x8dc15a4a778d2a 0x80453cc27b054a 0x29e41ab4a7b8d32) (w 0x26dc1504357854a 0x29f62be84d0936f 0xa9253fc2fd14a5 0x1a2450e4a8191f2))))) (q (q (q (q (w 0x9ec1ab829e9507 0x2a161a782a486af 0x29de13d8a771281 0xfb2543c97f0d9d) (w 0x1641584a8988ea 0x2a3629c84b09517 0x2a3e30083a30b75 0x2a4619083110401)) (q (w 0x1ad2530c3b514c1 0x3145124a938cde 0x7d40fd8332952b 0x2a5e32e86ce83f7) (w 0x1b1254cc5b50bb5 0x189c4bf4a9b8d12 0x293a54ec6d30da2 0xe22537ca7114de))) (q (q (w 0x170a538c31904ca 0x2a863598a9f8cb2 0x2552442c0331109 0x17cc317405580aa) (w 0xf461cb83d08c5f 0x225224ac3990929 0x17cc484489589be 0x255615d8a849213)) (q (w 0x67a2fec5e90bf9 0x5d40d0419f82ea 0x9e60bb82788343 0xef21cfc38d073d) (w 0xe3c1df43bd871e 0x18762f5861c877f 0x60230dc5eb0c35 0x5cc0c1418182e6)))) (q (q (q (w 0x22d633988b48307 0x26fa48ec6751239 0x19d44f349bf8cde 0x2a163378aa093cf) (w 0x23ca4b8c1f912e1 0x146c4e548f3872e 0x20e20080829543 0x28e24a1c6731285)) (q (w 0x19cc5264a398bd6 0x1b8e3718008949b 0x2236dc6db0011 0x1c2c0f940098dc2) (w 0x1c2e38681f28dc3 0x9e20f9c71103e5 0x1c7413c470d8e36 0x9e638f82788e23))) (q (q (w 0xfea38dc73b07f5 0x1d041fd471d8e7a 0x1cee3a183fa8e3f 0x1a4a1fdc74507f5) (w 0x1da4349473d8ed6 0x1b863b286e08d27 0x1bea38dc7650e35 0x1d9c36d46fb8ece)) (q (w 0x1c2e3b3870a8db7 0x1bf238ec7670e39 0x1d8c38346fd8ec6 0x1cb63b1872c8e0f) (w 0x1c32399c7630e65 0x1d7437f470d8ec6 0x1cd63ae87348dff 0x7ca004c75d0011)))))) (q (q (q (q (q (w 0x1d7438f41f38eba 0x1bb63a886ec8e3f 0x1bda379c7510de5 0x1d4439746f78ea2) (w 0x1cde3a887368e5f 0x1d3a3a0c7510e91 0x1d4437147438ea2 0x1cee3a8873a8dc7)) (q (w 0x5a381c7290e05 0xe6400b4405880a 0xe561ca80168733 0x5a394c7b1002d) (w 0xe2c00b47459042 0xe5e1cb80168717 0x5a1cdc39b002d 0x102c00b43ff87fe))) (q (q (w 0x1d263e580168817 0x5a3a7c80f002d 0x20a400b47518ff2 0x1d8e41680168ebb) (w 0x5a3b2c813002d 0x205c00b47679036 0x1dae3f180168ed3 0x5a3bbc777002d)) (q (w 0x5420740178f2a 0x3e007840e802b 0xada009c013081d 0x34041440f933a) (w 0x12341d483988107 0x19c429c84b1095e 0xbd417b87a48f2b 0x9dc13a893c8f63)))) (q (q (q (w 0xa3c145817f0f97 0x1fe623a89fa8fc7 0x3c00980151049 0xeac1f7480f90ca) (w 0x984196481388ea 0x1ae435986410d32 0x18da40bc66f0bfe 0x4a40dc60108de)) (q (w 0x1ada410c5790afe 0x23e41594829843a 0x267630f8638905b 0x2a8e2b8856b0e75) (w 0x9ec552c18b0541 0xbf43c74aa78ce6 0x11942d34aa985ee 0x2ab60d385dc9557))) (q (q (w 0x295a557c5b50c3e 0xe241c1825904c6 0x295e1a6838684c7 0x98e1318a9104b2) (w 0x24ea558c0350539 0xa2a49dc4830902 0x8544734ab3920e 0x24f2473c6b90d6e)) (q (w 0x1b4249ec19b033a 0x156447e4ab58d2a 0x2ade065874e91fb 0x166a55cc0b90209) (w 0x5cc0e14abb8ab6 0x15642cd4abd82ea 0x2aea560c509157f 0x38c07f4ac38a12))))) (q (q (q (q (w 0xaec4d04ac5816a 0x2b262c0880e958f 0x1c8a565c6990d6d 0x1bc2185c30b03e6) (w 0x143455f46f18012 0x2afe1e088888a1b 0x12c2566c5431181 0x2c43714acf81ae)) (q (w 0x4c00a875095a3 0x4c3b14ad3801e 0x24a56ac86d001e 0x126a56bc07b00e6) (w 0xaec1594ad98a0e 0x2b761a186c695b7 0x2b7e03180e70205 0x167a570c0f10ec5))) (q (q (w 0x1aa44334ae38a2a 0xc1a572c5e90bde 0x17bc3534ae78e42 0x2bae26d84b095d3) (w 0x1a343554aed81aa 0x2262178c2f115df 0x3c451748998cf2 0x89c11586c4945f)) (q (w 0xe441c6849895e3 0x89c11586c895e7 0x2bde13d82a295eb 0x1d1e22f871b0e8d) (w 0xa7a57cc3c7099d 0x134257dc27b0576 0x1c3a57ec48909b6 0x2c0616a8aff8e1a)))) (q (q (q (w 0x2c0e2f9823b1281 0xd3c1c083191539 0x3bc3ae4b058576 0x17a45744b0781e2) (w 0x2c2610386ac95d3 0x322585c2ed15dd 0x30408246f18de2 0x110c2e64b0d80ce)) (q (w 0xc6c3d24b0f887e 0xc7457d4b11863a 0x187c31f4b138ce6 0x2c5e0838138962b) (w 0xaec339831d1341 0x2c6e1a783809633 0x1d3405a80b10a51 0x2c7639f871f0dba))) (q (q (w 0x2baa58fc07d0401 0x197435b4aeb8912 0x1b0a591c2a31643 0x1b1a592c5ef0bd6) (w 0x2c8a593c33b0d22 0x187c3694b238ce6 0x2cae23c863a9653 0x187c596c3c70bb5)) (q (w 0x2cc624484b4965f 0x158c2ce843b0d85 0x2cd619d83669667 0x2bb633c848915d9) (w 0x167256dc27b15b5 0xe41ca4b37887a 0xbb419c83669673 0x8a61148b169677)))))))) (q (q (q (q (q (q (q (w 0x126a58bc0210389 0x2c2259ec0b5013a 0x136c45d4b098412 0x35c3ae4b3f8912) (w 0xd341a48b1e9683 0x12d258fc37f0126 0x1b1a5a1c48901aa 0x155426a4b45866e)) (q (w 0x20145694b4781c2 0x2d2619e836895a7 0x24e25a5c6910d89 0x181c4614b4d8c4a) (w 0x2d463398327169f 0xae25a9c6131345 0xe5a5aac0e10332 0x105c4404b57802a))) (q (q (w 0x1d8430d48818826 0x2cd61768b3496b3 0x2d6e122824b0e25 0x2d7631181ad0bb9) (w 0xd3c58282651539 0x3c0098764960b 0xe025afc845002a 0x1b525b0c2bb069a)) (q (w 0x33c48b4b638cb2 0x3c42694b658cf2 0xe841f34b678792 0x1604026880f08d6) (w 0x122455f84cf09a6 0x23e43684b698792 0x135a5b5c69516a2 0x120424c4b6d8912)))) (q (q (q (w 0x46620c811896df 0x2a7220cc6990d75 0xd2c5434b718696 0x2bea543c26504b6) (w 0x2dce33c831b01aa 0x187c543861f1441 0x136c2448af896eb 0x2dde30986c295f3)) (q (w 0x203a5bcc3c707d9 0x1ad25bdc46308d6 0x159c4394b7d8d32 0x2e0630386b496ff) (w 0x2b7c5628b0d0db9 0x2e0e0098b3895bf 0x2e1631083c30bc1 0x2b56436801515a9))) (q (q (w 0x166a22ec45d0b3d 0x96c1004b878a36 0x35c00b4b8984ca 0xf245ab4b8b81aa) (w 0x33c1cb4b578782 0x2e3e2448898971b 0xf925c5c0cf1715 0x12ca016c3ed005a)) (q (w 0x2ac414f4b91819e 0xf2407884d49563 0x2e5634486c29727 0x12da5cbc6270d9d) (w 0xa7a5ccc6050a86 0xa8a5cdc0d50626 0x27545b844ab8956 0x2d225cec3810632))))) (q (q (q (q (w 0x2f45124b498492 0x2e86579880c973f 0x16725d1c099020d 0x1241de4b0f961e) (w 0xe7c3978754974b 0x83c0118ba78bfa 0x10dc2e64ba98936 0x2c3e5878bab8876)) (q (w 0xac25d6c24f06d5 0x17e43564baf8346 0x2ece2c084ce9763 0x1afc2ed83350bb9) (w 0x2ed617b86a8866b 0x15362a984010a99 0x27222a9c5ff0d75 0x14c0444bb782b6))) (q (q (w 0x2eee22683d09773 0x12fa5dec5a10d6d 0x14e42574bbf8aaa 0x2a445c48a569783) (w 0x2a1a527ca4f0622 0x17e42df4bc38c3e 0x2f1e3008640978b 0x2a441c086331185)) (q (w 0x2a82319c9db0c4e 0x183435c4bc98ace 0x8ec2ec81b29797 0xd2c1c145d980ba) (w 0xb9c5d84bcd94e2 0x2f3e22c83e89763 0x12d25e8c3230f19 0x15842cb4bd38916)))) (q (q (q (w 0x180c0c885bc97ab 0x2f662dc84b497af 0xf662ed83d90bb9 0x16f25edc14f13d9) (w 0x16d44c54bdd8b6a 0x29d611e8a7497bf 0x12ba5f0c0d71425 0x6c45134be3874e)) (q (w 0x9ec54589bc97cb 0x2f9e22c863c937b 0x229a5f4c0590365 0x126a5f5c3230a8e) (w 0x12242564bed8186 0x2fc6271868297df 0x25fa5f9c6670cfd 0x23e436986d114ea))) (q (q (w 0x2fde0688a1297eb 0x27f24a7c319129d 0x13945f149fd89ca 0x23ae1a488ea97c7) (w 0x6ca534c0e914d1 0x2fee15b8bf98462 0x98a475c8eb1341 0x2bc4db426382d6)) (q (w 0x269619289a497fb 0x2ffe28585570b35 0x2c2617d8b0906d5 0x16ba555c57b1555) (w 0x300e26f8c0188ea 0x13d627884f50935 0x20543c9816914dd 0xaec40f85150a42)))))) (q (q (q (q (q (w 0xe44061849c980b 0x301424c4c07871a 0x1f841c68391104e 0xc745264c05980e) (w 0xe341c882bb180a 0x1992526cc070fc2 0x1a243274c058b6a 0x12b401b84b09813)) (q (w 0x303628a8af29817 0x127a607c0bb01fd 0x2eda608c0bd0a2e 0x189c3694c138abe) (w 0x11d426f85a6982b 0x306606989f8982f 0x176a60dc47b0b59 0x307e3158c1d8786))) (q (q (w 0x1b32610c18d0535 0xe3c4934c238c3e 0xe3c2614c258722 0x19bc3594c278722) (w 0x1a54615c5ff1853 0x18942bf86d2985b 0x30c62b0859a985f 0x1ae2619c21b032d)) (q (w 0xb1c14d4c358646 0x19dc5584c37831a 0x19c42a386ba9873 0x30f60b280909877) (w 0x40a61fc6711519 0x5242cd4c418116 0x311612883689887 0xda2623c6130b99)))) (q (q (q (w 0x5a42d64c49828e 0x133c02d84d09897 0x313e270867c989b 0x16ea628c2910b79) (w 0x9b431f4c53874e 0x245e33a891698ab 0x122426d86711599 0x315e280810e959b)) (q (w 0x1f8262cc46307dd 0x19c4339880d180e 0x31760a9836698b7 0x30da62fc53b17c5) (w 0x51c1b34c618636 0x17fc2838c2898c7 0x319613586409853 0x2df2633c48d0961))) (q (q (w 0x8cc31e4b7d8bfe 0x31ae246891698d3 0x2992636c5b50b81 0x19c45f54a658cde) (w 0x31be626839697d7 0x3022638c3a707c9 0x1aca639c3930722 0xf1c2f04c758cb6)) (q (w 0x31e617b828898ef 0x24a63dc69514c9 0x232a239c47300fe 0xca45324c7d8652) (w 0x118c31f4c7f8d2a 0x320e22486389903 0x31c61e0846318e1 0xd9a642c6290c71))))) (q (q (q (q (w 0xe9c5f74c87829e 0x322624784d097df 0x16ea645c6750959 0x30cc2dd4c8d8cbe) (w 0x30ce32a865f0b82 0x24a2647c47507dd 0x22da648c391071e 0x198c1594c938cde)) (q (w 0x14e433884ac992b 0x326629c84b6992f 0x162264dc1a70569 0x141c35d45898802) (w 0x9ec33b82a0993b 0xd8e1288362993f 0x6825a6c57f1699 0x8640cb41a18e0e))) (q (q (w 0x124c08580ac8e0f 0xd9c1688afe8217 0x1c40e87af1602 0x2c0607484c295ff) (w 0x32861c8838f1022 0x63464f4ca389b6 0x1a43ba4ca5857a 0x18ec125825d0392)) (q (w 0x193c10083dd15fe 0x196434386990b76 0xe4c40f85ff0d76 0x5ec0b08ba10a0e) (w 0x209c19482a30322 0x1f2426f8815181a 0x2f43c98ca1194a 0xe441c6849d015e)))) (q (q (q (w 0x301c3f0867704f6 0x66c3098ca3101a 0x1f242f285d10b9a 0x1f841c9838f194a) (w 0xe3424e80af180e 0xe4e1c88ca3101a 0x9ec62d83290545 0x1a6408482e48eeb)) (q (w 0x6440ca82010716 0xc4c4a18775054e 0x30340d681b1104e 0x137c1e388150bbe) (w 0x1e4c1c988190b6a 0x9ec24e80af017a 0x328c4068c070fc2 0xe341c8881f1942))) (q (q (w 0x328c526880c8213 0x2cba084c1090fee 0xbdc1b343938b6a 0x250e03983e68eeb) (w 0x4c00780150e9d 0x9f414e4a4d906e 0x954462427d831a 0x188c12b8638918b)) (q (w 0x130a57fc6b912a2 0x1441e84c5b88fe 0x32861f283ef089e 0x328e21084f107f5) (w 0x85c653c039032d 0x1acc32c85bd1316 0x22e2654c5ff1196 0x254420c4cab8b6a))))))) (q (q (q (q (q (q (w 0x31c37244198402 0x14544d84cad816e 0x11842348012995f 0x32ce47c89da9963) (w 0x1acc10e82d70401 0x4fc6074cb58d6e 0xc401381d8996f 0x1f2e3e5828a804f)) (q (w 0x2eca5f7c67517dd 0xc043554bb3891e 0x32ee07484c09973 0x14dc4604cbd88fe) (w 0xa2410686ac9183 0x10dc1df4cbf8602 0x5cc0bb8c789983 0x11f43274cc38f56))) (q (q (w 0x331e44184c0998b 0x1ea2664c5730682 0x1ca2665c5e5194a 0x1ed407880ef1426) (w 0x27c3944ccd84f6 0x2bc5004ccf853e 0x334e0a380fe99a3 0x16fa66ac34d175d)) (q (w 0xbf41b34cd7873a 0x2ff65fe849a99b3 0x2a9633c80d71549 0x3fa46ac0f111a9) (w 0xbf462e4cdb8282 0x2e3e26d8b8e99bb 0x3342667cab1199d 0xb9c4f04cd1827a)))) (q (q (q (w 0x5d403481c499bf 0x1ef4131876f02e6 0x19cc53f87c099c3 0xb5c3e187ad053a) (w 0xaf413d83530692 0x54c02f810494ff 0x84c3d681e319c7 0x80433b829d1356)) (q (w 0x1ecc3c5818d14fe 0x2bc3de80cf0196 0xaf413d82a514f2 0x8041098c3899cb) (w 0x1ecc3c581e314fe 0x2a940c580d10052 0xa940d28ce50e52 0x9ec3de82b514f2))) (q (q (w 0xa40ef4a7f857a 0x33243e14ce58316 0x61447588f90f5a 0x77c0f08299052e) (w 0x1ca4078804d0f6a 0xaf43de82af19ca 0x30e214cc09f01c2 0x1e2c66d87ad1356)) (q (w 0x1640d1872901a2 0x38404f82990562 0xaf413d87bd14fe 0x3a46644299815e) (w 0x1f0423f8c0891d7 0x5dc33c86730f66 0x2940794a7f82f2 0xa646524cc9834a))))) (q (q (q (q (w 0x141c1d384b48533 0x1e2c52987b31126 0x294e589831b0f82 0x11e431d85b907d1) (w 0x94402f83b50ede 0x5d455e81c50ba2 0x33963d4817902e6 0xa646728a530f59)) (q (w 0x26343df8ccb05ce 0x1f0c2b98cc694a7 0x1302663c33706aa 0x339e36a8ccb8aaa) (w 0x28ea666cccd14f1 0x33943d64a3b835a 0x1ea455e824314ea 0x339613d82a10532))) (q (q (w 0x1edc28d81551739 0x288e12187bd1446 0x1f0c3448cc514a5 0xc6c3e0878b1446) (w 0xa7c1508ce51626 0x90c13d8a7502ee 0x714034876f157a 0xa643d4817902e6)) (q (w 0x339a511c23702ea 0x29fc3d987c308fe 0x8dc51186510cf2 0x29e4070827b14ea) (w 0x331c1584a23999a 0x6b451187b894a7 0x29e4070827b14a6 0x28ec3dc4a23999a)))) (q (q (q (w 0x9ec53a8a230bca 0xa643d4898d0f7e 0x3344047876e9447 0xa43c580ff02a2) (w 0x6ac394802f01a2 0x38405782390462 0xbe53c8a23013e 0xac41a68cd30f59)) (q (w 0x9ec53c80e1005e 0x28ea017ca23015e 0xf1c51342398c46 0xef4399875a9447) (w 0x17442e784410c3a 0x5e400281750d7e 0x26343df85e503d6 0x18fa002c2990f52))) (q (q (w 0x184c3b781eb88f2 0x2af42e7824304a2 0x1eb4513c17902ea 0x263415d87bf0bca) (w 0x8e43dc82990f52 0x143dc402f805e 0x12444b28014800b 0x16f42dd8b390746)) (q (w 0x159c3db42398bfe 0x11f42aa84cf09be 0x1f04344864f0d86 0x1f0c30986210472) (w 0xf1c59781b10bb6 0x5e43de81771446 0x8e62f287b90b6a 0x25962dd85071305)))))) (q (q (q (q (q (w 0x1ecc3db83a713fa 0x1b0c23e847f0abe 0x187c3e186890c9e 0x16d40bc81770c26) (w 0x80434f801494a7 0x6540c886010e52 0x1ecc1d3891d0b76 0x5dc343864f08fe)) (q (w 0x19dc01781790f7a 0x176c1e185dd0362 0x1efc2f287b90b6a 0x2e7614c87a9131a) (w 0x1a242aa888f0f85 0x199423e864f097e 0x294c2ed83b5173a 0x1ee42da817902ee))) (q (q (w 0x19dc11c87b50bca 0x26343df82990f52 0x327424c4b9d84f6 0x8043d9869908fe) (w 0x16ec0c8839d074e 0x1f044a085ff0b7a 0x1ef411c87b5173a 0x16d433b802f04f6)) (q (w 0xa643d485e50f72 0x272a11cc98d0f7e 0x159c4e54b9d8a2e 0x173c3098b2a9397) (w 0x333a595c17902ea 0x9ec52c80590cee 0xbc3de89ab0576 0x2e6c09f878a998b)))) (q (q (q (w 0x11fc05787b301fe 0x1a2453f864f15f6 0x38413d817902ee 0xbc3de89ab0576) (w 0x331e0a480fe9737 0x2c4c67080af0f6e 0x33143e18b9b0f82 0x8e414c87a90576)) (q (w 0x22f42604b9b81c2 0x1ecc27289fa917b 0x30243e049fb88fe 0x90c23c86409813) (w 0x1a43b78abd198b 0x8e40b98175038a 0x3022666c2990f52 0x5dc23b89fb19c2))) (q (q (w 0xcdc15249fb82f2 0x25543e182bb0d8e 0x16e45e7859c9813 0x130456383b501f2) (w 0x30243228a7f124e 0x1f0c4fd87b70abe 0xaec4d58b9b12aa 0x1dbc02f802f0f7a)) (q (w 0x5cc0ba81c500d2 0x333414c87a90472 0x1a242ff87c081f3 0x1f04529863e93f7) (w 0x1ee423c86770bfe 0x333407c87ad144e 0x1a43b78abd0486 0x8e40b98175038a))))) (q (q (q (q (w 0x1207cc2990f52 0x1ed44fd87c30726 0x3c4667400581f2 0x86c100834915b6) (w 0x26ac15d827b158e 0x2d5a017c02f0f7a 0x204c1f685a90aee 0x14543db84df02ce)) (q (w 0xbf43c58aed0f66 0x1f0435386a90a0e 0x1eb423c85ff0c02 0x17e40028677005e) (w 0x1a43b7805f0f7a 0x8e40b98175038a 0x3e43da82990f52 0x714034876f198a))) (q (q (w 0x1ea40b98175157a 0x412002c2390532 0x54394402f80d2 0x26fa07cc00f0026) (w 0x136c48b42398322 0x187c4ed42998912 0x27ee2da8b2c8e53 0x289e344855f0d85)) (q (w 0x2d92529c5151121 0xc3413e4a7f891a 0x41213ec2c70cee 0xd2c51f415182a2) (w 0x28fe5e68a711356 0x330a487c34f121d 0x11e458f4a71800a 0x17c034876f02ca)))) (q (q (q (w 0x5d455e81c50486 0x166a58fc1730f7a 0x2cac25d876f02be 0x16ec2da87b90ba2) (w 0x141c3db86a70bf2 0xe9c48b84b509ca 0x11f40bc81750cea 0x151429980f882eb)) (q (w 0x9ac0ba40f98f7a 0x5e43278b1f0f52 0xb9c0578a710f5a 0xa3405d878b0512) (w 0x143d5817302ee 0x19d425a44bb8f66 0x31943d4476f874e 0x16ec2da87b90bca))) (q (q (w 0x1a9c2fc8675074e 0x1dbc28380f908c6 0x5e4327847d0976 0x1e2c0578a710f5a) (w 0x5cc0bb828d0176 0x27943df80050f56 0x16d44b240f98f66 0x1ee433a83a70ede)) (q (w 0x90c0ba44bb8bca 0xa3405784bb157a 0x193c23e82c30f7e 0x5dc0bc80050f56) (w 0xb043d481730f66 0x3e653887ad01f2 0x32020bac1491861 0x155436844bb8c4a))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c074834f0982 0x1eb434487c30c8a 0x78a07cc0f914e2 0x63c0f147a9830e) (w 0x1ee61d38ca08f5b 0xac219ac61f0669 0x274c3d547bd8502 0x3e607c87bf800a)) (q (w 0x154a395c5070e55 0x154e24c85070cde 0x1eac0b981770519 0xb1433f49d3800a) (w 0x279632d84b4858b 0x232a538c6271521 0x111c2d84abd8a8e 0x2cae2af859a963f))) (q (q (w 0x5dc242868f0c9d 0x1054294417982f2 0x2cb62af892a8a53 0x2d9623a84e50b61) (w 0xa245cdc2e71195 0x143d5817302ee 0x1f043df87b30a72 0x157c6214bcd81f2)) (q (w 0x30265e687b7179f 0x1c943a185291375 0x3e40f781e50612 0x1eac05d855f0f7e) (w 0x191449341e5800a 0x1c6c0f7cb33086e 0x167429484150e96 0x5e414481e502c2)))) (q (q (q (w 0x5dc2af89d30176 0x3e43dd87af02e6 0x302400287ab0f7e 0x5e45e687b682f3) (w 0x1e2c2a386b682f3 0xa3414480bb05ce 0x5dc0bc87c30d2a 0x1efc3d9867102e6)) (q (w 0x143d580f90f82 0x5ce0b0836a81f3 0x18ba0bbc51513e1 0x18e432081798892) (w 0x1c96237864083cb 0x1364546478b8c0a 0x23ba3d7c4890ce2 0xa643d947b78646))) (q (q (w 0x1ed44e980af0186 0x1600287ab01f2 0x3e60b3847715ad 0x2fba3d5c2bf1379) (w 0x13943fc47b389b6 0x1eee15e8aa68f6b 0x26923dfc6791685 0x19d44fe47c18cee)) (q (w 0x1fe63378b7c8f87 0x2b3a471c67311c5 0x136c63849a58cf2 0x274e2f48ca2937b) (w 0x2d223cac4e50f29 0x137c55549fd8296 0x29be15d8a6e951b 0x32a2553c4db16d1))))) (q (q (q (q (w 0x5746224acf8cd2 0x37400680de95af 0x161c203858a81bb 0x161e2018b7481bf) (w 0x28aa2c5c51d1101 0x61458c4881813e 0x142428983fa9457 0x1405c8ad09687)) (q (w 0x2d262a08c7c95a3 0x1ae4591865b17b1 0x35419485470d6e 0x2da600a8b829647) (w 0x2dd60ce80630389 0x190236bc0050dad 0x2e0e3038b7d84ce 0x16c25e6cad90d65))) (q (q (w 0x3942614bd988ee 0xc9c35c4bef890e 0x13942d34c098c0e 0x3942604c7188ea) (w 0x14ec0b485b098fb 0x2e32640c47509ca 0xf542584b8d81ae 0x135a1eacb8d096a)) (q (w 0x143c24c4b8d891e 0x265c24c4ca387f6 0x8140c14ca98a3a 0x278e2b389e29987) (w 0x33163b6851b0f0d 0x5360a1814d0ed9 0x4c00780150eed 0x2c7c2d547838f06)))) (q (q (q (w 0x11bc29f85ac963f 0x223613d888c999b 0x2eb2667c2fb0d55 0xf1c0924bad82ba) (w 0x250e1d48942824b 0x1a3e34785690d85 0x334607485731179 0x15ae074856b0981)) (q (w 0x221a669c739077d 0x197c25a4ce184ea 0x3a450b4ce58ca6 0x167420a859a942f) (w 0x2656002899499cf 0x1f8a51cc0051471 0x1449e47e3800a 0x1b6600286d8927b))) (q (q (w 0x1b6a004c0050011 0x1449d46db800a 0x1b9600286e49277 0x1b8a36ec0050db9) (w 0x1438946e3800a 0x1c5600287148e27 0x1b82387c0050e1d 0x1438546e1800a)) (q (w 0x7ce00281f28e17 0x2d6a467c005119d 0x141854b5b800a 0x2b7e0028ade8617) (w 0x1bc258ec0051639 0x143e546f1800a 0x160028cac8f97 0x1d32656c34118c5)))))) (q (q (q (q (q (w 0x321a294c5290e3e 0x26409b4ce98682 0x93c4674ceb812e 0x171415a424f8e8e) (w 0x33be2da8aac99db 0x1a6415a81a30401 0x84431d4cf18cba 0x1b643744cf38436)) (q (w 0x1bd41144cf580d6 0x8a637186dd0e26 0x1da267bc6670589 0x214400a800f0026) (w 0x1814235863699f3 0x33f637283fa99f7 0xe125c3c15b170d 0x3bc2684cff82ca))) (q (q (w 0x17fc3204d018922 0x276a682c4751a07 0x195c5314a7194e2 0xac0ed4a638cc2) (w 0x19744854d0783c2 0x342605d87969217 0x342e10f821d024d 0x1c6e38d874b0a49)) (q (w 0x27723a5c1930b7d 0x39c36e4d0d828e 0x268615e89a09a1f 0x6a60d483cf0bbd) (w 0x34462ae85570e7d 0x257a689c22b0c35 0x20b615b882d0346 0x257e29080c513e1)))) (q (q (q (w 0x282268ac8f90da9 0x14544954a0985ea 0x12bc01483e69a2f 0xaf45524d198752) (w 0x19e406b84b4954b 0x196433082e49a37 0x32ee2b98cba9a3b 0x17c42f984750c6d)) (q (w 0x17c42fb8a929a3f 0x348628a849a9527 0x141c28a86b910d1 0x19d46294d238be2) (w 0x21ea692c5f50be2 0x17cc5564d2793c6 0xdb45494aad8bea 0x1cfc39983be9527))) (q (q (w 0x34ae0a281049a53 0x159c5af8c0310a1 0x21b443d855514ce 0x10341ba8337069e) (w 0x2a4c43484030812 0x21ec2b68a389527 0x145c2cf4d2d8d8a 0x102467c87a102b2)) (q (w 0x56641b840d0806 0x348c697c15f0b3d 0x33e441b81590636 0x329c22c8d1f1a4a) (w 0x7e42dd85bd0c6e 0x1e0c2fa85f10be6 0x100c206840904de 0x348e0a2810282b3))))) (q (q (q (q (w 0x165a698c0c30201 0x116467c85150ace 0x100c2f986371a3e 0x100e2f8840d0812) (w 0x21b2204c1990561 0x17cc2fb86cf0806 0x19d4337883710d2 0x2fc20acca9302b2)) (q (w 0x17dc36744038cd2 0x2fa41594a938be6 0x2fa41584bf18562 0x3fa5f4c27b15b6) (w 0x9ac0ac4d338266 0x11fc692883682b3 0xed42f04d25897e 0x34de2fa85da9a6b))) (q (q (w 0x334a69cc17b19ad 0xed44e74cd38dca 0x34ee2f189cf8572 0x30ee4348c3b0f41) (w 0x17c42fb86670d65 0x16f465385ba9a7b 0x17d42f881f91a7f 0x350e243864e9a83)) (q (w 0x18da6a2c1411265 0xd041b24d4788f6 0x17cc2f88d469a93 0x7f40fc815904e2) (w 0x34de2f98d369a8f 0x256a66bc5f119ad 0x15846924d4b866e 0xf1c4224d25876a)))) (q (q (q (w 0x351c4288d371a4a 0x34960a38932908b 0x254e2fa85f112a5 0x14e433884891815) (w 0x351e48084d09a6f 0x30ea422caad1089 0x17dc17382f505ee 0x141c24c4aad8be2)) (q (w 0x353639586ba9877 0x74c14482730561 0x9b44424d4f82f6 0x141c05787a1024e) (w 0xcbc4d88ab312be 0x19bc1ce883710d2 0x353c2de85bf0cea 0xd941b58337027a))) (q (q (w 0x17d42f881ff03f2 0xa140ac88050486 0x141c061849e83ff 0x19bc2dd86bb073a) (w 0xbdc5568869106e 0x17c42fb81ff05ce 0x7fe0ac88050bea 0x1fbc197c67712a5)) (q (w 0x30c68641ff83fe 0xba417987148f43 0x26c669e886892a7 0x2ab613a82771279) (w 0x350269ec5151259 0xd0454d4d4f857e 0x354e1d583e89aa3 0xae26aac6170e1d))))))) (q (q (q (q (q (q (w 0x352a6abc33701c2 0x352e0ac88050486 0x18da6acc20b06d5 0x9c42f985f108f2) (w 0x5640fe81f903fe 0x141c28a89b083ff 0x356e0b0859c9363 0x1a9a549cd4b1525)) (q (w 0x30aa6a5c68b0a1e 0x73c0d94d5d8a72 0x17c44fa41cf809e 0x19d44fac1ff0bea) (w 0x73c1d383e69abf 0x1740fc827108f2 0x5640ff81fd0366 0x24d44284d61908a))) (q (q (w 0x20141218d6109ca 0x73c3da4d6182b2 0x73e0fe884503fe 0x21b40e78a9310a1) (w 0x2aca0e7cd5f1ac2 0x21a417b886d8186 0x26643f7866f073a 0x20dc2f8832f13ea)) (q (w 0x7fc0ac8805039e 0x347e68f88509527 0x1b5c2e883b912b9 0x2dc20e86430d16) (w 0x32bc35586ad0046 0x207c2f382f713e2 0x211442d81ff0332 0x20dc28a8159100a)))) (q (q (q (w 0x1f5a1dccd1f039e 0x17c419786771262 0x7fc0cc82430bea 0x19bc4fa8d408bcf) (w 0x179c3f783b910d2 0x21a417b8cae8773 0x26643f7866f073a 0x17943eb832f13ea)) (q (w 0x216c0ff85f10772 0x347c0e78837108a 0xdaa0e7c159100a 0x335c24f432f850e) (w 0x18dc23d88511362 0x73c43285f10be6 0xa140cb815904e2 0x7fc0fe81b30016))) (q (q (w 0x30c0fc8a93108a 0x1a044ad885083f3 0xafc0ac88050486 0x199424a87ab066e) (w 0x19b42fa85f704f6 0x73c43281f90fde 0x7f454981b30022 0x125c206884503fe)) (q (w 0x2a4c6a7867e82b3 0x21940ac88370cd6 0x1a243544159839e 0x7e617b8ce8839f) (w 0x65a0fec50b1471 0x17cc31c41ff806a 0x2fa20acc1590be2 0x9d414443b98576))))) (q (q (q (q (w 0x158c30a86c2881b 0x17c637087528bcf 0x2baa2f9c2e71959 0xcec5a545f58ce2) (w 0x1a0656f870e8bef 0x1a9a3d5cadf0e7d 0x1b923ebc68b09e2 0x1aa23f7c0e501d6)) (q (w 0xa92402c68d05de 0x5843ba481f857a 0x20de0578ca48eeb 0x1c4a422c33706cd) (w 0x32a2428c33f0676 0xcdc533485b88fe 0x21a62a08c3490cb 0x49a1ebc3d70b7d))) (q (q (w 0x190c2e740338066 0x26c621d88ce9263 0x173a22ec51908b9 0xf9a4fac22d045e) (w 0x58c6224a9388b2 0x2824326896895d7 0x2fa6283859e9697 0x311603180eb0201)) (q (w 0x335e0218049038d 0x35640c14d1f877e 0x35060e381c301f6 0x1fbc37283bb0985) (w 0xb5416883649a9f 0x1c4432742d184f2 0x328a388c5ef03e2 0x2e52651c731073e)))) (q (q (q (w 0x15bc25f8d598882 0x1c7c3a685269abf 0xfa423a84ec8a4f 0x330425f471f87d6) (w 0x1b9466b84c28e9b 0x17b43884cd78fde 0x143c34586aa8e23 0x2c6401a80da9ac3)) (q (w 0x1fbc5a14d639626 0x126c2c9855d01fe 0x1240e24d6588fe 0x12607580630986) (w 0x359e35d86870d85 0x3946b4c38d0dad 0x35b623b83e89ad7 0x164c4ae884f0f02))) (q (q (w 0x10fc02f806700d2 0x130c08080ff076a 0xe741c6841b01d2 0x11fc24d849d09ea) (w 0x15044044781997a 0x1264209859e9adf 0x330c0244d719686 0x1c0e3818cd70dca)) (q (w 0x1bfc00481830091 0x229a004c1e90e22 0x202440586770652 0x1a543d341e98f22) (w 0x335e4658c2b0652 0xce41b382d30269 0x35ce1228b5b010e 0xb3c2e586930c9d)))))) (q (q (q (q (q (w 0xdac1b48d4105a2 0x1b8c66987011ae6 0x2b7c03180690dd6 0x14740f48147142e) (w 0x130c05e800907f6 0x30405a8c270e06 0x15cc283847f050a 0x32f4261843f09e2)) (q (w 0x2623f878101d2 0xc1c10582070391 0xc1e65486ad0d1a 0xeec0248cc31a3d) (w 0x1c8439186d90dfe 0x7a2346c7030e72 0x7a63ff87911ade 0x11fc24c841d060d))) (q (q (w 0x1a46b68772860f 0x1a340f4830700be 0xed440187ff07f6 0xa1461387030986) (w 0x11fc2b58499073a 0x193c584873c83d3 0xb4416785cb127a 0x35cc1b583691a82)) (q (w 0x2b7c37580690ad6 0x12641cf83f5028e 0x1b8c38087030e62 0x11fc261806319a6) (w 0xa1461380b50182 0x15842b981e9142e 0x2d406080bd0012 0x3a4261843f0f02)))) (q (q (q (w 0x71a004ccbd08fe 0x1e9a0f4c1c51986 0xc6c57d42d1960a 0x15cc33b82d1060f) (w 0x2405e80af0aaa 0x1b5a004ccbd0f02 0x7c4ae42d1803e 0xfd62618101087e)) (q (w 0x164c346c01f0209 0x11fc24e849b1aca 0x21f427a83f48b27 0x11fc24d849d0836) (w 0x1f2437fc0e90d27 0x1cf600487218faa 0xe7450b805f0e3d 0xed425c84970cf6))) (q (q (w 0x1f1c23f80e90986 0x10c50b471f8012 0x1f543e483fb0dca 0x13c43e384c3087e) (w 0x229c47587dc8f03 0x1e0428e87db0652 0x19dc38f84990a0e 0x2f43c680b50182)) (q (w 0x11fc074887d0e7a 0xfea38fc0090f8e 0xc1c3c647819ae2 0x19dc39e80af017a) (w 0xa3a004c0090e3e 0x2ed4401471f8d4a 0xa3a39ec5e90bde 0x7cc3914cc385ea))))) (q (q (q (q (w 0x35ac1fa41f38612 0xc261c68c450fda 0x17bc2f682770c9d 0xfd6080869305a2) (w 0xe3462280e50dad 0x13d4622830907ea 0x126c24e841b071a 0xc2665e800908fe)) (q (w 0x1aca13cc6e304f1 0x15cc3fa8695113a 0x19bc4b687e90a82 0xfea1fac0c30fe6) (w 0x15a42b7868910b6 0x1c0449e8d4089eb 0x1b8c1df8d731612 0x18c034851d0dd6))) (q (q (w 0x2cec26183fb15be 0x15c42b58147142e 0x30c381873901d2 0x1f7c1fa847f016a) (w 0x30c3f08cbd0fda 0x2121fac3090012 0x1a5c2308477001e 0x16b4093821f0c16)) (q (w 0x21a4191866f0d6e 0x1bae0ac81690a82 0x15c42b58ca907f5 0x1fd41a786d10d0e) (w 0x25b437587f309ea 0x2d43818555015e 0x32f43f087ed08fe 0xc2406187e907ea)))) (q (q (q (w 0x4b408043098012 0xc240608067161a 0x158465e4309997a 0xae2184c30907eb) (w 0x19bc1c288e7130a 0x30c39044f582b2 0x2600483090f8a 0x1fd2381c47507c9)) (q (w 0xe22390c7f3185a 0x25544394723863a 0x29ee0ac8a7a9953 0xaca68fc1b10bbd) (w 0x8026a0c687168a 0x5641598349069a 0x2c5e00d8b169acb 0x8600d80210391))) (q (q (w 0x219a123c2470e1d 0xa3a6b5c5e912c6 0x2b726b6c17d05e6 0x19bc5904add8d22) (w 0xb3c36344f589ea 0x187c54c4b218d22 0x32ce0ac8cb29adf 0x1cfa47cc15911f1)) (q (w 0xae26b8c51d0a1e 0x9341234d7391f2 0x35d633788a6848f 0x10326bbc5ff0b7d) (w 0xcf4387440d85de 0xbe41b54d798672 0x106c36b4d7b8496 0x21526bec49b093a)))))))) (q (q (q (q (q (q (q (w 0x22be42b87e9115e 0x1fd26bfc6470d4d 0x30b26c0c8731626 0x175c5424d838a0e) (w 0x175e2ff88cb05ce 0x2a7449c82d711a1 0x1a545328d77042e 0xc438348d182b2)) (q (w 0x36161a78ab48e0f 0xa3a6c3c93d0b9d 0x1b3a17fc17d05fe 0x66c2e94d898c3e) (w 0x16d430f85dc9b17 0x363e1a786d09b1b 0x1c026c8c20d0391 0x36143ef4d938e5e))) (q (q (w 0x19642dd4d958fea 0x36666c687ea9b2f 0x366e4358d8d10b1 0x16ea6cec60d032d) (w 0x22743378d9f8b6a 0x5641a54da18fd6 0x8060ac82008697 0x2542207c159081d)) (q (w 0x564189495182b2 0x26ae0ac89aa8627 0x2902187c159061d 0x5645374a4182b2) (w 0x2a460ac8a9094df 0x29da4a0c1591281 0x5645404a7782b2 0x3e0ac800e9503)))) (q (q (q (w 0x4a473c15911cd 0x56400a401382b2 0x20860ac8820802b 0x2a1a5b5c15916d5) (w 0x5645b84a8782b2 0x18ce0ac863296e3 0x28fa5c4c1591711 0x5645e14a3f82b2)) (q (w 0x293e0ac8a4e9787 0x2d5a4b7c15912dd 0x5645fa4b5782b2 0x98e0ac826297eb) (w 0x231265ac1591969 0x56457f48c582b2 0x32c60ac8cb095ff 0x2da220cc1590831))) (q (q (w 0x56468a4b6982b2 0x29c60ac8a709a2b 0x33c2416c1591059 0x2ba4433415982b2) (w 0xc1e183879a99e3 0xc226d1c00f0ed5 0x1b845734309836a 0x369653a8d1495cf)) (q (w 0x1fca457c8af0ffd 0x543ae4d959b2a 0x1184658800f1b4f 0x4c3b34da988d2) (w 0x2b1a6d5c00f002a 0x363c0c283190ca2 0x36b6163827b17ea 0x1fd26d7cbed0fbd))))) (q (q (q (q (w 0x9541874db197da 0xd3c1c3838304ab 0x1fa40b48db38582 0x1ab26dac0c312da) (w 0x19dc17382a114c6 0x298e1638c37031a 0x2c4661b80bd1621 0x298a61bcc610f35)) (q (w 0x2423f8499073a 0x240578b11015e 0x180c1a54a639122 0x31860098da29623) (w 0x15846da4db7802a 0x11fc5318db10012 0x36d630185bc94c7 0x194432c8db98312))) (q (q (w 0x298e53188909b77 0x36f60c486030b7d 0x36bc18488370f8d 0x20de4488a6308fe) (w 0x1d22531c8f91539 0x22426d7c00f002a 0x9f44624dbf815e 0xd2446247238e46)) (q (w 0x295a1c4c3890706 0xe241888a91118a 0xb9466482b094af 0x332641682010502) (w 0x11fc3f580b51a9d 0x1ee03d803a9b83 0x130a6e1c2f70d59 0x40c6e2c6e50086)))) (q (q (q (w 0x11fc0b080b50fde 0x372632382889b8f 0x285a6e5c2bd0011 0x11fc05a80e91b8a) (w 0x3c0098da69b8b 0xba417987129b4f 0x373e6e283fa9b9b 0x22440578ca50011)) (q (w 0x374e17e878c9ba3 0x1b5a6eac0c30fd1 0x373c21f84c301d6 0x12640118af3016a) (w 0x373e41b889108fe 0x1c3c37489fd00d5 0xeec36e86d9142e 0x2d41da8cab0fd6))) (q (q (w 0x370c35682fb1602 0x2bcc1848dcf083a 0x11fc24c80231616 0x246e888371122) (w 0x32ac6e08ca280d7 0x17f2374c47f076a 0x1ba426187ef0eae 0x13dc3eb8ccf0186)) (q (w 0x2403583f707e6 0x11fc24c802315e6 0x1ae6e888371122 0x32921fbcdc90d55) (w 0x2fb43f944f79b7e 0x1ae23f806b1ba2 0x3692374c2231281 0x2ff45fa47578d2a)))))) (q (q (q (q (q (w 0x19cc184847f0fba 0x155427b8dcb04f6 0x25446ba44f780d6 0x375455a83550a82) (w 0x33e23ebc89112da 0x181c47786b90a6a 0x1e6c47c862512a2 0x15843eb483786aa)) (q (w 0x36c42aa806b09ee 0x371a035c47f09ee 0x1d5c4a044f78182 0x19cc13d888d136e) (w 0x1f5e0c689a08eaf 0x3fa4d0c6730652 0x9b40f04b01827e 0x2ff6176836697db))) (q (q (w 0x694079809f186d 0x9ec3ff895514b2 0x34340608dc4986f 0x15c41fd8c371947) (w 0x13c425c85210a3a 0x1f4440a8dcb00d6 0x343261bc5610612 0x22bc3ab8ccf815e)) (q (w 0x141c2aa8c3710aa 0xc243e88dcb00d6 0x369466447578ac2 0xa6c328818511f2) (w 0x2eba457c27b111a 0xc944d68c3791f2 0x1f0447c49ad84f6 0x32c3a881a50562)))) (q (q (q (w 0x26b443c88af1993 0xc4a6bac27b0972 0x9ec4578325186e 0x246e58d74915f) (w 0x5a42aa806b0a42 0x22bc0578d0d0eae 0x12e46e585550012 0xfec65187908eaf)) (q (w 0x6943a847938f26 0x2a0447c80a50562 0x49c091829b0432 0x21e4664887904f6) (w 0x1d5c13d8dcb135a 0x15c40048dad0f26 0x141c27885210a3a 0x237243cc55500d6))) (q (q (w 0x23761aa88f90626 0x3cc18980a50245 0x207c15881a50346 0x21e4667827b11ba) (w 0x15c46d687930eae 0x14746e584f10972 0x1ac28385210012 0x2bc45747578aaa)) (q (w 0x26846d688091a1a 0x29dc45347938972 0x202240fc7a50ce6 0x22d45fa48799a1a) (w 0x36b443c48af84f6 0x1e4c40f80bd115e 0x15543ab80091b96 0x164a004c06b0a0e))))) (q (q (q (q (w 0x18408144f789ee 0x30405a86e50eaf 0x15c40748d0d07f6 0x59c0b487710fbe) (w 0xfea3c9c7e1027a 0x207e03584f11946 0x36cc3ef88798ae2 0x1f143f084f10f26)) (q (w 0x14742b087e90612 0x2403585210f1e 0xd543378cb48f27 0x1e4c3f986950da2) (w 0x1ac28385550012 0x95c13082008013 0x32da457c1dd0f27 0x309c34948b581d2))) (q (q (w 0x2600480c301d2 0x1f5a349c0e91601 0x1e9c18d87d78cee 0x1f743fa806b0a42) (w 0x202a46ec0090612 0x147441588dd10f2 0x1bfa43cc00900d6 0x2443c882b0186)) (q (w 0x5a404f8d628dff 0x215c471872302b2 0x1fd46c08a2b13c6 0xb044398507092e) (w 0xc8c1c441599016 0x1e9a391c2c102d2 0x164c42b87230d26 0x12e440581590186)))) (q (q (q (w 0x20ac18487dd00d6 0x56600486ff10e6 0x13de2ae84f71685 0x2bc293841b0939) (w 0x11fc08a88f50ae2 0x21cc415806b09e2 0x15c66e580090dfe 0x174c0cf86e90fad)) (q (w 0x326c36d88610e0a 0x38407580e5003e 0x3fc082843f0886 0x2f40a9881f093a) (w 0x372c2b887a70a3e 0xc243ee847f04f6 0x56427b86ff10e6 0x1ae03580091056))) (q (q (w 0x56403587a10fe9 0xca461040098012 0x167402f8a9280d7 0x113c3664159820a) (w 0x161227bc3d1089a 0x15c655a89db08a6 0x2b4a2c9c8f91059 0x946be46e98a6a)) (q (w 0x190411a89408dff 0x18142358cfb0d6a 0x189c31e47058ce6 0x540098016903f) (w 0x85c35c482d801e 0x237665287e890f3 0x1daa27cc68b09f1 0x2a441c048e38506))))))) (q (q (q (q (q (q (w 0x260048cbc9343 0x26b630f82610c71 0x36ba37fc6ff051d 0xd241004a778026) (w 0x2a4e50f87a69503 0x22e664d86611171 0xfea004c5730011 0x2b0467387ef086e)) (q (w 0x157c07a80c10b3a 0x69c1584c21871e 0x9ac6508a549937 0x260048cbc9947) (w 0x63413e88c503c5 0x2a061a68a809993 0x1b926bac89d0c71 0x1e726c0c0b50182))) (q (q (w 0x257247ac85f11ea 0x8cc0ec495d871a 0x8341444da59282 0x1b1468983649b5b) (w 0x36be23285ac9a27 0x365a6d8caf106c9 0x36ce61585ff0cde 0x602479c8f31171)) (q (w 0x1f5a6dfc28b0416 0x32ac42c4dc185ce 0x371626183b50776 0x17bc6e3c5730d85) (w 0x21626e7c0090bd6 0x6640d38dd18b9e 0xefa6ebc5ed0bd6 0x1c2439a819f0b9e)))) (q (q (q (w 0xefe04d8d0c833f 0x384261819f0e22 0x375c52c82b51006 0xfe42f7847f0c9e) (w 0x1f542f685eb03da 0x9ec6e7886b0612 0x67e00487ed1b96 0x375c15a80e11b89)) (q (w 0xc243ea847f033e 0x243f68dcb04f6 0x3846eb82b4833f 0xc2400487d510fa) (w 0x1c260b4896e87f3 0xbdc28a8803109e 0x2a5435486a70f3e 0x67a388c5ef0bd2))) (q (q (w 0x1a4c3cf47358186 0x213c68688030e46 0x1c4443387350ac2 0x11fc0cf83090faa) (w 0x193c13983f90012 0x242f6847f0bde 0xb043d0880287f3 0xc2400487d507f2)) (q (w 0x9545204009833e 0x19a4162419f8712 0xb1605e87a284ab 0x1e9a184c3551969) (w 0x2f43cd4389817a 0x21f461084be87f3 0xe941f3471188fe 0x35941ab472388d2))))) (q (q (q (q (w 0x2b9a1abc27b136e 0x25be1178735841e 0x149a573ccd51355 0xa5c6d245278836) (w 0x369628a8b2a9843 0xac26e2c09f01e5 0x2a0447b486590ca 0x2b9e13d8ae69b97)) (q (w 0x2d4e1c08b530c71 0x26fa6e7c3d107d1 0x1dc5f64dd78312 0x376631185dc97db) (w 0x18f26edc52f101d 0x18341004ddd8c52 0x378636e8d109bbf 0x378e36286130bb9))) (q (q (w 0x3796297853f0029 0x32d26f3c625101d 0x5a40cf4de9847a 0x37b60d288249bd7) (w 0x376a6f7c62b1271 0xe8c2df4ddb8a7e 0x15fc4074df18c02 0x37946304df38af2)) (q (w 0x189c6ba4c618a5e 0x1a8418b89510f26 0x379602f8a169aeb 0x37d6296853d1b6d) (w 0x12fa6d8c33f1b61 0xf426fbc3eb076a 0x37e61f583ef088a 0x203a6fdca8310e1)))) (q (q (q (w 0x945594dfd88d2 0x380654188569bff 0x380e28e850f119d 0x18f22f8c5f10bf9) (w 0x35e2702c6250c06 0x1d342cb4e078dba 0x382651287a28e9b 0x37aa705c46b0c81)) (q (w 0x180c3204deb8582 0xeec1db8cfc9c1b 0x1274293849a99fb 0x383e4fe87128a4f) (w 0x229a448c5071121 0x26ca708c54112a2 0x384e3378c2b0cb2 0x1a5c232846f16d1))) (q (q (w 0x30ac70988171b66 0x1bfe37f8ab2902f 0x215a709c01d051d 0x5844ee4e158ae6) (w 0xc261848ab49c2f 0x1e9a70cc9510d6d 0x15243744e1b818a 0x1b3c2298ab48dd3)) (q (w 0x26343ef4e1d8d2a 0x264e0af89929c3f 0xba710c0e9198d 0xb0c33f4e2382be) (w 0xb9c147467f8cce 0x389e05e86929c4b 0x38a615886df17e1 0x1f8a715c0c31c41)))))) (q (q (q (q (q (w 0x2f458042ff85fe 0x24e456c8de89c5b 0x11fc43e8555156a 0x202c34a80c30cce) (w 0x387c074867f14d2 0x181c47c467f8cfe 0x188431f4de98e52 0x38be31086369c3f)) (q (w 0x1702718c2310bc1 0x367633785bb1b3a 0x38ce1d581950b81 0x126c3a680050e71) (w 0x118c320400588fe 0x1a5c5c483a316d2 0x24123a6c5bd0b76 0x2e22482ca910c46))) (q (q (w 0x19bc4d94e358ff2 0x1fe432c874c9367 0x1d362ff866f14ca 0xc445488b8911bd) (w 0x1a5446fc5ff14ca 0x38e60d389109c6f 0x24fa71dcd050fa1 0x232c53285070cb2)) (q (w 0x1a4a49fc66f0bfe 0xc8c3d18e3d92da 0x182c4614e3f863a 0x19fc71f874c9c83) (w 0x23dc09e8a009c7f 0x9dc6be4e4394ae 0x2e244824d7d980e 0x241619183110f3a)))) (q (q (q (w 0x2414191831d1c79 0x241600485e50e9a 0x1a3647d868d0dad 0x11fc346851f0935) (w 0xe3407f80eb01ca 0x2e2471d438d91f6 0x11fc3e2878d12d2 0xe7456c8db28a3f)) (q (w 0x390a346c47f11f6 0x2a4428f82c11502 0xc8c4b683110642 0x38fc3a68905063a) (w 0x1b5e28385d68a3f 0x241631c86231521 0x29c24b4c13d0209 0x30c3464ad9869e))) (q (q (w 0x38f628f87df1c77 0x25324d6c6071359 0x118c70f494d8746 0x188c23186369c3f) (w 0x1fe434b820115a6 0x38c271fc5ff14ca 0x188c31b863907a6 0x16ec1d18e3f1282)) (q (w 0x179440085b50472 0x22ba1e9c5ff0ce6 0x18e43208b0307be 0x29944a0831504ae) (w 0x6346bb85bd0cb2 0x242ff83d30f8e 0x19cc33f851f100e 0x11fc24c43d39c7a))))) (q (q (q (q (w 0x187c3108ad487bf 0x2d746ef86b88a3f 0x19fe35b86590d32 0x1aec20c865916b9) (w 0x194408685048833 0x188460e48af8caa 0x307611886389607 0xcac718c6271965)) (q (w 0x8ec60e432b92a2 0x38f61088640983b 0xf7669f85bd07ba 0x262a448c891159d) (w 0x54c3cd43dd87ba 0x224606188909c7f 0x1fd2721ce210fd1 0x390c4b6832b1656))) (q (q (w 0x1fa432c816114ca 0x19f4448860f07ba 0x19bc1e98acf0a0e 0x1a545e6460f8bfe) (w 0x22462ff866f08fe 0x2f3669f8e3d0b79 0x1ad429a865916f6 0x2dee2ff866f0d72)) (q (w 0x1e8c5bd82e719d1 0xf4c44888711826 0x34fc10885bc9123 0xb5c1658bf09c87) (w 0x29942a08213065a 0x196433085b51856 0x11d431b82351c86 0x17fc33788531a0a)))) (q (q (q (w 0xcac6748870865b 0x3143d18b7b05ce 0xf4c1ac832d1122 0x1aea196c60f0fe2) (w 0x229a307c6970a6a 0x2d7410048918a82 0x391632c869916f7 0x175a723c6871439)) (q (w 0x32ca724c49d073a 0x39437f4e4b8c5a 0x377e34c8dde8dff 0x393630585490d65) (w 0x393e35986591a7d 0x1ae2728c0630205 0x377e4a886b71bbe 0x21e63068879137d))) (q (q (w 0x1b224dfc2170b85 0x15046ef4e538682 0x18b63168a3a9cab 0x68619e81a11af1) (w 0x1524236807f0865 0xa22236c60b0746 0x14040894e5782fa 0x2ac28184949cb3)) (q (w 0x2ae140895905ca 0x2e32092c4df0249 0x9ec55244958b02 0x2a9626c8d368a07) (w 0x38ca591c6771645 0x19bc7264b8d8cee 0x24ee1c8893a9a6f 0x36822b5c4850ad5)))))))))) (q (q (q (q (q (q (w 0xe3c6694da18d42 0xb461c782d099a7 0x3322573c2c715cd 0xb040cf4cc9858e) (w 0x295e1608a56833f 0xf52719c66f1ca9 0xe3c69443d58cf2 0x33f61c78cfc9a53)) (q (w 0x30826a0c65d1a81 0x19a41ee4c218526 0x2656592899487bb 0x243a168c04305a1) (w 0xc0c4af490f8582 0x35d61948d7492bf 0x18fa726c98d0659 0x393272ac4630c52))) (q (q (w 0xf141f44e5b99ee 0x397e0c689b29cbb 0xae2730cca10c6d 0x196435d4e638cba) (w 0x1aea733c5071ccb 0x365e283839d1b2e 0x299410086590471 0x18dc11a89410ff2)) (q (w 0xa740c88a7a9cd3 0xa7613d867314ca 0x341253dc17f0519 0x29843644e699cd2) (w 0x39b602783e89cd7 0x157c43187110d19 0x39be726885310e2 0x39c6081805f07d1)))) (q (q (q (w 0xb12739c4131ad1 0x39bc196868d18fe 0x13ec369432d9c9a 0x1c1431c854b0466) (w 0x189c63f8c2b0bfe 0x152e34a8a651282 0x1fd2382c0bd0f19 0x28744384c7f9c36)) (q (w 0xca447288910d0e 0x30c2a083d30fe2 0x3934196868d058a 0x30c3f6432d8cde) (w 0x208400a8da29123 0xcb2410c57f0af2 0x184400748e5857a 0x396c71d87f08c23))) (q (q (w 0x1aa472c8e51b47 0x368c196868d015e 0x396c34682c511ca 0x1274307838880d7) (w 0x2534148839d16d2 0x16d45ee85bb1606 0x1f742f288610bfe 0xb2c339800908fe)) (q (w 0x1ac33d83d306b2 0x16ec3958418865b 0x11fc2ff85b50322 0x1066339832915ee) (w 0x11fc47d8d970935 0x1f442f2884c8d1b 0x157c59287108e57 0x10642ff868d0e56))))) (q (q (q (q (w 0x1ac33980090652 0xa447228d4c8833 0x16d45ee82390b76 0x1e72388c5ff0ce6) (w 0x1cac609878d0bca 0xb2c23f84190e22 0x2433d83d306b2 0x17fc346441980d6)) (q (w 0xcb420c80af0526 0xd6416586730a96 0x125c035867b07a6 0x2d4447c87288527) (w 0x1f742f28860865b 0x17fc23a8e688833 0x19ec1e983590596 0x34a2149c29300d6))) (q (q (w 0x11c00285130a12 0x23ea002c47f0982 0x253456a860f18fe 0x85c2dd839d1606) (w 0x17fc5ee85b51a7e 0x11044ca47118cde 0x11fc2af89271ace 0x239635d868707a6)) (q (w 0x19bc581894d19f1 0x2c0c56a49958b6a 0x189c31b4d4d8d2e 0x152c53284751282) (w 0x1c422a5c5ff0d2a 0x17fc3378e43133a 0x39142a947118b6a 0x16ec1ce82391282)))) (q (q (q (w 0x16d45ae85ff0cde 0x365e23f8711133b 0x165c04b80471ce5 0x23442aa84c1097e) (w 0x126c24c8023073a 0x1cac20c8c2d0a0e 0x1ac004847f1b2e 0x239434b8994812f)) (q (w 0x171c10182170aa6 0xe7424c850717ba 0x17fc33785b50b76 0x34fa472c09708fe) (w 0x19bc2da88e5133a 0x1faa472c47f0bfe 0x2422085c9000a 0x19841594005871e))) (q (q (w 0xe7410b8552932b 0x26542dd85bd1a7e 0xcdc2ff866f1a82 0x249c14980050d92) (w 0x157c26080e1164a 0x25c00488e50e56 0x1a324cec06b08fe 0x35dc1ab80af052e)) (q (w 0x1afc2ff866f0526 0x1cac2af84c101c2 0x11fc04b800911ca 0x1e326cbc99d00d6) (w 0x2bc19488f50bca 0x365c1ce88fb0aa6 0x304c14986a11a82 0x1cac2af84c101c2)))))) (q (q (q (w 0xf4c04b800911ca 0x25e4ce806b08fe 0x18946d585e514ed 0x30b431b852d0a7a) (w 0xa4e2ff841908ea 0x18dc359852d0a3d 0xe8c23a854b1a9a 0xa4c2da87110b76)) (q (w 0x19bc0358009092e 0x34fa149c0970bfe 0x1c462da8bdd042e 0xb9c68282431a91) (w 0x11fc04b8293127e 0x39ac25f409787a6 0x11fc149c3410ae6 0x1ca44d688f891cb))) (w 0x11eb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,38218956012160029756363740446643101767),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(16,468400752277233669),(19,6789194545579405975685),(22,118761216065669),(23,22542136016913),(25,66498188942734347585355909),(36,3837314625581896466439),(42,13825794191),(53,139096274690133),(61,59243416400319521383055493),(65,66498484113164671900614789),(75,139099495915605),(85,619043772456578838027178574011),(110,116560313417877),(111,139653010940118),(124,1013406683718885509),(132,14563614787),(133,8080475631340185878675),(140,27808282570471177405546516),(144,66498963579883003948712076),(146,127008694296791),(166,85771571437601),(168,15944260919304),(172,65289300052602024003633172),(185,53330676514864),(186,6510313559),(187,4612122914324513988628),(188,1144045712428376238),(192,1315075283132653572),(193,1315079681447600132),(207,106114214789277),(208,32040297648347323226710022),(212,1040455773166313607),(231,69827377856572),(242,1144044063160664238),(244,88255421988844984502124548),(245,15973351569),(247,4685909891720273322016),(249,307041168638452088749129302044),(252,572025878662881333),(253,1135011022027219100),(254,21104030009139818081447655068085469228),(255,810742502202318997),(256,12483674284),(276,9683496604854182252543147880195922846789358632964),(284,139103388999853),(291,14610298719827592028177),(295,17614096561584327188230061121174118446),(298,2039977),(305,1139534413736378513),(308,58337681405931763667304593),(316,19949416080169151068422148),(318,106115422920873),(329,8523413645394426085441),(332,14430150804),(333,846777897163456660),(334,1139514072167260310),(338,104465954152598),(354,1116978477548609557),(360,342312608973602825),(365,51682885394454),(368,1099002567986733211),(369,53332488675393),(376,68725651234845),(383,2150098844208105591414070947512326),(387,73752740007131645353918492),(388,9408979025752925913308),(389,307041168527758110209454997532),(391,106115557081245),(393,103915996954781),(399,109413756452999),(405,140204712632477),(406,140204712976565),(407,2398315446753254703125),(408,1135012671898681500),(410,140204444541154),(421,140200686117036),(427,9372044968920748310676),(433,2398355985747239239697),(452,1144000075715485717),(453,80273342496835),(454,391859898973134868),(457,17114652887),(458,108311694327940),(459,109411205955716),(460,116008275722372),(461,124804368744580),(463,178125984538628),(476,8486371573100229017768),(478,1468220762757849094),(479,47833118302227),(488,1035945575865442438),(489,139094060081216),(490,8117526774614909689990),(491,129755728085129),(492,1121527164602957921),(494,9187541522478794178728),(495,50583374045252),(506,6510272597),(507,563000534983155748),(508,1008892084881104917),(509,15053020595190753755202),(511,112709740839044),(513,16711868600),(514,113809252466820),(516,104465954127911),(517,120406322233476),(518,68723436593188),(519,1040435979876663446),(524,9371981909726180876393),(529,134155586904269),(534,7564052382712138514580),(558,563003284902903825),(566,139101979517073),(569,7563957791726800871560),(586,1148538315932745878),(597,604181540181999570305777287332),(599,990910679573102740),(603,1148557009039884501),(605,17114456240),(611,1121513967375269952),(634,76472675527316921807798422),(635,9408965503956914069638),(636,4612109407376003186714),(641,117110136447109),(646,572010485097168925),(655,1076487319165960318),(659,20605184107795874617124120365495451668),(660,20605184100368234344513846969725632540),(677,140204712820917),(678,1135030266232471708),(681,9335178504563673677892),(693,745559),(696,9408979011457529856190),(707,140203236368577),(708,1144037465621381325),(709,68725181653069),(713,1148519071593341078),(735,15839297700),(738,130857387319462),(747,1139531665157562388),(748,131404995559591),(755,572024229798355023),(760,4021867631414518071340),(761,12684615745),(762,1139531666433941652),(763,69826370871355),(766,200118431744044),(775,9335151509363181977757),(776,9335119974269313196165),(781,1648378493358686254),(782,1648386740299874350),(790,17114652847),(791,1144045712428351662),(793,9408979022450968215736),(831,1139544861647274172),(832,262468980437398880948345708576),(834,562985691106377760),(838,76473561164686137552969748),(839,69826371084375),(841,5838708756),(860,139104060407996),(862,6510272582),(875,1139518464105816084),(876,1751936540138848260),(877,1769950938648330244),(878,1787965337157812228),(879,869298094524981415),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,7748447747163028619411),(884,9335047910077265846336),(885,9335065933271935459476),(886,3318031),(888,207993875794555023565875363844),(889,3318037),(891,3318043),(893,3219749),(894,3252517),(895,1764780110109788384092887699324934),(897,123709555261636),(898,756690505009790997),(899,98967322140813),(900,123708011643037),(901,1769972931565568044),(902,1787960941393371154),(903,1783483730447679532),(904,9003074084488598683816),(905,1819512527466643500),(906,1842030525603495980),(909,2150173130585465956269840052797468),(910,14499618272979467206722),(911,4612176961917619044372),(912,990890882524741684),(913,8302007723402040770693),(914,129757473251504),(916,140204712976574),(917,8486511172590022500448),(918,3252549),(919,3318085),(921,3252551),(922,269902967459890680502558244892),(923,3318087),(925,14942340130748496445506),(926,105561505751093),(927,14610298737421724516418),(928,3318097),(929,3318109),(930,80273342496875),(931,32039854998555396720312336),(932,756685010740740136),(933,129755526832261),(934,16980123836),(935,954843394345042004),(936,864771401797632064),(939,17593662578695),(942,1134987379439861884),(945,1143994578694602878),(946,963850593599782998),(947,1035908187637710950),(948,1008886589873487968),(949,810728206269186100),(951,120960574963860),(954,563003284097843253),(955,657604719426961424),(960,8275485590897981956027835883208736),(961,981897982155816976),(965,139103322087600),(969,12483698857),(970,1139534415078260870),(976,47834460594229),(980,6789194547778630516869),(981,262470492295739762522475274272),(982,828759099801927813),(983,1139534415213011092),(984,1134992872366907445),(985,14765711573),(986,15101239432),(987,139101979811997),(988,8818579613909079728336),(989,1139510222869659781),(990,104466155503782),(991,8117535783463230546077),(992,101167217877149),(993,123709823819986),(997,2150098844208105591415719610859524),(1003,12617949353),(1009,2150098844208105591415721020260358),(1015,1842020080779714564),(1020,16980082875),(1026,68726724976693),(1031,1117012568181407864),(1033,123709554753669),(1035,76472860116355947817148572),(1037,15973753037),(1039,1148547661311639727),(1040,9408852910117267865652),(1042,1116972980930379896),(1044,9335178535360200933549),(1046,981897982155915292),(1051,77078356129417375983075356),(1058,105007723020320),(1064,14905541226988472623148),(1069,563017029469773901),(1074,6789203551126775898199),(1076,1139540463197888669),(1078,46733808074805),(1082,463924093772251215),(1083,46732801212438),(1084,139103389319341),(1085,69827377741886),(1086,51682885672982),(1087,6383316631413488566420),(1088,972895730300788883),(1089,69825297276990),(1090,108313439240333),(1091,46733271146546),(1092,9408812373322977894598),(1093,1076464776492998806),(1094,1098981675319500948),(1095,140203706269907),(1096,98963227844629),(1097,69827377725500),(1098,123709488226454),(1099,9002984002601855647877),(1100,972894631594729605),(1101,32988906012701),(1102,130304208502836),(1103,130306355986516),(1104,977380083239649332),(1105,414377898519330836),(1106,977386680309416000),(1107,1148557009576755388),(1108,8117324066447155691560),(1109,8117432152838212583488),(1110,13540387581146570522690),(1111,9039904516195933970589),(1112,16980582616),(1113,16711876821),(1114,5838905373),(1115,139104597328068),(1116,1040440377923149974),(1117,1040450275608510614),(1118,572017632124526614),(1119,572017632124526662),(1120,9003024536647971258573),(1121,1148557009576886460),(1122,106115355779241),(1123,990910679573176468),(1124,136905640345652),(1125,16980345020),(1126,139104663273524),(1127,262470492037476332793191841836),(1128,140204712902852),(1129,140203773083820),(1130,968375086901174407),(1131,9002970478057333629075),(1132,869299194305118377),(1133,118210855846020),(1134,1008899235196436532),(1135,140204713132225),(1136,1139548159443902652),(1137,810746348211044404),(1138,8523413645394426110017),(1139,9335151500565008490670),(1140,9335025395928627650708),(1141,8523538497),(1142,139102986543292),(1143,139101979771037),(1144,572010484829126688),(1145,1040432680334966916),(1146,140204712976553),(1147,855785096015585430),(1148,17114325164),(1149,47834460618772),(1150,69825498669118),(1151,16980492496),(1152,116010826121366),(1153,9335065933273479381197),(1154,9335115477815639122096),(1155,46733808001044),(1156,1144045712428294318),(1157,139104060407987),(1158,9224371956933029240979),(1159,140200685936800),(1160,869295894495019144),(1161,563017029805056029),(1162,972894631258988692),(1163,118761551708308),(1164,118760409800713),(1165,121504424476732),(1166,15168348324),(1167,9003029041896664555698),(1168,118761014722696),(1169,118761551667336),(1170,45633759518740),(1171,572010484829143110),(1172,53332153090118),(1173,53332622934081),(1174,563000536660975669),(1175,274854729019115366590001463342),(1176,554003234286264358),(1177,69823350833184),(1178,69825498456112),(1179,2040024),(1180,140204713033950),(1181,32039670540121858879045636),(1182,2150190453584585897409895756611588),(1184,139100905971886),(1185,7969952820925654245509),(1186,69827377741889),(1187,130300517498940),(1188,134155586797677),(1189,8523620432),(1190,139104597328077),(1191,9002880403865561612461),(1192,139100905914525),(1193,15089914069593136472110),(1194,140200686035094),(1195,69825498579009),(1196,1126034062429536443),(1197,53330676531248),(1198,3911115110478942609412),(1199,68725181423645),(1200,122604070346817),(1201,69827377856604),(1202,9003029042995236151418),(1203,414377900465627165),(1204,10804690952),(1205,6510272520),(1206,98966516178965),(1207,2251617368972795316747496375877660),(1208,1071976571437711533),(1209,15973613741),(1210,2039992),(1211,16712106197),(1212,2040021),(1213,136903559659604),(1214,16711868629),(1215,140204578291884),(1216,114905475416096),(1217,130300517498972),(1218,869298093920936096),(1219,67626139820052),(1220,2040001),(1221,136905037201604),(1222,2039989),(1223,69825498677280),(1224,9003029041897000100018),(1225,53329065590801),(1226,124807321944214),(1227,563017029805252677),(1228,1062957276078612647),(1229,32947139699609123953328172),(1231,81919790981188),(1232,9334921800491069735086),(1233,105011884277870),(1234,8117540287063797440645),(1235,58035080926042198874169384),(1236,563009333223923732),(1237,106115557138606),(1239,68725651431484),(1240,2251609936497483573855380341899308),(1241,16980394148),(1242,382843355278901268),(1243,9002839869819446468756),(1244,46732801359908),(1245,6510329936),(1246,14430150863),(1247,9003074081740289450157),(1248,105563586043937),(1249,46732801212424),(1250,6509723656),(1251,436895898602283028),(1252,436900846605959197),(1253,69825498677277),(1254,140204176163009),(1255,7342659923133277651031),(1256,563003286044188704),(1257,15053034108739421585474),(1258,122602056810528),(1259,1126004373065261210),(1260,9999482902),(1261,140204713033918),(1262,5838733332),(1263,10805239828),(1264,69823350931488),(1265,139652338819167),(1266,9261364524271848161428),(1267,124259109470341),(1268,29139205685253),(1269,1067421839351357493),(1270,53332153073696),(1271,68725651243059),(1272,563000534983155732),(1273,98410317651988),(1274,468430992672546863),(1275,572010484829044787),(1276,990910679572709509),(1277,15973802199),(1278,4362461201),(1279,130857723101233),(1280,10133700628),(1281,9371909852130196578344),(1282,1126034062429560979),(1283,436896998315434013),(1284,382841706011574301),(1285,999917878962200726),(1286,292766963879641105),(1287,67626274054214),(1288,563003285574426689),(1289,828761849185075333),(1290,2040033),(1291,5839003656),(1292,68723839205405),(1293,69827176415297),(1294,69827176357953),(1295,68725315903517),(1296,15973589168),(1297,15503909030),(1298,562996688168656916),(1299,572025879535558743),(1300,14362534021),(1301,1139516820744937641),(1302,118761685827731),(1303,1117010915222388856),(1304,1148555359034204353),(1305,6936804533563976507539),(1306,869298644079460476),(1307,614092010897349642291787120760),(1308,314470321470415540720478142508),(1309,15973802159),(1310,8486452634594114191494),(1311,1148524020201070752),(1312,869295894964732061),(1313,1013430876934611104),(1314,1139534415280054432),(1315,1013428677844263072),(1316,8302021240249377882269),(1317,972894630654935133),(1318,981901280825409620),(1319,139101174431904),(1320,1040435979876712623),(1321,563003285574426644),(1322,15973753008),(1323,139101174309024),(1324,1148524020201046182),(1325,103366442524845),(1326,68010268703105347361185942),(1327,1013431976379195542),(1328,127008760520775),(1329,17114579116),(1330,16980590780),(1331,69827377684542),(1332,8523538517),(1333,1022418282630906004),(1334,9408852906269715513494),(1335,12953493664),(1336,1148557006153957565),(1337,15839535280),(1338,131403989008559),(1339,981897982156013608),(1340,101167217893526),(1341,238718270792957957),(1342,9408852906269715611798),(1343,118761551470739),(1344,12953575596),(1345,69827377684545),(1346,1139540462862368932),(1347,140203706032305),(1348,123709555261576),(1349,855785096216764551),(1350,123709823836367),(1351,16376414413),(1352,139101174472878),(1353,9371648620263943888981),(1354,562996688168853533),(1355,140203706007731),(1356,15973802182),(1357,69827377872958),(1358,140202632265900),(1359,1130537662727880868),(1360,68725987065885),(1361,14942340133497879494722),(1362,1139534415213011077),(1363,9408956488511254487160),(1364,810733703222796349),(1365,1013430876934693071),(1366,2150190453584401461496005454520324),(1367,17114652841),(1368,9002857885867424759941),(1369,382843355748802580),(1370,140204712902846),(1371,64079746868077093224218708),(1372,17594132267013),(1373,53332488708128),(1374,139102516641949),(1375,1148536666665402575),(1376,572010485097603104),(1377,53332421550112),(1378,5704515603),(1379,1098984424568430756),(1380,77078171589914098054824056),(1381,1139544860908814523),(1382,139102651064525),(1383,1139547609687818408),(1384,1823994134915096582),(1385,981897982156210240),(1386,1144034165945630846),(1387,35738288988177),(1388,140204712665277),(1389,106115624247446),(1390,8523595835),(1391,1787975785739788320),(1392,9371914346387263750270),(1393,563003285440167968),(1394,16912310332),(1395,106115557138601),(1396,8389484636),(1397,436884902143926289),(1398,990910129817165981),(1399,68725651243067),(1400,69827176046639),(1401,6174711875),(1402,69825296998447),(1403,1098981675319459988),(1404,127008492937429),(1405,1098984424568430740),(1406,122060220833942),(1407,9335115477817450897565),(1408,1946337300),(1409,15503999183),(1410,140202632290485),(1411,1135025313731870844),(1412,563000535318634528),(1413,68725651284027),(1414,46731995906053),(1415,3837386691975785865248),(1416,140203638923455),(1417,139101174407316),(1418,140203236393136),(1419,468396903785209861),(1420,139101174407332),(1421,1148524020469530800),(1422,20605184100368234123130393486312914948),(1423,1013430876934627488),(1424,69825297096763),(1425,139102516584605),(1426,8523702366),(1427,69825297129531),(1428,140203236507838),(1429,572010485164728352),(1430,572010485164728385),(1431,140203236540631),(1432,9003002018100078477460),(1433,572024229395554336),(1434,572025876515348512),(1435,436900846203305999),(1436,108312969494662),(1437,68723839295520),(1438,50583239319571),(1439,127008023158934),(1440,76170185763930494244798588),(1441,123314344747336099095494722),(1442,105011884277854),(1443,972895730300346391),(1444,139103321890973),(1445,436895897461628957),(1446,140204712927439),(1447,1148557009576493229),(1448,140204712566957),(1449,71333744647253470022197370),(1450,104465550336023),(1451,981902929958592644),(1452,1837529677708247086),(1453,14905446628855839596585),(1454,15503999151),(1455,981902380337037398),(1456,869298094323663023),(1457,1148548762098712766),(1458,123709823819936),(1459,118761685926023),(1460,981897982156251301),(1461,140204712902837),(1462,999917329072046230),(1463,50583642480708),(1464,140202632290476),(1465,117110941851805),(1466,468430988847120391),(1467,131400163344478),(1468,1040450275608494216),(1469,127008761135276),(1470,129756332138641),(1471,1144052852139499615),(1472,1139548161054310573),(1473,139102180974737),(1474,15503843494),(1475,563003286044024861),(1476,12953534641),(1477,959366236432547868),(1478,15168086149),(1479,118211795656837),(1480,73752444949314404689027219),(1481,122060287959175),(1482,69827377872990),(1483,140204511314095),(1484,140204712829133),(1485,16980344893),(1486,53332622876701),(1487,68725181661213),(1488,14227832899),(1489,10404369013426366930965),(1490,1468220762757849127),(1491,490934145456111620),(1492,32946623168259260972310589),(1493,468430992672694351),(1494,35738154803217),(1495,855785096216961193),(1496,130304812490844),(1497,1148538315999994054),(1498,563017030878896181),(1499,436900846606229533),(1500,113261375840399),(1501,1035950524204638342),(1502,76473782561664169179316385),(1503,122601385640006),(1504,9335065929974743072916),(1505,140203236270257),(1506,13154680941),(1507,13960323248),(1508,69827377766429),(1509,139102986404013),(1510,9003074081741094682792),(1511,69825498677335),(1512,9334921799940239065116),(1513,9003002020299101733012),(1514,53332488675408),(1515,134155586674861),(1516,1013430876934242449),(1517,53332153073729),(1518,134156258173092),(1519,136905037242564),(1520,959367887847833733),(1521,123709823819924),(1522,15503769735),(1523,130857722839121),(1524,121502545084448),(1525,1148557007496159389),(1526,101166412513425),(1527,5839044627),(1528,8486358059002610696360),(1529,16980582584),(1530,1148539963119648940),(1531,828761849185149061),(1532,1035925232349929606),(1533,69520245219348836665966726),(1534,562985691710447648),(1535,563003285842878496),(1536,123709958062240),(1537,123709958054048),(1538,1126034062765080754),(1539,5704802357),(1540,139102986346669),(1541,9003002018649834406021),(1542,68725986992195),(1543,29139205857302),(1544,53332018757661),(1546,140202632265903),(1547,123709958095063),(1548,990910679572783237),(1549,1013431976714305681),(1550,15839125671),(1551,140203236540623),(1552,626455393059973521956687487112),(1553,140204511650014),(1554,69825498636355),(1555,5839020054),(1556,16980590685),(1557,16980590812),(1558,17114833116),(1559,140202833731774),(1560,53332488675360),(1561,950367285595668612),(1562,1139540462862344349),(1563,9408668237791587827881),(1564,846777897163571333),(1565,121501739794500),(1566,62871263855893024783581320),(1567,9335065929974743187604),(1568,364809163479588879),(1569,6510329948),(1570,47831507435527),(1571,1076417492459208774),(1572,4362584112),(1573,8302034753246813757597),(1574,999917878962176135),(1575,136905574064343),(1576,9003074081739819655349),(1577,134156258132181),(1578,130855843733649),(1579,122606016749714),(1580,118761148940424),(1581,47834460635158),(1582,35738289143837),(1583,123709353599124),(1584,68010231742057156204273716),(1585,4362584124),(1586,129756332302505),(1587,9003002018649833898131),(1588,1071986467646464175),(1589,118761551200403),(1590,134155922342052),(1591,67103352950441143683924100),(1592,123709958095061),(1593,69827377520690),(1594,1139544861982818515),(1595,130857387614374),(1596,562985691106394148),(1597,17114833084),(1598,51682885648403),(1599,9371756723147742289941),(1600,123709353894045),(1601,129756399526064),(1602,129756265054383),(1603,53330676531260),(1604,999919528296767638),(1605,990910679573217476),(1606,134156258009284),(1607,123709555245192),(1608,6510272579),(1609,16980394180),(1610,116011228922006),(1611,9335065929974743187652),(1612,1148557009039925461),(1613,1040435979876712617),(1614,9335178535360133562461),(1615,101167217803412),(1616,8818579613909079687364),(1617,569520428118585573869822156969),(1618,12148088980),(1619,887308094182588581),(1620,9298028307393566195836),(1621,15503769769),(1622,8523358268),(1623,563003285440069692),(1624,123709689569415),(1625,140204713033900),(1626,9335178535359059845294),(1627,3557007382),(1628,563017029805056045),(1629,8523538514),(1630,6308946005),(1631,563000534513369133),(1632,1468229559052197894),(1633,292763115253374996),(1634,9297861653862831333392),(1635,6509740052),(1636,106115020169352),(1637,122601385639958),(1638,1013431975707672733),(1639,9999933505),(1640,8523726935),(1641,3763487110841554223108),(1642,869295895099072681),(1643,1139531664151527452),(1644,562985691710226461),(1645,35736074240020),(1646,68723839320093),(1647,103912372183072),(1648,46733271195701),(1649,75320908816404),(1650,1022438075987951764),(1651,53332622811168),(1652,69825498456124),(1653,423372451980943379),(1654,1071983717256577174),(1655,15973802153),(1656,16912310364),(1657,130855843766437),(1658,19948751844240868136501252),(1659,16980582569),(1660,1008926177124515936),(1661,16980492493),(1662,262474421489161483201370275844),(1663,7121298999746992775313),(1664,122060287959187),(1665,16980246704),(1666,16980385968),(1667,828759099802173573),(1668,954848888547090453),(1669,8744747577974843482260),(1670,5839003668),(1671,1787965337493454852),(1672,119687567288493311217205314),(1673,906210496653136089734894305340),(1674,1148555359906676908),(1675,563003286044188737),(1676,8117540287063663362181),(1677,8117526774614708363397),(1678,1022421581635739802),(1679,127008761233543),(1680,563003285440184340),(1681,1476534280),(1682,8523358256),(1683,9371909829592087273534),(1684,32040297760945562395926534),(1685,1342316552),(1686,2576175541549621358745259415650348),(1687,53332488618001),(1688,46732801130504),(1689,52231030439956),(1690,130857387212871),(1691,139104999809181),(1692,15838257189),(1693,589329282504707858800415850583),(1694,563003285440045109),(1695,9003074081739215569064),(1697,549493036447842323),(1698,69823350833181),(1699,8191327264456402321558),(1701,68726725238869),(1703,123616465476733269268643844),(1704,69827377872961),(1705,114362497958021),(1706,119688342114800850189107244),(1707,97867675459607),(1708,572025878461669447),(1709,53332622835777),(1710,139104999973077),(1711,572025877991931983),(1712,68725584339004),(1713,9335007370533055725714),(1714,869295895099048086),(1715,626471413061253009550160543838),(1716,342311506039324676),(1717,138546988802140),(1718,292763115857453076),(1719,17114652870),(1720,119688268305299409180672066),(1721,1148515773058433174),(1722,9408978992212787568692),(1723,16980148388),(1724,1783483730917580844),(1725,292758717542432797),(1726,25692699171557777468342276),(1727,68726725247027),(1728,1842018981268070406),(1729,17114832989),(1730,140204712902849),(1731,149741855825782718108185127149784916967428),(1732,140204511649982),(1733,4058752127206894723113),(1734,17114652838),(1735,140204511576257),(1736,4021858608821228085256),(1737,2662693),(1738,8191165085937522180148),(1740,1148516872166883380),(1741,91267921698918),(1742,9335070422577039343748),(1743,134156258173124),(1744,1139518469944688692),(1746,4686035998007800537120),(1747,1135026966690889852),(1748,1135030815786934396),(1749,1035947774888738918),(1750,490925348289396781),(1751,1013431976714690720),(1752,572024227247915055),(1753,16980345028),(1754,134155586609316),(1755,981897982156111924),(1756,134155586609321),(1757,16845742249),(1758,13154754729),(1759,88253540411941717050294276),(1760,12148088893),(1761,563009333223759925),(1762,117657878831238),(1763,69827176546391),(1764,67623992074276),(1765,7121271971002134634646),(1766,14905446628856040955950),(1767,69521130771166710578872454),(1768,8485997728696256708646),(1769,6198808639032118452264),(1770,1008905279020638229),(1771,139103388934313),(1772,127008761045158),(1773,9150598491985956544632),(1774,1062963875161702575),(1775,1139544860908699805),(1776,2150175607069896720337864199553028),(1777,8523413666837587509310),(1778,9194627137),(1779,9408956501705730130040),(1780,140204713025767),(1781,123708011520157),(1782,9150346260715983110264),(1783,1148557008704356559),(1784,1679524),(1785,9408956494009484279928),(1786,9335065932723052249140),(1787,7969876220142590550098),(1788,8486475169086804394118),(1789,9372062950879570616385),(1790,9150598490336890830968),(1791,3136216737647807332357),(1792,9371954864486903111745),(1793,2535563671855448907461402672087084),(1794,1148532268081741997),(1795,262463238002884740209226858500),(1796,74959156763273936035790868),(1797,15839371440),(1798,13960085677),(1799,14905446628855839555601),(1800,9408979022453115568285),(1801,270245116042616837),(1802,1144037457097646167),(1803,53332152950804),(1804,9335178535359059706013),(1806,140204712779966),(1807,15503843504),(1808,6510272532),(1809,53329065574417),(1810,103907405889556),(1811,5839167517),(1812,69520355926840925075423400),(1813,53332153114677),(1814,5704491030),(1815,129757875929295),(1816,140204712517804),(1817,139103321833629),(1818,139101174464689),(1819,17114833089),(1820,1040437629144080520),(1821,139094060081205),(1822,129756332138661),(1823,1008892084880941089),(1824,1148557009576632508),(1825,9003074081739215610024),(1826,139105067131052),(1827,137997232824385),(1828,9335043339949802168340),(1829,1148557008703971500),(1831,76473561164703735980851368),(1832,22542136033287),(1833,69826371108929),(1834,13892976815),(1835,270245118056177705),(1836,122608030015634),(1838,936862535100989575),(1839,139103388999849),(1840,8707899149466822377668),(1841,138001461330070),(1842,9335151509363719110844),(1843,9335151509363718848605),(1846,936857587298918535),(1848,936857587297812502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613013,get4 s2613013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c15c83370d91 0x3842ef85e10cc2 0x157c49384c1076a 0x281c4a887a6927f) (w 0x2d7472288570aa6 0x25c6eb847f155e 0x17fc2da85bb073a 0x25c47a87f50cde)) (q (w 0x154e2da83d311ca 0x23962ff854115fd 0x14f45b484751c5d 0x154c47288170a5a) (w 0xd642da8bdd0b76 0x17fc337809707a6 0xb9c02086fe8aa7 0x584346810501fe))) (q (q (w 0x301c337847f0186 0x141c171468d87a6 0x1a3240bcc2d0dff 0x259c3cd468d8bfe) (w 0x30b4461832b0a0e 0x19bc23f868d10ae 0x25b41c6468d8bfe 0x2604320438d8f1e)) (q (w 0x56c472c36b0486 0x35d428382e70f1e 0x1fd439087e91186 0x19bc1e986a10d1a) (w 0x1b22346c0970bfe 0x249c5928341000a 0x1ac1e9847f0abe 0x17262e484be800b)))) (q (q (q (w 0x21341a085730d92 0xf4c004847f000a 0x16346855300d6 0x38cc3c781570719) (w 0x341413682570ee2 0x25c1e980051c76 0x36c04f8a78800b 0x32941948941006e)) (q (w 0x6346bb82bd0fae 0x160028097092e 0x19cc4a08acb0401 0x54007839a80d7) (w 0x194c35b40978026 0xed449440db8cb2 0xe3621b874682af 0xa321e9c0690f09))) (q (q (w 0x39407f455384ee 0x1c8607580fe8d1b 0x1cec66084f3097d 0x3ac26047378e6e) (w 0x1cec39b84f311eb 0x1cde34b86b289e7 0x16d433e85ff07b9 0x22de1d388b687bb)) (q (w 0x13946ce80351781 0x24a62da83a7123a 0x1c462ff87111195 0x150c53b49678a72) (w 0x1234474499d8a62 0xd3c70e49ad819a 0x27b60a489ec940f 0x2902557c5471869))))) (q (q (q (q (w 0xd42574a4182ca 0x239a565c3b313ce 0xd3412cc38504b2 0x1a5441484b691cf) (w 0xba45ad44b78ce2 0x2bfe0f7859c9053 0x334a5e0c2730571 0x13945ec4c138882)) (q (w 0x130c21f8cd29983 0x3506326827705b6 0x3526296853d1499 0x19bc2da889f0b79) (w 0x19c6a0828d02f6 0x1f3462280e90202 0x142e386a10fca 0x35d62da891c9a9b))) (q (q (w 0x19c6a0828d02f6 0x3a462285c70202 0x38846a687d10fd2 0x365e3068a809a83) (w 0x35066a689291a81 0x35362988543101d 0x201a6cec2330401 0x150c4164da39a1a)) (q (w 0x38be2a38e1b8a62 0x54c66d8d5706cd 0x38ee28381749aaf 0x27ce17a89f31aad) (w 0x16d44f3c18f13cd 0x17842e289ce9c8b 0x220c36183370c26 0x17162af893f0c8a)))) (q (q (q (w 0x24fe6868e210ffd 0x273e29c85410f2d 0x14e470884b71c95 0x184c69a84c49c23) (w 0x38444058cd10ae6 0x1f7c07488b50f22 0x69c0028d0d0ff6 0x24fe337893f1a82)) (q (w 0x238a4efc9df14ad 0x2a0415b82b100b6 0x16d46558dd71c8a 0x24fa471c2c1034e) (w 0xae249fcd4113be 0x9d414549df8502 0x178c33082b09a6b 0x220c1da8613066e))) (q (q (w 0x178e26084c5117a 0x20926a0c0cd0ed5 0x8141b54e11819a 0x3862710c2f3051e) (w 0x378a70cc6710a8e 0x34ea6f1c6590d0e 0x196432e868716ee 0x22fa5a2c687168a)) (q (w 0x32ac67783b50c26 0x23a4245858c917f 0x14e42728c71170a 0x22fe2b988be96ef) (w 0xe5260dc1671835 0xecc1d68013002a 0x34ee0d68dde875b 0x24a4726c8eb0ffd)))))) (q (q (q (q (q (w 0x23ac3fd48bf917e 0x12fa45fc005117e 0x334a1c7c38f0722 0x22f422089298086) (w 0x2cc05f80f7098a 0x22fc2e3896b0abe 0x15cc2f140f7927e 0x178e0d382c101d2)) (q (w 0x143cd89cf0e21 0xc8c55e47118ce2 0x2ec07b85e30e22 0x6b454845e3927e) (w 0x38ec338867f0b8a 0x176a2e2c0f70bc6 0x10c4526844d08a6 0x36c09181270a02))) (q (q (w 0x273c0b488690dd6 0x227a06dc7970646 0x30d2091c0050d42 0x36c41881231c76) (w 0x2bc00285c50f2e 0x36e07b893f0176 0x342c4428a8104b1 0x304a07bc323024e)) (q (w 0x40c26288bd00c6 0x10c60758e508247 0x36c2e2c8eb0fbd 0x1adc07b89e48bc7) (w 0x151c191816910d2 0x1447187e481ef 0x23344b387e48cff 0x48a375c0050cfe)))) (q (q (q (w 0x2c405c815501d2 0x171c2b0867f0f8a 0x1adc69d8b448173 0x2e43c783230a8e) (w 0x178c37587e90ac2 0x1406d87e5119a 0xcbc0e440b9927e 0xd9c19d8b5a81b7)) (q (w 0x392c70c412386d6 0xcbe34a8547096e 0x2d3430285791059 0x1e6c34a8c991846) (w 0xcbc42b433b8f4e 0x377c0d78b76865f 0x30b42a386710f2a 0x12e419d8547065e))) (q (q (w 0x2e449f80bb015e 0xcbe19588ee835f 0x308c5a68579149a 0x20f43cb88310d2a) (w 0x2ec05c8005035e 0x157449441af927e 0x2c7219dc4c10986 0x16746738043086e)) (q (w 0x1af42b581750206 0x20ac4f180e90292 0x32d22f1c4b910d6 0x1a5439483551c76) (w 0x2fc05c86a10bc6 0x178e33881af127e 0x40c169803f0451 0x80c3fd836706d2))))) (q (q (q (q (w 0x52409b813b0ad6 0x155447c834f01d2 0x1a543948c23066e 0x178c4068835107a) (w 0x2ec05c8005035e 0xfe49f80b3017e 0x1f9209bc5431b6d 0x1fd434a80051aba)) (q (w 0x32ca0d7c03f0172 0x187c00287e5096e 0x8a605c803f0fea 0x14c42c2844d1add) (w 0x12e40d78c230452 0x1fd434a80050fca 0x4da05cc0b9007e 0x121426041378a62))) (q (q (w 0x12ba114c569035f 0x1c545ac44b7815e 0x19fe3378bdc8bc7 0x245a319c34f0c65) (w 0x19c42ff83a7191a 0x14c424584ac8dd7 0x111c31e47118ce2 0x181c1a585708f2b)) (q (w 0x2b6445388c30a62 0x22162c786710972 0x24e435882130f29 0x15c43128cb511f2) (w 0x22aa358c69515a6 0x1e5635f86a10a62 0xd5430386b11185 0x12e43ca857111f2)))) (q (q (q (w 0x2e642c78671000a 0x198c1584571910a 0x1e563148ad48d63 0x1e24233c4670c79) (w 0x9ac1638380910b 0x12ae25585c2858f 0x111c30382130c79 0xe6406c84b4888f)) (q (w 0xeb400a800f0026 0xeb245ec6710c16 0x22fe6158db30d2e 0x1e6a471c6971855) (w 0x1fa42ff8aaf116a 0x12d405785d69253 0x114c31e45d78ce2 0x12d249fc4651b5e))) (q (q (w 0x37720ffc5c303fe 0xc461888a911712 0x189465984471271 0x259e2bc8c22888f) (w 0x12ac0c88b610401 0x1fe446586590cba 0x19c418e8a651c6a 0x2bc08244ab8bfe)) (q (w 0x14c42a18cf88ff3 0x8024f2c8bf12d7 0x1a646eb8793190a 0x30ac45f85ff0cb2) (w 0x36255ec539155f 0x11a42d34b45813e 0x19646284b5989ca 0x30ac4ba88cb159e))))))) (q (q (q (q (q (q (w 0x151c3cd4b618bfe 0x22f463a8c9696ef 0x2f7629c8671075a 0x196c69b80130731) (w 0x2f7464b89ad1832 0x2c6a4d6c539075a 0x15fc6f74b1b8582 0x1ae604806a97bb)) (q (w 0x11946a487371499 0x17fc135878b0c82 0x25cc47c478b8cde 0x304e12283689813) (w 0xfec3a380650dc9 0x414346872100cb 0x1674673850d0176 0xcfc60947218abe))) (q (q (w 0xc8418e8e4e9827 0x17fc3388c359196 0xc741d381fe98a3 0x232c32c865b0642) (w 0x1435088ab1856 0x30c20ffc5ff0ce2 0x1e9a455c1ff0a0e 0x7fc2a385710286)) (q (w 0xe9c2eb41ff9156 0x18da2ebcc2b0cb6 0x2c8c4e0859d08b2 0x184c2eb8c510fbe) (w 0x17fc61586870d86 0x386a455c1ff0abe 0x2c8e2a3831102aa 0x1b0c3098e350c79)))) (q (q (q (w 0x17fc5918a650d0e 0x11642a389c10abe 0x22ac283859b0b2e 0x30d20ffc1ff0abe) (w 0xa5c25a48ab8bfe 0x2212591c671150a 0x18a41b5824304a2 0x335c0ad8b23075a)) (q (w 0x1a8445487f500d6 0x1a5c32d8c2d0bfe 0x221646582e71856 0x175c4428e471855) (w 0x7fe0ff86ff000a 0x12ae0ff84ab1251 0x30b4461844712d5 0x111e0ff85ff0ce2))) (q (q (w 0x1ffa12ec25d0401 0x111c42b84ab143a 0x175e615868703fe 0x1e6c3ff814119bd) (w 0x215c25585d70a8e 0x29922ebc1ff088e 0x111c42b85d71c8e 0x111e0ff84ab0ffe)) (q (w 0x339c28681ef0e75 0xd9c12588510b3a 0xdaa0f7c55f06d6 0x38415944ab85ce) (w 0x15ac29445d784e6 0x21460338ab88dff 0x21aa442c06713d1 0x157c57f48a9964a))))) (q (q (q (q (w 0x1b0c117861a9253 0x13040238d2892d7 0x12f47384a1d897e 0xd1436444bd876a) (w 0x21ac39488589573 0x11245f488be9647 0x9ac632863908b2 0x2cc37244498bfe)) (q (w 0xe9c1f448bf817e 0x250261ac3b51863 0x9ec15e8327186e 0x14a2628c7d7186f) (w 0x22d42b586bd076e 0x22a42ce859b19ce 0x31d600286a1071e 0x11240ff45718ae2))) (q (q (w 0x1e72224c5710fbe 0x15c64008beb116a 0x218457f88b50dfd 0x16742cd8ce70ae2) (w 0x112442c87eb1032 0x112605c80050d42 0x30c22b8cd830b35 0x23ac3fa46ff80ee)) (q (w 0x2bfe224857118ea 0x23f4347833f0c35 0x13cc390875f0a52 0x1fac2b888611252) (w 0x166c6738aff10b2 0x1a84224838f0b3a 0xcfe2b080b9000a 0x1e4c0d1818d03b5)))) (q (q (q (w 0x1f5c15e83151282 0x7fe0a481ff067e 0x299428382e711c9 0xcfe34a85ff185a) (w 0xe3e24285c90d1d 0x27ca224c00f0731 0x73415c44f38176 0x3892294c661132a)) (q (w 0x19c467286bb015e 0x207437045718cb2 0x3ac0c086f90db2 0xa3c113827504ee) (w 0xd9c14580ff1c42 0x186e17a80bb06d6 0x186c347ce130209 0x398230dc2f50176))) (q (q (w 0x139423a85ff074e 0xbfa223c4b9088e 0xc40cb42ff8176 0x1c860a3836a8063) (w 0xf92472c16b1981 0x2eba4f9c3ef00a2 0x2bfe3318a9106de 0x1a325d7c2f518b9)) (q (w 0x11ac0074beb8166 0xeec2624c5d88c6 0x121c63e4c7581d6 0x186e0a9861a98fb) (w 0x9ac6328c8313c9 0x27960ff87ff0bfe 0x186c3cd85471859 0x320e0ff81b513ca)))))) (q (q (q (q (q (w 0x320c642c8eb10ad 0x1fa2641c9e503fe 0x32140ff8c8318a2 0x111c55e81ff13ca) (w 0x3a409f810283ff 0x27961a489d6888f 0x7fc2da8671116d 0x22de1a0887083ff)) (q (w 0x31462be84df099d 0x2d742ed89710401 0x1b3c32c869b0d3a 0x25c61a7861f1786) (w 0x141c28a87b31069 0x20d2641c86719e2 0x14543f6879f15da 0x33c45da82fd0a0e))) (q (q (w 0x17a4591886715ca 0x2bb640188430bde 0x219c5da8a5b0fd9 0x17a46c6833f054e) (w 0xd9c17388f90bde 0x21ac5768337029e 0x1f0252dc80310b2 0x1fb43cf8d9b054e)) (q (w 0x2b9447c8bb505fa 0x187c49c86d310ce 0x15f442c85ef0bd2 0x200c52d884f10d6) (w 0x2a9441a47c19086 0x21644b887c094b7 0x98447c47c190d6 0x6e415887d51a0e)))) (q (q (q (w 0x40c2ea85cd0332 0xab40dcc5ed0bd6 0x200c0a380e10da2 0x1d1426783b51462) (w 0x29f42be8d01189a 0x19740a381b895cb 0x97c03a87a895db 0x29643698bf50bb2)) (q (w 0x2bb4401425f869e 0x384572865d04be 0x31343a284cf076a 0x97e53e857d1a02) (w 0x132c6a381990ba9 0x15f42f685eb076a 0x30c02182788f53 0x193c56280ff0206))) (q (q (w 0x3c43a280190372 0x51c3d48a6d01c2 0x122451888351006 0x97c32d866308fa) (w 0x17b40f885ef1a02 0x6e626f857d103a 0x97e43586331005 0x19bc12f8161067d)) (q (w 0x6e4427886b1906 0x6e6421886b0f82 0x4c00780150e89 0x9e627188b084bf) (w 0x31ea319cc831085 0x1ea6435863305ce 0x21ac34a88df1005 0x1554614859a903b))))) (q (q (q (q (w 0x20741b38337156a 0x21ac31986950f52 0xed462846338292 0x1f5432d85e50b9a) (w 0xb0c1608a3110c6 0x1d123d4c5ed0bd6 0x32d429e8013001e 0x340453e8c890caa)) (q (w 0x20762be8ab50d2a 0x207246fc4df109d 0x24e455a844f06aa 0x17321aaca6d0afa) (w 0xaf443187d50bca 0x20762f685eb057e 0x207640e8bb50fd9 0x29b41da835510ce))) (q (q (w 0x200c2f785e911be 0x20721aac84f0f52 0x200c2f785e9076a 0x136426747a98f52) (w 0x196c368481d8912 0x15f43d482a9099e 0x2ad443347a989be 0x15f41aa82a90f52)) (q (w 0x210c0dc8633109e 0x24aa0dcc7c110d6 0x325426843558aaa 0x200c1a086c48c67) (w 0x17ac2f285ce8f53 0x136447447c18bda 0x2ec41a879f0912 0x1d1246fc0af0186)))) (q (q (q (w 0x2e4c1e08d01005a 0x23a6421846509be 0xae2495c6211531 0xf1c42c49a39346) (w 0x198c15c81990baa 0x17ac26a84d1076a 0x2bc09345d58bda 0x20440180ff02d2)) (q (w 0x3c43a28341025e 0x34042ea8a9981c2 0xaec44845d5866e 0xd04097880301fe) (w 0x175412f489181c2 0x14843cf88911912 0x35ac5ca82e70a0e 0x17bc2f48a9b0d52))) (q (q (w 0x27e22eac8670bd6 0x3fc3cf80af0a76 0x4bc5924891996e 0x200c15d87ed1122) (w 0x17ac54d48918682 0x313407087451122 0x175441a848914be 0x12ba2eacd0110ce)) (q (w 0x1e7c06981690066 0xb9c4d287ed0606 0x1fb413d8bf68067 0x148407f879f0186) (w 0xd044018033106a 0x3c42658745025e 0xcdc319850701c2 0x1aa46b58b950d8a)))))))) (q (q (q (q (q (q (q (w 0x219c2f585ef0bd2 0x1e7a019c5d51a02 0xb9c28385211532 0x2a6c3548d6b172a) (w 0x135441a848f04be 0x17a4019881d099e 0x340443385eb0bde 0x132e0978d328067)) (q (w 0x210c0dc84df0065 0x137c680403391d2 0x68c61082b089ab 0x2ac43dd89410052) (w 0xaf446a84d50e8a 0x374226ac67304f6 0xdac0cc81ad037e 0x2f40a98d57020a))) (q (q (w 0x250418e879f1006 0x17b42f582e70652 0x14f412f41bf84f6 0x6b4035425f8a5a) (w 0x17bc36283370572 0x1ea2035c27b0bd6 0x3bc3a28ab10576 0x19cc13d85eb0bde)) (q (w 0x1f040cc89a28bab 0x17ac2f7806b10b2 0x6fc52d406b84f6 0x3c407785d50e8a) (w 0x97c26a87d500d6 0x1b1426588a880d7 0x17bc03587ed11be 0x210c0dc86bf0bd6)))) (q (q (q (w 0x22c2035c8e90066 0xcc035886309c2 0xeb425640339086 0xcc2aa8b2480d7) (w 0x159c45440338372 0x6e4019884f0d7e 0x6e6492849a8067 0x16f20dfc50705ce)) (q (w 0x70c2e7817b0b66 0x21543da883a84bf 0x175620e85fc89ab 0x17b634b852d1855) (w 0x17be3fd81ff0ff9 0xfec07180e70dc9 0xb0447b463393d2 0x1f0603481508f53))) (q (q (w 0x22460a381450ee5 0x1f9a458c05d0571 0x1e5a46fc7e5000a 0x140ff88df116a) (w 0x24962bc8d8e91d3 0xc740c88a810705 0x23a21c1cb190576 0x12e41c185ff10d2)) (q (w 0x268e46283808707 0xe0c0b484b911d1 0xc7404f829c91d3 0x23a45898d630576) (w 0xa761c1816903fe 0x6445408e350701 0xe0e15d8b19063a 0x1e62474c3c1099d))))) (q (q (q (q (w 0x19c405780bb01ee 0x16bc1bc874c81ef 0x137c6a4857b08c2 0x182c1bc86b893d3) (w 0x27a45468a4d148a 0xc21bcc4df0bda 0x10cc35c8a850642 0xc623483a30c16)) (q (w 0x137c0188aab1499 0x225407080fc88d3 0x273c6a480bb027e 0x98c3bc806908d2) (w 0x1f943e685ed06f2 0xde614e8383105e 0x15ec40e8d0118dd 0x122426c8aa5135a))) (q (q (w 0xc8c4738e3288d3 0x4fc0a287990ef6 0x14e44b4866f020a 0x17b423487e701ee) (w 0x1a4472877a81ef 0x17b423487cf01ee 0xa741c183790a72 0x359214ecabd01ef)) (q (w 0x9ec5158d6301de 0x3dc14e878a86f3 0xa76160837881ef 0xacc05683490221) (w 0x2b6141849101de 0x16841cb86110d71 0x137c44a84d109a6 0x2e02088ca570bda)))) (q (q (q (w 0xdbc088865b0caa 0x295c46a82b31aca 0x17b41608deb015a 0xdbc47b8a908223) (w 0x297435b43798582 0x195c3318379177a 0x44652b81110cba 0xb0414082ad1345)) (q (w 0xe0417288c4855b 0x43c16086b51b2e 0x43e15685ed1bd6 0xe5c0c380270441) (w 0x16842d286af099e 0x303c6db40278cb6 0x9c5e54187905a 0x23141c08a81055e))) (q (q (w 0x295c160810f0d32 0xb04056866f01e2 0x9e08885ed1bd6 0x3c228844f0481) (w 0x16842d284cf072e 0x109c007410f8a7a 0xab626785a7088a 0xab42bd860b001d)) (q (w 0x10141ff8186855b 0x137c087813d055a 0x68c158810f1216 0xdbc1bd8a9115fe) (w 0x44407080f1004e 0x295c14e80dd015a 0x3dc24b85ed1bd6 0x28041bc40278582)))))) (q (q (q (q (q (w 0x1e6409e80bd0e9a 0x140138deb14ae 0x2c4c3f3402781ee 0x2b600280af0186) (w 0x1dec23b826f1a05 0x1f3c056810500d2 0x37607b8005004e 0x21a4087c13f0f31)) (q (w 0x44606e80f7000a 0x3dc002810f01b9 0x3840348100821f 0xc8c12c84f50ef6) (w 0x1834540810f0a82 0x37409e87cf0cde 0x9c00280ad0222 0x137c47440ad81ee))) (q (q (w 0x2e6c14540dd8af6 0x1934724410f8186 0xe62087c0c3021e 0x3745c98d01005a) (w 0x15ec26f84610782 0xc629e80308223 0x126a0c3c02f0f05 0x2aac06e850708fa)) (q (w 0x61c53b425989be 0xe0c4b6803104b2 0x3dc05680270bda 0xc60b4816b027a) (w 0x3de0578b1312d9 0x348a0c3c4df148d 0x32dc416425980d2 0x16c415d85411bea)))) (q (q (q (w 0x9643bb847704c6 0x2d5c1cc84d301c2 0x29dc0098015001e 0x17b40188a45030e) (w 0x9e05684df004e 0x3c1ca8b570e05 0xc626f8013002a 0x2b65af80051499)) (q (w 0x2d5a131c96d01fd 0xa764408afd09f6 0xab631583cd0bb5 0xabe07880ef0729) (w 0x6e081801b01fd 0xdbe12582fb06d5 0xde65848b0b0e1d 0x109e1d685370959))) (q (q (w 0xe32222c3011cad 0x15ac35e8bdb19ce 0x142c1fd438d8ac2 0x10400f893a88a3) (w 0x3fc082849f0936 0x926124874688c3 0x146c3a787bf002d 0x33a2234c5070a2a)) (q (w 0x8f467644f585ea 0x103e0fa81ad081e 0xe1c2d2c2811711 0x574506460d97e2) (w 0x191c4f585be8c23 0xbdc147828b02f6 0x140ff88308c57 0x160c2c08db68cc7))))) (q (q (q (q (w 0x1f9c0ff88de8d5f 0x19fe2ff867e8f07 0x1ab238dc4210e35 0x120c24d478b8a0e) (w 0x290a05bc0b70f7f 0xb9c4d748698a6e 0x26bc24d48818936 0x2206057888091cb)) (q (w 0x1732473c5070f65 0x258a2e6c5cf174a 0x26bc51248e98bf2 0x574017490b8a42) (w 0x12142b488f49347 0x2ec05985250dc6 0x12163a180bf0186 0x32b2292c34f0da5))) (q (q (w 0x304371474385ee 0x19e425648f5816a 0x146c5c584b4935b 0x19924f4c6790a0e) (w 0x19e45e949f984f6 0xaf40d281d89403 0x9346c886a8941b 0x16452c424d860a)) (q (w 0x28ae13d82bb12aa 0x277236dc0b30db5 0x5d44254a5b8186 0x2a161e6892a94bb) (w 0x7d4108821b03c9 0x2a661d38c3283cb 0x23a459c8b310e1 0x112e0b280930896)))) (q (q (q (w 0x22ce43884e91165 0x20f254cca99122d 0xa0410048b39166 0x37456a4aa59aca) (w 0x136c24488c10a56 0x80416f82b8957b 0x2d741418a05034e 0x2d1c07f4ae581de)) (q (w 0x21ca0acc15502b2 0xa743d385430606 0x2d9c3b1809f019a 0x2bc26d8489051e) (w 0x1d8c1e48158853b 0x1fd406a80cf0f4e 0x5ec55e8857053a 0x1ecc1d384db0cea))) (q (q (w 0x20f414c8035015e 0xa7601c82ae82b3 0x3a1e4c0ef15c1 0x134255ec5450a66) (w 0x2e42570c4890aee 0x8241b54aed8cf2 0x278c2cd4aff841e 0x1dbc272850710ae)) (q (w 0x1d8a589c48d18d6 0x1a4c0578b131516 0x6440ca8a81027e 0x2dcc3d382bb04f6) (w 0x2a2e41e81591096 0x2442589c17510ad 0x29c3b14b198582 0x32ac540805b1936))))))) (q (q (q (q (q (q (w 0x47a053c1890582 0x23a08fc09f014a 0x47c3b1804d00a6 0x84410c878902ca) (w 0x29c3ee819704b2 0x1fd407088b50f4e 0x2ec181828e80a7 0x23c2258bb89647)) (q (w 0x23e0fa82110432 0x2a040cb82c104d1 0x28a40a28789011e 0x3fc080813d00be) (w 0x1fd459187a701c2 0x5ec42581ff10e6 0x2a04135837e811f 0x33f435e42698582))) (q (q (w 0x215c3c4845d06ff 0x9a409e816902ca 0x21ac0cb805310c2 0x7fc4398b230f4e) (w 0x14e3fa856b02f6 0x1b742ce84370e7d 0x1844f1845d0d7a 0x59408188570f12)) (q (w 0x20ac435813d02d2 0x44a134c84b0ad6 0x21fc08f812709fe 0x14c0fb821904d2) (w 0x21cc59187a701c2 0x2bc0bd884b03fe 0x1fd404780bf0166 0x274c35440539452)))) (q (q (q (w 0x353c430408f87ee 0x10fc0478b5d04ee 0xb6c672830f0986 0x141c3d386470c9a) (w 0xd41fb8b230512 0x5ec41580190072 0x38442581ff10e6 0x2a2c02982e70fea)) (q (w 0x23a089c83d02b2 0x2fc2618d4f087e 0x191c326827705b6 0x2184047c289051e) (w 0x85c0898197014e 0x2a2c3fa805305ce 0x21cc0bd882b01c2 0x20f40ac884b03fe))) (q (q (w 0x1674620813a80a7 0x278c19b878901d2 0x67c1c08a41027a 0x1c2442b826b1096) (w 0x1fd459187a70582 0x5ec42581ff10e6 0x85c6e5830e814f 0x2c8c3d382c1014e)) (q (w 0x212c0ff88730fea 0x252435440a782f6 0x191c057867519ca 0xa241478ca70a0e) (w 0x1fd4173821707ee 0x44e0bd81ff10e6 0x1e2408fc0e904b1 0x14ec589416582ca))))) (q (q (q (q (w 0xd4093c1270a0e 0x49a0cfc707032e 0x21cc59187a702ca 0x34aa093c17b03fe) (w 0x8663ee821780d2 0x17c42b84770125 0x3a416d810113c6 0x2bc14682190f12)) (q (w 0x5940cf8211024e 0x29c3ee87070226 0x5ec3fa8b230f4e 0x24e42581ff10e6) (w 0x4fc07f80af06ad 0x1e9c15d867901d2 0x14c049884b16e6 0x2bb2029c159107a))) (q (q (w 0xb9c3c54093891a 0x1d5c12940a78ede 0x1c2c371871901d6 0xdac1b382270e26) (w 0x1c4c1df86e28227 0x19c62482d5045a 0x21ac02481c90386 0x126326817b1056)) (q (w 0x19d420c83a71b3d 0xb546314127836a 0x17f43a986e105da 0x20f40ff887310d6) (w 0x14c40581591096 0x31f425e84c282cb 0x1c341d3847901ca 0x1aac38782f706c2)))) (q (q (q (w 0x1e240b284211616 0x21ac0248251048a 0x56442581ff10e6 0x193432380531016) (w 0x20f445985f9024e 0x17c3da885682cb 0x92c57f81c902c2 0x20f40bd812702ca)) (q (w 0x17e445980531016 0x3ac55182da82cb 0xd9c11387130dc6 0x10840a38aff06d6) (w 0x9d414783f7017e 0x6343fa82f704ee 0x20ac43581650fba 0x20f40ff887302f6))) (q (q (w 0x14c40581591096 0x39404d80fe82cb 0x9141b0870f0e1a 0x18045008ad48137) (w 0x49c1d3819f9606 0x26c02484190b6a 0x19e406a888d0fba 0xbb417e87f50f4e)) (q (w 0x2ed428382e705f6 0x191c0b28d7f0d52 0x20f40ff887310d6 0x14c40581591096) (w 0x16e40cf40499166 0x1f7420c81270b6a 0x6842e586bc8137 0x1dbc42b847d0c9e)))))) (q (q (q (q (q (w 0x70c0318c4917c6 0xbec435809b0392 0x1e9c06a888d0fba 0x1fd433c82e705fa) (w 0x7fc439817b18f2 0x21cc02486a70a0e 0x212c029880b03fe 0x26e41e88b302b2)) (q (w 0xb8c093cc5f10ad 0x1e9c06a809b0d46 0x12463c87f505fa 0x202c0ff887302f6) (w 0x20f40ac884b00a6 0x26e029880b0e42 0xb8a093c161024d 0x317c1b588570d4a))) (q (q (w 0x1e9c0ff8873024e 0x212c0ff88731432 0x26c50c87a701aa 0x5ec0248c790fea) (w 0x202c41e81ff10e6 0x26e0ac884b00a6 0x167c2cd843908bd 0x59c27285a8824f)) (q (w 0x11e442b85550a76 0x19c378838d18fa 0x285c0a38d0d00c6 0x21ac3ee82510f12) (w 0x5ec0248c791056 0x202c41e81ff10e6 0x26c0ac884b00a6 0x31e43fa818d022a)))) (q (q (q (w 0x7fc439817b0092 0x212c029880b107a 0x2b445ad416582b2 0x34340c687dd00c6) (w 0x20ac4358a171676 0x5943d3887302a6 0x12463c87f50136 0x21cc0bd80531016)) (q (w 0x20f40ac884b03fe 0x14e1db84be8093 0x1b5a04dc2fd0c21 0x56624e849b073a) (w 0x18aa0b2c5771911 0x30c47d819f873a 0x8663348c6c8343 0x12c2116c3c70e05))) (q (q (w 0x107c6b442698a66 0x46c24f8b3d00c6 0x2f407f8851020a 0x81c102828e8237) (w 0xd4050839685ab 0x302c5a28ae08143 0x19d429584d90962 0x35e41b4438d891e)) (q (w 0x14542c5859e876f 0x107e3048e0a877f 0x112e1fe84070a9d 0x117e5ab83c1001d) (w 0x22223bc52b1b6d 0x9e446f4089847e 0x25da11fc7f3092e 0x8fe11f87e51192))))) (q (q (q (q (w 0x1d3225ec00b01b1 0x290c6db45b98646 0x172e2f68a471bea 0x193e232846f1b6d) (w 0x1a8e07880ef0ed5 0x16aa352c53f1b6d 0x1b5e5238ccd18c2 0x16ac2d885770c9d)) (q (w 0x1d5c2bb86a48eaf 0x1a960b48a470dae 0x47e0b5811f0ee1 0x2e542aa84e50b5d) (w 0x1f9425c87830fe6 0x179431b86130012 0x141c5b246d78f8a 0x11d436b85f912c6))) (q (q (w 0x179400487e5023e 0x1e0c3f987eb0f8a 0x1b5e4c487f10972 0x1e2e52a86131729) (w 0x1fcc36b857304d6 0x11da36bc4b90f06 0x13643ab8a4710d2 0x2e54099825888ef)) (q (w 0x1f1401387f31536 0x4ce23b816b0ee2 0x1d5e33a85391155 0xb3429185111471) (w 0x9342fc8b890d4e 0x4cc30986370c7e 0x1a43ab87f30d12 0x5ac1c687710c9e)))) (q (q (q (w 0x1364352878f08ee 0x4ce3e285e50fc2 0x28e437089f51535 0x12042ea841d0ea6) (w 0x127c17883050c92 0x14844728a250d4e 0x1fb43f0878f12da 0x4b443d424d8d12)) (q (w 0x93426f86a4825b 0x9363e285e50fce 0xe3631b825b0c5d 0x1f9c099824d0fc9) (w 0x26243f887eb0dae 0xc4471a86408267 0x19bc4558df508ca 0x4ce09987f3113a))) (q (q (w 0x5a43b8896d005d 0x5d2126c13d02d6 0xc3c1c243118a2a 0x189c20f897e88ef) (w 0x2e2425d863f1b6e 0xe0220fc69d0d36 0xb0c3f845118b4a 0xe361c686408587)) (q (w 0xb0e16189750fe1 0x15cc5ca8a61097d 0x11fc4b887f50a47 0x1fac2da80050fe6) (w 0x169616180090bca 0x1662352c46b178d 0x18c324893b1756 0x1e3c08289c70a0e))))))))) (q (q (q (q (q (q (q (q (w 0x18143db80f70d72 0x2c344e887f314e2 0x1abc3f484110292 0x1f9c3f685550afa) (w 0xd3c16185e50b4a 0x156c3d540f78fea 0x4f44e88ae30872 0x145435582e7070a)) (q (w 0x26fa161c7ed0fc2 0x11bc2d683850852 0x182416187e9049a 0x1a6c3128db70822) (w 0x1b4c32886590d0e 0x3dc5318d8f1b2a 0x1fac3fa8359069e 0x99407b8b70849b))) (q (q (w 0x3de3fa87eb049a 0x187c5e18a210d5d 0x16943f387f501ee 0x1fd407b861f0a4a) (w 0x9361a489de81ef 0xb0e12d8a911c69 0x109e33a84271b6d 0x412214c6011b3d)) (q (w 0x2b943b5452582be 0x19d46dc81a91c8a 0x65c6ba45998b6a 0x314a2d2c00d0b32) (w 0x16d433a85a50c06 0x16d459787f48b4b 0x141c01a84b48eaf 0x17e43018963032e)))) (q (q (q (w 0x36846cf85c10fe6 0x1ede2da85c70cea 0xecc3b583cf17c9 0x1d5c2d284890f6e) (w 0x115404443b38b32 0x1fa428389808113 0x115623a87e90292 0x22222ccc1490b3d)) (q (w 0x180c6cf45a5911e 0x1ede56f87c48eaf 0x18f43c782431a89 0x184c61584550a82) (w 0xd0436386c90d0e 0x1fcc2ff80270fbe 0x2226548874c90ff 0x36da446c65b0d6d))) (q (q (w 0x395422a889d91c6 0xb0c44486a50c82 0x118c44e48b38bfe 0x17fc352864108aa) (w 0x23262b38e52913b 0x390c2f285b50fd5 0xcfc3fa48df8f8a 0x38cc0b685ca91c7)) (q (w 0x9b445987e909be 0x19bc2ff88df04ae 0x1a8411f87f10f06 0x24cc47148e5913a) (w 0x1dc4472816311c7 0x227412188df04da 0x19bc2ff88b30fbe 0x58e350823f0fe2))))) (q (q (q (q (w 0x1e0c3d989bd026d 0x1b04204825e826f 0xcfc2cd83370fea 0x17fc337816112b6) (w 0x1fa406e8df484bf 0x90c3c1850704be 0x197c33082cb0f8a 0x19bc72185b50fd6)) (q (w 0x58c16187df0bfe 0x196461586a1047e 0x58e2ff866f1c86 0x17fc33784ab0d75) (w 0x1f7c12188e284bf 0x15040b644098586 0x1e0c3f484df0b96 0x1a640ae825f0812))) (q (q (w 0x58c13687930ee2 0x58e12182c30fbe 0x58c68288e30fd1 0x34140a787e884bf) (w 0x159c4e4440982c6 0x93c21d88c88957 0x2c9c673859d15ea 0x2b0412f87ed0fc2)) (q (w 0x1fa4204833f0fea 0x4dc3f281631a0a 0x97e011895c826f 0xcfc3fa8567026d) (w 0x58c68287e90812 0x36dc22a8736826f 0x222435286411caa 0x17fc0b181370fbe)))) (q (q (q (w 0x159c62141378cde 0x126412f849a82c7 0xcfe1fe858884bf 0x10260a487e10f6d) (w 0x2061d280810865 0x33fa2c4c47918a9 0x160c49c45cb84de 0x25ac36346c18c4a)) (q (w 0x1ede32785a68e6f 0xb3c353896f1729 0x2276344887b1126 0x16aa0d4c5b50351) (w 0xad22d5c5af08aa 0x1dba459c28301de 0x238e24688df819a 0x239603783c51861))) (q (q (w 0x97e23f855704bd 0x24ee24484db16cd 0x36da4a4c0d31a81 0x55444e496b8a6e) (w 0x25be2448916913b 0xea428280a50815 0x2272282c48908be 0x134244ec59b02c2)) (q (w 0x109c35f8489067e 0x25de20083fd0912 0x10041fe8489084d 0x227628d889c884f) (w 0x3842138cc70fd1 0x109e4b780af12ee 0x25de4b7893b1291 0x282a25ec0110979)))))) (q (q (q (q (q (w 0x25bc05780ff01c2 0x26064bb878f02aa 0x22744dfc1370fe5 0x25dc3c789810aaa) (w 0x15ec6db489d8fda 0x38452f49778aee 0x25bc057813f01fe 0x109c44e87e912ee)) (q (w 0x1e3c62689489303 0x22743f489771302 0x109e244896f084e 0x109a44ec20706d1) (w 0x160445e442789b6 0xc841a58ab51c3a 0x19c434a88a70d66 0x109c3fa851b0fe6))) (q (q (w 0x169a45ec78f0a0e 0x1fd426c857d08ea 0xe84282496f884e 0x252425884af0ca2) (w 0x136c57e893b099e 0x252425749778912 0xe8649d84db0742 0x1fa445e89770d5e)) (q (w 0x141c21387f512de 0x1e3c28d87f2917b 0x1abc28383a1026e 0x109c3fa857d0fd2) (w 0xc2634a83088d5f 0x1fcc2138b990fe9 0x141c26c87b69277 0xe843c747b78d5e)))) (q (q (q (w 0x10043db87e90a36 0x16a21d0c5071276 0x19c418445a982ce 0x234e4698d148f6f) (w 0x24ee28386af12ed 0x1fa428d87b70fe5 0x141c35784270fea 0x3fa4a4c93b0f1e)) (q (w 0x117c34d8505096e 0x1e3c0a983a10a0e 0x207445e87df1276 0x29f407086af189a) (w 0x136424484270fea 0x14ac4b543a19292 0x2cfa282c7b3096f 0x1b6a357c3a9055e))) (q (q (w 0x1a743c946db817e 0x367234ec63f0d9a 0x764109c2d70426 0x24ee05d879883b3) (w 0x252607180e71c0d 0x1b824b5c0e31a1d 0x35a24b7c33d0672 0x25de24e849b0836)) (q (w 0x260641381ff1019 0x2f5a1e5c3cb1a3d 0x247a4e3c6770b6a 0xaac373491f8926) (w 0xae2373c27b053e 0x274e0d68a3b047a 0x277e2278a8f0029 0x124c33b85b50bbe))))) (q (q (q (q (w 0xb5c153829e93eb 0x2c0c00a42a784f6 0xb5e2e085bd0856 0x16d405582a50522) (w 0x1244246865b0cee 0x1772055c4930152 0x28c05582a713ea 0x1772051c6770b6a)) (q (w 0x199434f85df13be 0x19dc2da827b0146 0xa9414a82d68157 0xb7c05586e7013e) (w 0x199417082dd0d3e 0x19dc13d85b50146 0x1fec17e87968147 0x6b45eb82008157))) (q (q (w 0xa9e05186770b6a 0xad410082951b69 0x19dc13d809f13a6 0xb5e2da82a70146) (w 0x6442de821d0545 0x376410042dd8cee 0x28c15382d705ba 0xf2a051c27b0b6a)) (q (w 0xe542dd42a78b6a 0x16d45c682a70bfe 0x202216bc0a30cee 0x2e341cb42dd91d6) (w 0x16d42ee85db0362 0x10ae30f82e18146 0x1d8c3ae86891b8d 0x184c05182a70eca)))) (q (q (q (w 0x2e3421582d705c2 0xf3c68f42a78b6a 0xec4310800e85af 0x11a44b142e1872a) (w 0x17fc3ae80310ed2 0x17e41ff84050a3e 0xb842e085bb032a 0x6b44e382011322)) (q (w 0x19dc13d85df0bb6 0x16d415382d70146 0x3c4c88b7a835b 0xe5c0ca85c10762) (w 0x28c33b827b138e 0x6b41e685b505ae 0xc9c15141ad854e 0x2b1a153c6770322))) (q (q (w 0x19dc54089ab0322 0x1f3400287ce85c3 0x10ae1d685ba8763 0x1f943f880090fcd) (w 0x10ae33a842a88d3 0x124e41c8005108d 0x12f228fc7070865 0x122c25984ad0a66)) (q (w 0x120428784f88967 0xadc13d82ca8903 0xe9c3ab44f98572 0x105c46745db8cea) (w 0xdac1b386ad044e 0x1cd2373cb091616 0x2ec0a842cf859e 0x344c21088ac82a3))))))) (q (q (q (q (q (q (w 0x13c434488930d52 0x21ec22186890d56 0x8cc4bf47079536 0x3012119cb151846) (w 0xb0466a47358cea 0x190c62386d48eaf 0x82435448ad8d0e 0x3522104c2fb06ca)) (q (w 0x19e446b43658a72 0x1ea61a687a891af 0x2d624a6c66f1299 0x150460d49918a6e) (w 0x230627288c0938f 0x8b2492c69b1249 0xd34170422d89be 0x274e3348b6085c3))) (q (q (w 0xb3a2d2c5830b49 0x17ac2f142cf8bd2 0xf7633383dc8bc7 0x9222a9c0b30aa5) (w 0xde2124c24f03da 0x2ba4373424f95d2 0x1b9e06688c686f3 0x316a4efc4751629)) (q (w 0x126c20d810105a2 0x2572168c8fb08fe 0xb4443e8001087e 0x30c3f9400198b6) (w 0xed40748c5a85a3 0x180c53949f59956 0x180428f8df09417 0x28ee1328e0c8a3f)))) (q (q (q (w 0x1e1c03480e91a61 0x11d4320826f000a 0x2022521c0050fe6 0x16d423f8a430526) (w 0x140d689f50fb6 0xb7600282dc8527 0x1a7c187810d13c9 0x279671387a4821b)) (q (w 0x18046d382dd021a 0x180c1008b03000a 0x148c2da8b5d0526 0x10a2149c5b508fe) (w 0x22a450e42dd8746 0x2dba291c5730853 0x143c6b08d4b1752 0x35ba1f9c47f07e6))) (q (q (w 0x54009800f072e 0x31fc24d48a995aa 0x287430f8636943b 0x180428f85070a7e) (w 0x6b458188a90746 0x27d42da847508fe 0x1a6c4b348a98526 0x42e141810a92cf)) (q (w 0x4341008b891c19 0x21cc23a81a11016 0x1fd42da8b5d000a 0x6b414988a912ce) (w 0x4344af87a6821b 0x259c43981ad0fea 0x43600282931152 0xda409e8c3b0b59))))) (q (q (q (q (w 0x20042f287c68527 0x8442df839d0526 0x180c539824304c2 0x357c291429391f2) (w 0x11fc430868910b6 0x2e52291c4ef021a 0x242b985c98b92 0x2291c52308fe)) (q (w 0x2bc24d849d0a3a 0x202c0d087f5194a 0x3a443e85551896 0x11fc50f87a70a5e) (w 0x2420c84ef08ea 0x6291886b021a 0x144048deb13c9 0x106c00f8d6889df))) (q (q (w 0x127408280e501d6 0x2f40a98cdb0936 0x23ac277452388fe 0x21cc42f85e50fb6) (w 0x43400480050002 0x1b4419b82928003 0x4492869b0af2 0x43423a800908fe)) (q (w 0xe8c6de8a628003 0xa4e34e86251b4e 0x72c34ec8f90f79 0x1a946de879303a6) (w 0x15fc6d383a31be2 0xe3a149c4750526 0x3294168438f8ad2 0x15bc0294569815e)))) (q (q (q (w 0x148c1c785690a4e 0x163c149887309de 0x209c433800108fe 0x43442f85e50fb6) (w 0x32f2029c0050012 0x28ec40042938aaa 0x37c46d5438f94c6 0x298c4b981910c4a)) (q (w 0xa4c1c781a10fd6 0x4086847510c2 0x37c453b410d80a6 0x29cc31282610422) (w 0x298c23a860312e6 0x37043fa438f8bca 0x202c0ae81a106d6 0x1624121826b0f12))) (q (q (w 0x2a4a277c05314aa 0x6843fa87d70626 0x1fd454a87a68343 0x684405827d1bd6) (w 0x686029847f0402 0x95c31486a515a9 0x180c1308a728a47 0x68429184ee8a4f)) (q (w 0x179400087dd0a4e 0xe3a0d0c009021a 0x43400081a10526 0x172421440018012) (w 0xfcc42d8d5f0ae6 0x2400086bf0d12 0x1772000c05308fe 0x14e32c897f0462)))))) (q (q (q (q (q (w 0x2a1409283a30061 0x13c4355410d845a 0x2a0415841258d16 0x43fe41a18576) (w 0x226a116c8070ff6 0x33463342938606 0x140ff8832871f 0x13be0b38bd88853)) (q (w 0x32b443044f18a82 0x271c477857d05ce 0x2002291c0051082 0x271a291c523004e) (w 0x21042918dab0af6 0x15dc4e34523800a 0x148e00288410a46 0x148c41984d909e1))) (q (q (w 0x15a40ff88408ad3 0x2102291c5231066 0x150447644298852 0x20040a589e08ad3) (w 0x21842b482e70646 0x34dc291877f0d2a 0x148c5558daa8a47 0x148e21485410bda)) (q (w 0x15045a4810f0fd5 0x10a429184d91066 0x10fe21f8d58821f 0x148e21d84391729) (w 0x23dc2b4cdb90401 0x3c415c456f932a 0x198414085688b13 0xacc140856e8ad3)))) (q (q (q (w 0x1f6c0ff87cc8adf 0x177629d8c188b93 0x18a6245852b0f85 0x21ba3c9c15f0f0d) (w 0x37da3deca150002 0x7c28986dd1a22 0x126c07280eb00be 0x23ec1ce80ff020a)) (q (w 0x13b423f882710ce 0x1ef442a84b9092e 0x10dc2848b1c81cb 0x167443e859b008e) (w 0x209c43384bf19ce 0x3043de885508fe 0x353c19d8102808f 0x155c3c0847f0fde))) (q (q (w 0x30405a80470aba 0x11fc413886701ca 0x21540a487bd10aa 0x7ec36f40478f7a) (w 0x3960ab8d6e816b 0x3ae4048989008d 0x55e023898d047d 0xcee2ec8e6d0365)) (q (w 0x3ae07587a102ad 0x35d403981ad032d 0x1f6c2f2885f0bb6 0x55405d89dc82af) (w 0xd43b785330f4a 0x122c0d687f3032e 0x136c1e188491b4e 0x55c1f784d507d2))))) (q (q (q (q (w 0x35d41d385db05ba 0x179442f84970cea 0x30f20abc7db08f2 0x154464880904de) (w 0xfa41ce8c110f4a 0x2a1451183c708f2 0x184c2da8b2f10e6 0x156086885513f6)) (q (w 0x1d7405182d11389 0x15402f806d00e6 0x11c424810d10aa 0x217c33d81571076) (w 0x1cd2023c7db0bca 0x369c140869f0916 0x16d45ae8b030402 0x15633a82dd0bb6))) (q (q (w 0x179442f80eb1076 0xb4471140a38fb6 0x215402a883b035a 0x1e1c0518849021a) (w 0x1f6c2f2885f008e 0x28e299876e808f 0x1cea0abca35158d 0x9ec15a42d18aca)) (q (w 0x17662b2873e856b 0x1ea43ae804d1419 0x3fc05782988d3f 0x166c2aa84d101c2) (w 0xe8436fc48909b6 0x15a21d0c7e502c2 0x22f436f47818cae 0x20842d546df8292)))) (q (q (q (w 0x25cc11945ab90d2 0x187c4b386d30c9e 0x1ef60b08ae28467 0x35e21dbcadf076d) (w 0x51456f47ef95be 0xebe1d784ae9043 0x97244dca7517e1 0x19a4627425d84ce)) (q (w 0x22f62b288ce9153 0x1a0247bc14f131d 0xac48e48fb9826 0xf7a4e2c65f1866) (w 0x180c5be43df8a2a 0x1fa4188823e938f 0x1f9c33d88a1142a 0x1cda11fc93709c6))) (q (q (w 0x157c599873b0ebe 0x1fb43f086890b8e 0x2e43f985190a16 0x1aaa3afc55f0b36) (w 0xb3e3448963059e 0x1d7e3fa81490ebd 0x195c3308dd90ad1 0xb044324569834e)) (q (w 0x1fcc0d385690b8a 0x47c5b245698172 0x1fa43e280010fca 0x15a42e2823f0fe2) (w 0x19d42da8bcc8ad3 0x2e43f989630bf2 0x8fc3f880010fca 0x115425b862119de)))))))) (q (q (q (q (q (q (w 0x43f285690a0e 0x1d7c11f87f10fd2 0xf3c45c40b98fea 0x22cc683876b01e2) (w 0xf3e0d382c104d6 0x2a6c332866f0fe5 0xa0c15c833705be 0x1dac100849101de)) (q (w 0x1fca16fc18f0312 0x184c16f867f1aa2 0x16d467781a91bb2 0x1f9c0d383cf0fbe) (w 0xb3a0d4c7f50172 0xd1456f80bd1ae2 0xd042ba812f0996 0x1f943f087ed172a))) (q (q (w 0x1fcc54d87c5084e 0x2e43f38613026e 0x1f9c4fd81a90fea 0x69c6cc80b98172) (w 0x6c37841a98b8e 0x11f45df86d4859f 0x206c6db42df8cb6 0x25621e7c61f12ce)) (q (w 0x176c25bc20112fe 0x132e31685b50cea 0x1b5412f868710b5 0x145425f85550aba) (w 0xb7c26587e508fe 0x35bc1e783b50fd2 0x2e43f68c1f0c3e 0x16d43c187f30fce)))) (q (q (q (w 0xf3e59480b884bf 0x1f7a265c6bf01ed 0x15f43f484cb1a2e 0x1ca43f983cf0aaa) (w 0x1f1405c83b30fca 0x1dc212fc25f0352 0x1824392826715ae 0x259c119857f1b6e)) (q (w 0x4e40768106879f 0x1bdc3a3843d0276 0x2e1c67387130a16 0x91459d859b17b6) (w 0x53c2b0836904a2 0x1e0c3f983cf0fd2 0x1fb43f283b30fce 0x3b63e282030fc2))) (q (q (w 0x2cec1df88bd1a2d 0x18f21d9c14f1586 0x1fcc30386b908aa 0x914173861f0766) (w 0x1fb41b483670486 0x1f140a782030fc2 0x23e41a787df01da 0x2e40d4825f066e)) (q (w 0x1f9c2be8232879f 0xd3c3ef80ed0002 0xcdc11f87f111f2 0x1fa405c81a904be) (w 0x36ec3e240b9879e 0x1fb419b87ef0da2 0x51c53182030fc2 0x6a6122870e81db))))) (q (q (q (q (w 0x90c505423395be 0x298c0a380ed06d2 0x258c2fc863881db 0x2bc430986151c06) (w 0x1fcc3448a9b1676 0x90c6568207026e 0x1fd41a081471266 0x1fac3f087ed01da)) (q (w 0x258443f40ed8172 0x3b42be87f50aaa 0x15944fe874681db 0x2b0c68b83b30f7a) (w 0x1fcc28a8b09077e 0x53c3f087ed026e 0x1a9a076c0ed0fd2 0x17f4112822b1262))) (q (q (w 0x2c24467833d06d2 0x97e39d87551676 0x40758a110fd1 0x1fc407687e70f06) (w 0x1e0415940ed847e 0x1fcc54187e68767 0x3b43f284270f06 0x31f45c382ce879f)) (q (w 0x15840748d0d0776 0x1f9a167c1610d7a 0x1fcc3f082cf0742 0x167a09bc7eb026e) (w 0x2e409b43a186f2 0xc2209bc7e901da 0x1b42184c8cd0a72 0x5043438367066e)))) (q (q (q (w 0x14ec3c78aa90d56 0xc243f987c30a0e 0xf3c3fa81370aaa 0x1412184c0ed0fca) (w 0x4dc07687e501ba 0x10f607484c4879f 0xf9c0578ce30f1d 0xe9c48b84550a76)) (q (w 0x10f41da84e50f86 0xc2409b80ed0fca 0x33f209bc3cf0fce 0xf3e26283098036) (w 0x193c1f384a50b4d 0x13042aa84e50916 0x1f9c07084c3076a 0x1f9409b847d0912))) (q (q (w 0x17743c7445581da 0x134081876b02a6 0x384272845500be 0x3b43f28137091a) (w 0x1d41658a3c88ab 0xb2c48044a58016 0x12943b5806f009e 0x12341ac80b9047e)) (q (w 0x115407687e5026e 0x3a461a84c288ab 0x123423e876b1962 0x4dc24487e70916) (w 0x129622a80ed0fca 0x129400583a91bf1 0x122405c84e508aa 0x115607687e5026e)))))) (q (q (q (q (q (w 0x11543f487e1059d 0x12243f387830fe6 0x1fac07687e5026e 0x105c35340ed8172) (w 0xc2209bc5190b2e 0x52435e80e918fa 0x146428582cf8ac2 0x2e43f587ed02ea)) (q (w 0xc2625c87830fe6 0x1fd222ac4790dfd 0x3b43ef8567121e 0x5241df873e894b) (w 0x12943f087ed0812 0x1b7c3f285650ab6 0x3b43ef83090fce 0x1f9428a8c428813))) (q (q (w 0x1f7c18487e70dbe 0x10264df840901da 0x159c3fa841f1b1d 0x167c2cd84590aaa) (w 0x102409e89bf0a2a 0xc243f386df0fca 0xeca184c0ed0fbe 0x1d43d643b38f52)) (q (w 0x1f9427289168813 0x1f9c07980010152 0xac43518b4500b2 0x7ec3c084090766) (w 0xb042938a810702 0x1f7c0138deb04d6 0x1fac2f287c501da 0x107e11f87f10172)))) (q (q (q (w 0x1aa45b886451995 0x190407485f9043a 0x249458d864f05ce 0x2e413586d70fea) (w 0x3b43ef80270fe6 0x16aa252c3090fd2 0x47c25c846909ca 0x1fa407687df083e)) (q (w 0x12943e2823f0612 0x47c36b87f4823f 0x1fa407687df0172 0x17e45a9411f8612) (w 0x148435586a705ce 0xb041358deb0f1e 0x1fcc34480b90266 0x1f7c18487e9004e))) (q (q (w 0x1f9c21387e501da 0x36e43e240b9823e 0x3de07687df01ee 0x189407b85050fc9) (w 0x194432c86d314c6 0x1fd41a78a310afa 0x1fa408f87e70172 0x2e607687df0612)) (q (w 0x15b409785750f55 0x7c01281c881db 0x167410389b081ef 0x2bd447e8add19ce) (w 0x53c1b489e11192 0x84c31e411f8682 0x189423286d3025f 0x14b429e8b5f0afe))))) (q (q (q (w 0x1a5461585ff14ca 0x181409786b88267 0x81e4d580b8825f 0x328a11fc7291081) (w 0x1684097430988ea 0x2f746118b5f0b46 0x1a5439489670c3e 0x14b429e8b5e825f)) (q (w 0xc7618e80b8883f 0x2d7a213c41b132d 0x1a7a234c5790afe 0x32942818157019e) (w 0x63413e88c50cf2 0x249c26a415783fe 0xf9a13ec5d10c92 0x129627286291b52))) (q (w 0x26ac57d80af0d25 0x13065b987a50cf2 0x682261c50702c5 0x5d442a44cb84f6) (w 0x29fc3b784e50a0e 0x32a425c80f3091a 0x13040fa84cb0356 0x4d5815e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(2,16979255381),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,2147663877),(16,468400752277233669),(19,16980385985),(22,118761216065669),(23,22542136016913),(24,1013429777355882700),(25,876630),(31,1139537711398051893),(35,1134999473396588649),(36,139649050722388),(41,9408970011955728621740),(42,138553968992380),(50,2150158271677774314969486728437766),(53,73752592545788292178264270),(61,59243416400319521383055493),(64,8707854109071897763973),(65,66498484113164671900614789),(68,16040190086),(71,309516142871230884815804071958),(73,972894630655205523),(75,124809201172684),(77,562985690300915729),(80,896314743211597958),(81,986405430476644500),(83,7859258835235798753388),(85,7822284264151601283133),(86,9335034403677772824780),(90,76169447907695389121503388),(91,50583239565331),(92,1474612),(109,257511175171498902040569094152),(110,123709488251087),(111,139653010940118),(114,1148544905082757202),(117,138546787311701),(118,314468810017970599256520122409),(123,468412297619251205),(124,1013406683718885509),(132,14563614787),(133,986374640124461203),(134,15503990999),(135,1139537164662710374),(136,15101255887),(137,144294180267732053650733324581469654499332),(140,27808282570471177405546516),(141,3394583748518984548381),(143,4685950429615350104129),(144,66498963579883003948712076),(145,122106193731489567527477280),(146,68725852823612),(147,12396648917279309037584),(150,572025876313808919),(151,77078356093389130263961686),(153,1148557008301637718),(155,563017030140936269),(166,85771571437601),(168,29139004432392),(171,7859182269645496221783),(172,1139457440472277012),(177,8523620444),(178,1013430327178879126),(185,53330676514864),(186,6510313559),(187,4612122914324513988628),(188,1144045712428376238),(192,1315075283132653572),(193,1315079681447600132),(195,123709488226464),(207,562987890934980628),(208,869294245831606438),(212,119687567144357779625836585),(214,1892533),(215,51683154124822),(220,414377898989232148),(223,995399427202392084),(231,69827377856572),(236,57733181584613656612864136),(242,139653413183653),(244,88255421988844984502124548),(245,15973351569),(247,21103644608690190752616251699107201053),(249,307041168638452088749129302044),(252,572025878662881333),(253,1135011022027219100),(254,21104030009139818081447655068085469228),(255,16980287575),(256,12483674284),(259,106115557081140),(260,563017027993190445),(265,12819341489),(267,2751627281),(268,136904701411492),(276,69825095983126),(278,9150598488138068787264),(281,2150145887743429941191824487292960),(284,139103388999853),(287,9408979005958091751510),(291,14610298719827592028177),(292,2150158271677774314969489882955825),(294,106115422797974),(295,14610384306913283522592),(298,2039977),(300,2751643665),(302,12483698833),(303,170158797841039024103484407978871717634080),(305,810733700538171414),(308,73752555643291296035217556),(316,16980582615),(318,41873440589405197139928908481398620198),(329,68723033915421),(332,14430150804),(333,846777897163456660),(334,118210721783959),(338,104465954152598),(339,1139510223473844372),(342,1148544913740849359),(343,118210721669252),(346,101167217819798),(353,16980123825),(354,1116978477548609557),(355,869299194305093801),(359,3911173667720398561356),(360,122407650382626227061620802),(362,29140346839060),(363,127008761372807),(365,51682885394454),(366,16376455373),(367,9408911450314413629510),(368,12953575605),(369,53332488675393),(376,68725651234845),(383,262463237818372264576912957446),(387,73752740007131645353918492),(388,69521536635569527254950057),(389,307041168527758110209454997532),(391,106115557081245),(392,68725987008597),(393,103915996954781),(398,139101174472756),(399,109413756452999),(405,140204712632477),(406,140204712976565),(407,140204712763549),(408,1135012671898681500),(410,140204444541154),(413,72241804161104485893341351),(415,139653010940109),(421,140200686117036),(426,122602056810561),(427,9372044968920748310676),(433,2398355985747239239697),(434,1139534415615606868),(439,562985690569449504),(444,2535529008627506978150144409042976),(447,262474421747429417079835607044),(449,16980123829),(452,1144000075715485717),(453,80273342496835),(454,9372008965414309183681),(455,9003002018649833971859),(457,17114652887),(458,108311694327940),(459,109411205955716),(460,116008275722372),(461,124804368744580),(463,178125984538628),(464,2535541388632694783153534759567392),(470,119861063303365),(471,8117540287063461625989),(472,1139528367697362984),(473,869299194036560022),(475,262468980437430407245248929824),(476,8486371573100229017768),(478,1468220762757849094),(479,563003285440143392),(484,1144032512986611838),(485,15503999111),(487,2150190462048247420007042351546386),(488,1035945575865442438),(489,1116971880478482441),(490,8117526774614909689990),(491,129755728085129),(492,1121527164602957921),(494,1139547610426015912),(495,563003285574426692),(505,68725584355413),(506,6510272597),(507,563000534983155748),(508,1008892084881104917),(509,15053020595190753755202),(511,112709740839044),(513,16711868600),(514,113809252466820),(516,101166882300037),(517,120406322233476),(518,68723436593188),(519,127005942472854),(524,9371981909726180876393),(527,9335065932723589333078),(529,134155586904269),(531,68727664648261),(532,139103657705574),(533,1062973771504853198),(534,7564052382712138514580),(536,47831507533831),(542,6308945990),(543,69827377619015),(546,562979093835259945),(547,5838708744),(548,8043730788922128744582),(549,1135030266232430748),(552,1010196854899879905402200621122),(554,117111277297809),(558,563003284902903825),(559,119861197504711),(560,32039928803546090067722260),(563,1071986467579232401),(564,9408852910117939150934),(566,139101979517073),(569,7563957791726800871560),(571,7121298993149788815517),(576,563001636575420442),(578,8214690355266556165292224770646037),(585,1139547059529613432),(586,1148538315932745878),(594,76170628629930392740233340),(597,572010484694515741),(599,990910679573102740),(601,73752555643291295095881863),(603,9408938480159857950892),(605,17114456240),(606,98966516703367),(608,76170185817991283838255191),(609,14832099425),(611,1121513967375269952),(613,106115020193958),(618,623986162220984570814707458069),(631,1013430876934217873),(632,1139534415279661201),(633,91263827615773),(634,572010483352510493),(635,9408965503956914069638),(636,9150449856153273024662),(646,572010485097168925),(648,869299194305118387),(655,8117504253867792433320),(657,69827377635407),(658,53327656263688),(660,1022421580360491158),(677,140204712820917),(678,1135030266232471708),(681,3557064723),(693,745559),(695,1098982775032455318),(696,626468994877572400713564594212),(707,140203236368577),(708,968378385436033159),(709,68725181653069),(713,1148519071593341078),(716,6510313552),(722,9408911453064871403718),(724,68010268698602297355378833),(732,16980123805),(735,15839297700),(740,756672912958324776),(741,869299194304897169),(742,98531513050719486512644174),(746,200118431686700),(747,104465953087511),(748,119687567288493311418531906),(749,15503892653),(753,4095636594410358423596),(755,572024229798355023),(758,16980386011),(759,1139528366354497600),(760,4021867631414518071340),(761,12684615745),(762,1139531666433941652),(763,69826370871355),(766,200118431744044),(774,69520355926838725380997280),(775,9335151509363181977757),(776,35738154770449),(781,391848905266233373),(782,1648386740299874350),(788,15101288661),(789,882774250803863572),(790,17114652847),(791,1144045712428351662),(793,2150158270771006118239077849554952),(817,139103254085719),(831,16980435108),(832,262468980437398880948345708576),(834,562985691106377760),(838,47830903455763),(839,270245116848013317),(841,5838708756),(846,1148520721666113702),(850,1679536),(855,127008023158981),(856,116011228922022),(860,139104060407996),(862,6510272582),(864,140204712845519),(876,1751936540138848260),(877,1769950940997263366),(878,1787965337157812228),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,8117540287063461699731),(884,9335047910077265846336),(885,139102718173332),(886,3318031),(888,207993875794555023565875363844),(889,3318037),(891,3318043),(893,3219749),(894,3252517),(897,123709555261636),(898,756690505009790997),(899,314474552821518694062750154812),(900,123708011643037),(901,1769972931565568044),(902,1787960941393371154),(903,1783483730447679532),(904,1139531116745236676),(905,1819512527466643500),(906,1842030525603495980),(909,2211045119104011747347490360803356),(910,14499618272979467206722),(911,4612176961917619044372),(912,4362567728),(913,8302007723402040770693),(916,140204712976574),(917,8486511172590022500448),(918,3252549),(919,3318085),(921,3252551),(922,1126026914731540658),(923,13503588686185123004494),(926,105561505751093),(927,14610298737421724516418),(928,3318097),(929,69827377504309),(930,80273342496875),(931,32039854998555396720312336),(932,756685010740740136),(933,129755526832261),(934,16980123836),(935,954843394345042004),(936,864771401797632064),(939,106114818891945),(942,1134987379439861884),(945,1143994578694602878),(946,963850593599782998),(947,1035908187637710950),(948,1008886589873487968),(951,120960574963860),(954,563003284097843253),(955,657604719426961424),(965,1013406681705455710),(969,1134986279256858657),(970,9372022469615852839038),(976,47834460594229),(980,106114617516182),(983,1139534415213011092),(984,1134992872366907445),(985,14765711573),(986,15101239432),(987,1148557008100360405),(988,8818579613909079728336),(989,1139510222869659781),(990,563003285440168001),(991,50583239294995),(992,22541934690321),(997,2150098844208105591415719610859524),(1003,12617949353),(1009,2150098844208105591415721020260358),(1015,262468980437430415491586138144),(1020,9999482888),(1026,68726724976693),(1031,1117012568181407864),(1033,123709554753669),(1035,1148556999710662721),(1037,15973753037),(1038,1013431976379195590),(1039,1148547661311639727),(1040,1787975785739788305),(1042,1116972980930379896),(1044,122105418783588687511167017),(1046,981897982155915292),(1051,77078356129417375983075356),(1058,105007723020320),(1064,22542136090629),(1076,1013428677710028960),(1078,46733808074805),(1082,463924093772251215),(1083,46732801212438),(1084,139103389319341),(1085,69827377741886),(1086,51682885672982),(1088,851262251578654805),(1089,69825297276990),(1090,29139809861637),(1091,46733271146546),(1092,16980123822),(1093,1076464776492998806),(1094,1139544860909002940),(1095,140203706269907),(1096,12886081569),(1097,69827377725500),(1098,123709488226454),(1099,9002984002601855647877),(1100,972894631594729605),(1101,8818579599613415014568),(1102,292768064733552672),(1103,130306355986516),(1105,414377898519330836),(1106,977386680309416000),(1107,1148557009576755388),(1108,16711950551),(1109,1139544860908855464),(1110,77077212210552893074104390),(1111,9039904516195933970589),(1112,896320791397974151),(1113,118209849376915),(1114,5838905373),(1115,1144050652847546431),(1117,1040450275608510614),(1119,1842008535035191302),(1120,1099002018432434381),(1121,1148557009576886460),(1123,990910679573176468),(1124,69826371133505),(1125,16980345020),(1127,262470492037476332793191841836),(1128,140204712902852),(1129,1148555358832640172),(1130,968375086901174407),(1131,959370087072440467),(1132,869299194305118377),(1133,118210855846020),(1134,1008899235196436532),(1135,990909030104014995),(1136,1139548159443902652),(1137,120960574529683),(1138,959381083732123783),(1139,14430150749),(1140,130300651741276),(1141,8523538497),(1142,139102986543292),(1143,139101979771037),(1144,572010484829126688),(1145,1040432680334966916),(1146,1824004582758588422),(1147,69825498677313),(1148,17114325164),(1149,2576128488644199574254043720392736),(1151,16980492496),(1153,9335065933273479381197),(1154,9335115477815639122096),(1155,46733808001044),(1156,1144045712428294318),(1157,562996686692261908),(1158,9224371956933029240979),(1160,869295894495019144),(1161,563017029805056029),(1162,972894631258988692),(1163,118761551708308),(1164,118760409800713),(1165,121504424476732),(1166,15168348324),(1167,9003029041895120978067),(1168,118761014722696),(1169,118761551667336),(1170,140202833830081),(1171,572010484829143110),(1172,572010484829118496),(1173,15503843526),(1174,563000536660975669),(1175,274854729019115366590001463342),(1176,554003234286264358),(1177,69823350833184),(1178,69825498456112),(1179,2040024),(1180,140204713033950),(1181,963856087936049173),(1182,2150190453584585897409895756611588),(1183,8707876633667238756512),(1184,139100905971886),(1185,7969952820925654245509),(1186,69827377741889),(1187,130300517498940),(1188,32038969482774016138862596),(1189,8523620432),(1190,16980394189),(1191,9002880403865561612461),(1192,139100905914525),(1193,15089914069593136472110),(1194,140200686035094),(1195,69825498579009),(1197,53330676531248),(1198,3911115110478942609412),(1199,68725181423645),(1200,122604070346817),(1201,69827377856604),(1202,9003029042995236151418),(1203,140203236532443),(1204,10804690952),(1205,218257487486980),(1206,98966516178965),(1207,1751958533525987372),(1208,17114652865),(1209,15973613741),(1210,2039992),(1211,3136315798696392441860),(1212,2040021),(1213,136903559659604),(1214,16711868629),(1215,140204578291884),(1216,68175560081475),(1217,130300517498972),(1218,869298093920936096),(1219,67626139820052),(1220,2040001),(1221,136905037201604),(1222,2039989),(1223,69825498677280),(1224,123709958037709),(1225,53329065590801),(1226,124807321944214),(1228,1062957276078612647),(1229,32947139699609123953328172),(1230,9335047913926496157736),(1231,81919790981188),(1232,9334921800491069735086),(1233,35736879530001),(1234,8117540287063797440645),(1235,58035080926042198874169384),(1236,563009333223923732),(1237,106115557138606),(1238,8117540287063797563573),(1239,68725651431484),(1241,16980394148),(1242,382843355278901268),(1243,9002839869819446468756),(1244,46732801359908),(1245,6510329936),(1246,14430150863),(1248,105563586043937),(1249,46732801212424),(1250,7859263342685864657033),(1251,13960061073),(1252,436900846605959197),(1253,69825498677277),(1254,140204176163009),(1255,1139534415614607388),(1256,563003286044188704),(1257,139104932823208),(1258,122602056810528),(1259,1126004373065261210),(1260,9999482902),(1261,140204713033918),(1262,5838733332),(1263,140203236532400),(1264,69823350931488),(1265,139652338819167),(1267,124259109511301),(1268,527425932573040667241065750621),(1269,1067421839351357493),(1270,6510272592),(1271,68725651243059),(1272,563000534983155732),(1273,118761216049287),(1275,572010484829044787),(1276,1126034062429536437),(1277,15973802199),(1278,4362461201),(1279,130857723101233),(1280,8117553797861740028052),(1281,9371909852130196578344),(1282,1126034062429560979),(1283,140204712779969),(1284,382841706011574301),(1285,15100936365),(1287,67626274054214),(1289,828761849185075333),(1290,2040033),(1291,5839003656),(1292,68723839205405),(1293,69827176415297),(1295,68725315903517),(1296,15973589168),(1297,15503909030),(1298,562996688168656916),(1299,572025879535558743),(1300,14362534021),(1301,140200686035079),(1302,118761685827731),(1303,1117010915222388856),(1304,1148555359034204353),(1305,6936804533563976507539),(1307,614092010897349642291787120760),(1308,314470321470415540720478142508),(1309,13960224941),(1310,8486452634594114191494),(1311,1148524020201070752),(1312,869295894964707473),(1314,1139534415280054432),(1315,1013428677844263072),(1316,8302021240249377882269),(1317,972894630654935133),(1318,981901280825409620),(1319,139101174431904),(1320,1040435979876712623),(1321,563003285574426644),(1322,15973753008),(1323,139101174309024),(1324,1148524020201046182),(1325,47834460495904),(1326,1144031961552789596),(1329,17114579116),(1330,16980590780),(1331,69827377684542),(1332,8523538517),(1333,1022418282630906004),(1334,9408852906269715513494),(1335,12953493664),(1337,15839535280),(1338,131403989008559),(1339,981897982156013608),(1340,101167217893526),(1341,238718270792957957),(1342,9408852906269715611798),(1343,118761551470739),(1344,12953575596),(1345,69827377684545),(1346,15503909071),(1347,140203706032305),(1348,123709555261576),(1350,123709823836367),(1351,16376414413),(1352,139101174472878),(1355,140203706007731),(1356,7969952805530478215300),(1357,69827377872958),(1358,140202632265900),(1359,1130537662727880868),(1360,68725987065885),(1362,869295894830612630),(1363,9408956488511254487160),(1365,1013430876934693071),(1366,2150190453584401461496005454520324),(1367,139102986608809),(1368,9002857885867424759941),(1369,382843355748802580),(1370,140204712902846),(1371,64079746868077093224218708),(1372,69826371108911),(1373,53332488708128),(1374,995412629462950021),(1375,1148536666665402575),(1376,572010485097603104),(1377,53332421550112),(1378,5704515603),(1379,1098984424568430756),(1380,77078171589914098054824056),(1381,1017934476562047109),(1382,139102651064525),(1383,1139547609687818408),(1385,981897982156210240),(1386,1144034165945630846),(1387,35738288988177),(1388,140204712665277),(1389,106115624247446),(1390,8523595835),(1391,1787975785739788320),(1395,106115557138601),(1397,436884902143926289),(1399,68725651243067),(1400,69827176046639),(1401,6174711875),(1403,1098981675319459988),(1404,127008492937429),(1405,1098984424568430740),(1406,122060220833942),(1407,59927746158624),(1408,1946337300),(1409,15503999183),(1410,140202632290485),(1411,1135025313731870844),(1413,68725651284027),(1414,46731995906053),(1415,3837386691975785865248),(1416,140203638923455),(1418,140203236393136),(1419,468396903785209861),(1420,106114214838408),(1421,1148524020469465257),(1423,1013430876934627488),(1424,69825297096763),(1425,68723033800733),(1426,8523702366),(1427,69825297129531),(1429,572010485164728352),(1430,572010485164728385),(1431,140203236540631),(1432,9003002018100078477460),(1433,572024229395554336),(1434,572025876515348512),(1435,436900846203305999),(1436,108312969494662),(1437,68723839295520),(1439,127008023158934),(1440,76170185763930494244798588),(1441,123314344747336099095494722),(1442,810733704968315012),(1445,436895897461628957),(1446,140204712927439),(1447,1148557009576493229),(1448,140204712566957),(1450,104465550336023),(1453,14905446628855839596585),(1454,15503999151),(1455,981902380337037398),(1457,1148548762098712766),(1458,123709823819936),(1459,118761685926023),(1460,981897982156251301),(1461,140204712902837),(1462,999917329072046230),(1464,140202632290476),(1465,117110941851805),(1466,468430988847120391),(1467,9335061429123893952540),(1468,1040450275608494216),(1471,1144052852139499615),(1473,139102180974737),(1474,15503843494),(1475,563003286044024861),(1476,12953534641),(1477,959366236432547868),(1478,15168086149),(1479,118211795656837),(1481,122060287959175),(1482,69827377872990),(1483,140204511314095),(1484,140204712829133),(1486,53332622876701),(1487,68725181661213),(1488,14227832899),(1489,10404369013426366930965),(1491,490934145456111620),(1494,35738154803217),(1495,35738289086493),(1496,130304812490844),(1497,1148538315999994054),(1498,563017030878896181),(1499,436900846606229533),(1501,1035950524204638342),(1504,104464745938995),(1505,140203236270257),(1506,13154680941),(1507,13960323248),(1508,69827377766429),(1509,139102986404013),(1511,69825498677335),(1512,9334921799940239065116),(1513,9003002020299101733012),(1514,53332488675408),(1517,53332153073729),(1519,136905037242564),(1520,959367887847833733),(1522,15503769735),(1523,130857722839121),(1524,121502545084448),(1525,47832312840211),(1526,101166412513425),(1527,5839044627),(1528,8486358059002610696360),(1529,16980582584),(1531,828761849185149061),(1532,1035925232349929606),(1533,69520245219348836665966726),(1534,562985691710447648),(1535,563003285842878496),(1536,123709958062240),(1537,123709958054048),(1539,5704802357),(1540,140203706155199),(1542,68725986992195),(1543,29139205857302),(1545,571992889958408224),(1546,140202632265903),(1547,123709958095063),(1548,990910679572783237),(1549,1013431976714281105),(1550,15839125671),(1551,140203236540623),(1553,140204511650014),(1554,69825498636355),(1555,5839020054),(1557,16980590812),(1558,17114833116),(1559,140202833731774),(1561,950367285595668612),(1563,1148557005885448361),(1564,846777897163571333),(1567,9335065929974743187604),(1569,6510329948),(1570,47831507435527),(1571,1076417492459208774),(1572,4362584112),(1574,999917878962176135),(1579,122606016749714),(1580,118761148940424),(1582,14631444613),(1583,123709353599124),(1586,129756332302505),(1588,1071986467646464175),(1589,118761551200403),(1590,134155922342052),(1592,123709958095061),(1593,69827377520690),(1594,56631157776391),(1595,130857387614374),(1597,17114833084),(1598,6308945939),(1600,123709353894045),(1603,53330676531260),(1604,999919528296767638),(1605,990910679573217476),(1607,123709555245192),(1608,6510272579),(1609,16980394180),(1614,9335178535360133562461),(1615,101167217803412),(1616,8818579613909079687364),(1618,12148088980),(1619,887308094182588581),(1622,8523358268),(1623,563003285440069692),(1625,140204713033900),(1627,3557007382),(1628,563017029805056045),(1629,8523538514),(1631,563000534513369133),(1633,292763115253374996),(1634,9297861653862831333392),(1636,106115020169352),(1638,1013431975707672733),(1639,9999933505),(1640,8523726935),(1641,3763487110841554223108),(1644,562985691710226461),(1645,35736074240020),(1646,68723839320093),(1647,103912372183072),(1648,46733271195701),(1650,1022438075987951764),(1651,53332622811168),(1652,69825498456124),(1653,423372451980943379),(1656,16912310364),(1657,130855843766437),(1658,19948751844240868136501252),(1659,16980582569),(1660,1008926177124515936),(1661,16980492493),(1662,262474421489161483201370275844),(1664,122060287959187),(1665,16980246704),(1666,16980385968),(1668,954848888547090453),(1670,5839003668),(1674,1148555359906676908),(1675,563003286044188737),(1676,8117540287063663362181),(1677,8117526774614708363397),(1678,1022421581635739802),(1680,563003285440184340),(1682,8523358256),(1683,9371909829592087273534),(1685,1342316552),(1686,2576175541549621358745259415650348),(1687,53332488618001),(1688,46732801130504),(1690,32989308690452),(1691,139104999809181),(1692,15838257189),(1694,563003285440045109),(1695,9003074081739215569064),(1697,549493036447842323),(1702,9335169515514951745656),(1705,114362497958021),(1706,119688342114800850189107244),(1709,53332622835777),(1711,572025877991931983),(1714,869295895099048086),(1715,626471413061253009550160543838),(1718,292763115857453076),(1719,17114652870),(1721,1148515773058433174),(1722,15503892644),(1723,16980148388),(1724,1783483730917580844),(1725,292758717542432797),(1726,25692699171557777468342276),(1728,1842018981268070406),(1730,140204712902849),(1731,149741855825782718108185127149784916967428),(1732,140204511649982),(1733,4058752127206894723113),(1734,17114652838),(1735,140204511576257),(1737,2662693),(1743,134156258173124),(1745,1116998268757925908),(1746,4686035998007800537120),(1747,1135026966690889852),(1750,490925348289396781),(1752,572024227247915055),(1753,16980345028),(1758,13154754729),(1759,88253540411941717050294276),(1761,563009333223759925),(1762,117657878831238),(1764,67623992074276),(1766,14905446628856040955950),(1767,69521130771166710578872454),(1769,6198808639032118452264),(1770,1008905279020638229),(1773,9150598491985956544632),(1774,1062963875161702575),(1775,1139544860908699805),(1776,2150175607069896720337864199553028),(1777,1130530511204114494),(1778,9194627137),(1779,9408956501705730130040),(1780,140204713025767),(1781,123708011520157),(1782,9150346260715983110264),(1784,1679524),(1785,9408956494009484279928),(1789,9372062950879570616385),(1790,9150598490336890830968),(1791,3136216737647807332357),(1792,9371954864486903111745),(1793,2535563671855448907461402672087084),(1794,1148532268081741997),(1796,74959156763273936035790868),(1799,14905446628855839555601),(1800,74961259836229473207877752),(1802,1144037457097646167),(1803,53332152950804),(1806,140204712779966),(1807,15503843504),(1808,292763115857379348),(1809,53329065574417),(1811,5839167517),(1812,69520355926840925075423400),(1813,53332153114677),(1814,5704491030),(1815,1139532216055480348),(1816,140204712517804),(1817,139103321833629),(1819,17114833089),(1820,1040437629144080520),(1822,129756332138661),(1823,1008892084880941089),(1824,1148557009576632508),(1830,1008911878170869847),(1834,13892976815),(1836,122608030015634),(1838,936862535100989575),(1839,139103388999849),(1841,138001461330070),(1842,9335151509363719110844),(1843,9335151509363718848605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d442a85071655 0x1d741da848d094a 0xe9c26a8be104fa 0x5ec0e2805f01f6) (w 0x19e424b80af0542 0x217c26581ab0332 0xd3415d827b14a2 0x13043ed804703ea)) (q (w 0x3ee0678b40808f 0x2dcc3d280470d25 0x9f64c4886e808f 0x9f2150c2e10561) (w 0x2f845834047808e 0x2b6a13ec84904f6 0x11c13e84a585c2 0x145c41d40478576))) (q (q (w 0x426084882284fb 0xfaa25ac5831591 0x6b405c44c18d5e 0x2124075883a8997) (w 0x140e069889689ab 0x19020bbc0c302ed 0x9bc23c83851622 0x190411e81788a0b)) (q (w 0x7020bcc3710c72 0x243446d41c1850e 0x2bba143c69b0b02 0x10745d3452785de) (w 0x15a62c08c888abb 0xf922bac537118d 0x25fc17245a1878a 0x27ba2d1c201069e)))) (q (q (q (w 0x16ae14983030a36 0x10dc02182cf19a5 0x2ffc35e859d19ce 0x52400d81030ac2) (w 0xefc2b284608087 0x524061851513a2 0x12ae0a484aa8b8b 0x127c0bf8427174d)) (q (w 0x32fc213c6a71146 0x348428a864d0c8a 0x191615d80b88bbb 0x38e213bc2771a85) (w 0x9ac204464f8582 0x15f4531469f8582 0xadc05a8aa48d47 0x2fc205aca8115b6))) (q (q (w 0xb660fd833305b2 0x29ca199c5111c51 0xf1c016451186f6 0x444317863e8daf) (w 0x20742a846df88ea 0x101c2a8c57b151a 0x18f4317890907fa 0x2a041a6836d043a)) (q (w 0x18321b6c475004e 0xe1a306c25b06f6 0x1c241b6860d0a22 0x1b4c32e889a86db) (w 0x14461a7857d1462 0x6544098029193d 0xccc1b6821d05b2 0x1b5c2888709004e))))) (q (q (q (q (w 0x87626f869f08ea 0xd241a68b890dbd 0x1b5c34f8511043a 0x18f210ec47509be) (w 0x16c4317800f085e 0xdc41b9889502ca 0x137c36b82a9069a 0xc0c0e742a988ea)) (q (w 0x137c36b86de85b3 0x14fc007433388ea 0x5a45248a470b62 0x303c13187968693) (w 0x59429580e10172 0x137c1a486a5001e 0x3a131c13d08ea 0x98c60b85770d4a))) (q (q (w 0x137c1a481fb070a 0xaec013833308ea 0x15420fdc21d0552 0x98e1fe84070782) (w 0x20f2199cd311075 0x20843cb436d9a62 0xc0c387876d0f1a 0x2e544498cb9045e)) (q (w 0x2e84199836d10f6 0x1c8c29b868700be 0x384266800f05ca 0x15542bb8c570a0e) (w 0x16c41668281049a 0xddc5c48bf90b5e 0xaa40fd826f06fa 0x12e4019800b001a)))) (q (q (q (w 0xaec05c86d70d3e 0x137c1a48263043a 0x3422006c02708ea 0x1de20fdc0b912da) (w 0x994352421d80d2 0x2494351800f049b 0x137c1a48263001a 0x1e5a006c475004e)) (q (w 0xa140fd88a31646 0xa1423a851f0a0e 0x98e6f883a502f6 0xb04131853f0a3d) (w 0x3426a83a508ea 0x373a154c285004e 0xff400580750c9e 0x1c2413142e5874a))) (q (q (w 0x135423a82e50552 0x1de2131c027001a 0x407487cd04b2 0x1dec05e802e8553) (w 0xaa441787cf0f32 0x1c2409e833382d6 0x98c05c82bb14de 0x98e006847505ca)) (q (w 0x34642c6858707a1 0x98c27289910a6e 0x2c23a83fd0802 0x30bc0074263801a) (w 0x323a172c34f124a 0x3c29584af0052 0x1c0a1a4c3a909ca 0xdf45fd436d8786)))))) (q (q (q (q (q (w 0x16bc5148a5506ea 0x2c23a8bbb089e 0xea41a4836d0d3e 0x11d4272802d09ca) (w 0x16bc27d85b0805b 0x4f40b483328693 0xdb606188a28667 0x1cc048808914a9)) (q (w 0x2c23a816b04de 0x212c000883c8113 0xdce3098cd086e3 0xaa4135837594aa) (w 0x1a44e180b886fb 0x20bc19987cf14de 0xdf43bd83a5828a 0xb434f83710112))) (q (q (w 0x36006826305ca 0x1e5a016c5f91a71 0x20ba044c7990002 0x2e40fd895f0d26) (w 0x29cc29088e884c7 0xccc1be826b105e 0x2241318a6f02d6 0x98e01384d506e2)) (q (w 0xb964b185f914e5 0x141c2d685550f15 0xe943bd826f05ca 0x9c26a837108ea) (w 0xb9613181691bd6 0xb94154826f06e9 0xb961b882631bd6 0xdc65af80011499)))) (q (q (q (w 0xb941a78925185e 0xf9c02f844685cb 0x544168395072e 0x139464084750026) (w 0xe9c272870286eb 0x139423a85af089a 0x13c02682b686fb 0xf941e28078856f)) (q (w 0x139423a83a70f6a 0x1ee2223c16b074b 0x111c1358a551c3e 0xdf41ba84e508ea) (w 0xb9431482e506ea 0x141c48980b886eb 0x32043cc8b6514de 0x9c424884b0d12))) (q (q (w 0x31c4283896286fb 0x295453984530bf2 0x9c42483a504d6 0xdf61be816b1096) (w 0x2d7c1be834f185d 0x3417283750c52 0xabc1cb83e485cb 0xf92157c0f101de)) (q (w 0x117c0098015072a 0x137c08882af02ca 0x28b40b2845e86eb 0xdd21bec4df01de) (w 0xb9600682e508ea 0x37ac12682af0169 0x137c23a80270582 0x2d612680b4874b))))) (q (q (q (q (w 0x37c2223c0270e12 0xaec266c24d032e 0xffa1d2c3a5088e 0xe961d280f101de) (w 0x20ca223c4e50ae9 0x98a288c8410002 0x3ca131c333199a 0x27c5a2858d1456)) (q (w 0xff46408991088e 0x2c1405c43338802 0x1f3c12c877a8aa3 0x9bc35242a98552) (w 0x9ac5e342a98552 0xccc07084750552 0x9342c9862e8553 0x9ac47987a914aa))) (q (q (w 0x98a199c3fd0582 0x98e20083fd0b1a 0xccc13189550999 0x8ec4e642638552) (w 0x161c15c88c10366 0x12f4141848d0666 0x16341a7895501b2 0x98c6408991088e)) (q (w 0xff420083a50552 0x2e2006c00d05ca 0x834147426396e6 0xb9618081cf0553) (w 0x1772199c55516e1 0x2b9c3eb43a58186 0x19dc4ec8afa8803 0x13340708ada899b)))) (q (q (q (w 0x133618d814905c2 0x136c5b38b8b0961 0xd5a2bac6790912 0x3ce33c848d01e6) (w 0x2e2c07983a713d1 0x141c28d85750576 0x6ac358876e81e7 0x26dc14f8a811356)) (q (w 0xa7e33c827b0576 0x3a40a4868d0085 0x1e64079829f015e 0x13343cf87970aea) (w 0x58c28385150a36 0x11a079c6bf0172 0x55e42484d502ae 0x100402389c91075))) (q (q (w 0x2c1c56d404782aa 0x9ec15d82e117ee 0x55c5bf80470f4a 0x11e35f80b901e6) (w 0x3ce28a851b0f2d 0x1aac1d480d71495 0xc6c3cd8a1f1062 0xaec558868905ce)) (q (w 0x20c20abc67704f6 0x27c1838a1f14fe 0x55e33b81570ed2 0x235c173891b0edd) (w 0xaec3b480a9013e 0x2f8413d81a100b2 0xaec25c815709da 0x9ec0d080590d12))))))) (q (q (q (q (q (q (w 0x1e6c1fc890a8153 0x20c461c82e70636 0x20fc0778769171e 0xaec0d080590152) (w 0xaec51940a984f6 0x164150415784f6 0x30e413d82bb0ed2 0xaec054831902ae)) (q (w 0x141c3b740a984f6 0x129405480b882af 0x344c4804710aa 0x2f0c5fc40478172) (w 0x5ba054c381058e 0xdec31381eb83d6 0x2964054831b1356 0x215c1a78a3f1456))) (q (q (w 0x28fa14fc27b0576 0x2e2418d82bb03d6 0x7ae4d5823b061a 0x1d6438e85fb0e15) (w 0x173c2e884410c3a 0x1aac17886430d16 0x1e9c430851b0d5a 0x21ac415841910e6)) (q (w 0x88c52881a303d6 0xaec0cc89ab1502 0xc6c173829f04f6 0x9ec18c81a10632) (w 0x12433c8ac683d7 0x100420c423b907a 0x30e41e4429f835a 0x2442582e115b6)))) (q (q (q (w 0x9ec15d823b053e 0x296211dc00d03d6 0x8ec1a78a2b0152 0xaec006804703d6) (w 0x2e41c180b904f6 0x7ae4f18c42808f 0x20fa11dc34d1111 0x5443cb429f8cc6)) (q (w 0x8741d842a18ef2 0x8760ff80050542 0x1dec3cc806902a1 0xa3a10ec21d0f9e) (w 0x14c40bd828503f6 0xe6c1d5800f1aee 0xae410e858901de 0x3074320866108f2))) (q (q (w 0x1a9472a88ab1a7e 0x11c142866f0bfe 0xc8c19082e70476 0x7ee3a68a9104b6) (w 0x295c0d18bed02dd 0xc8c54881fb0582 0x7f20fdc00d0e9a 0x1a245da41fd8a32)) (q (w 0x8ee1748ce0843b 0x48e6098dcd0245 0x138c26a42a18dc6 0x15649b8055058f) (w 0xc1e2de81f90091 0x16d40d680b9066a 0x247c00a430d8cd2 0xc841d583948643))))) (q (q (q (q (w 0xc3430186010402 0xf643108b5d0cd2 0x6b405c8d3d0b6a 0x16c42282b8861b) (w 0xbdc18681b117ca 0x6c60d680b902c2 0x8642fc821d0091 0x16d419a81b117be)) (q (w 0x6c60d680b91a7a 0xa041008603060d 0x16d45ae83350362 0x6b405c8d3d0cd2) (w 0x18b425b405580aa 0x15467b83dc8363 0x289c3fe4055835a 0x123c15584d2860f))) (q (q (w 0x138c2018a23078e 0xb744048ad3060e 0x1884405825507ba 0x6b433483351312) (w 0x1542da83d90c26 0xaae3238bb480ab 0xf72183ca1510a9 0x380441f430d835a)) (q (w 0x262427384dd0ffe 0xc3418385b5066a 0x1ffc10e88568643 0xaac144421d8172) (w 0xd5e05c834d85ee 0x1fec4058a690ff9 0x5ec10e84e106ae 0x6b45ef82190bf2)))) (q (q (q (w 0xc1c2da83351312 0x224a10cc321061a 0x3754559421d85ee 0x13ac3ff883105ee) (w 0x2e41908219073a 0xc341838989035a 0x95402a86690cfa 0x6b623885b080ab)) (q (w 0xa2a10cc5410d71 0x197c1e542ab8556 0x14fc297800e860f 0x30c52987fc861b) (w 0x152452643219a7a 0xf342f043358a6a 0x34455b43578c42 0xabc45d437b8f2e))) (q (q (w 0x1452980ea8707 0x9fc06782a28797 0x1cc036876284ff 0x6be2ab81ae879b) (w 0xebe0078abd075d 0x32ba134c48b04d1 0x151c3cc43d985ce 0xfe66e987da87bb)) (q (w 0x59c0d644018f8e 0x100e23885a8835b 0x11c63fd80050ff9 0xb1a224c0130891) (w 0x186436442c789d2 0x12de69e882e894b 0x13361808dad0d51 0x6b2270c1470f8d)))))) (q (q (q (q (q (w 0x8543a541ad8a7e 0x139e4ce88e0842b 0x29da18dc31b0171 0x2f4435c44eb8b02) (w 0x1f42276c5070a2e 0x180c5b845578ac2 0x161e34389828aeb 0x1b9a2c6c6cd0c7a)) (q (w 0x2e22c9c54509b6 0x7fc1d845a993d2 0x13ac1d845dd8f9e 0x2b6435c84e70c0a) (w 0x182c27644e78d2a 0x160453b8acd0f9a 0x13ae5038d850bba 0x10e63e80e90085))) (q (q (w 0x158427587db0faa 0x164c2b4845e89db 0x30643a480ef145a 0x15a624484db16ce) (w 0x1e343e684ed0f9e 0x13ac3ed851b0a2a 0x1f542e244eb8a0e 0x262402387d889db)) (q (w 0x15a43e684ed89da 0x14cc55f8a768ad3 0x1f3424484db0a8a 0x29da276c56909da) (w 0x281c6c285811a6e 0x13b627687db0d2a 0x150c2b4c9c90f99 0x160453b84e70286)))) (q (q (q (w 0x139e5038d850aaa 0x3bc26489a50e91 0x16ac05c8adb1456 0x15542b4834f0912) (w 0x15422a1c4e70fb6 0x139c3ed85430b56 0x2f843a445438f1a 0x2b6c515827b01de)) (q (w 0x15342d580b90576 0x1f6c1a7858f0a86 0x13b43c6814309ce 0xaee55880b88287) (w 0x13ac0a181750f9d 0x343e841438fba 0x50e4c487d90286 0x139e4c4800d0fb1))) (q (q (w 0x1f32275c1fb0fb5 0x139c3e8816311ce 0x10c2e444ed8286 0x159c3ea84ed0f9e) (w 0x13b60a184e70fa2 0x4a42918481119d 0x165c09b820f068a 0x258c43d86ab0b36)) (q (w 0x159c56e85150d12 0x1f2427684eb0253 0x1f6427387d10faa 0x252a107c1431312) (w 0x159c08f448188b2 0xde60928378823f 0x1ef2021c5610085 0xa643e683bf0492))))) (q (q (q (q (w 0x15942ad87d50f92 0x2cec3ea80430f9e 0x35405c44e7828e 0x13ae237890281ab) (w 0x13b63138c690d9d 0x1f344c48d3d0f8d 0x15a64c680b88a87 0x150e3ed897d0a86)) (q (w 0x24522cbc9af173d 0x31f41e745c989d2 0x146c05d89f0879f 0x178605789dc8bbb) (w 0x5842ee878d0b92 0x17264c487c705ee 0x17764c482e30f8d 0x1f6c2b485c90f9d))) (q (q (w 0x14542ee45c98a86 0x17243e687db0bbb 0x27c22e4c5430f9e 0x385c3e345fb85ee) (w 0x182e4c480af0f9e 0x155426b847d1a41 0x29e40d9831f1a2e 0x15415f827b056a)) (q (w 0x269c30587c7015e 0x3844c487cd0a2a 0x1f6c305893709ba 0x1f1c0b080af01fe) (w 0x26dc531431f9312 0x182e33682bf04f6 0x26243e3850706a9 0xafc335868286ab)))) (q (q (q (w 0x1d22306c4e90172 0xfec372803d1832 0x2ec05f85190f1a 0x2ffc07f859b0166) (w 0x1f543e4816101d2 0x10d44c487c70aaa 0x1886285859a8c33 0x19ac258848d0c31)) (q (w 0x12c42458a770f9e 0x19ac1aa860d09d2 0x150c18f85c90fb6 0xd542ee87cc86ab) (w 0xd562a187cf0fb6 0x2e4541860b0fb9 0x1312258c9890f8e 0x1f4c3ea851919fa))) (q (q (w 0x2fc059862100aa 0x53c074817501fe 0x12c44c487c70ac2 0xc7c2a187cf06aa) (w 0x194454f431f8fb6 0x219c0ff883486ab 0x54c05d8e208963 0x2ed41028dc8898b)) (q (w 0x8161798aff06d6 0x7760ee829503c1 0x2e22a1c9c101fd 0x61405c4325864a) (w 0xa9615280b8830b 0x2e215fc2bf0171 0xa8c05c43198632 0xa6e14d80b88547)))))))) (q (q (q (q (q (q (q (w 0x2e206cc28501b1 0x34405c45c98cee 0x32e06580b881a3 0x2e2067c0cf0171) (w 0xa5405c40d781ae 0x177633980b8852b 0x2e20c5c18b0171 0x9ec05c42bd857a)) (q (w 0xc5618a80b884f7 0x2e20c6c18d0171 0x65405c41918322 0xb2e14282ca832b) (w 0xcc20cbc285032d 0xa4405c4331850a 0xa5e14b80b88523 0x2e2194c3290171))) (q (q (w 0xa144d34327864e 0xc4e18980b88c17 0x2e2306c9410171 0x29e405c4619946e) (w 0x193e50980b88c5b 0x2e2331ca6b0171 0x2b6c05c466b8f76 0x19ce5b580b88cdb)) (q (w 0x2e233bcb510171 0x226405c467995ee 0x1a2e5c580b88d07 0x2b3a346cbf70171) (w 0xa146194693850a 0x1ac665280b88d3f 0x2e236fcc9f0171 0xa1465343d587aa)))) (q (q (q (w 0xee61dc80b88dcf 0x375237fcd1b0171 0x2b9c05c471d850a 0x1c9666480b88e47) (w 0x2e239dc7d70171 0x2e3405c42398472 0x1d6672f80b88e97 0xfa196c32d0171)) (q (w 0x152c05c403f850a 0x1d7e61b80b88a97 0x2e23b5c2851689 0x27e405c4771935a) (w 0x24e04980b88f03 0x2e23c1ca2b0171 0xb8405c478b9402 0x147e142851e85c3))) (q (q (w 0x12ca153c2a70171 0xa1425e44b3850a 0x6860d080b8897b 0x271215ac2b50171) (w 0x9fc05c478f850a 0x3ee07d80b884ff 0x2e21bdc37b0171 0xa1454c40a98152)) (q (w 0x1e7e4a780b8850b 0x26d205cc1dd0171 0xa3a00fc01f003a 0x4b2063c0c71bfe) (w 0xe8c219412d8256 0xddc40f407f80fe 0x19644c541dd861e 0x131a1bbca650bfe))))) (q (q (q (q (w 0x2fc53d443386b2 0x1ea617382a2898f 0x1e8a3d5c4df16f1 0x15f460147ad82d2) (w 0x29246fe85b08f73 0x1eee0c384df1bb6 0x1364244867500d5 0x198e33185c080d7)) (q (w 0x1f0e27d8425101d 0x306a3e2cc191c21 0x2afa3e9c5790a5e 0x268a3ebc48909b6) (w 0x56c0f74117822e 0x1f7e3448d2c83df 0x14ac29b89bd0061 0x594007452b8f66))) (q (q (w 0x137c409802b1be2 0xed4623888e8fc3 0x137c2be8a6d14fa 0x1a6c2c086cc8fcb) (w 0xf5c1f084ce8d9b 0x1b74673873e87af 0x1f9e05f80f507c3 0x1d42075c00501d5)) (q (w 0x1b5c5168383060e 0x2b4c23783c709be 0x462183c57b0aee 0x2243d141198b2a) (w 0x16561358b1a8707 0x212236bc21b032d 0xf7617b82f507ba 0x2ed42fec4210bf9)))) (q (q (q (w 0x7223f4c2f70d56 0x6342df47eb80c6 0x1fc612d83808fdb 0x21223f9cc5d07dd) (w 0xbd417b87990432 0x10cc4ba421985ce 0x276c10986388867 0x1fd64c487fc8c73)) (q (w 0x1dea40ec1410f31 0x17f4402414b8296 0x11644dd41e783ce 0x14cc5e945fd8aaa) (w 0x19d41d386a516be 0x2bc49d80c3105e 0x16ac3cc481f9c46 0x31ec2e588219092))) (q (q (w 0x2a441878820905b 0x207c416877a908b 0x189430f83b9108a 0x264a40fc7cf069e) (w 0x116c28580690c66 0x4dc2ce859b0ef6 0xe143cc813d0b96 0x210c1dc88450b56)) (q (w 0x25c43e7834f1022 0x1b3c2aa88490d0e 0xd3c40f86d313b6 0x168c28085848c67) (w 0xee45318625108a 0x2f0c1328a870502 0x20fc1a786331712 0x2bc0ab882e8a03)))))) (q (q (q (q (q (w 0x57c71189d10b36 0x7722c2c7cf0ef6 0x17f452082e7128e 0x2a843cc834f0b96) (w 0x96c41f85850aaa 0x1a1c32d8c150aaa 0x3428086270d9e 0x189c6598849069e)) (q (w 0x1ff4006850103ea 0x189c54b875683bb 0x7742ca8723108a 0x1ff4006834f107e) (w 0x774219884683bb 0x87c01d41dd8ffa 0x1ff201dc1930b86 0x191c354421f87ba))) (q (q (w 0x10ce212854e87bb 0x10aa280c14d0b3d 0x10ae2a780970bfe 0x1e1a2c2cd2f0ed9) (w 0x5443be459582a2 0x16ac2ca45a38f36 0x14c42d1858500be 0x11d423c84630856)) (q (w 0xf9402f8459084a 0x161628383a707d6 0x13f448b80a10e69 0x35d416e854f0916) (w 0x12e40ff844b07a2 0x16562c785850cea 0x168e2cf89190209 0x4f40af85050ed9)))) (q (q (q (w 0xb9c26187a70b46 0x1e9431589f10f22 0x26f428383a71c5e 0xeca282c299015e) (w 0xb0454084090ed6 0xece13583a71b7a 0xe9c56687110855 0x5542d145c3937a)) (q (w 0xa6405785050bfb 0x1e62282c507074e 0x1654282893b0bfa 0xa7a282c507074e) (w 0x5ec59145958a72 0x112c1e88d750bfb 0x16542c288550f36 0x224408246338a0a))) (q (q (w 0x245c01480788e23 0xc242d7878f02d6 0x1ed423a83a71776 0xac00a83968613) (w 0x1c8e2da8d751606 0x1c4602f80770e21 0x1e42d7808d0c7d 0xe5c63580af0e22)) (q (w 0xe9c23a8ca11776 0x18a429b87230612 0x2362c286330f6a 0x1d4014878f122d) (w 0x1ed40468309874e 0x17f46f8408d8c66 0xe5c68084fb0a9e 0x1e6c2e188550612))))) (q (q (q (q (w 0x1414046852b0b0a 0x1b3416c88568a6f 0xd42df85f90c62 0x10cc27d8d010816) (w 0x21543cd853707de 0x23414c852b0b86 0xf42046c3a70a0a 0x1e8a1fec3fd05ba)) (q (w 0x1ed42a744339646 0xa1432f806f151e 0x12f425989170dd6 0xe9c33a808d0016) (w 0x123456580d8811b 0x23425684af0cbe 0x4a046c3a70cea 0xe64547806f18b2))) (q (q (w 0xe3c32f848b0d3e 0xe9c33a84ad1832 0x118c4724285811a 0x1234224869f0732) (w 0x118c2d0438f874e 0x57c2d144b38026 0x1da41f284790eee 0x245c05780cd072e)) (q (w 0x12cc29d8507071e 0x23414285450a66 0xc243f94505874e 0x23414285330a0a) (w 0x1d2c202408d874e 0x9a432f84490966 0x19d406a8915122e 0x9a61d3808d0126)))) (q (q (q (w 0xf943b884750855 0xe5c1ff84050732 0x9a41d3808d0126 0x12cc23589f2850b) (w 0x1d2c32f86828613 0xe9c184828487cb 0x1f42142c08d07ca 0x14043cd877d0f82)) (q (w 0x2bc314826908b2 0x27cc23c8507122e 0x1dc404983e50816 0xa1424583a7011a) (w 0x1fb431a80b88967 0x27cc028805d0966 0x245c04983e50816 0xe9c04682850916))) (q (q (w 0x5140a6877c80a3 0x1441f5805f020a 0x245c057862904d2 0x102c4f984790916) (w 0x23404983e5050a 0x388c3ec4051874e 0x28a046c8530f0a 0x27b40ee409381aa)) (q (w 0x1dec2af87888147 0x16740518a031c46 0xbc3ed40a38c56 0x2bc051878704d3) (w 0x141c1d3848b0ede 0x116423c85990292 0x16ea051c05109b6 0x317404b891d0dae))))))) (q (q (q (q (q (q (w 0x11ac1d386750146 0xe642d440a388c6 0x317400980151b4e 0x1e32142c46308d6) (w 0x146c134402f805e 0x2bc06a8cc5005e 0x52405182850f16 0x11641d385990a0e)) (q (w 0x1fe43b7402f88f2 0x197c034853102be 0x16ec3e78b5f0ef6 0x19d401785ff03fe) (w 0x11e402884db074e 0x10a017c46308d6 0x77416080a39006 0xfdc057815684d3))) (q (q (w 0xa1617b862b02af 0x14426d83a704d2 0x124017818d02f6 0xa12134c4970902) (w 0x55c1474285874e 0x28c1a788d882af 0xa140ee815705ce 0x6340bd805109b6)) (q (w 0x125c2408049005e 0x23e436740a384d2 0x1674160889082af 0x18c40f1815713c6) (w 0x24742df86590c6a 0xf8c23c84590146 0x136c1d3802f1b7a 0x14c421540a380a2)))) (q (q (q (w 0x57c3bd42698a8e 0x21221f2c79303fe 0x16742838aaf0ac2 0xf9401784590b3e) (w 0x14426d84790146 0x12342458448805f 0x10240d287688147 0x18ac3ff826b1222)) (q (w 0x1dbc299879a87cb 0x1ffa1fbc0af0176 0xfdc31583e50582 0x215467c83e3074e) (w 0x118c051802f053e 0x14427284db08d6 0x18d415e81e28857 0xe9c215818d0fda))) (q (q (w 0x1f42215c05107c6 0x1ffa10bc77d042e 0x1e6a04dc09b008e 0x33e404d80938126) (w 0xa7c42a84790efa 0x28c01787d109b6 0x144272846b08c6 0x26c1fb8d2a8137)) (q (w 0x1df467c87d100d2 0x118c051802f08f2 0x26e02884e508d6 0x78a240c53311bd) (w 0x9ac591817b0582 0xe9c1fb862b0ffe 0x29a259c05109ca 0x1fb4067827f0bf2))))) (q (q (q (q (w 0xe9c33a84b3031a 0xf8c26d829f10aa 0x26c21584810f36 0x118c051802f19f2) (w 0xbe02884e508d6 0x1da403782c107c9 0x14cc240876f01a6 0x21541fb862b0ffe)) (q (w 0x13941d384db053e 0x2f14354409b80a2 0xa4c591864702f6 0xe9c04d879b0606) (w 0x139426d829f10aa 0x90c50c409b80a2 0x1c9402e87ff0172 0x33c3b4806f07d2))) (q (q (w 0x13941d3876f0dfe 0x1ea435640a780a2 0x29c28384a90173 0xa7c42a802f0cea) (w 0x17e402884e509b6 0x247433083a70fda 0x26c049809b031a 0x2372049c05109ca)) (q (w 0x26e02884e501aa 0x1014053c06f1cb9 0x1dbc37f80cf07c7 0x37c467c809b0896) (w 0xa7c01783a7031a 0x24c02884e509b6 0x186c1d987fe8137 0x139426d883f0f36)))) (q (q (q (w 0x10121f2c1b500a2 0x29c1f280d3019a 0x34521f2c3a7005e 0x10ae31283e9089a) (w 0x112e3ff826b0c7d 0x258c42b86251b86 0x17e41f2876f0a0e 0xe9c6f885bf19f2)) (q (w 0x136c14f8855005e 0x144272809b0126 0x1894142844a87cb 0x136c14f8855005e) (w 0x5ec02884e50136 0xdcc31d444b87ca 0x1dbc28389630bf2 0x1ffc3cd826b019a))) (q (q (w 0x20fc42b82851646 0x26c26d829f10aa 0x10140bd805109ca 0x63c1d3802f014e) (w 0x1a92053c44b07ca 0x31943ff437384d6 0x29c67c8601050a 0x24c04d83e502f6)) (q (w 0x136c14f8855005e 0x632049c05109ca 0x247454789e7071e 0x19d4049865f0916) (w 0x345470a84be8127 0xfa41da844d089e 0x1e3c54784490076 0x123424584a30d3e)))))) (q (q (q (q (q (w 0x19d432d847d0cbe 0x136c41f802f074e 0xee02884e50126 0x11344b18a6310ad) (w 0xac3b783e90a0e 0x17e43018197006a 0xec049802f074e 0x139426d829f10aa)) (q (w 0x113c31b409b80a2 0x29e1d3802b07d2 0x184c3128cd110ad 0x26c053819719e6) (w 0x136c41f8093005e 0x1e6a04dc05109ca 0xe9c28f85451646 0x136c14f8855005e))) (q (q (w 0x29e02884e50126 0x1dbc0698a3b032d 0xbc591879b0a66 0xec04982850ffe) (w 0x33e426d829f10aa 0x144272817b014e 0xccc42b409b8136 0x19340748cbb05b6)) (q (w 0x20fc142828d0ffe 0x26c1d385bf0c06 0xfdc26d829f10aa 0x29e02884e50076) (w 0x2441f4805709ed 0x1ffc09e805f04de 0x3a468680ff0202 0x173a048c217107e)))) (q (q (q (w 0x9dc49e86dd1aaa 0x24442b8689100a 0x3114053817d02fe 0x213c40a802f07ee) (w 0x16cc32c872b0076 0xe9c2df85f9123a 0x26c6ba884d107e 0xa7c42a80930fa2)) (q (w 0x24602884e509b6 0xfa4027804d0571 0x3343b483c5009b 0x1ffc3b78a8101a6) (w 0x258c5da879b0a0e 0xec017868905b2 0x180c2fc891d0cc2 0xa7c42a83a70b7e))) (q (q (w 0x13940488cf909b6 0xee04d8df100a2 0xec42b862502ad 0x1964301809119f2) (w 0x26c6f8891d0b7e 0xee02884e5074e 0x196434d8a8f19f1 0x136c6f2883e809f)) (q (w 0x22c2048c05109ca 0x19644b2405b80b6 0x22b416f86d507aa 0x16c1e88bbb0c4a) (w 0x1ffc04883e9076a 0x9ec47c884d0e56 0xe9c33a84cb008e 0xa7c42a883f005e))))) (q (q (q (q (w 0x144272809309b6 0x6442df40918076 0xec04880938c06 0x11c7264091874e) (w 0x215c01d84db107e 0xee02884e50122 0x9a2048cc65043d 0x2344616863708a6)) (q (w 0x13941d385ff1732 0x122c1c7409b80a2 0x234c19889d6814f 0x14cc27d84ff16e2) (w 0x212a10bc8f90d36 0x33c40b188730086 0x9a601d805109b6 0x9a413bc17503b9))) (q (q (w 0x141c01d805109b6 0x17fc632426986b2 0xa3a134c02f04d2 0x151c0bd80911276) (w 0xe9c2ff8d7703fe 0x246017805109b6 0x75412b890907d1 0xac20eac6410c6e)) (q (w 0x378216cc99903a6 0x166c21c874700c2 0x154c2cf81030036 0x151441089c1035e) (w 0x38431280970822 0x85c16c85290c76 0x5ec67881d511f2 0x16ec6cf85bf0cc2)))) (q (q (q (w 0x141c01784db0cea 0x24408483a71b7a 0x14427482690076 0x5d60ba8848835f) (w 0x75628386870d4e 0xb666d3828515a5 0xb6429987b10f21 0xa2414680bb07c6)) (q (w 0x19d4502866504e6 0x12840bd81d50b6e 0x6bc2fc8601031e 0xbc01d809104d2) (w 0x7561d3805109b6 0xa264248b2d1011 0x34542aa88910b35 0x25c215862500ee))) (q (q (w 0x7ac32c8507042e 0x75448e850709b6 0x9a404881af0c02 0xbc02883a71b7a) (w 0x141c13b40918076 0x141c4b18dc314ba 0x17e428384db02ea 0xec1d38d770b7e)) (q (w 0x130c024409780a2 0x5d601d8497012e 0xb2c32e8a290565 0x113c2268b710daa) (w 0x5d447c8217001e 0x2c01583e907fa 0x136c1d38675032e 0x25c02884e9005e))))))))) (q (q (q (q (q (q (q (q (w 0x180c71e40918122 0x24604b802f0122 0x17bc3cc893b1985 0x2440ff854703f6) (w 0x5ec02884db092e 0x278c5ca4091812e 0x258c2fc86370c26 0x25e28382890a0e)) (q (w 0x19e20bac2e70d59 0x12443985bf1762 0x27fa04bc507012e 0x210c08f41af8c26) (w 0x7fc2f7804903ab 0x11c08480971aee 0x13a426d8675092e 0x144254803b005e))) (q (q (w 0x93a04bc3a70122 0x173c2e6819b0e66 0x7ae2d98b630c26 0x7ac2dd85870f01) (w 0x167c2cd84390aaa 0x212442085e502c2 0x7ae26587cf03ba 0x1ac404988f905c6)) (q (w 0x25c017809b0952 0xec28384a10122 0x19d41d3805109b6 0x200c0218808849f) (w 0x23e402381eb049e 0x26c25486b10126 0x12840488097005e 0x14426d803b0a0e)))) (q (q (q (w 0x2d8a048c675074e 0x16fa04bcbbb0c4a 0xbc1d386031c7a 0x13602d804c83d7) (w 0x1bc120805707d1 0x65c31382570346 0x1984140891d0402 0x23e401783a7009a)) (q (w 0x28415c405783d6 0x15bc0eb81cd07d2 0xbc1d38675032e 0x15c6e281eb11f2) (w 0xf4202dc05109b6 0x2e5c0d94097812e 0xae404b83e903a2 0x247432c8661132a))) (q (q (w 0xe9c02b8dc500b6 0x23e4017805109b6 0x25c1f4405783d6 0x2c01a8029123a) (w 0x14426d83a700ae 0x15e0f588f9005e 0x7ac02b85b50361 0x15e02884a30cea)) (q (w 0xa3202dc5250eed 0x20841da809793ee 0x17c0a681048143 0x33405083e908aa) (w 0x14426d80af005e 0x15c02485ff02f6 0x180c0cb803b092e 0x247401a83a70b76))))) (q (q (q (q (w 0x17c02d40a18cea 0x2841cb83e908aa 0x65c01d80af005e 0x19d41d385bb0c06) (w 0x1ff202dc91d006a 0x25c42482851632 0x69403783e9076a 0x17fc301819700b6)) (q (w 0x16ec0bd80350092 0xe9c33a8497123a 0x128c057803b005e 0x16e02884db00ae) (w 0x1d9402683371a4d 0xbc4108849019a 0x1242b880350cc2 0x136c02b803b092e))) (q (q (w 0x2441d3817b00a2 0x65a04bc05b0b6e 0xcdc0708cf30a52 0x1b0c36382db0c26) (w 0xa3432380970abe 0x5ec02d80af005e 0x125c02b8049006a 0x7f451340978076)) (q (w 0x1e9c3ce896305ca 0xf82050c5ab100a 0x157c0aa850d18ea 0x219c439885f0f4a) (w 0xf445f784350142 0x34c1f48821076a 0x2bc00580190052 0x339c032859c8033)))) (q (q (q (w 0x55428681051252 0x32ea032c55f18fa 0xe6c02683371106 0x31d403287a5019a) (w 0x219c439885f0abe 0x19633080af1092 0xcdc5408d271015 0x33405088208363)) (q (w 0x18ac0d8804d0736 0x180c084801900ca 0x25c6bb85bf0bf2 0x15c02d86610b6a) (w 0x13a426d83a7015e 0x6601d802f00a2 0xfec0fe8d8b0e29 0x179428585190602))) (q (q (w 0x1f3c4028963039e 0x249c42188491082 0x113c68a80490212 0xac1f483b51776) (w 0x180c21a8b030016 0x29c0c785f90bfe 0x2a3c32d847d0146 0x33943b7891d0b76)) (q (w 0xe9c33a84970032 0xbc02884e909b6 0x7ba00cc0910076 0x20243c387a5022e) (w 0x166c42488670fb6 0x484309814d1536 0x12c042817108ae 0x1244f180df00da)))))) (q (q (q (q (q (w 0x42419b88f907d2 0x17fc1cc804d078a 0x2a3c3a5848d0146 0x1e2c358891d0b76) (w 0x19d424b8ce50ede 0xec01784e509d2 0x11c1d380930122 0x14426d801904f6)) (q (w 0x21cc47c804c8097 0x212407d880911d6 0x24c017805109b6 0x6413d8047074e) (w 0xa5c73240578096 0x19d42ff8d770b76 0x12c00c8091074e 0x23e4693804880b7))) (q (q (w 0x3842a14065866e 0x125c14a8065054a 0x2bc26d83a70126 0x11c01d804b01aa) (w 0x16c02b80510032 0x21ec5c387a680cb 0xcdc47c89e30362 0x19448e839b009a)) (q (w 0x33c06b805b00ae 0x24c13d804b01aa 0xe9c017803b0032 0x21c200cc05109b6) (w 0x13419b88f91a4e 0xe9c04984e510a6 0x14427484db0032 0x9fa017c91d0cc2)))) (q (q (q (w 0x197c2d4882502ea 0xec06b80b88077 0x16fc2fc86610cea 0x64429802f0b52) (w 0xe9c02884e509d2 0x23c2017c91d0cbe 0x1e140ab887102be 0xbc22c84790c62)) (q (w 0x214c48e85bf0cb2 0x13a400c884709ca 0xe9c049805109b6 0xee057808c805f) (w 0x57c01d8be90edd 0x11ac23187850146 0x1394429845908f2 0x63402884e90032))) (q (q (w 0x157c550403b805e 0x15e27e87808097 0x98c02dc2e31149 0x141c25080570a9e) (w 0x211c2728853092e 0x15e35084db09d2 0x214c26d82e3108d 0x14427284e90032)) (q (w 0x21647c8dfa80cb 0x1dbc2468825009a 0x19428d87a301aa 0x15c13d84e510a6) (w 0x136c423803b151e 0x24c017819509d2 0x19d41d380510032 0x226c543863e80af))))) (q (q (q (q (w 0x19143d1804b10e2 0x15c403826305c2 0xbc0c684e510a6 0x6442384cb04f6) (w 0xec02884e909b6 0x226c12d863a8097 0x132c17086450772 0x2fe431d405784f6)) (q (w 0x3472032c89b0562 0x2fe410084f9014a 0xa4431b8641046a 0x64026882500ca) (w 0xe9c049805109d2 0x15c13d84cb032a 0x63401d804b0b6e 0x15c4528085005e))) (q (q (w 0x125c01d804b0b6e 0xe9c04984db108e 0x144274802f031a 0xa5c35d402f8032) (w 0x21c201dc6750ede 0x1e8c04d81551656 0x12e6a6854708c6 0x196432f803b0a0e)) (q (w 0x21bc2ff8d770b76 0x214c1d38675005e 0x13a400c884709ca 0x214a017c05109b6) (w 0x6442384e50096 0x141c02884db09d2 0x12e2fc8dc28077 0x2dc436784fb1bcd)))) (q (q (q (w 0x2f3c43840578696 0x12c403805700cb 0x24742df86590c06 0x139442983a71be2) (w 0x21bc28384db108e 0x14427480190076 0x141c032404b805e 0x19643e18d8e80af)) (q (w 0x8442dd86410976 0x15c1d386750c06 0x214c26d88470096 0x144274801909ca) (w 0x1961e981048097 0xdcc35287d904de 0x1e8c2a781550176 0x2754369408590a6))) (q (q (w 0x15140a4880f0c4a 0x12c1a58217010a 0x211c272885300ae 0xec283802f09b6) (w 0x16c02884e90032 0x139442984970a0e 0x136c2748019108e 0x2a3c051403b80a2)) (q (w 0xe9c33a876f19ca 0xb2c51e404b8076 0x29c00589e71452 0x33940258a8f1606) (w 0xe9c33a85e10ede 0x58401d84db108e 0xbc27284e910a6 0x14400c8497114a))))))) (q (q (q (q (q (q (w 0xe1c08e843280af 0x1dbc54082c10702 0x21bc0bd86a5014e 0x13a400c803b1b66) (w 0xe9c6de802f00a2 0x16e02b826b031e 0x216026845913d9 0x216042834f02f1)) (q (w 0xcdc1a78a6710e1 0x20940428bf0811b 0x16ec33081f511c6 0x65c2ed808d0c06) (w 0xec6d9886f00b6 0xbc02b8675074e 0x139442984db108e 0x21602884e90032))) (q (q (w 0x12f43b581b30571 0x16ec330808d010a 0x1dbc0fa85db0c06 0x136c423869f032e) (w 0xec02b8db310de 0x16c0178675074e 0x16e00c805109d2 0x2eec5b8892710e1)) (q (w 0x118c58183e9076a 0x1dbc672804b08fa 0x2c01a81930056 0x214c1d3805700b6) (w 0x13a400c884709ca 0x2e01d805109b6 0x13401ac47900c9 0x640a488528097)))) (q (q (q (w 0x13602884e509d2 0x1b3c6b986270675 0x146c59588710696 0x16e066809f0f46) (w 0x2cac1f484f710e1 0x12f406c851b0052 0x12a032c8470f46 0x19406988251502)) (q (w 0x1f64057884700b6 0x1394429804d006a 0x35dc4378d7509b6 0x16fc30186610cb2) (w 0x2c48e8ce5015e 0x1f64017803b074e 0xd600c805109d2 0x2294025c2f70555))) (q (q (w 0x21bc0178497006a 0x14427480191aee 0x339405785bf0bf2 0xec1d3800b123a) (w 0x10244718dec806b 0x2a0416083b30562 0xbc00c805109d2 0xec48e8ce50cc2)) (q (w 0xe9c00585bf0c06 0x2e02b803504d6 0xa32017c56b059d 0x1f1a01ac1b7155a) (w 0x644151403b841e 0xa2c05f8180809b 0x15e2b38adc80a3 0x16e3e487d5023d))))) (q (q (q (q (w 0x1f6a032c2e91a69 0x221c1944085928a 0x1b0c6b3864705ce 0x2142f988ca811b) (w 0x345c3ed40858076 0x50c3e387dd185a 0x24600587cd010a 0x1f74049c57d182d)) (q (w 0x21604887d1010a 0x1f6204bc19f10d9 0x1f3c04dc001142a 0x1f3404887d1010a) (w 0x34f426540858016 0x30c38f836c8123 0xe740bd89b4813f 0x28606185bb0b7a))) (q (q (w 0x6e2052c89d06cd 0x19340ac40a7818a 0x24c205cc0c51412 0x1f42062caf1044a) (w 0x2142aa8567182e 0xda40d786c4819f 0xfbc211845e81ab 0x19542e0802b07d6)) (q (w 0x35e1d5848f0cbe 0x124406b8b930731 0x1f4206bc0850aaa 0xdac3ed809309ce) (w 0x65433c82e70652 0x1e3405780c30b92 0x2142708e2d01fe 0x33c0a187c70fba)))) (q (q (q (w 0x1d24070800b0f9a 0x35c62684d11a02 0x1f6a049c0850aaa 0x1f743de80d7985a) (w 0x50c3e3800b0f9a 0x24c26f87d1019e 0x35e2c580d681bf 0x25ac08180610e8d)) (q (w 0x1cfc23080c11b02 0x164406b80fb87f6 0x1f243ea855b01be 0x1f440b087dd010a) (w 0x33c0a187c709be 0x33e049800b0f9a 0x24c26f85650fa1 0x97a049c0cf010a))) (q (q (w 0x42ab40cf829e 0x1f3404987cf010a 0x28543e840858016 0xec404287d9063e) (w 0xa8a042c00b0126 0x3bc26b4093832a 0x159406740d78922 0xbd40dc40cf8ab6)) (q (w 0x15243608a7681bf 0x3044ae41178a6a 0x47624c849b0826 0x1f3438280df0f19) (w 0x1f74283854b0016 0x163c042854d00b6 0xbdc1bc40df8016 0x45c3ed41218872)))))) (q (q (q (q (q (w 0x167c2cd87c90242 0x37c0a780850a0e 0x152a06fc05b0fba 0x156c07d41178016) (w 0x21428387c90faa 0x3ee21c800b0f9a 0x3ea090c99f0545 0x37c08b87db077e)) (q (w 0x141c0a7859b0b3e 0x1f3402d87dd010a 0xb8c3e7405b8016 0xec042850700b6) (w 0x2c04d87cc8077 0xdd202dc03b0fa2 0x444200830d0a7e 0x141c10784751126))) (q (q (w 0x1f3c01d87d1010a 0x38b204dc6a100b6 0x1e3453b889501c2 0x1f6c2a0853d0a5a) (w 0x21400587cd0136 0xec3e8805b0f9e 0x17e438289a88137 0x65408885bf061a)) (q (w 0x2e4c68087490756 0x1f742be854b0fb6 0x141c00587cd0136 0x16c3e784df010a) (w 0x165a04dc03b0fa2 0x2c3e6878d07f2 0x225453b40df8d42 0x1f6c070853d0a5a)))) (q (q (q (w 0x83c3e380df19b6 0x214283878d0e0a 0x16c3e7800b0f9a 0x182a02dc03b0fa2) (w 0x1f342a087db041e 0x1f4404285070016 0xee02d809b0076 0x16e22f86250b49)) (q (w 0x2b52042c53d11d9 0x137c2f68187148a 0x37e00688468137 0xac207dc8850541) (w 0x1cec01d414383b2 0x556283858c829b 0x1e920abc5151351 0x212a0acc0f304fa))) (q (q (w 0x1ad2002c83d000a 0x57e2ff85bd0cb2 0x57c1bb81e50dcd 0xb9c333805518f6) (w 0x2dd407d415f836a 0x20bc2a3869282e3 0x5d60da80c31276 0x5e60ba815f051d)) (q (w 0x141c25381b9105d 0x5ec2ff89d30b7e 0x19f40af817502f2 0x57e2b481b50cce) (w 0xea0bac18d0075 0x57e0af817999ee 0x212c61586871435 0x63601387fd0266))))) (q (q (q (q (w 0x6340c7c5411039 0x6362aa80270ffa 0x212c01389e10ff9 0x16b20c9c2e70266) (w 0x6360c9846f031a 0x2d7c49f825d0295 0x30ac34b8699031a 0x64c2ff80270ffa)) (q (w 0x9c3fe8193031e 0x52c09e8cde8297 0x4cc42580270ffa 0x5041a080d48297) (w 0x107c343879908ca 0x52c4658a650a82 0x1ff409985ff1096 0x31741f34133804e))) (q (q (w 0x52e0f1803a8283 0x20c20c6c3df01d5 0x2c41c418f8ac2 0x67e2f280088327) (w 0x33e20d7c1df0075 0x308a0d8ca851442 0x6de2c182ad0cb2 0x2f0c30f86cd0361)) (q (w 0x194460f804e8363 0x187c1a786cf0cb2 0x7363118c76809f 0x1f2a0e8c4430bc5) (w 0x1041b384c5044e 0xbd408280ff06d6 0x10bc5af41d98176 0x2f448541df89f6)))) (q (q (q (w 0x18340d1814283c7 0x177433582bb0052 0xa60c582bd04f6 0x38fa049c0d10125) (w 0x132c426414382c2 0xa41cd87588317 0x3bc13d82bd11aa 0xaf439d860d0c5a)) (q (w 0x23ac0ff80048053 0x7ae4f0884a83cb 0x51c173875f03ca 0x2b2014c73b0052) (w 0x230c70e84fb0c0a 0x19dc47c88a70ce6 0x2b62ee81ff03ca 0x19cc4618e1d03bd))) (q (q (w 0x77e2ee88f9114e 0x141c47b8133053d 0x7be42585ff0d72 0x2b40f7867703bd) (w 0x7940a381ea815b 0xb9c193860d1c62 0x341442b40ad815a 0x1e2408d825d0a2e)) (q (w 0x20f405e810500d2 0x51c4f087a70032 0xca417380290076 0x132c20c4019862a) (w 0x64718860c8237 0x1a4406a4019864e 0x1df456f84790e1e 0x34941258251048a)))))))) (q (q (q (q (q (q (w 0xd0440a800b1062 0xcc01d814710ae 0x1e5431d40d58972 0xb3423c846d0402) (w 0x1a41218b5b0f12 0xae40cc81c50386 0x6545ba83c911ea 0xe24153867902f6)) (q (w 0xec2ee827b015e 0x20ac2ff84b90066 0x2c41e84cb10c2 0x2c3c1de85d0838b) (w 0xae439c86490332 0x18c07086e512ee 0x2b140e2810501fe 0x46c430883d161a))) (q (q (w 0x132c005827b1056 0x2b425c803b18f6 0x11646ee411b828e 0x16ec4ab820116d2) (w 0x1a644a685bd0472 0x141c12186bb0cb2 0xd042b3859b06d2 0x51c2ff80d50236)) (q (w 0x46e0568c7b0bba 0x1594098811908c1 0x167c1c48e2d1392 0x141c4c7883d0f4e) (w 0x17fc005860f0d76 0x12e401985dd028e 0x46634b80ad18f6 0x2b463d85ff01a9)))) (q (q (q (w 0xa400c811b0232 0xa62a383348033 0xea056c1250c41 0xd3c2e540d584aa) (w 0xe541cd8c928233 0xb245f9411b8eba 0x3ac4c041318076 0x77e07584b0838b)) (q (w 0x11a20f2c68b06f5 0x369407541eb8afa 0x34e06983ae83df 0x100a0fec4e510d1) (w 0x17243cf420f8a7e 0x85e1a887f08423 0x3aa112c351172d 0x9ec0d0423993a2))) (q (q (w 0x9062f485f08343 0x198a127c66f18d9 0xfcc07542558b92 0x98e2f5892e84bf) (w 0x312134c5e91335 0x1a246d840c58456 0x7e060801e8457 0xea060c2610075)) (q (w 0x9ac01d4185830a 0x9ae160803a84c3 0xea136c26d0075 0x95c01d41cb8396) (w 0x1de03b803a84af 0xea038c0710075 0xaf401d406f80de 0x68e0d1803a84ef))))) (q (q (q (q (w 0xea0d3c1a70075 0x1d401d41898312 0x74e0e9803a80eb 0xea0ebc1d70075) (w 0x76c01d41a5834a 0xee0f0803a83b7 0x65a0d9c1b50365 0x6d41384197836a)) (q (w 0x1e60da807883c3 0x19b20dac1b50595 0x142c55d427185c2 0x9fe26f870284fb) (w 0xa162e481750b81 0x65a144c4e3126d 0x19a44c585c10436 0xa460d385de8437))) (q (q (w 0x1d4201dc2610075 0xefc4e885e5019e 0x1d9c2e28285008e 0x14540a487631ade) (w 0x9fc3a78cf90252 0xe6c1c587450016 0xffc1cb811b072a 0x2092067c4050816)) (q (w 0xac2067c0cf0512 0x258c3b1427f952e 0x28c64542959ade 0x14ec0b48869163e) (w 0x22d43b24297872a 0xa5e14b8017019e 0x12bc05d85070bf5 0xe5408d80d9002e)))) (q (q (q (w 0x12ba00bc2970ea2 0x1d4400b853b199e 0x33c3b28395052e 0x1d14021401789ca) (w 0x1da406787650236 0x10c407d4017802e 0x4715876881b3 0x5c3a780cf0eca)) (q (w 0x209410d80d4802f 0x5e1cd8395002e 0xe8210dc8250ad2 0x4962cf8439024a) (w 0xa52054c0a914b1 0x17942fc8767072e 0xe542e482850b76 0x145400480170736))) (q (q (w 0x1d9410d80010ed2 0x1d3a00bc11b019e 0xa3208dc0170016 0x7605f8101003a) (w 0xac0eb88b3019d 0xee135803a8057 0xe7a0ebc64d1af9 0xa1624e821b8836)) (q (w 0x135214ac4750f55 0x1a3c0ec42979446 0x54c0ecc0bb05ea 0xa9641388670543) (w 0xa9e47a87bf0dc5 0xaae06082570401 0x296215dc5151b85 0x10a215ec1a704d6)))))) (q (q (q (q (w 0x1032160c4b9007e 0x1c2c177827500a2 0x2c41840518df6 0xb2e55e8c188593) (w 0xb2c5d98533050d 0xa6441842878fae 0x52a14cc0af0186 0xf1c260426d84da)) (q (w 0xb661d18920859f 0x6ca16fc5470f65 0x3bc45982b3046e 0x2a0c07542378506) (w 0xc560ba86de861b 0x62a177c2ef1a69 0x1084120418b8bca 0xc9e32186a8863f))) (q (q (w 0xca6158821303b5 0x1f2a038c07104d9 0x2132001c0030166 0x6c642b87ff0362) (w 0x1e6a136c0e11781 0x110470143319a6e 0x5f42e885cf0446 0x1e6c1358199061e)) (q (w 0x192c29082b30572 0xa2c0dc828f04e6 0x213c40a80c319c2 0x2134164834f05ce) (w 0x11cc3be4273809e 0x34c409e814500be 0x34c41880c301fe 0x1a6c2c184c919f2)))) (q (q (q (w 0xc3c12d8225182a 0x3c43b48cb70f36 0xd3c13980e101de 0x2a2069c855008e) (w 0xd3c322827b0f06 0x2a9402c81b28153 0x9845c482650d3a 0x1661a78381042e)) (q (w 0x9643cd85cb0ef9 0xeb45984217981e 0x2bc38e88310a8a 0x172c3be8069020a) (w 0xc0c17f425b99f2 0x85c073825b0f36 0x194434d8583027a 0x88c1128c15130a))) (q (q (w 0x13c42788150366 0x303c13682928447 0x33e455e808284db 0x8042c085830236) (w 0x8946c782830502 0x20e1a78e630572 0x20c404180e104b1 0x1a408280af0e3a)) (q (w 0x9b43cd85cb0efa 0x2a402c826b0446 0x1df2041c34f009e 0x4f41c2826f028a) (w 0x80416682468447 0x6ae0cc81ab038e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,262463237818372264577114202116),(2,1144053407936053374),(4,66527433515093),(5,213),(6,15101075577),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496853),(12,9335061412075289452596),(13,2147663877),(14,29140413759493),(15,46732801024005),(16,468400752277233669),(19,16980385985),(20,1139532215585316948),(21,7932847639952155000872),(22,7315431461),(23,477438191860375628),(24,1013429777355882700),(25,876630),(26,17614360195763416514307347751828004868),(29,106114013265960),(31,139103723774005),(33,68726591070295),(35,12953002036),(36,139649050722388),(37,563009331411722260),(38,9002857882568352759860),(39,1148544913606451296),(40,118781573940566444449562664),(41,9408970011955728621740),(42,2040039),(43,8523620411),(44,1148544361770221752),(45,9408821381072323993804),(50,35738087759892),(53,8302025744948517314766),(55,9195020328),(56,828752501121523752),(58,9195003944),(59,9731907624),(60,648593671881523241),(61,59243416400319521383055493),(63,8707854109071897763985),(64,8707854109071897763973),(65,5172569111055659902718879527075872),(66,139103322087612),(68,8301998720048258031644),(70,5132053815797784514623326726635605),(71,309516142871230884815804071958),(72,1040400239909576769),(73,9002857882567278895156),(75,4612068860133869264916),(77,9372085523859664797822),(79,563009882509713444),(80,1099008066617778229),(81,117112150016204),(82,35738289020960),(83,414377898989232157),(84,140200686092340),(85,7822284264151601283133),(86,563003285842657312),(90,9298082357188446355606),(91,50583239565331),(92,1139457439331426333),(96,11879686184),(98,572014334193311791),(99,46733271146501),(101,86321663205428),(103,118207298977924),(104,86321663090740),(105,5172638438418754657434667179638880),(106,2039848),(107,122060220711059),(108,2576128489248662484058609327276050),(109,257511175171498902040569094152),(110,123709488251087),(111,1117016417008885846),(114,1148544905082757202),(117,8322211925),(118,314468810017970599256520122409),(121,954848891298914397),(123,468412297619251205),(124,1013406683718885509),(125,2576128482901764983543865538658310),(132,16644776003),(133,986374640124461203),(134,15503990999),(135,1139537164662710374),(136,15101255887),(137,144294180267732053650733324581469654499332),(139,17114832948),(140,1148524020469309585),(141,9798992004),(142,32039928826067936898326606),(143,572015433302425665),(144,604171565252566992884712636468),(145,122106193731489567057715232),(146,309514329777766464941046857760),(147,12396648917279309037584),(148,4686036002956273950786),(150,69827377242135),(151,77078356093389130263961686),(152,139104932601896),(153,139103322161238),(155,563017030140936269),(160,8043753302521682133125),(161,123155771826209),(165,828759099466383400),(166,12616892456),(168,29139004432392),(170,77077802650532322905292925),(171,563009333559468052),(172,1135023664799686749),(175,139104932773974),(177,8523620444),(178,1013430327178879126),(184,172881056776406523952251127530316598870034),(185,53330676514864),(186,11073388584),(187,563003285440004149),(188,16980582440),(192,1315075283132653572),(193,1315079681447600132),(194,95118829191208),(195,123709488226464),(196,11611185192),(197,8264686338307594289193),(198,53332153114692),(199,1008922871139590228),(200,11611185204),(201,16643981396),(202,11074052148),(203,774709854475821097),(207,544992185599828009),(208,106114416164916),(209,11745419304),(210,11208286248),(211,15503515688),(212,119687567144357779625836585),(213,8032260104897209725947084288434184),(214,1013428677172764817),(215,828753601908244520),(216,8265109688217842221120),(217,1035923583015108649),(218,1116998273119723561),(219,140203236450511),(220,414377898989232148),(223,995399427202392084),(224,18438074320190232779202568),(226,8322211907),(229,97317987590184),(230,127008022847654),(231,69827377856572),(232,4095636603756207259692),(233,101716705189928),(234,7895778474032449994817),(235,3136185211349763145732),(236,3911007016939516330013),(237,828759099600830504),(238,140202094542912),(239,8322375767),(240,7084346957107567919145),(241,68725181480989),(242,671110017394835484),(243,1639378990081204277),(244,88255421988844984502124548),(245,1148541615004549206),(247,572010484829167648),(249,307041168638452088749129302044),(252,572025878662881333),(253,16980123769),(254,123709353992352),(255,16980287575),(256,12483674284),(258,562985691106353184),(259,106115557081140),(260,563017027993190445),(263,8302034751047588880529),(264,869295895099056180),(265,12819341489),(266,107764019208325),(267,4543737653504051171591599977398294),(268,71334925355913894225748021),(269,178127125389316),(270,572025878327337013),(271,66801047699544089108652085),(273,8265010644216183521313),(274,140204511338671),(276,69825095983126),(277,572025876515356719),(278,9150598488138068787264),(281,2150145887743429941191824487292960),(283,8486470648991214256169),(284,436900846740611104),(285,46733606740021),(287,9408979005958091751510),(288,490934144717930540),(292,2150158271677774314969489882955825),(294,13758898349),(295,139103724667044),(298,882806693041438772),(299,11879702568),(300,2751643665),(301,22290397949520456068497386091838178865255584964640),(302,12483698833),(303,6107619413),(304,12953460776),(305,33551455035463848864268334),(308,4021795574921199894572),(309,12953526312),(312,12953239604),(315,12415565864),(316,16980582615),(317,1466420),(318,68725987041312),(319,1148548759615373478),(322,11953909041263882174468),(323,9408825884671951413405),(324,2040023),(328,127008761233448),(329,68723033915421),(330,127008694263944),(331,1135034113918812284),(332,1008924520473862165),(333,846777896022474804),(334,118210721783959),(335,139103255052384),(336,477417848747499549),(337,9002857882567748780084),(338,1134975280180797469),(339,14942277077604128309252),(340,490925348289355796),(341,12483698728),(342,1148544913740849359),(343,972895730971893892),(346,101166211055668),(347,104465953792135),(349,4612172460519162650677),(350,1148544911525953576),(351,16711622708),(352,139095066730549),(353,16980123825),(354,1116978477548609557),(355,138555176984700),(356,15033172052),(357,972894631326097541),(359,1040450275608535176),(360,122407650382626227061620802),(362,29140346839060),(363,127008761372807),(364,14497194120),(365,51682885394454),(366,16376455373),(367,139102651064477),(368,12953575476),(369,53332488675393),(370,572025875709927444),(375,68723436593172),(376,68725651234845),(387,8523409194579947683904),(388,119861264547975),(389,307041168527758110209454997532),(390,69824827531329),(391,106115557081245),(392,68725987008597),(393,103915527053364),(394,101165002293288),(396,106115557072948),(397,106115556941876),(398,139101174472756),(399,490943490566766636),(400,7896071223402130219061),(402,103915459944500),(403,68726725304380),(404,6973698020061322969128),(405,140204712632477),(406,140204712976436),(407,140204712763549),(408,9335178524362936156188),(415,139653010940109),(420,1013430327178821792),(422,563009331411722276),(426,138004548583588),(427,127008023109798),(433,2398355985747239239697),(434,1139534415615606868),(438,50583239565348),(439,562985690569449504),(440,68010121097625910757654649),(442,1013428127618662532),(446,123709488201875),(447,262474421747429417079835607044),(449,9150598488138068492316),(454,9372008965414309183681),(457,17114652887),(463,178125984538628),(464,2535541388632694783153534759567392),(466,563003285439946793),(475,262468980437430407245248929824),(479,563003285440143392),(484,1144032512986611838),(485,53332153114644),(486,1143994579432841342),(487,262474421636748952637578412054),(491,71334814680021230175944841),(492,851249055560015940),(494,68726724984883),(506,6510272597),(509,15053020595190753755202),(519,127005942472854),(531,309521885453427059585504845844),(532,139103657705574),(534,7564052382712138514580),(536,47831507533831),(542,6308945990),(543,69827377619015),(546,562979093835259945),(547,123709353992340),(552,1010196854899879905402200621122),(558,563003284902903825),(559,119861197504711),(563,1071986467579232401),(568,1139528367697559616),(571,7121298993149788815517),(578,8214690355266556165292224770646037),(585,1139547059529613432),(586,1148538315932745878),(594,572008835024666671),(597,69825498619933),(602,9408956492909435781240),(603,64685353331873199203819573),(605,17114456240),(610,35737685041181),(611,29140413915141),(613,1892404),(614,563017027187785773),(618,138552828133500),(629,1139534415682797773),(630,1148555359772344495),(631,1013430876934217873),(632,1139534415279661201),(633,91263827615773),(634,572010483352510493),(641,9002984002601855721605),(648,8486515701484524347494),(657,69827377635407),(659,68725651234869),(661,15101255893),(680,140202632290356),(681,3557064723),(686,59928014585860),(693,745559),(698,140203639161025),(708,968378385436033159),(709,68725181653069),(713,968391031631618195),(714,1139532216122646624),(725,68725986730013),(732,16980123805),(735,15839297700),(738,563008234047840309),(740,2007092),(741,869299194304897169),(746,200118431686700),(747,104465953087511),(748,119687567288493311418531906),(750,16980549684),(755,572024229798355023),(758,16980386011),(762,1139531666433941652),(763,69826370871355),(774,139100905914420),(775,9335151509363181977757),(776,35738154770449),(780,614092010897349625797971738676),(781,391848905266233373),(782,1648386740299874350),(784,563003286044237856),(791,1144045712428351662),(796,1148557009174233277),(802,12953526324),(807,828760197904244788),(822,106115623993396),(825,140204712902708),(827,140204712501300),(831,16980435108),(832,262468980437398880948345708576),(834,562985691106377760),(838,828760198508224564),(846,1148520721666113702),(849,140202833797292),(850,1679536),(855,127008023158981),(860,139104060407996),(862,6510272582),(864,140204712845519),(870,140203706245335),(876,1751936540138848260),(877,1769950940997263366),(878,1787965337157812228),(880,1751958533056086060),(881,1823994134176776196),(884,9335047910077265846336),(886,3318031),(888,207993875794555023565875363844),(889,3318037),(891,3318043),(894,3252517),(899,314474552821518694062750154812),(900,123708011643037),(901,1769972931565568044),(902,1787960941393371154),(903,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(909,2211045119104011747347490360803356),(910,1008859098793811989),(912,4362567728),(916,140204712976574),(918,3252549),(919,3318085),(923,13503588686185123004494),(926,105561505751093),(927,14610298737421724516418),(928,3318097),(929,69827377504309),(931,32039854998555396720312336),(934,16980123836),(945,1143994578694602878),(954,563003284097843253),(961,140200685658164),(976,47834460594229),(982,9150598476589773553692),(983,1139534415213011092),(984,1134992872366907445),(985,14765711573),(987,1148557008100360405),(988,140202833797280),(989,9150598488684334653560),(991,50583239294995),(994,614084758375580213839393767544),(1001,1148541614735728785),(1007,314474552710721136029979852844),(1008,1013428127484002437),(1009,2150098844208105591415721020260358),(1010,77077323003622169422651490),(1011,144295842370696156140246871918623695454214),(1012,13429792702688546693164),(1013,468400752277356551),(1015,262468980437430415491586138144),(1018,136903559659584),(1026,68726724976693),(1031,1117012568181407864),(1033,123709554753669),(1035,1148556999710662721),(1037,15973753037),(1044,122105418783588687511167017),(1051,77078356129417375983075356),(1064,22542136090629),(1078,46733808074805),(1082,463924093772251215),(1083,46732801212438),(1084,139103389319341),(1085,69827377741886),(1086,51682885672982),(1088,851262251578654805),(1090,29139809861637),(1093,1076464776492998806),(1094,1139544860909002940),(1097,69827377725500),(1098,123709488226454),(1103,130306355986516),(1107,1148557009576755388),(1108,16711950551),(1111,9039904516195933970589),(1114,5838905373),(1115,1144050652847546431),(1119,1842008535035191302),(1121,1148557009576886460),(1124,69826371133505),(1125,16980345020),(1127,262470492037476332793191841836),(1139,14430150749),(1141,8523538497),(1143,139101979771037),(1146,1824004582758588422),(1148,17114325164),(1149,2576128488644199574254043720392736),(1151,16980492496),(1154,9335115477815639122096),(1155,46733808001044),(1162,972894631258988692),(1169,118761551667336),(1170,140202833830081),(1173,15503843526),(1174,563000536660975669),(1176,554003234286264358),(1177,69823350833184),(1178,69825498456112),(1179,2040024),(1180,140204713033950),(1185,7969952820925654245509),(1188,32038969482774016138862596),(1189,8523620432),(1192,139100905914525),(1193,15089914069593136472110),(1197,53330676531248),(1198,3911115110478942609412),(1199,68725181423645),(1200,122604070346817),(1201,69827377856604),(1203,140203236532443),(1204,10804690952),(1205,218257487486980),(1207,1751958533525987372),(1208,17114652865),(1209,15973613741),(1210,2039992),(1212,2040021),(1213,136903559659604),(1219,67626139820052),(1220,2040001),(1221,136905037201604),(1223,69825498677280),(1225,53329065590801),(1232,9334921800491069735086),(1233,35736879530001),(1236,563009333223923732),(1241,16980394148),(1242,382843355278901268),(1244,46732801359908),(1248,105563586043937),(1251,13960061073),(1252,436900846605959197),(1253,69825498677277),(1255,1139534415614607388),(1256,563003286044188704),(1263,140203236532400),(1264,69823350931488),(1269,1067421839351357493),(1277,15973802199),(1278,4362461201),(1285,15100936365),(1287,67626274054214),(1290,2040033),(1291,5839003656),(1296,15973589168),(1297,15503909030),(1298,562996688168656916),(1299,572025879535558743),(1302,118761685827731),(1303,1117010915222388856),(1308,314470321470415540720478142508),(1319,139101174431904),(1322,15973753008),(1325,47834460495904),(1329,17114579116),(1330,16980590780),(1331,69827377684542),(1332,8523538517),(1337,15839535280),(1338,131403989008559),(1344,12953575596),(1345,69827377684545),(1346,15503909071),(1348,123709555261576),(1351,16376414413),(1357,69827377872958),(1358,140202632265900),(1363,9408956488511254487160),(1365,1013430876934693071),(1369,382843355748802580),(1370,140204712902846),(1372,69826371108911),(1375,1148536666665402575),(1376,572010485097603104),(1377,53332421550112),(1378,5704515603),(1385,981897982156210240),(1387,35738288988177),(1388,140204712665277),(1391,1787975785739788320),(1397,436884902143926289),(1401,6174711875),(1404,127008492937429),(1406,122060220833942),(1408,1946337300),(1409,15503999183),(1411,1135025313731870844),(1413,68725651284027),(1414,46731995906053),(1415,3837386691975785865248),(1418,140203236393136),(1419,468396903785209861),(1424,69825297096763),(1426,8523702366),(1427,69825297129531),(1431,140203236540631),(1432,9003002018100078477460),(1433,572024229395554336),(1434,572025876515348512),(1435,436900846203305999),(1436,108312969494662),(1437,68723839295520),(1439,127008023158934),(1441,123314344747336099095494722),(1445,436895897461628957),(1446,140204712927439),(1447,1148557009576493229),(1450,104465550336023),(1453,14905446628855839596585),(1457,1148548762098712766),(1459,118761685926023),(1462,999917329072046230),(1464,140202632290476),(1466,468430988847120391),(1467,9335061429123893952540),(1468,1040450275608494216),(1471,1144052852139499615),(1473,139102180974737),(1474,15503843494),(1475,563003286044024861),(1481,122060287959175),(1482,69827377872990),(1484,140204712829133),(1486,53332622876701),(1487,68725181661213),(1489,10404369013426366930965),(1494,35738154803217),(1495,35738289086493),(1498,563017030878896181),(1499,436900846606229533),(1507,13960323248),(1508,69827377766429),(1509,139102986404013),(1514,53332488675408),(1517,53332153073729),(1523,130857722839121),(1525,47832312840211),(1534,562985691710447648),(1535,563003285842878496),(1536,123709958062240),(1539,5704802357),(1540,140203706155199),(1542,68725986992195),(1545,571992889958408224),(1547,123709958095063),(1549,1013431976714281105),(1553,140204511650014),(1554,69825498636355),(1555,5839020054),(1557,16980590812),(1558,17114833116),(1559,140202833731774),(1567,9335065929974743187604),(1570,47831507435527),(1572,4362584112),(1583,123709353599124),(1593,69827377520690),(1597,17114833084),(1598,6308945939),(1600,123709353894045),(1603,53330676531260),(1607,123709555245192),(1608,6510272579),(1614,9335178535360133562461),(1622,8523358268),(1623,563003285440069692),(1625,140204713033900),(1627,3557007382),(1629,8523538514),(1638,1013431975707672733),(1644,562985691710226461),(1645,35736074240020),(1646,68723839320093),(1647,103912372183072),(1648,46733271195701),(1651,53332622811168),(1652,69825498456124),(1653,423372451980943379),(1658,19948751844240868136501252),(1660,1008926177124515936),(1661,16980492493),(1664,122060287959187),(1665,16980246704),(1666,16980385968),(1670,5839003668),(1675,563003286044188737),(1682,8523358256),(1692,15838257189),(1694,563003285440045109),(1705,114362497958021),(1709,53332622835777),(1711,572025877991931983),(1714,869295895099048086),(1718,292763115857453076),(1719,17114652870),(1723,16980148388),(1724,1783483730917580844),(1725,292758717542432797),(1731,149741855825782718108185127149784916967428),(1732,140204511649982),(1734,17114652838),(1735,140204511576257),(1737,2662693),(1745,1116998268757925908),(1747,1135026966690889852),(1759,88253540411941717050294276),(1773,9150598491985956544632),(1775,1139544860908699805),(1777,1130530511204114494),(1780,140204713025767),(1784,1679524),(1785,9408956494009484279928),(1793,2535563671855448907461402672087084),(1794,1148532268081741997),(1796,74959156763273936035790868),(1799,14905446628855839555601),(1808,292763115857379348),(1809,53329065574417),(1811,5839167517),(1813,53332153114677),(1814,5704491030),(1817,139103321833629),(1819,17114833089),(1824,1148557009576632508),(1834,13892976815),(1836,122608030015634),(1841,138001461330070),(1843,9335151509363718848605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x398c14082250401 0x3c41a781ab0b12 0x10b42a28b308357 0x16042c18e5919f2) (w 0x162473186571b1e 0x460788011069e 0x12542c1867504b5 0x7dc008805d16da)) (q (w 0x2bc38e88310356 0x1a40a881050f36 0x85c4b580f1109e 0x9ac1a78223110a) (w 0x13c40a80a900b2 0x2c0eb88308023 0x17644280bb0526 0x1e6c2e580110ef9))) (q (q (w 0x88c041803d00ba 0xd3c054805904d6 0x46027885501a6 0xc6410381a30341) (w 0x19dc47c8018807b 0x1094276401990aa 0x181472086b30c1a 0x1ffa02ec5dd0d2a)) (q (w 0x14c441840198032 0x2ad441b8c2d0172 0x20e14f85810d9a 0x33e45cc80b91061) (w 0xcc414f86c10106 0x1ffc00c808319f2 0x215414f86c10d2a 0x2b4c31386cc8033)))) (q (q (q (w 0x2b64360805d0c1a 0x2a605387fa8107 0x1e4417385070a62 0x2b643608c2d0dd2) (w 0x1a7205ccc7b0106 0x34e0e582ab03a6 0x2e45698b990151 0x1ba43c882e70a0e)) (q (w 0x20c56c86c1185a 0x9ac02c408398f6 0x2a62c0857480b3 0x2e603781a50075) (w 0x12ec32080a91b4d 0x1e1c13784790d4a 0x135402380c31c46 0x68c13f40a9892e))) (q (q (w 0x24143a641518c4e 0xc20d0c2c30bfe 0x30b4018c53d0a5a 0x9c3fd41ab8d82) (w 0x74e5e58a628397 0x190201cc039032d 0x29a060c6030182 0x14a053c7a50f62)) (q (w 0x187c58a805392e6 0x85e2328e0483ef 0x46a111c16908ed 0x3e00a8013001e) (w 0x4e23786090c79 0x3a00ac4e51801 0x7f400a857f0af2 0x16c4217800e802b))))) (q (q (q (q (w 0x61e26f81870692 0x9dc0d280f10569 0x91e1958c7a83fb 0xf6212dc1250b35) (w 0x5d412a829b073a 0x9b602e800e84ab 0x203407980ab04b5 0x55c016849e81e7)) (q (w 0xb628a80c306da 0x9dc0a6888104a9 0xa943d241578a2a 0x96e275800e84ab) (w 0xc2139c337175d 0x4cc26a427f969a 0xa4e29f800e8503 0xa6e5a683651859))) (q (q (w 0xa962aa8b9d0f39 0xd3c02c8151061d 0x20ec2d587968567 0x20c40442b5861e) (w 0x1b8c7078cf48587 0x41471080e7003e 0xbfe11d8877158a 0x25ac67a89fd0e1d)) (q (w 0xc0e00f8ac501ce 0x12e401980c305fd 0xb0a17fc147180e 0x25a016c2ff005a) (w 0x1ffc38e801905ee 0x14d40e9402d805a 0xcbc195800f0b02 0x301c18140978d82)))) (q (q (q (w 0x3fc0618e210476 0x51c0e9c0c3020a 0xe7c6c981808587 0xa3c559851d041a) (w 0xbdc496804b018e 0x304351420d8186 0xb601682ff88ea 0x12e17782410095)) (q (w 0x90437e81810699 0x2fc1028b3b1af2 0x1c64129845d0096 0x5cc1b3822700a2) (w 0x14617b8161040a 0x7643cb80971076 0x20c4406883502c2 0xb617f802d0ff6))) (q (q (w 0xb9c17b8c7b09a9 0x34f412384d483b3 0x145409242ff8f32 0x301c17f80eb0472) (w 0x4960ec814f1696 0x49414f820d10a9 0x210c1614125805a 0x49601681250002)) (q (w 0x8c4ae858b17a9 0x97c0c683cb10ea 0x135428a847f1006 0x8b423887fd0ffe) (w 0xb433d81251002 0x1ee1d5807a8047 0x1fec3cb815b01e5 0xb8c20a802e81e7)))))) (q (q (q (q (q (w 0x205c418412597b6 0x116c38b825282b7 0xd9c124896f044e 0x188410286851676) (w 0x63c0a78bdb19ce 0xbdc418880d106a 0x1fec417815b1076 0x1a940698df082b7)) (q (w 0x298c617857906e2 0x30623a80c111f2 0x8e016802302b6 0x482016c1571011) (w 0x16fc2de839d0cc2 0x16c00740d38b92 0x305c26f853f0a5e 0x1c4067405b8afa))) (q (q (w 0x9dc680816d030a 0x16c2be81fd0d46 0x68c18940718f72 0x9ec0ba814d0652) (w 0x52a090c02304ee 0xdac082824300be 0xc5417380af02af 0x56e13b8175029a)) (q (w 0x50e01181210286 0x45c0a1802d0ffd 0x8c038402d8046 0xb2038c02d09be) (w 0xe82016c0710182 0x54c0ad40718a32 0x1fec01181210f2e 0x3cc41d4023805a)))) (q (q (q (w 0x3062c0800e805b 0x3ce14585d701fd 0x63c0a48ce7005d 0x16fa017c831106a) (w 0x624301814b07ae 0x3c2c0848f16e2 0x48613084bb0d4a 0xb9c09e80c301e5)) (q (w 0xd3c1358059070e 0x20c209ec02304c2 0x16456c8151056a 0x4f41a7826b001a) (w 0x8e01180470046 0x363202cc1a71445 0x18e4461413d834e 0x3a0a1c61f1bd2))) (q (q (w 0x19640fb82ad08de 0x5464b3857d1846 0x54e15e86610521 0x187c36681b7001d) (w 0x6160d3829682b7 0x1b0402e86cd001d 0x187c510815a8313 0x2d34136415b84c2)) (q (w 0x8e09e8022831b 0x4f61b4882906cd 0x127a0dbc147076d 0x34020ecc28d1a72) (w 0x1b406780d707b6 0x149c387406d80e6 0x2de60380b70dba 0x1b8c7108d790279))))) (q (q (q (q (w 0x38c07380670dba 0x35e0a480ff020a 0x132071c2fb036d 0x1ea026c5c9064a) (w 0x1b7203dc19500e6 0x2cc06d813d80c6 0x22144ad80d71af2 0x36e0b982f302c2)) (q (w 0x120c0fbc39f0939 0x1274289839e841b 0x2154394884c844f 0x8fe11f84d484bf) (w 0xd6400c8c0701b5 0xa9455a40db8046 0x8fc1c9885f012e 0xcc06d85e504be))) (q (q (w 0x2bca06dc02301d6 0x6dc18588150a2e 0x2c1a12fc14706d6 0x1e9413d82b90126) (w 0x24e2e48c7b09aa 0x35ec10581c30332 0xcc1b582e704be 0x36c0a3802301d6)) (q (w 0x45c1c9885e84bf 0x36c12f85e5047e 0xcdc0118339067a 0x20c42f40db81d6) (w 0x45e01185e50726 0x77404180a91011 0x2152054c02301d6 0x2a605480191c6e)))) (q (q (q (w 0x9f416840db81b6 0x1c4c60683bf1a2e 0xcc0a7836b05f6 0x145419c833d05c6) (w 0x38c1b5423f81b6 0x51c427881501c7 0x8fe06d8023047e 0x27441df827d0bb1)) (q (w 0x8c606814915be 0x36c12fc4b90066 0x21f4095823884db 0x8fc13681dd0ac2) (w 0x24008883e8257 0x1ffc027884d0bca 0x36c350823f0256 0x17406040db8046))) (q (q (w 0x90202ecab50d82 0x175435640c1883a 0x127a095c515195e 0x90207bc0f70042) (w 0x8fe35586a90a3a 0x3c32c8651151d 0x30bc2be86d10d36 0x36c14bc33704db)) (q (w 0xa9606d80010502 0x141c2d3810915bd 0x90411f86a706ba 0x19ec19c833d1af2) (w 0xcc011846f0822 0x3c34382a50002 0x30bc2be86d10d36 0x2b7a152c0db066e))))))) (q (q (q (q (q (q (w 0x20446bc872106ba 0xab601180db0002 0x187c6c4805313bd 0xa94156405388ea) (w 0xa9606d80010066 0x772156c00d1011 0x36c1528001052e 0x9b40298510852f)) (q (w 0x2a72029c0230bca 0xbec390426d8afa 0x9b40ee813309aa 0x36c00082970406) (w 0xa5e62480db866e 0xa5c054825f0ffd 0xa9412f8010854b 0xa9614b80a90d42))) (q (q (w 0x2022008c0110ffd 0x256c41f42b5869e 0x2406d82a503ba 0x2d342f6825a81b7) (w 0x2ad4156425b8afa 0x6ae0d582b50afa 0x257c006805b0f21 0x19246c342a58356)) (q (w 0xbc405e80f70f7e 0x16c3c88521173e 0x6ac01987f71002 0x187c309826d0406) (w 0x240ee857d0da6 0x154406d82970046 0xa5c0ee857d054a 0x36a07bc0db0012)))) (q (q (q (w 0xa5c00481dd00b6 0x192407087e484db 0x9b43c88b9f1c5a 0x240ee81ab1002) (w 0x3dc1a780db052e 0x2414b81dd02a2 0x171408b40db81b6 0xcc1c98801008e)) (q (w 0x179435f84b90362 0x38ac02340f78046 0x8c2f2884d1002 0x1ffa08bc0f703ba) (w 0x77423f897101ca 0xa5c072c11701ee 0x1cc40940f781b6 0x2e4c680801702da))) (q (q (w 0x16c26f87b9001a 0x8c2f285110afa 0x302200bc0f701b6 0x14c00b861f08ea) (w 0x1fba00bc0f701b6 0x301c125803306be 0xd9c174868080a7 0xcc00c8053029e)) (q (w 0x92c60383590012 0x14e0118017048a 0xaec6578b0b0181 0x12a039c2f70a2a) (w 0x1cc38e892d0a3a 0x5c029824b048a 0x92c3f7404b8046 0x2cdc09c4053904e))))) (q (q (q (q (w 0x192408e40738aca 0x187428985cf0b3e 0x24c0cc80730e7e 0x1d6c38782eb05a6) (w 0xb9c35f8ac315be 0x209c0a38053190e 0x24019805d10be 0x12c00b824b048a)) (q (w 0x14e01183590032 0x88403e815901a5 0x19dc0c882e70f0e 0x51c47c83670c06) (w 0x90c00c8053066e 0x8c00b825106b2 0xefc093404b8096 0x1d043a9812b06c2))) (q (q (w 0x145458587130dc2 0x17659d868080a7 0x9141258053102a 0x51c00b802304a2) (w 0x12e00480330096 0x44025825f0151 0x4602580a90d42 0x2d2c5db85550ce5)) (q (w 0x12c12387988097 0x14c00481dd09aa 0x20fc12882450496 0x24019801103ba) (w 0x217a008c0170046 0x1dfc23c8d0300a6 0x216412882450496 0x442f28117109a)))) (q (q (q (w 0x4600b82430046 0x31ec0c486270c19 0x1f61c980108097 0x1f426a866f0285) (w 0x92c02940938022 0x240198251048a 0x14c1c981dc80a7 0x2401180170126)) (q (w 0x1f441f40538022 0x42029c00900a6 0x14c07280930122 0x3ac04f834c80fb) (w 0xe4c3ff883f0316 0x14c0de807d009e 0x4600b80230022 0x30b43c38c1b04a9))) (q (q (w 0x14bc149404f8afa 0x13c283827f014e 0x8c1288243042e 0x13e00886a3002e) (w 0x1902029c0af0099 0x19cc3c3860308f6 0x8c12880110486 0x15f4351804f002e)) (q (w 0x4400082810022 0x40d581dc809f 0x1a8a027c04f0022 0x1f600b82431416) (w 0x51c02e40918022 0x5c1258245009e 0x24400088111086 0x77200bc0230022)))))) (q (q (q (q (q (w 0x44000801700fa 0x2ad413987968023 0x40a00bc0970ce6 0x13e4a48d79027a) (w 0x814079805d8166 0xbdc44281b50eea 0xd6440688350cf6 0x58401180171076)) (q (w 0x844a4407d8022 0x3fc03389488123 0x6642c44093820a 0x65404a81c30236) (w 0x8415180c90306 0x9ec2e4836b05ce 0xc9c5874021815e 0x1c204ac8cf0482))) (q (q (w 0x841ad809507e2 0x25bc37786f90126 0xcf40b0827d0672 0x45440688350043) (w 0x5841b78359005a 0x8c00880171076 0x3fc033896a80e3 0x15940434095820a)) (q (w 0x25ac6758099026a 0x2d5400d40878192 0x5ec5ba8087162e 0x172404a80af0546) (w 0x1c3c37686f304f6 0x2ff41228b5b05ce 0x1c41b48aeb190e 0x454406883500fa)))) (q (q (q (w 0x5841b78359005a 0x8c00880171076 0x1c3c029809480e3 0x1dd45fe824504f6) (w 0x1c419b88f91892 0x20ec016816106de 0xd644068835002e 0x8c00888331062)) (q (w 0x44616883a802f 0x221402e402d8a0e 0xdbc19b80210126 0x2e8c04a4021829e) (w 0x233c38786f700e6 0x841b4824516b6 0x2e1c13e8b3b06de 0x53c2cd8ce7005a))) (q (q (w 0x203441a80170aaa 0x4441988310046 0x20cc41a8124802f 0x4400b8831105e) (w 0x2f6c12e8be6802f 0x23e457586070ef2 0x8619b83530d96 0x20bc5d780970f2d)) (q (w 0x1ca449c83370042 0x2cba010c61f065a 0x187c1b3833716c6 0x5c010883b05ee) (w 0x53c00880231062 0x20bc26580111062 0x10a016c011002e 0x14e010883b106a))))) (q (q (q (q (w 0xb400880231062 0xe4c00b402d802e 0x10dc50787e880bb 0x2cec4b788cf0ea6) (w 0xbdc0568ce70b3a 0x8141b3836b048a 0xbdc2aa880d106a 0x20bc0a780110046)) (q (w 0x5c010883b00ba 0x4401680231062 0x20ea00bc0170996 0x8600b80110536) (w 0x22141228003009d 0x20d40a3868506ce 0xbdc0118011101a 0x8400b86a30406))) (q (q (w 0x23c0dd86848007 0xbdc0748a17028e 0x20bc0108023101a 0x4441980030022) (w 0x6342bc86728007 0x268c04882588043 0x3a016c25115ae 0x59c3e98ccd042e)) (q (w 0x2c4049405d84ce 0x1e5c66e8851009e 0x20d4016877900ba 0x51c41d836f101a) (w 0x8c00880030042 0xf3a001c01714c6 0xdc420880e90ad6 0x15fc2be8579105e)))) (q (q (q (w 0x20cc0a380030aaa 0xe00b8011106a 0x3c00982130d71 0x1ca46f48cb306ca) (w 0x4e4b3861f169a 0x99c34389eb0c79 0x8630f8a631846 0x15fc016c81b001d)) (q (w 0x18443bc847b0042 0x259c30f802305ee 0x5c00180131076 0x55460d40218022) (w 0x1de4055824308f6 0xcdc56b836706d2 0x187c01183590da6 0x5c00180131076))) (q (q (w 0x1bc202ec011028e 0x31f400d804f19b2 0xdbc0748d0d0862 0x1742aa857d105e) (w 0x4c41d8021028e 0x4440688350006 0x20ba001c023002e 0x1794419839300a6)) (q (w 0x4e00880230006 0x5e30f89670059 0xf0c00b80131061 0xc2f288331ade) (w 0x20c001c0110046 0x1a6c352800e8027 0x1b4c36882650c4a 0x1fec00bc34f14c6)))))))) (q (q (q (q (q (q (q (w 0x65a010c0110006 0x37c4300824d0102 0x1674007850708b2 0x15542c185810b36) (w 0x16ac3cb81490042 0x1fec41880131076 0x11c01180110006 0x4e00880030ff6)) (q (w 0x20cc009802f105d 0xc3fd89710022 0x343fd40138022 0x4400180130043) (w 0x1f9a008c00b0007 0x41408180b301ce 0x2c8467040138292 0x12e4019811e8047))) (q (q (w 0xb5c01581da805b 0x16d413582610076 0xbe11b87628057 0x13e51c8ab9119d) (w 0x902029c549001d 0x944ae405d888a 0x1292012cab3051e 0x25c45b40718ac6)) (q (w 0x254c012407d82f2 0x9628985091686 0x356c22d82531269 0xd9c179870b0e32) (w 0x208c43180250ac6 0x1f4032809710e2 0x960bc814f0186 0x159c6ad82491269)))) (q (q (q (w 0x208c43185130a12 0x30c032809710e2 0x21c403e802500e2 0x12d2012c179012e) (w 0x64a038c7b71732 0x21c2012c179004a 0x20e43d1807109ea 0x9428387a30a2e)) (q (w 0x2454407402582f2 0x2a9c55f82870f8a 0x141c438848909b6 0x146c3d185151072) (w 0x21bc0fc802510de 0x64a012c0d5004a 0x282038c5150512 0x203a03ec5b50bfe))) (q (q (w 0xb9c49585ff0c1e 0xf1c2c78ce9067e 0x28ba040c09710e2 0x135c23c806d1aa6) (w 0xb9c56b888d0f0a 0x2041e38ce90682 0x1b6337809710e2 0x17fc16e860f001d)) (q (w 0x1e8c036885c8103 0x21bc00588390a2e 0x1b6283802500e2 0xbcc1748a391191) (w 0x208c04b887119d2 0x144c284807110de 0x2c41c85170f46 0xe44c5406d80da))))) (q (q (q (q (w 0x17fc61586591366 0x20e6ef81f50073 0x141c13c87b31075 0x20a043c06d00e2) (w 0x19f2041c5070cce 0x20e0418669058e 0x125c041827902b1 0x94038806d010e)) (q (w 0x1b6087884c804b 0x377c0fa803902f1 0x1acc32c887880e3 0xe633380390c0e) (w 0x20e2041c74310dd 0xd8c3c240878a56 0xd0447781ad05ce 0x17b45558147101e))) (q (q (w 0xaac5e3408f89be 0x203c477846f062e 0x23c26f85ed1556 0xa2401288530a0e) (w 0x21c2041c2890106 0x94429808300b6 0x32b443840838512 0x23e3d182f50afa)) (q (w 0xa2401284df10a5 0x17b4555800e8123 0x1484043409389d6 0x1e8c048809310de) (w 0x944298083011e 0x2022012c5070512 0x1e42041c7ff0a2a 0x1ffc3fd851700e2)))) (q (q (q (w 0x4c2038c6670a0e 0x9428380710072 0x1fea01cc93709ba 0x137401c89890106) (w 0x232a01cc025126e 0x145c3d183230a0e 0x201c429800b1072 0x64a038c0250072)) (q (w 0x1c4429886f0a2a 0x42c22f40398072 0x15dc2bd806a80e3 0x16c429087ac80d7) (w 0x14ac26f84751072 0x201c013886f0a0e 0xe44548039004a 0x68c54089a0804b))) (q (q (w 0x11e403b803b1706 0x293c0b7826b04c2 0x484438403984d6 0xe4437826b1792) (w 0xaca01cc7a310a6 0x263a01dc26b02b6 0xec4388149004a 0x101c1e081408077)) (q (w 0x1de16580750752 0xe6429803b0071 0x17c57e89230969 0x21c466d810501c2) (w 0x201c0b084db09ea 0x6e441c403b8176 0x201c17a80250076 0x164c038403b8176)))))) (q (q (q (q (q (w 0x28bc08d84d3019a 0x122426d807716ce 0x21c2041c03b0f46 0x34f44378097131e) (w 0x940418839010f 0xec3d1880702c2 0x21c201cc03910a6 0x9440389cb1c6e)) (q (w 0x20e4429895f10de 0xd6401d40838016 0x109a01dc8530106 0x20e06189870186) (w 0x30c71181190f09 0x5dc173816310e2 0x9440385b910de 0x2c41c88530072))) (q (q (w 0x21a01cc03b0f46 0xec3d1803902c2 0x214c012800b1072 0x190425a85748073) (w 0x594007403b8d4a 0x323a043c4df112a 0x46c03a814b1672 0xdf407780b4811f)) (q (w 0x5a413580b9011e 0x137c23a8a73030e 0xe4403802704c2 0x1a405d80fc811f) (w 0x5ac043878501c2 0x1afc1c681870c02 0x434088813f08ea 0x23e01c8807011e)))) (q (q (q (w 0x21c435182650075 0x201c01c8475011e 0x5a43dd403b8f46 0xee01c88070076) (w 0x136429c806b0125 0xbd4012889280d7 0x21ba047c03b0f46 0x4443174091843a)) (q (w 0x341408688ff046a 0x137c12d809388ea 0x23c43740958072 0xeac10a408f812a) (w 0x2e4c6808a0b0236 0x21c42be84df0d46 0x242047c039011e 0x23c02d8871012a))) (q (q (w 0x9601280390076 0xe60cd80c5038d 0x368a012c2890049 0xee012884706b2) (w 0x23e0128e27108d 0x88c3528e55101d 0x52452d81928123 0x64a04ac025108e)) (q (w 0x51452d408f811e 0x2494048826f0f0a 0x20e45348871069e 0x211c04787a31902) (w 0x201c04a8853004a 0x24619588a6811f 0x1a24449871b0d51 0x1fe300807e812b))))) (q (q (q (q (w 0x64a01dc03b011d 0x24201dc03b0186 0x57c424408f8a8e 0x1d4037811a8123) (w 0x1d625b883e80df 0x25e01d80250fe9 0x266012897b0075 0x1d204fc0d50075)) (q (w 0x26424b8097142a 0x1d601d80250122 0x3aa04bc22b0fc5 0x2c01287fb0642) (w 0x26601d898900ea 0x2fac406883501f5 0x58400582390862 0x1d404f855f0132))) (q (q (w 0x2a650a87fe814f 0x2b6053803b1312 0xec058ca151061 0x1d418680a70016) (w 0x26405440a7815a 0x302204cc03b1312 0x20ca054cc2f0c4a 0x20f202ac05512f2)) (q (w 0xdfa053c0a70016 0x25e401d40ad8a32 0xa43128cb2816b 0x1e5c19588a7169e) (w 0x29c03a8667116a 0x166a014c0b50076 0x22140c78beb015a 0x20d401484d517fe)))) (q (q (q (w 0x942c78161016a 0xec02a8099013e 0x2c058402580ea 0x1d43d0803b004a) (w 0x10a442f40258132 0x1e940ff87988053 0x9e01387fc8077 0x20ea02acc071019)) (q (w 0x9c42440758396 0x30c3d7883c804f 0xf741454099815e 0x29e0968100813f) (w 0x79c21084850ea9 0x29c08240ad900a 0x2c60ee884a814f 0x2182015c1a70055))) (q (q (w 0x19bc03e40b58022 0x306008887280fb 0x142c291822f04c5 0x252c09b8b9510f6) (w 0x316344856702c6 0x204401581f90fed 0x213a062c0c51032 0x2052064c5eb144e)) (q (w 0x4440540db984a 0x39e008885681cb 0x3ce42c80431099 0x3de30b83451535) (w 0x66012801910ad 0x20aa07ec01110d5 0x4404c41018022 0xaa404f4099804a))))))) (q (q (q (q (q (q (w 0xb540f9409f8602 0x30404c80188217 0xa0c6b24099804a 0x1b43ce40ef81de) (w 0x16441f406d90be 0x4562b38ab8821f 0x45e07f80410209 0x20c2013c027107d)) (q (w 0x1244037411980ea 0x11d418384cf07da 0x200208ec3c709be 0x94090c85f03f6) (w 0x49e0fd87fc824b 0x2bc598829d0cfd 0x5240b180ff0a0e 0x19c40938b3f01c2))) (q (q (w 0x1fea095c125004a 0x494095882f0056 0x212401588088257 0x4ae092812b025b) (w 0x494095807d0259 0x43401587fe8257 0x9409580270242 0x3040d080e48057)) (q (w 0xae012802b016a 0x166c05785070be9 0x1adc29a80528243 0xd5c6f1865300a7) (w 0x34143cd81a70522 0x32b41a0824305ce 0x612095c3c71a4a 0xa8409588550a56)))) (q (q (q (w 0x33ec31189508257 0x15544574085810a 0x184c31182010d92 0x86431f86b70c0e) (w 0x32b41a0824305ce 0x21400786971a4a 0x15040d38475170a 0x4ac4248799107e)) (q (w 0xac150811f00da 0x1e9c4a88052801f 0xd5c0e686590ca6 0xf1c0d3829109e6) (w 0x14e01280b50022 0x321c173821f114d 0xc3948671066e 0x2d41ac80531096))) (q (q (w 0x17c4b44053804a 0x4404c82950136 0x21601280c10032 0x212c001812f0029) (w 0x3040298019010a 0xac1ac800f016a 0x2032007c033004a 0x28b4603806f059e)) (q (w 0x20640848811078e 0x1b200ac0250cf6 0x6609282a1023e 0x524015c12101fd) (w 0x2cfc57c80e10aaa 0x1b60fd87fa80a7 0x2be407085550055 0x54007402b967e))))) (q (q (q (q (w 0x5600584d4801f 0x3e00782c10972 0x89a037c8e702c5 0x206400c4085813a) (w 0x9200cc4b90066 0x1140e0409983f6 0x26e5bb84ac808b 0x38402986af196e)) (q (w 0x2cfc29584db0ce2 0x45438740538912 0x2b7c67387470876 0x15c4a585671586) (w 0x1fec0618e230292 0x15425c80330132 0x26403e81188133 0x584015409980a6))) (q (q (w 0xa84357809a8057 0x136c338802b102a 0x12e401984890a56 0x19bc54280808057) (w 0xac02a802c8103 0xb600c800f0132 0x1de426f89cf09dd 0x23ea04dc7971062)) (q (w 0x19404d8109828e 0x12e401982a11346 0x3ea032c02b00aa 0x9443088103008a) (w 0x2cc04d806902ba 0xa8401680650186 0x6404c802b00aa 0xb625c8033001e)))) (q (q (q (w 0xd0456b8baf0135 0x440fd880a808b 0x93a04cc02500cb 0x4424b86af0092) (w 0x25440404049804a 0x38415087a7081e 0x404019816101fe 0x2d4024883d0186)) (q (w 0x20601284b90022 0x137c51683cd1511 0x268c3c4808110ae 0x6d4024883d0186) (w 0x2d41e3809906b2 0x44007867b005a 0x1f4036402d804a 0x26a029c02500a6))) (q (q (w 0xac5d681730186 0xbcc1258d6d098a 0xb4007801900a6 0x20f40618d6c8033) (w 0x2d40fd80e50092 0xb401280110032 0x11644a14019801e 0x21544c9894b0f0e)) (q (w 0x14ac26d80e1160e 0x9406083c7167e 0x41c1a280728057 0x339c37a870f0e7e) (w 0x2b1456f80571586 0x442558b7f0292 0x20ec0608867104e 0x2152016c0250056)))))) (q (q (q (q (q (w 0x217c012802d001a 0xb600c8809001e 0x27ec3098b7f0d85 0xa34006864710aa) (w 0x44404802d02fa 0xac41d80c30182 0x64007885f004a 0x8ec6b68108805b)) (q (w 0x20ec061802d0093 0x219c42f80c10056 0x3c0128019104e 0xa401f81268033) (w 0x752015c0250032 0x13c43bd402d9022 0xa843cc84e51346 0x28a029c8111086))) (q (q (w 0x30fc223865f1606 0x14e2728053015e 0x20bc039c0c30091 0xac016883f00a6) (w 0xfc4218811001e 0x50a007c0190052 0xfc42580030ce2 0x64014800f004a)) (q (w 0x3c00c8014801f 0x58463e80d8801f 0x1bc03240158abe 0xb9c64e4019804a) (w 0x1964061828b03b2 0x399a014c66f0142 0xa2c0ec80a105ce 0x1040eb866f0bfe)))) (q (q (q (w 0x52443b8105003e 0x9400c806d0186 0x6409380248033 0x3ac0ff806c8033) (w 0xca00cc0250032 0x15408f402b83be 0x64015806f005b 0xb7c0e9883c807f)) (q (w 0xfc08082a10f4e 0x58401280110056 0x204408f40538032 0x14c00c802d03fe) (w 0x77c421402d8056 0xec047884a80cb 0xee15081ff0ce2 0xc002406d80ca))) (q (q (w 0x7fc408806c80df 0x94029802d00de 0x154c0b8402d8032 0x241a029c0250bca) (w 0x20bc1ce80290186 0x5ec0058d770bfe 0xac0b0801500a6 0x540e28810802b)) (q (w 0xb400c800f007e 0x140c5b3802e802b 0xa6338848909b6 0xa441e80c301ad) (w 0x4407e82a10f4e 0x1ba014c0250b8e 0x9401480650076 0xb40da80150202))))) (q (q (q (q (w 0x9433d801906b2 0x7ec3ff4015801e 0x26e200cc0250a56 0xa606181d71b7e) (w 0x196453281bf1855 0xb633785ff0142 0x1cbc153809d0509 0xa437c87010db2)) (q (w 0x30c01640298186 0x1d200cc0190232 0xa7c013800103fe 0x42a00cc0250032) (w 0x31c01c81c904ea 0x1794033817f098e 0x86a013c0250186 0x1c4c0dc886d0e5e))) (q (q (w 0x26e2016c0c303e6 0x30c2f28b7503ae 0xac150402f804a 0x38ca01cc0150032) (w 0x1e5c01dcd0504ae 0x54164803900d6 0x7c02080288073 0xa606180ff020a)) (q (w 0x6401c803f828e 0xec0444039802a 0xa7c09981ff0c36 0x5400c80250072) (w 0x2044295880c8073 0xee0e28c07102a 0x1e6c28182370235 0x136c338848916ce)))) (q (q (q (w 0x1062e388310542 0xac020852b0089 0xac03980190076 0x4ca020c0190076) (w 0x64020829f11d6 0xd6433d8039036a 0x3c00a803b0032 0x14ac41e4039804a)) (q (w 0x7aa020c01110ae 0x212c23a85a71732 0xa7c0ff859509ca 0x106012804100de) (w 0x64020803b007d 0x1e2426f84ee808b 0x1e9c4d188570a82 0xa840228003000a))) (q (q (w 0x10424b80c301fa 0x5400c803b0072 0x2c41d4005804a 0x5240144015800a) (w 0x660028827002a 0x185c0cd89310d85 0xbc0be802c8053 0x9c5bf80230052)) (q (w 0x219c2f284ab0d7e 0x2143714023804a 0x48c08b872f054e 0x8c0b08877161a) (w 0x3c00a80c30032 0x3e0028867104e 0x215429588b51091 0x5464087a4802b))))))))) (q (q (q (q (q (q (q (w 0x212447588551012 0x3c41d88550a56 0xab442a4015800a 0x66413803f004a) (w 0x6402482ad0049 0x3c42a80150186 0x3040028867104e 0x314002c025000a)) (q (w 0x560648042801f 0x3e002858f001e 0x212a00cc0110f4d 0x3c05a80590022) (w 0xc41e4023804a 0x21ac1da8152804f 0x10c07986bd0e7a 0x3c01180050b1e))) (q (q (w 0xd6439e8042801f 0xb9403088be8047 0x13c00983fb0e8e 0x252c02b827d0a32) (w 0x1540a481630ace 0xcc34485e70016 0x28b2014c005001e 0xf242c980cd00e2)) (q (w 0x136c05c8077019e 0x171401380b10022 0xcc014801901ca 0x4601280050b56) (w 0x441ac873d00a1 0x163c00a4011800a 0xa628c8450802b 0x4ea00ec2db0039)))) (q (q (q (w 0x1b6c0458727068e 0xeec63e859d19ea 0x7b4081801b01fe 0x1af4648856103e2) (w 0x5402180e90292 0x8c002800f0022 0x1ff2007c0050022 0x9a008c83f01be)) (q (w 0x2c01040158016 0x43c426401b8002 0x200408e87fc8047 0x3c0128023001a) (w 0x26d428e839e8047 0x7c0a5817b06da 0x1cc405380c300be 0x30c04f82ef0e2a))) (q (q (w 0x3dc130826b0592 0x14ac3fd402d8ffe 0x26d2017c00d0ffa 0x7c647839d0302) (w 0x1bf405380c300be 0x3dc26f82ef0e1e 0xbc061809f0022 0x9433d8023005a)) (q (w 0x39a008c00f000a 0x9400880e5001a 0x1cda008c033001e 0x10fc3b086e30776) (w 0x7426687150e26 0xd0c1a28b25087a 0x15cc3268391090e 0x3a43448cbb14ce))))) (q (q (q (q (w 0x9400d80e6803b 0x3c0028011003a 0x81461381128023 0xbdc0a38b3b01d2) (w 0x2cc05f83590e7a 0x6e00280111a1a 0x7600c8c5f004d 0x7e00887430009)) (q (w 0x30c0578025003a 0xa6441f401d8176 0x3e00d800f003a 0x27c063894906cd) (w 0x20f40a382f701fe 0x3f4080800b0006 0x44007801f0037 0x1ff2007c005004a))) (q (q (w 0x1d0c0174011801a 0x434400401d804a 0x18542e9401f8bca 0xd405b8e03087e) (w 0x18c5bc880101ee 0x7c053805f00ce 0xbbc04f8c0709be 0x3423a80250186)) (q (w 0x4400e8033004a 0x14012800f0e86 0x1d1c0348012803b 0x28e44fd884c8027) (w 0x3b45ca401f8c26 0x143c28e801f1536 0x30c04f82ef0106 0xcc02a883f1062)))) (q (q (q (w 0x148c009401f8016 0x159c4a585190a16 0xcc00f801382c6 0x74007800b00aa) (w 0xbdc04b401d800a 0x25200fcc45013e 0x3d432682291abe 0x1214056812300ba)) (q (w 0x8ac1508421003e 0x8417b8893176a 0x20d402a858f0d12 0x1400580250002) (w 0xb22000c01d001e 0x32465d801308fe 0x1400e800101b6 0x6c0124001801e))) (q (q (w 0x4c00680e48027 0x30c00a4013804a 0x9400080050026 0xc1d2883c8027) (w 0x4c07380250016 0x40078005004a 0x16413811e8003 0xada007c41704d1)) (q (w 0x9dc0ed81af0426 0x73a009c001034a 0x34a00ac893063e 0x6e00085c9193a) (w 0x196400d82e7190d 0x3a00dc5ff1366 0x2ccc2cd859f0ab2 0x76000807a801f)))))) (q (q (q (q (q (w 0x191200fc0eb0121 0x42e440218002 0x96000827a8047 0x642016c0010305) (w 0x40ca402f8002 0xe6000831c806b 0x183201dc001040d 0x430c403f8002)) (q (w 0x10e000864e8083 0x19b2022c0010e19 0x418540498002 0x146000868c809f) (w 0x1e0a029c00103d1 0x417040558002 0x17600084ca80b3 0x792023c001008d))) (q (q (w 0x4065405f8002 0x196000821080c3 0xc6a033c001057d 0x4068406b8002) (w 0x1be000817480db 0x9da038c00104e1 0x40a640738002 0x1de000831480eb)) (q (w 0xf203dc00103f9 0x4025403d8002 0x6000804c8097 0x2a6c17682fb03a1) (w 0x422026c70710f6 0xd040a382091676 0x7c249407d8d12 0x9c41c401f89aa)))) (q (q (q (w 0x2060738852804f 0x20e42380031095 0x2892042c0e5100d 0x11fc00f8383058a) (w 0x68c1944089908e 0x1bc0ab403f807e 0x1dc057807505ce 0x214a045c14700e6)) (q (w 0x18408d408f8622 0x1cc03b802500a2 0xec0d181da80c3 0x2c3fd803b84c2) (w 0x22c03a807300de 0xf401f880880ef 0x1d4039806f004a 0x78c3c8403f8116))) (q (q (w 0xb9c03d803d00c2 0xfc03b808b00ea 0xee039803a807b 0x270400181ef1015) (w 0x18403b800b100e 0x1ffc01e87fd0026 0x22c03780750076 0x8b2009c07312ea)) (q (w 0x1bc00580d50076 0x4c01e808b00ea 0xcc08f88308027 0x12c41e880d0972) (w 0x196c06e403b8016 0x8c46586b50062 0x227c0a38cdf0076 0x2c41d804b107a))))) (q (q (q (q (w 0xa400789628063 0x20c42f3836f0e2a 0x2cd46098689101a 0x51c02e800b1066) (w 0x743bc400f8026 0xd0456b805f0236 0xbf426f8b931a02 0x25841b780150156)) (q (w 0x12e40198359001e 0xc40138b351826 0x3e0058013028e 0x3c00ac06712e9) (w 0x160028854801f 0x159c02b8bb7009d 0x10442338cf88053 0x213430a873e8063))) (q (q (w 0x184c2b6860f0062 0xbac2fb8b270f36 0x1df456f81090bfe 0x92c0028029102a) (w 0x349456b82e70486 0xcc011834113c2 0x3c02e8c130972 0x832002c013028e)) (q (w 0x23d415386e30a26 0x18c02940298e5e 0x2d6c38780290dfa 0x12e401980130496) (w 0x6740144031801e 0xcc0098b5b0062 0x222a014c00f0972 0x18ec10083c9047a)))) (q (q (q (w 0x6c23c802f006a 0xa46bc8789059a 0x90c122824b04a2 0x12e40198013004a) (w 0x7200dc5ff001e 0x1e2415c83c900da 0x7240e180690332 0xcdc17c820b0032)) (q (w 0x6c4ad836b036e 0x404019802515be 0x2c3425c80b50bca 0x3c005800300ba) (w 0x20406081470026 0x12c438401b800a 0x1400d802990de 0x83c07c8374800b))) (q (q (w 0x2c9c17585550f4a 0x2b5c12181090f0e 0xd0449989e1014a 0x209c25c8033028e) (w 0x11d426f800f0026 0x6c35f80928037 0x24c060401b800a 0x6c002800b0006)) (q (w 0x7da002c01b0052 0x1b8c15384830a3a 0xd6c026401b91ea 0x1c4c00d8b750fd6) (w 0x1c3c37e802d0e5a 0x8fc58684b90066 0x304c59a836f0d12 0x6e0098147001e))))))) (q (q (q (q (q (w 0x6c003804518e5 0x2cd41b78c130e1e 0x12e40198013028e 0x179440c8ade800f) (w 0xdbc609870f000e 0x51c0078b3500ba 0x1e25c80330026 0x2b7c59d81a906d1)) (q (w 0x1c080836f0fde 0x12e401981470026 0x1f7a003c00f000a 0x2174411814717fa) (w 0x4c125800700ba 0x6e00780050a3a 0xbb43878adf0025 0x914125801b1126))) (q (q (w 0x3c25c8033028e 0x1c00980051046 0x6e1a0814706d2 0x1454585824b0465) (w 0x208c25c8033028e 0x1c009800510a6 0x51c00980e3001e 0x3c00284b90066)) (q (w 0x5b2002c0071046 0x16c23a87b9138e 0x4162400f8d46 0x12000c025015e) (w 0x6c4388359001e 0x21c2002c015000e 0x4c02e8861033e 0x20fa003c00b004e)))) (q (q (q (w 0x23ac4088133023e 0x1400584d50056 0x4c019807c801f 0xa6475882e8037) (w 0x1401488110035 0x3e0078a830016 0x282c3528df314c5 0x78200dc00b0006)) (q (w 0x37cc40d807f0c4e 0x2a46ed801314c6 0x6c005800308ea 0x6c0008d0c8037) (w 0xc1fa88530112 0x3c0138083000e 0x5400283590016 0x1e5c0578b008003))) (q (q (w 0x3c408d80510086 0x194077804901c2 0x1fec41780590042 0x1600080250016) (w 0x1e4439f86150119 0x2724673850715be 0x58c0a48ac10bfe 0x1fdc3ff88090ace)) (q (w 0x200400980010046 0xcc023800100ba 0x1fdc09487fe801f 0xcc000800f008e) (w 0xe40ac898e801f 0x3c4517804100a2 0x16401081490092 0x3c403884710a6))))) (q (q (q (q (w 0x4012800b0046 0xc2403c400f800a 0x14fc1d182d900fe 0x137c23a808702ca) (w 0x6e08887e10026 0x964036801d0ee5 0x400d80e1055e 0x6e23a84df0026)) (q (w 0x26a424f83050ab9 0x78c09f88510a42 0x202400d8791017a 0x1afc00080470126) (w 0x4600080110026 0x6cc53a823114a9 0x8402482b101e2 0x44403884700b2))) (q (q (w 0x1740128005001e 0x1fea002c0010026 0x3e000800b008e 0x242f280471001) (w 0x4009805d001e 0x20e4047801e8013 0x1425c800b0012 0x20e438480888013)) (q (w 0x241168021001a 0x400580050972 0x267168018800b 0x89425a860106a9) (w 0x4c02e81b3002e 0xdc01a80590562 0x1c4078811b0086 0x84012806501de)))) (q (q (w 0x46c028800910e2 0x3bc03880e101e2 0x20c042802100ca 0x140138001004a) (w 0xb1470440098016 0x8402a804100d6 0x11fc001880700e2 0x9c004800701d6)) (w 0x40058023000a 0x2a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h81 h91 h100 h114 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1891 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨Z291,(R u121 (R u91 Z1274 91) 121),(R u57 Z2070 57),(R (R Z3101 u123 123) u128 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1518,(R u101 Z2317 101),Z3495⟩,⟨(R Z906 u50 50),(R Z1654 u128 128),Z2420,Z3912⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u37 Z1913 37),(R u120 Z2838 120)⟩,⟨(R u65 Z440 65),Z1338,Z2144,Z3158⟩,⟨Z719,Z1541,Z2348,Z3598⟩,⟨(R Z962 u27 27),(R u100 Z1749 100),Z2465,Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4126,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u37 Z1970 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u12 Z474 12),(R u91 Z1425 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u15 Z780 15),(R u15 Z1563 15),Z2371,Z3666⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1796 100),(R (R u114 Z2591 114) u116 116),Z4013⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4153,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1221 120),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨Z512,(R u85 Z1490 85),Z2255,Z3323⟩,⟨(R u12 Z796 12),Z1620,(R u15 Z2389 15),Z3825⟩,⟨(R Z1040 u116 116),(R u100 Z1859 100),(R (R Z2645 u116 116) u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨Z650,Z1524,Z2330,Z3503⟩,⟨(R u114 Z922 114),(R Z1658 u128 128),(R Z2432 u79 79),Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1132 21),(R u101 Z1936 101),(R u120 Z2842 120)⟩,⟨(R u65 Z447 65),(R u91 Z1373 91),Z2156,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z727 15),Z1545,Z2354,Z3613⟩,⟨Z972,(R u100 Z1753 100),Z2483,Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨Z484,Z1438,Z2203,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u91 Z1580 91),Z2375,Z3694⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1800 100),Z2600,Z4020⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4159,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1225,(R u100 Z2048 100),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1501,(R u100 Z2263 100),Z3351⟩,⟨Z819,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2394,Z3871⟩,⟨(R u21 Z1048 21),(R (R u100 Z1867 100) u116 116),(R u37 (R u21 Z2710 21) 37),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z1905,Z2799⟩,⟨Z404,Z1325,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1530,Z2339,Z3522⟩,⟨(R u114 Z927 114),(R u37 (R u1 Z1677 1) 37),Z2437,Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨(R u12 Z460 12),(R (R u91 Z1389 91) u123 123),Z2166,Z3204⟩,⟨(R u15 Z737 15),Z1549,Z2361,Z3641⟩,⟨(R u91 Z982 91),(R u114 Z1757 114),(R Z2487 u128 128),Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨Z502,(R u21 Z1452 21),(R Z2219 u123 123),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u12 Z788 12),Z1588,Z2380,Z3756⟩,⟨Z1023,Z1817,(R (R Z2618 u59 59) u179 179),Z4025⟩⟩,⟨⟨⟨Z179,Z4166,Z179,Z179⟩,Z1229,Z2052,(R u121 Z2978 121)⟩,⟨(R u91 Z558 91),Z1510,(R u37 Z2278 37),Z3417⟩,⟨(R (R Z828 u76 76) u79 79),Z1637,(R u15 Z2400 15),Z3901⟩,⟨(R u21 Z1057 21),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z4047⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u85 Z1108 85),(R u37 Z1909 37),Z2826⟩,⟨(R u1 Z411 1),Z1334,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R Z693 u142 142),Z1537,Z2343,Z3546⟩,⟨Z936,(R u101 (R u65 Z1703 65) 101),(R (R Z2457 u44 44) u176 176),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R u12 Z470 12),(R (R u91 Z1393 91) u123 123),Z2170,(R Z3208 u128 128)⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1556 15),Z2367,Z3651⟩,⟨Z999,Z1784,(R u114 Z2586 114),Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,Z2011,(R u121 Z2939 121)⟩,⟨(R Z506 u76 76),(R u85 Z1478 85),Z2250,Z3318⟩,⟨Z792,Z1606,Z2385,Z3820⟩,⟨Z1036,(R u100 Z1849 100),Z2639,Z4031⟩⟩,⟨⟨(R Z188 u76 76),(R Z1256 u27 27),(R u120 (R u100 Z2056 100) 120),(R u121 Z2982 121)⟩,⟨(R u12 Z570 12),Z1514,(R Z2299 u173 173),Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),Z1644,Z2411,Z3907⟩,⟨(R u85 Z1064 85),(R u37 Z1880 37),Z2753,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4073,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u101 Z1892 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨Z292,(R u121 (R u91 Z1277 91) 121),(R u57 Z2074 57),(R (R Z3102 u116 116) u123 123)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1519,(R u101 Z2320 101),Z3496⟩,⟨(R Z908 u50 50),(R Z1655 u128 128),Z2425,Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4097,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨(R u65 Z441 65),Z1339,Z2147,Z3168⟩,⟨Z720,Z1542,Z2349,Z3602⟩,⟨(R u91 Z967 91),(R u114 (R u100 Z1750 100) 114),Z2470,Z3958⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4127,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨(R u12 Z475 12),(R u91 Z1427 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z781 15),(R u15 Z1569 15),Z2372,Z3668⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1797 100),(R u114 Z2592 114),Z4015⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4156,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1222,(R u120 (R u100 Z2043 100) 120),(R u121 Z2944 121)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u85 Z1493 85),(R u100 Z2257 100),Z3325⟩,⟨Z797,(R (R Z1627 u28 28) u160 160),Z2390,Z3854⟩,⟨(R Z1041 u116 116),(R u100 Z1862 100),(R Z2646 u123 123),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u114 Z2796 114)⟩,⟨Z360,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨Z651,Z1525,Z2332,Z3517⟩,⟨Z923,Z1659,(R Z2433 u79 79),Z3941⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4101,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u101 Z1937 101),Z2849⟩,⟨(R u65 Z450 65),(R u91 Z1375 91),Z2161,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z730 15),Z1546,Z2356,Z3632⟩,⟨(R u91 Z979 91),(R u114 (R u100 Z1754 100) 114),(R Z2484 u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨Z491,(R Z1446 u76 76),Z2211,Z3257⟩,⟨(R u15 Z785 15),Z1583,Z2377,Z3742⟩,⟨Z1016,(R u100 Z1801 100),Z2610,Z4021⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4160,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u120 Z1226 120),(R u120 (R u100 Z2049 100) 120),(R u121 Z2975 121)⟩,⟨(R u12 Z521 12),Z1503,(R u100 Z2266 100),Z3385⟩,⟨Z823,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3872⟩,⟨(R u21 Z1049 21),(R (R u100 Z1868 100) u116 116),(R u37 (R u21 Z2716 21) 37),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u37 Z1906 37),Z2806⟩,⟨Z405,Z1326,(R u121 Z2109 121),Z3129⟩,⟨(R (R Z670 u69 69) u79 79),Z1532,Z2340,Z3524⟩,⟨(R u114 Z928 114),(R u37 (R u1 Z1678 1) 37),Z2439,Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z1957,(R u120 Z2889 120)⟩,⟨(R u12 Z462 12),(R (R u91 Z1390 91) u123 123),Z2167,(R Z3205 u128 128)⟩,⟨(R u15 Z743 15),Z1551,Z2362,Z3645⟩,⟨(R Z985 u81 81),(R u114 Z1758 114),Z2488,Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1205 u56 56),(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨Z503,(R u21 Z1455 21),(R Z2220 u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u12 Z789 12),(R u91 Z1592 91),Z2381,Z3810⟩,⟨Z1026,(R u100 Z1845 100),(R (R Z2619 u59 59) u179 179),Z4027⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4167,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1235,(R u120 Z2053 120),(R u121 Z2979 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1511,(R u37 Z2281 37),Z3418⟩,⟨(R u21 (R u1 Z836 1) 21),Z1638,(R u15 Z2401 15),Z3903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R Z2829 u56 56)⟩,⟨(R u1 Z414 1),Z1335,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R Z697 u142 142),Z1538,Z2345,Z3557⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3952⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u12 Z471 12),(R u91 Z1421 91),Z2181,Z3209⟩,⟨(R (R u15 Z749 15) u143 143),Z1557,Z2368,Z3661⟩,⟨Z1001,Z1785,(R (R u114 Z2588 114) u116 116),Z4005⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1217 120),Z2020,(R u121 Z2940 121)⟩,⟨(R Z507 u76 76),(R u85 Z1481 85),(R u100 Z2251 100),Z3319⟩,⟨Z793,Z1608,(R u15 Z2386 15),Z3821⟩,⟨(R Z1037 u116 116),(R u100 Z1853 100),(R (R Z2641 u116 116) u123 123),Z4032⟩⟩,⟨⟨Z284,(R u121 (R u91 Z1265 91) 121),(R u120 Z2057 120),Z3052⟩,⟨(R u12 Z576 12),Z1515,(R u101 Z2304 101),Z3489⟩,⟨Z883,Z1646,Z2413,Z3908⟩,⟨(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2773,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4074,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R u120 Z2793 120)⟩,⟨(R Z296 u69 69),Z1288,(R u57 Z2076 57),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1520,Z2325,Z3500⟩,⟨Z920,(R Z1656 u128 128),(R Z2430 u79 79),Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R u120 Z2840 120)⟩,⟨(R u65 Z443 65),Z1340,Z2148,Z3178⟩,⟨Z722,Z1543,Z2351,Z3603⟩,⟨(R u91 Z970 91),(R u100 Z1751 100),Z2474,Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨Z478,(R u91 Z1429 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u15 Z1573 15),Z2373,Z3670⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1798 100),(R (R u114 Z2593 114) u116 116),Z4017⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4157,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1223 120),(R u120 Z2045 120),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u12 Z516 12),Z1496,(R u100 Z2260 100),Z3327⟩,⟨Z817,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2391 15),Z3866⟩,⟨(R u21 Z1045 21),(R (R u100 Z1865 100) u116 116),Z2656,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R u114 Z2797 114)⟩,⟨Z396,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨Z654,Z1527,Z2333,Z3519⟩,⟨(R u114 Z924 114),(R u37 (R u1 Z1666 1) 37),(R Z2434 u79 79),Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u101 Z1938 101),Z2850⟩,⟨Z455,(R u91 Z1379 91),Z2164,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z731 15),Z1547,Z2358,Z3635⟩,⟨(R u91 Z980 91),(R u114 Z1755 114),(R Z2485 u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨Z492,Z1447,Z2214,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u15 Z786 15),(R u91 Z1584 91),Z2378,Z3746⟩,⟨Z1017,Z1808,(R (R Z2615 u59 59) u179 179),Z4023⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4161,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1227 120),(R u100 Z2050 100),(R u121 Z2976 121)⟩,⟨(R u15 Z525 15),Z1504,(R Z2272 u76 76),Z3388⟩,⟨(R (R Z824 u76 76) u79 79),Z1634,(R u15 Z2398 15),Z3896⟩,⟨(R u21 Z1052 21),(R (R u100 Z1869 100) u116 116),(R u37 (R u21 Z2719 21) 37),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2823⟩,⟨Z406,Z1328,Z2112,(R u121 Z3132 121)⟩,⟨Z671,Z1533,Z2341,Z3525⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1692 65) 101),Z2444,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),Z1958,(R u120 Z2901 120)⟩,⟨(R u12 Z463 12),(R (R u91 Z1391 91) u123 123),Z2168,(R Z3206 u128 128)⟩,⟨(R (R u15 Z745 15) u143 143),Z1552,Z2365,Z3647⟩,⟨Z989,Z1765,(R u121 (R u114 Z2516 114) 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R u101 Z2000 101),(R u121 Z2933 121)⟩,⟨Z504,(R u21 Z1458 21),(R Z2221 u123 123),(R Z3263 u123 123)⟩,⟨(R u12 Z790 12),(R u91 Z1597 91),Z2382,Z3816⟩,⟨Z1027,(R u100 Z1846 100),(R (R Z2620 u59 59) u179 179),Z4028⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1242 57),(R u120 (R u100 Z2054 100) 120),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u12 Z566 12),Z1512,(R u37 Z2287 37),Z3445⟩,⟨(R u21 (R u1 Z842 1) 21),Z1640,(R u15 Z2402 15),Z3904⟩,⟨(R u85 Z1060 85),(R u37 Z1876 37),(R u101 (R u85 Z2745 85) 101),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R Z2830 u56 56)⟩,⟨(R u1 Z421 1),Z1336,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z709,Z1539,Z2346,Z3559⟩,⟨Z946,Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3954⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u85 Z1170 85),(R u37 Z1962 37),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u12 Z472 12),(R u91 Z1422 91),Z2188,(R Z3210 u128 128)⟩,⟨Z777,(R u15 Z1561 15),Z2369,Z3663⟩,⟨Z1002,(R Z1787 u36 36),(R (R u114 Z2589 114) u116 116),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1218 120),Z2026,(R u121 Z2941 121)⟩,⟨(R Z508 u76 76),(R u85 Z1482 85),Z2252,Z3321⟩,⟨(R u12 Z794 12),Z1609,Z2387,Z3823⟩,⟨(R Z1038 u116 116),(R u100 Z1855 100),(R (R Z2642 u116 116) u123 123),Z4033⟩⟩,⟨⟨Z287,(R u121 Z1268 121),Z2064,(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1516,(R u101 Z2310 101),Z3491⟩,⟨Z894,Z1649,Z2414,Z3909⟩,⟨(R u85 Z1068 85),(R u101 Z1889 101),(R (R Z2776 u50 50) u56 56),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R u120 Z2794 120)⟩,⟨(R Z323 u5 5),Z1305,(R u57 Z2080 57),Z3105⟩,⟨(R Z643 u5 5),Z1521,Z2329,Z3501⟩,⟨Z921,(R Z1657 u128 128),(R Z2431 u79 79),Z3916⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u120 Z2841 120)⟩,⟨(R u65 Z446 65),(R u91 Z1372 91),Z2154,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z723,Z1544,Z2353,Z3608⟩,⟨(R u91 Z971 91),(R u114 (R u100 Z1752 100) 114),(R Z2482 u128 128),Z3960⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨Z479,Z1431,Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z783 12) 15),(R Z1575 u27 27),Z2374,Z3689⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1799 100),Z2594,Z4019⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4158,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1224 120),(R u120 Z2047 120),(R u121 Z2973 121)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1500,Z2261,Z3328⟩,⟨Z818,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2392 15),Z3868⟩,⟨(R u21 Z1046 21),(R u100 Z1866 100),Z2700,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u114 Z2798 114)⟩,⟨Z400,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1529,Z2335,Z3521⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1672 1) 37),Z2435,Z3944⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u101 Z1939 101),Z2858⟩,⟨Z459,(R u91 Z1384 91),Z2165,Z3192⟩,⟨(R u15 Z734 15),Z1548,Z2359,Z3639⟩,⟨Z981,Z1756,(R Z2486 u128 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z495,(R u21 Z1449 21),(R Z2217 u123 123),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u15 Z787 15),(R u91 Z1586 91),Z2379,Z3747⟩,⟨Z1021,Z1811,(R (R Z2616 u59 59) u179 179),Z4024⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4165,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1228 120),(R u120 Z2051 120),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u91 Z554 91),Z1507,Z2276,Z3412⟩,⟨(R (R Z825 u76 76) u79 79),Z1635,Z2399,Z3898⟩,⟨(R u21 Z1053 21),(R (R u100 Z1870 100) u116 116),(R u37 (R u21 Z2720 21) 37),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4086,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2824⟩,⟨(R u1 Z408 1),Z1331,Z2117,(R u121 Z3137 121)⟩,⟨Z690,Z1536,Z2342,Z3545⟩,⟨(R Z930 u81 81),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z469,(R (R u91 Z1392 91) u123 123),Z2169,(R Z3207 u128 128)⟩,⟨(R (R u15 Z747 15) u143 143),Z1553,Z2366,Z3649⟩,⟨Z992,Z1782,(R u114 Z2574 114),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1215 120),Z2009,(R u121 Z2934 121)⟩,⟨Z505,(R u85 Z1475 85),(R Z2222 u123 123),Z3317⟩,⟨Z791,(R Z1603 u79 79),Z2383,Z3817⟩,⟨Z1029,(R u100 Z1848 100),Z2636,Z4029⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1245 57),(R u100 Z2055 100),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u12 Z567 12),Z1513,(R u37 Z2290 37),Z3447⟩,⟨(R u21 (R u1 Z847 1) 21),Z1643,Z2409,Z3905⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u120 Z2837 120)⟩,⟨(R u65 Z434 65),Z1337,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z718,Z1540,Z2347,Z3560⟩,⟨(R Z957 u27 27),(R (R Z1735 u36 36) u50 50),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3955⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4124,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1171 85),(R u37 Z1969 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u12 Z473 12),(R u91 Z1424 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u15 (R u12 Z778 12) 15),Z1562,Z2370,Z3665⟩,⟨Z1008,(R Z1788 u36 36),(R (R u114 Z2590 114) u116 116),Z4011⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1219,(R (R Z2034 u36 36) u56 56),(R u121 Z2942 121)⟩,⟨(R Z511 u76 76),(R u85 Z1488 85),(R u100 Z2254 100),Z3322⟩,⟨(R u12 Z795 12),Z1614,Z2388,Z3824⟩,⟨(R Z1039 u116 116),(R u100 Z1857 100),(R (R Z2644 u116 116) u123 123),Z4035⟩⟩,⟨⟨Z288,(R u121 Z1271 121),(R u57 Z2067 57),(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1517,(R u101 Z2311 101),Z3493⟩,⟨Z897,Z1653,Z2416,Z3911⟩,⟨(R u85 Z1073 85),(R u101 Z1890 101),(R u120 (R u114 Z2790 114) 120),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
