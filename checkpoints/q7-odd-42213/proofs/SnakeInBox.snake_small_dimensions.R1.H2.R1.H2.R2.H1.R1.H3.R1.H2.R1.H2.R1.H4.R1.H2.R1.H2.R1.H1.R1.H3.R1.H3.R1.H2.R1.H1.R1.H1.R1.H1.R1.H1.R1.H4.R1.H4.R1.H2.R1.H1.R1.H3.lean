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
private def s1885740 : Store4 := (node (node (node (node (node (lf 155653) (lf 999917878962077846) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 1013430876934635680) (lf 6509830161) (lf 6509830161)) (node (lf 68723839311917) (lf 2007253) (lf 68723839311917) (lf 68723839311917)) (node (lf 1679437) (lf 3178833) (lf 1679437) (lf 1679437))) (node (node (lf 4899086345) (lf 1810525) (lf 4899086345) (lf 4899086345)) (node (lf 468400752277372936) (lf 66527500754985) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 35738289143856) (lf 2072701) (lf 35738289143856) (lf 35738289143856)) (node (lf 14966989007) (lf 98966515908636) (lf 14966989007) (lf 14966989007))) (node (node (lf 1946329093) (lf 139103322218653) (lf 1946329093) (lf 1946329093)) (node (lf 106114751733905) (lf 200118431744044) (lf 106114751733905) (lf 106114751733905)) (node (lf 1630279) (lf 140204511707358) (lf 1630279) (lf 1630279)) (node (lf 15101206729) (lf 109962437656616) (lf 15101206729) (lf 15101206729))) (node (node (lf 5838659591) (lf 140202833862875) (lf 5838659591) (lf 5838659591)) (node (lf 12953526453) (lf 130857454665904) (lf 12953526453) (lf 12953526453)) (node (lf 40136939708425) (lf 3162411) (lf 40136939708425) (lf 40136939708425)) (node (lf 46734747664404) (lf 138551887888456) (lf 46734747664404) (lf 46734747664404)))) (node (node (node (lf 4630683653) (lf 136903762043093) (lf 4630683653) (lf 4630683653)) (node (lf 4362346513) (lf 16376463556) (lf 4362346513) (lf 4362346513)) (node (lf 95507501207548606221221916) (lf 136905574121688) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241755205) (lf 3309933) (lf 6241755205) (lf 6241755205))) (node (node (lf 13423149193) (lf 68725987057741) (lf 13423149193) (lf 13423149193)) (node (lf 127555161366664) (lf 16712016103) (lf 127555161366664) (lf 127555161366664)) (node (lf 106115557171377) (lf 68727664771132) (lf 106115557171377) (lf 106115557171377)) (node (lf 1712209) (lf 1474612) (lf 1712209) (lf 1712209))) (node (node (lf 5704425477) (lf 69825498701915) (lf 5704425477) (lf 5704425477)) (node (lf 1378133375302656018) (lf 16980484301) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 56629748359175) (lf 3187075) (lf 56629748359175) (lf 56629748359175)) (node (lf 5839167571) (lf 105565196386356) (lf 5839167571) (lf 5839167571))) (node (node (lf 1476558856) (lf 140202699579599) (lf 1476558856) (lf 1476558856)) (node (lf 16711688377) (lf 679987) (lf 16711688377) (lf 16711688377)) (node (lf 468418346611146760) (lf 3178813) (lf 468418346611146760) (lf 468418346611146760)) (node (lf 9003002018649834406036) (lf 123159664394326) (lf 9003002018649834406036) (lf 9003002018649834406036)))) (node (node (node (lf 4764917767) (lf 136904298930389) (lf 4764917767) (lf 4764917767)) (node (lf 123708011454621) (lf 56631493189671) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971869) (lf 8389615707) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906480325) (lf 3187075) (lf 15906480325) (lf 15906480325))) (node (node (lf 1687695) (lf 123709890978005) (lf 1687695) (lf 1687695)) (node (lf 7315267629) (lf 15638257865) (lf 7315267629) (lf 7315267629)) (node (lf 46734412161093) (lf 1139548161054572732) (lf 46734412161093) (lf 46734412161093)) (node (lf 12396644407632502292496) (lf 1753174) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 117110136348821) (lf 6510338127) (lf 117110136348821) (lf 117110136348821)) (node (lf 134153036562613) (lf 16040911055) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211393167559) (lf 3293443) (lf 118211393167559) (lf 118211393167559)) (node (lf 5839151123) (lf 138550545711156) (lf 5839151123) (lf 5839151123))) (node (node (lf 6375612439) (lf 53332622934048) (lf 6375612439) (lf 6375612439)) (node (lf 4228358203) (lf 2056403) (lf 4228358203) (lf 4228358203)) (node (lf 8560262142083443769480) (lf 3293509) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1761367) (lf 138553901154406) (lf 1761367) (lf 1761367)))) (node (node (node (lf 4899020807) (lf 1794139) (lf 4899020807) (lf 4899020807)) (node (lf 56627600613383) (lf 15973810407) (lf 56627600613383) (lf 56627600613383)) (node (lf 8523341883) (lf 13946306041455445753914) (lf 8523341883) (lf 8523341883)) (node (lf 7449747535) (lf 1179664) (lf 7449747535) (lf 7449747535))) (node (node (lf 3422740499) (lf 139103322218709) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 16712016073) (lf 7449485359) (lf 7449485359)) (node (lf 13758963909) (lf 69827176546398) (lf 13758963909) (lf 13758963909)) (node (lf 123709085573265) (lf 2064508) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 188435) (lf 69825364418639) (lf 188435) (lf 188435)) (node (lf 1556664) (lf 16040960177) (lf 1556664) (lf 1556664)) (node (lf 126458200129735) (lf 3277077) (lf 126458200129735) (lf 126458200129735)) (node (lf 1744981) (lf 126456722931776) (lf 1744981) (lf 1744981))) (node (node (lf 6509830173) (lf 1013431976714764496) (lf 6509830173) (lf 6509830173)) (node (lf 1548349) (lf 16712114357) (lf 1548349) (lf 1548349)) (node (lf 1695949) (lf 3162443) (lf 1695949) (lf 1695949)) (lf 47834259308566)))) (node (node (node (node (lf 141838207991812) (lf 999917328870719638) (lf 141838207991812) (lf 141838207991812)) (node (lf 6510092321) (lf 23757373539) (lf 6510092321) (lf 6510092321)) (node (lf 68723839311901) (lf 2007221) (lf 68723839311901) (lf 68723839311901)) (node (lf 5436448837) (lf 3318163) (lf 5436448837) (lf 5436448837))) (node (node (lf 4899282953) (lf 68725987057755) (lf 4899282953) (lf 4899282953)) (node (lf 468400752277356552) (lf 57731273269289) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 35738289143840) (lf 68726792364093) (lf 35738289143840) (lf 35738289143840)) (node (lf 14966972615) (lf 105563585773596) (lf 14966972615) (lf 14966972615))) (node (node (lf 3557007381) (lf 139103053717661) (lf 3557007381) (lf 3557007381)) (node (lf 12953460905) (lf 2072813) (lf 12953460905) (lf 12953460905)) (node (lf 56630151028807) (lf 140204511576254) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709085524113) (lf 126455112319016) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1753239) (lf 123710025162959) (lf 1753239) (lf 1753239)) (node (lf 12416622761) (lf 1007715) (lf 12416622761) (lf 12416622761)) (node (lf 468418346611163204) (lf 3244331) (lf 468418346611163204) (lf 468418346611163204)) (node (lf 50583239688212) (lf 139651399532616) (lf 50583239688212) (lf 50583239688212)))) (node (node (node (lf 1543577607) (lf 123709622509769) (lf 1543577607) (lf 1543577607)) (node (lf 6510092321) (lf 16376496324) (lf 6510092321) (lf 6510092321)) (node (lf 106115557138589) (lf 136905574121656) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315497029) (lf 3342701) (lf 7315497029) (lf 7315497029))) (node (node (lf 13691388045) (lf 68725987057693) (lf 13691388045) (lf 13691388045)) (node (lf 163831125229612) (lf 15638257865) (lf 163831125229612) (lf 163831125229612)) (node (lf 869299194305052832) (lf 563017030879117372) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53331750412361) (lf 1572928) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 5704687637) (lf 69825498701911) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 1957999) (lf 1482805) (lf 1482805)) (node (lf 56630687948871) (lf 3227907) (lf 56630687948871) (lf 56630687948871)) (node (lf 6107603027) (lf 109963242962996) (lf 6107603027) (lf 6107603027))) (node (node (lf 2147663880) (lf 1843297) (lf 2147663880) (lf 2147663880)) (node (lf 16711622825) (lf 67076786634802) (lf 16711622825) (lf 16711622825)) (node (lf 8560262142083443769540) (lf 3277117) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9002984002601856041108) (lf 138552827412566) (lf 9002984002601856041108) (lf 9002984002601856041108)))) (node (node (node (lf 4765048839) (lf 136904298930377) (lf 4765048839) (lf 4765048839)) (node (lf 123708011454609) (lf 495453140528414790) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 8389615675) (lf 1564735) (lf 1564735)) (node (lf 13758931085) (lf 3309947) (lf 13758931085) (lf 13758931085))) (node (node (lf 7674638247921714299016) (lf 139103322218715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094009381) (lf 2040041) (lf 4094009381) (lf 4094009381)) (node (lf 46734143692805) (lf 1139548160517701820) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709085573321) (lf 1835104) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 12080873621) (lf 8523620447) (lf 12080873621) (lf 12080873621)) (node (lf 1098981675520925844) (lf 17114718415) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 127008023060679) (lf 3326211) (lf 127008023060679) (lf 127008023060679)) (node (lf 14430150867) (lf 139650057355316) (lf 14430150867) (lf 14430150867))) (node (node (lf 279240770828025870) (lf 53332622835744) (lf 279240770828025870) (lf 279240770828025870)) (node (lf 4094124083) (lf 16779215058) (lf 4094124083) (lf 4094124083)) (node (lf 8560262142083443753096) (lf 3342661) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 52232641372183) (lf 139653412798566) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 2751537157) (lf 6376104027) (lf 2751537157) (lf 2751537157)) (node (lf 1384489) (lf 15571148998) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 17114833147) (lf 17114341567) (lf 17114341567)) (node (lf 6375989319) (lf 105562780467216) (lf 6375989319) (lf 6375989319))) (node (node (lf 1220629) (lf 123709890928797) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 16712016041) (lf 7449600047) (lf 7449600047)) (node (lf 14295834821) (lf 69827176546366) (lf 14295834821) (lf 14295834821)) (node (lf 14027448465) (lf 2080894) (lf 14027448465) (lf 14027448465))) (node (node (lf 5838659603) (lf 6376054863) (lf 5838659603) (lf 5838659603)) (node (lf 12752191638) (lf 15906709713) (lf 12752191638) (lf 12752191638)) (node (lf 126458200178887) (lf 3260709) (lf 126458200178887) (lf 126458200178887)) (node (lf 51132995510293) (lf 138551351017536) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 270353) (lf 1013431976714764448) (lf 270353) (lf 270353)) (node (lf 68723839311931) (lf 2072821) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794253) (lf 3244363) (lf 1794253) (lf 1794253)) (lf 51682885550102)))) (node (node (node (node (lf 1409359877) (lf 123709622509781) (lf 1409359877) (lf 1409359877)) (node (lf 4362346525) (lf 16376496360) (lf 4362346525) (lf 4362346525)) (node (lf 68723570810925) (lf 16443416757) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241787981) (lf 3228003) (lf 6241787981) (lf 6241787981))) (node (node (lf 11275468937) (lf 68725718605909) (lf 11275468937) (lf 11275468937)) (node (lf 101166882300040) (lf 66527500509225) (lf 101166882300040) (lf 101166882300040)) (node (lf 35738289045536) (lf 68727664902236) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040714439) (lf 139648446742556) (lf 16040714439) (lf 16040714439))) (node (node (lf 5704491029) (lf 1826911) (lf 5704491029) (lf 5704491029)) (node (lf 11879653521) (lf 1941709) (lf 11879653521) (lf 11879653521)) (node (lf 56630687899719) (lf 140203706269886) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101206673) (lf 138549740404776) (lf 15101206673) (lf 15101206673))) (node (node (lf 2214764553) (lf 140202833862871) (lf 2214764553) (lf 2214764553)) (node (lf 16711622837) (lf 1007699) (lf 16711622837) (lf 16711622837)) (node (lf 468414498119122952) (lf 3309867) (lf 468414498119122952) (lf 468414498119122952)) (node (lf 9003002018649834406084) (lf 123159530176596) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 4764803079) (lf 136904298930391) (lf 4764803079) (lf 4764803079)) (node (lf 106113677893777) (lf 1892455) (lf 106113677893777) (lf 106113677893777)) (node (lf 139101174472885) (lf 2056315) (lf 139101174472885) (lf 139101174472885)) (node (lf 14027432133) (lf 3285391) (lf 14027432133) (lf 14027432133))) (node (node (lf 13691486349) (lf 68725718556749) (lf 13691486349) (lf 13691486349)) (node (lf 3288703013) (lf 15638257833) (lf 3288703013) (lf 3288703013)) (node (lf 869298094524989600) (lf 68726725247036) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53331750395977) (lf 1638472) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 46732801187861) (lf 6510338135) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 69826438291535) (lf 33538661720085) (lf 33538661720085)) (node (lf 56630687883271) (lf 3252619) (lf 56630687883271) (lf 56630687883271)) (node (lf 5704933395) (lf 123157382692916) (lf 5704933395) (lf 5704933395))) (node (node (lf 2147647496) (lf 53332555735073) (lf 2147647496) (lf 2147647496)) (node (lf 106115288703145) (lf 2056437) (lf 106115288703145) (lf 106115288703145)) (node (lf 8560226109437932765320) (lf 3350935) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003002017000365523092) (lf 138553498501216) (lf 9003002017000365523092) (lf 9003002017000365523092)))) (node (node (node (lf 1122313) (lf 1117015867454570708) (lf 1122313) (lf 1122313)) (node (lf 1315079681447600132) (lf 468430992672604198) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 4362592315) (lf 8523833435) (lf 4362592315) (lf 4362592315)) (node (lf 5436465223) (lf 3342715) (lf 5436465223) (lf 5436465223))) (node (node (lf 7674638256168252850312) (lf 123709890977949) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7315365933) (lf 1908937) (lf 7315365933) (lf 7315365933)) (node (lf 1459208065542299652) (lf 1139544861982818492) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14027448521) (lf 1884262) (lf 14027448521) (lf 14027448521))) (node (node (lf 14228553877) (lf 69825364451415) (lf 14228553877) (lf 14228553877)) (node (lf 134152768102548) (lf 139654017630414) (lf 134152768102548) (lf 134152768102548)) (node (lf 117661570236615) (lf 3350935) (lf 117661570236615) (lf 117661570236615)) (node (lf 14698586323) (lf 109964048269376) (lf 14698586323) (lf 14698586323))) (node (node (lf 1318945) (lf 53332488618016) (lf 1318945) (lf 1318945)) (node (lf 4094124059) (lf 2040053) (lf 4094124059) (lf 4094124059)) (node (lf 745549) (lf 3227975) (lf 745549) (lf 745549)) (node (lf 51682885648454) (lf 139654620758136) (lf 51682885648454) (lf 51682885648454)))) (node (node (node (lf 4899020805) (lf 6376087635) (lf 4899020805) (lf 4899020805)) (node (lf 468400752277372964) (lf 1908841) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 17047224511) (lf 16980599003) (lf 17047224511) (lf 17047224511)) (node (lf 7449731143) (lf 1277980) (lf 7449731143) (lf 7449731143))) (node (node (lf 3556941843) (lf 139103322218701) (lf 3556941843) (lf 3556941843)) (node (lf 35737416622121) (lf 15638012073) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295867589) (lf 69827176415294) (lf 14295867589) (lf 14295867589)) (node (lf 123709085556937) (lf 98967321215016) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 188423) (lf 8523604055) (lf 188423) (lf 188423)) (node (lf 1507478) (lf 130857723298000) (lf 1507478) (lf 1507478)) (node (lf 1646665) (lf 3309861) (lf 1646665) (lf 1646665)) (node (lf 50583239802948) (lf 139650862661696) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 532513) (lf 1013431976714698912) (lf 532513) (lf 532513)) (node (lf 68723570860085) (lf 16980549845) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794255) (lf 3293515) (lf 1794255) (lf 1794255)) (lf 999917878962176198)))) (node (node (node (node (lf 4630585349) (lf 119311441764553) (lf 4630585349) (lf 4630585349)) (node (lf 6509830173) (lf 15839592644) (lf 6509830173) (lf 6509830173)) (node (lf 68723570810909) (lf 2039929) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315529805) (lf 3178861) (lf 7315529805) (lf 7315529805))) (node (node (lf 13422952585) (lf 68725987057749) (lf 13422952585) (lf 13422952585)) (node (lf 127555698294953) (lf 1908967) (lf 127555698294953) (lf 127555698294953)) (node (lf 35738154827808) (lf 68727664902204) (lf 35738154827808) (lf 35738154827808)) (node (lf 16040714383) (lf 1376296) (lf 16040714383) (lf 16040714383))) (node (node (lf 3556941829) (lf 53332690034775) (lf 3556941829) (lf 3556941829)) (node (lf 12953460881) (lf 16980484301) (lf 12953460881) (lf 12953460881)) (node (lf 47833655336967) (lf 3162371) (lf 47833655336967) (lf 47833655336967)) (node (lf 1728595) (lf 139649252048936) (lf 1728595) (lf 1728595))) (node (node (lf 2147663892) (lf 140202833862863) (lf 2147663892) (lf 2147663892)) (node (lf 12953526441) (lf 1007667) (lf 12953526441) (lf 12953526441)) (node (lf 468418346611163144) (lf 3309875) (lf 468418346611163144) (lf 468418346611163144)) (node (lf 8117540287063797563540) (lf 138552693194836) (lf 8117540287063797563540) (lf 8117540287063797563540)))) (node (node (node (lf 2617434119) (lf 123709622493385) (lf 2617434119) (lf 2617434119)) (node (lf 123705863938193) (lf 61029942616135) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472861) (lf 8523849851) (lf 139101174472861) (lf 139101174472861)) (node (lf 14832738501) (lf 3252619) (lf 14832738501) (lf 14832738501))) (node (node (lf 9961593105863934074886) (lf 68725718556701) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094042157) (lf 16712016103) (lf 4094042157) (lf 4094042157)) (node (lf 1613893) (lf 1139548161054703836) (lf 1613893) (lf 1613893)) (node (lf 53331750363153) (lf 1736788) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 83418980840616371454885892) (lf 69825498701903) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32988906012692) (lf 17114718439) (lf 32988906012692) (lf 32988906012692)) (node (lf 12027736546106405347334) (lf 3260675) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6107619411) (lf 126455917625396) (lf 6107619411) (lf 6107619411))) (node (node (lf 8117414157133615890572) (lf 53332622934096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1116998273120764072) (lf 2007251) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8560262138234951729288) (lf 3178821) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003002018649834291348) (lf 139653010145376) (lf 9003002018649834291348) (lf 9003002018649834291348)))) (node (node (node (lf 2751537159) (lf 1117012018962530504) (lf 2751537159) (lf 2751537159)) (node (lf 56628003282983) (lf 130857454854342) (lf 56628003282983) (lf 56628003282983)) (node (lf 8523358271) (lf 8523833403) (lf 8523358271) (lf 8523358271)) (node (lf 6376005711) (lf 85771570872336) (lf 6376005711) (lf 6376005711))) (node (node (lf 1543675923) (lf 123709890928845) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 1908905) (lf 4228259887) (lf 4228259887)) (node (lf 1459212463857246212) (lf 2089087) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15101206735) (lf 2031736) (lf 15101206735) (lf 15101206735))) (node (node (lf 1237015) (lf 6376087639) (lf 1237015) (lf 1237015)) (node (lf 134153036538004) (lf 16040960209) (lf 134153036538004) (lf 134153036538004)) (node (lf 126457663258823) (lf 3244303) (lf 126457663258823) (lf 126457663258823)) (node (lf 14698602707) (lf 123158187999296) (lf 14698602707) (lf 14698602707))) (node (node (lf 270365) (lf 123710025212121) (lf 270365) (lf 270365)) (node (lf 4228341811) (lf 16712114389) (lf 4228341811) (lf 4228341811)) (node (lf 181425459019852) (lf 3342663) (lf 181425459019852) (lf 181425459019852)) (lf 51682885648406))) (node (node (node (lf 2751602697) (lf 14967087323) (lf 2751602697) (lf 2751602697)) (node (lf 468396903785332744) (lf 66527500755017) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 1581121) (lf 17114816731) (lf 1581121) (lf 1581121)) (node (lf 14027448519) (lf 92369446043676) (lf 14027448519) (lf 14027448519))) (node (node (lf 5704425491) (lf 123709890863261) (lf 5704425491) (lf 5704425491)) (node (lf 35737416605737) (lf 1941613) (lf 35737416605737) (lf 35737416605737)) (node (lf 116561924391109) (lf 69826371108926) (lf 116561924391109) (lf 116561924391109)) (node (lf 15101206733) (lf 105564391079976) (lf 15101206733) (lf 15101206733))) (node (node (lf 712727) (lf 123710025195735) (lf 712727) (lf 712727)) (node (lf 1556630) (lf 130857723101360) (lf 1556630) (lf 1556630)) (node (lf 57729259987013) (lf 3326245) (lf 57729259987013) (lf 57729259987013)) (node (lf 50583239802900) (lf 126457259802696) (lf 50583239802900) (lf 50583239802900))) (node (node (lf 794657) (lf 1013431976446263456) (lf 794657) (lf 794657)) (node (lf 68723839311925) (lf 16980549813) (lf 68723839311925) (lf 68723839311925)) (node (lf 14631420108) (lf 3342667) (lf 14631420108) (lf 14631420108)) (lf 999917878962176150)))))
set_option maxRecDepth 65536 in
private def p1885740 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf21fbc14503e9 0x7240fb43f9861e 0xc9417281dc87f7 0xffe172833c87fb) (w 0xcce19a82ed0665 0x7f219ac24d03f5 0xbc41a0440184d2 0x7bc17781e68807)) (q (w 0x7be0e481de83cf 0x802202c30f0651 0x33a100c26302a2 0x17c19a44078086) (w 0x102616183d0866b 0xc22198c31b0661 0xb0c199440b85ee 0xd941c1837c881b))) (q (q (w 0x782207c0ab02ee 0xc5419e44118392 0x104e17481e0862b 0xb521b2c3650155) (w 0x4ec1444415834a 0x10660418270882f 0xd0220dc0ff0651 0xe3c1a543418636)) (q (w 0xd8e0018363083b 0x5dc001841d06f5 0x107e15f8326883b 0x4d21a9c35506a5) (w 0xde41aac34906de 0xc3c192436f82ee 0x108e18e82f28843 0xbde17b82090611)))) (q (q (q (w 0xa1d0c0450741 0xc2a1a5c34d0696 0xc9217cc2f901ca 0xe1c160434d8316) (w 0x10960bb83790692 0x33a1b1c3630155 0x106c07f804b05ce 0x77c17283248837)) (q (w 0x10a60118164884f 0xca21bdc37b02ed 0x10ae0ee82e585ca 0xe82216c2c30509) (w 0x4bc0f043a18096 0xd241a38002885f 0xc1aa83468693 0xd561138270868f))) (q (q (w 0x48a218c05f00cd 0x11c0364433822e 0x107e07f841e886b 0x33c21bc2e70651) (w 0x10ee09d81728873 0x19a21ec13b03c9 0xec0f6443f80ae 0x74c0ff4441819e)) (q (w 0x106612684188887 0x111614481910509 0xcf2223c07d00d5 0x7ba224c25d022e) (w 0x7f20f7c045045e 0x1ba225c1d704be 0x6f4140444d8122 0x98c13f41bd847a))))) (q (q (q (q (w 0x5140fd423d836e 0x114608d80d8889f 0xa5a221c2050885 0xa841ef42978596) (w 0xafc1454453854a 0xd4e1a9800288ab 0x112222bc2a70535 0x46c06d4459861e)) (q (w 0x1176159830a88b7 0xa5a0f4c23903d1 0xc3c19d42978282 0x80610582008677) (w 0x105a22dc0e108b5 0xbec14544178602 0xd461a8800288bf 0x2aa001c34f0005))) (q (q (w 0xd9c06440ab86c2 0xd3e1bc81768193 0x5da1b0c37d02ed 0xe14141417786fe) (w 0xd9e1ca83188507 0x2aa18cc3930631 0xe441a740ab8722 0xdd61c78374869f)) (q (w 0xd6a141c38f0505 0xe34001435b871a 0xdc61c183708007 0xd821a8c38306a1) (w 0xdb41af43618706 0xdb622a832c86bf 0xde60e082b50875 0x7ec0e881470695)))) (q (q (q (w 0xb3c14c414783ee 0x7340e5841c83f7 0xdf6022806c839b 0xd8a1bfc413019d) (w 0xc5204bc0970132 0x10403640998492 0xfc02c80668083 0xe001835880b3)) (q (w 0x36a016c1930059 0x46419e40db81c2 0x5c02e806a8233 0xc56011806a80bb) (w 0xcfa1acc22704e9 0xe0205bc0b70172 0x38406940b9869e 0xd3e057832c81a7))) (q (q (w 0xa52001c003009d 0x124036404f8022 0x3c02742958036 0xbfc08680d0801f) (w 0x8c0b3404f81c2 0xe01b800286c7 0x48a01bc02300d9 0x5a207dc0fb022a)) (q (w 0xb0419241af835e 0x2c6058834e8703 0xd3e0e9805103d9 0xff21c1c05701bd) (w 0xd921c2c183030e 0x35a05fc0bd017e 0x72c0ee43658222 0x42c02880d2871b)))))) (q (q (q (q (q (w 0xa541a5438f860a 0xd8202cc05d00b2 0xe7202ec24f0492 0x31c096405180a2) (w 0x9261878338825b 0xe220d7c021035d 0x24160813506e2 0xa4a05ac1df016a)) (q (w 0x9ca09ac199032a 0x6cc13f429384a2 0xdc618184548367 0xf0a0f5c30103d5) (w 0x5ca1c8c3c1053e 0x1841a94173856a 0x5dc0a3839380b6 0xbd422e414786f6))) (q (q (w 0xf0e0e981e4872b 0x9c2209c20f0879 0x49a123c223048e 0x9fa058c1010162) (w 0x77a080c20b0382 0x35a10ec21b043a 0x21c1be443b8606 0x10f6021806686fb)) (q (w 0x9e215cc2b90611 0x9f222ac1c10416 0xbec197445d838a 0x118e18d84618586) (w 0x99e16982670689 0x592232c24d04e1 0x43c1994467854a 0x7a617e81e888d3)))) (q (q (q (w 0xb1e11082c7065d 0x9c20dcc1b904fd 0xabc184446b80fe 0x11be048827c88db) (w 0x11c600a80c50151 0x11b2239c20d0611 0xb4c1a2447585ea 0x11e603e812288ef)) (q (w 0x6d415a813b02d5 0x20c091447b82a2 0xf0e09d83c288fb 0x7fa23fc11301bd) (w 0xc040f241ff83ae 0x8e417e81e48903 0x38c18180d48907 0x121e07f8122890b))) (q (q (w 0x56a244c1c903f1 0x102a0adc16b034a 0x89c215440b8422 0x10f603b843c8917) (w 0xca21e1c3010785 0x17c0fb448d820a 0xab414d448f8392 0x45c1ff81f6855b)) (q (w 0x5403643ff84ba 0xffe02f83fe8923 0x1b2249c07f00cd 0xaec1854495803e) (w 0x12660c8813e892f 0xa6c14c81a502a9 0x127603f84648937 0x5b224fc13b02b5))))) (q (q (q (q (w 0x3ac24b44a1856a 0x6860d08280892f 0x49a251c0f90819 0xabc0fd44a58116) (w 0x3ae075830a855f 0xf0a184c2b30611 0x83c1bc43c3840e 0xd3e182834e86f3)) (q (w 0x11ea209c3010825 0xbd42164207840e 0x8b41c2447b8566 0xe462298390870b) (w 0x7da0c8c1910665 0x5140fc433380b6 0x8b41a681dc88a7 0x2b60568094869b))) (q (q (w 0x20603c8081072d 0x9f20d0c1a104f5 0x120a1cbc1bf047e 0x95c0fb4483840a) (w 0xddc0a7425780be 0x111e02f8446894f 0x12a6139818504e1 0x4aa019c1a70065)) (q (w 0x63c0c8412b811a 0x10c603e84308323 0x10e2068c0e301a1 0x1072026c22f009a) (w 0xa9c14c44ab8262 0xdec1ba814e895b 0xa0e141837a86eb 0xa02257c04b00d1)))) (q (q (q (w 0xd4c25344b18126 0x120e0e98482894f 0x106a259c04b03c5 0xc0414244b5844e) (w 0x12e60898382896f 0xc9225dc0b3024d 0xdfa25ec311044a 0xc3c19344bf8096)) (q (w 0x93c16683388983 0xe0048002859b 0x6c2004c2250719 0x8c0b440b98172) (w 0x121e04584868363 0x37a261c1c90699 0x90423444c5823a 0x6660cc840e898f))) (q (q (w 0x105a040c08104e5 0xbec142440f856a 0x5c03080688993 0x3400980a08997) (w 0x252267c14f099b 0x28404e80650976 0x3dc079812080cb 0x67412440958192)) (q (w 0x85204ec25903ea 0x2860b7816d0382 0xe4c1a984cd03f1 0x89418883288193) (w 0xe9422d83a281e7 0x7e4009809e81ef 0xc9a009c061002e 0x65c0bb41218626))))))) (q (q (q (q (q (q (w 0x16c1c9834706c6 0x70c250405b83e6 0x8c00d836e82db 0x17c0fc80690336) (w 0x77c0f0821d0312 0xf6a0b7c48f0392 0x2b4009419d8482 0x3261af80c906a6)) (q (w 0xf7418181110661 0x1ca0f9c3a307b6 0xbc08a812301ea 0xbaa017c0bd017e) (w 0x25407882910632 0xbc093812500ca 0xd5c1a884a706ba 0x111c02c8017003e))) (q (q (w 0x6140d881f300fa 0x7e40228177045a 0x32c024803f0192 0x9740ed82210392) (w 0x123c0fc819b0436 0x1ce0e4816f00be 0x42405980af0145 0x28e1a6832d0626)) (q (w 0x53400980ad099d 0xda41b5834906b6 0x7ca009c0c906ee 0x2b61eb83a3033a) (w 0x7240ee818b0145 0x7c0b6839a8147 0x4c05680a3002a 0xf5c0bb813107aa)))) (q (q (q (w 0x32c06481f90282 0x72412b81dd025e 0x28615a80a08027 0x25c17580b106cd) (w 0x19404a80f10522 0x95c0178127024a 0x1f402c8357003e 0x129c1a8835d0192)) (q (w 0x1240e481f9002e 0x111c01180cb007e 0x1cc126825d0026 0x5bc01f8049008a) (w 0x72402f81f90336 0x18c07b4013891e 0x42c0694073823e 0x7c41818073012b))) (q (q (w 0x4c022803b04ba 0xd1a009c48f02de 0xdba039c00702c2 0x1a40cd800702c2) (w 0xfec10e80a383f2 0x7240ef81e10312 0xf02059c05f015b 0x111c00a81610142)) (q (w 0x7c40ec8307025e 0x72402f81f90282 0x111a050c013077e 0x66c0bb8353001a) (w 0x2f610d83bf03f2 0x44419883ff078d 0x88405e822d078a 0x12418180a103ba))))) (q (q (q (q (w 0x2cc022839f007e 0xefc0e4805f07f6 0x2541cf40a18026 0xc0c059803b008a) (w 0x28a009c0130142 0x62410e84cb00b6 0x123c0e481df03c2 0xc6c204832e80b7)) (q (w 0xf34120825d07a6 0x12c1e882fb0742 0xc3c2618176812b 0x192050c25504b2) (w 0xbc058835d012e 0x8b41ab8351029e 0x1640118017003e 0x111c07d81f902ee))) (q (q (w 0x17c12d825700fa 0xfc02580c906ee 0x123c1e480950392 0x7e02d80130096) (w 0xb2410b81c30055 0x43c13e806f04f6 0xae0488241098e 0x96c12b834d02ed)) (q (w 0xf4c08d8343061a 0xe8401583d10142 0x7640f882450076 0x123c0e4803f0192) (w 0x12c1e6801f060e 0x1a200fc01300b6 0x6c14a802b80e2 0x7e247801f0092)))) (q (q (q (w 0x7e00f824d091d 0xef4017c04b0165 0x462009c013003e 0xad40b5401f862e) (w 0x46c1d5405b8382 0x8b4112837a80cb 0x19603280de80df 0x12b2038c2c308bd)) (q (w 0x46c1a14095859e 0xeec04a83b48143 0x2c607384508147 0x4a059c0f906d9) (w 0x12c1e6401381c6 0x32601d8430817b 0x7c4009806301b9 0x17c21e40138752))) (q (q (w 0x4e017801281a7 0xb82017c30301a1 0xee2068c1c1057a 0x4cc25540f1809e) (w 0xfc024835281eb 0xaec17a80ea807f 0x3de0e4845281d7 0x3ee16182b70509)) (q (w 0x42614484990509 0xa1a078c0f10755 0xfba088c2c50272 0x6fc140411588b2) (w 0x5340a5841c8233 0x68c0cf827c824f 0x4ce02f84928263 0xae20a5c0230759)))))) (q (q (q (q (q (w 0x12c099414d8426 0x53e02f84528267 0xb820b0c0e90615 0xa9c142416b85a2) (w 0x5be17d816d8586 0xa740c2c2fb0859 0x67601d842e8317 0x3ea0c5c18b0025)) (q (w 0xa7c05140fb85f6 0x5ae0da816a833f 0x11220dac47b076d 0x4bc03841c3861a) (w 0x5c03541d983c2 0x7ce08b833e802f 0x532088c2b50221 0x73c12b414d85ea))) (q (q (w 0x1ce0068072839f 0x1b2026c1070099 0xb720fcc0890042 0x1141ce415b82b6) (w 0xf1c15083f2842b 0x62e0c581b4842f 0x7d20dac2210831 0x7ec1dd421b851e)) (q (w 0x876121846883f7 0x117212ac2fd02d9 0x4f40bf4257811e 0x62c12a83ae84b3) (w 0x5e030801684ab 0x19212dc4630775 0xbca031c1f100c6 0xe72147c17f03aa)))) (q (q (q (w 0x4bc214429181a6 0xf8c14ac14500e2 0xe4423183c707e6 0xbc420982fd02da) (w 0x111a15cc23908c2 0xacc20542bb8042 0x5ae158816a857b 0xb2612d822108c9)) (q (w 0x90c03180790749 0x362031c2c904b6 0x202094c2df0252 0x87409481a90376) (w 0xf541c1844e8103 0x4ec12c808107b2 0xb0c17e807102da 0xce4165840d063a))) (q (q (w 0x1184186833d0226 0xea2040c0630496 0x1e41ce410d821a 0x20411082710486) (w 0x1182031c0630496 0x18c0da825b0386 0x6c02040638766 0x6e00d84348083)) (q (w 0x7d40fb801106e9 0xfcc14f83e28023 0xf3c14f83ca80f3 0x4a60a284288103) (w 0xb0c10e82910219 0xf52086c239081a 0x18c1d3810d052a 0xae20b6c3b50722))))) (q (q (q (q (w 0x18c11c84610386 0xad40ad416d82da 0x83c0e082c30276 0x18e0f8806302da) (w 0x1ac09b839306e5 0xcca020c0850082 0x9141fb413783a2 0x18e07d806282b7)) (q (w 0x5b602f807700d5 0x29a031c25500c5 0x8140fe41b581c6 0xbbc0fe41bb83a6) (w 0xc7411984608387 0x7de13080a083a3 0x18e031818b075d 0x4341d742338762))) (q (q (w 0x7f60a881fc821b 0x74c102805303d1 0x6440d0817e83d3 0x7a411c810f0122) (w 0xec41d782050906 0x43608681d1009e 0x296052801500d1 0x3041cc807b00cd)) (q (w 0x3740258057014a 0x47c19080f10752 0xec2052c0e7021a 0x7f2060c10d0316) (w 0x33a078c2630416 0x762087c04b0946 0x434025810f05d2 0x1b2087c04f0752)))) (q (q (q (w 0x9041d083a70296 0x434052804f021e 0x52c03b839c8297 0xe62087c10f0482) (w 0x13c1d083a7092a 0x24c03a810d014a 0x98c0d9404f8122 0x13c0de817f0416)) (q (w 0x304087820b03a2 0x29613181b8809f 0x306035800500cd 0x73201ac0930069) (w 0x78c0ef800b000e 0xe72003c06700da 0x89c11583af069e 0xaa4144400b8442))) (q (q (w 0xb9c20f8286821b 0xa6a067c0ff019e 0x52e1d8810f82a6 0x9ec0c8c23502fd) (w 0x29a0d9c397047a 0xbf417941b98186 0x5bc1dc41bd83a6 0x64611f819082df)) (q (w 0xa3a0dec31b0379 0xaac0a541d1863e 0xc9c15f84b68297 0x50c0b141d9861e) (w 0x105c1d64135826a 0xbca0f4c29d053e 0x4441d641fd861a 0xb940ef4239853e)))))))) (q (q (q (q (q (q (q (w 0x35602880d4847b 0x8fe1d4805101ad 0x5ee0be817b03a1 0x12c10a83650751) (w 0xbfc1d4417d8076 0x8fa0bec04b02fa 0x74607c80ff0206 0x11e211fc03b0875)) (q (w 0x4c40aa42418226 0x8dc118817e8263 0x69408d834482ab 0xaa0d2c26502ae) (w 0x44c1d383f90046 0xae06e80df01ce 0x12ba0f5c20503d5 0x5b41ce42438046))) (q (q (w 0x92e0e284b082db 0x462074c0e90729 0x97c0ff4119846e 0x8de09780ce83ff) (w 0xfd40098411053a 0xbd408642558096 0x6e607681b8821b 0x96e113838504e9)) (q (w 0xf42138c02306f9 0xfc0fc427588f6 0x236046812c807f 0xb72096c14902c9) (w 0xbd4184427b85aa 0x92414b81f4851f 0xc0414441f584ba 0xc60d380308523)))) (q (q (q (w 0x6600e80190695 0x7ca00ec4030801 0x94c23541a784a6 0x4ae063812a83e7) (w 0x9a616982690681 0x93e12781ab04dd 0x12602481cd03b9 0x4fa0d5c1ab0525)) (q (w 0xa941f141938326 0xb5c13c41cd878e 0xcec25c848883bb 0x9be14d816f0282) (w 0xb2c05183b1075e 0x126a146c28d0532 0xa361468293881e 0x8c233410f821e))) (q (q (w 0xa540da83a6852b 0x50409782f9076e 0xeb4144829905b2 0x43c18184b70536) (w 0xa6c0a98108821f 0x426181828d021e 0x422087c1d70845 0x40c11e4109854e)) (q (w 0x24c0524153845e 0x6d615881fa814b 0x7440ebc3050751 0x75a0fdc47d090e) (w 0x720e8c1d101fe 0x9e40c882d302a2 0x760e082650416 0xc0c06b819d0511))))) (q (q (q (q (w 0x64600981c9053a 0x96c0cb823f000d 0x22c113835506b2 0x6441d8801d0766) (w 0x3fc08183a9073a 0xebc1d5824101f2 0xad42644103881e 0xb1c0ef41918586)) (q (w 0xbcc08781c702fe 0xee2087c18b0762 0x43a081c1030322 0x9a41d7817d05f6) (w 0xc6c03183b1037a 0xe741108256821f 0x7e40a981e30732 0x78c11383b304ca))) (q (q (w 0x99422e8398832f 0xecc03a80890442 0x3e424581230856 0x12c1d4830301ae) (w 0x35a044c1970076 0x76c1d483030166 0x2ce097803b0096 0x106c21383710751)) (q (w 0xecc1328256832f 0xe740cb8221044e 0x2cc0fc81530732 0xee40898089025e) (w 0xe72044c3ad021e 0x21410282650366 0x7ec09183b300ea 0x44c04483af03a2)))) (q (q (q (w 0x902042c10f0772 0xec400983af03a2 0x43c1dc819f010a 0xcdc1d58103075a) (w 0x12602481e2810b 0x352044c0bb0491 0xc7c0fb40bb860a 0x40e0e981ea81ab)) (q (w 0x562087c2a30251 0xa7c1f84129834a 0x1cc244415387c2 0x7240ef818900d2) (w 0x66c1b740738822 0x122403983fb0002 0x50402f84888003 0x39c0534073855a))) (q (q (w 0xb2c13740a78186 0x39e009829d0532 0xe320acc25d0021 0x89407984bd016a) (w 0x6d205ac1c902ea 0x8d423740e781ce 0x130c04e815881e7 0x5740e483f3061e)) (q (w 0xa1a0acc21901ce 0x13020bac485033a 0xbc0ba80f9057e 0x5d610d8248805f) (w 0x724009818984ba 0x8b4000415982b2 0x121401d81df03c2 0x11bc1ee825507a6)))))) (q (q (q (q (q (w 0x8d402f83fb048a 0x72418381ef074a 0x85c10c81c102ba 0x60ac80e70026) (w 0x40acc18b0771 0x98404283428003 0x600080d5063e 0xed206ac245091d)) (q (w 0x21423b40e781ce 0xe9c11c80b102fe 0x41dd80d50542 0x42000c01301ce) (w 0x130c04e825d02ea 0x4c000830f016a 0x60ac815d0392 0x419b819f0759))) (q (q (w 0xa0c17540118026 0xf8415283c48163 0x2d414e81f4816b 0x1cc00981c90316) (w 0x4c03981cd0002 0x3d2039c0110002 0x89424480b10072 0x72420881df02be)) (q (w 0x27418780130986 0x12c05680610392 0x72414f802f0102 0x62c0a98391053a) (w 0x4009807300f2 0x6241ef402f8022 0x1cc03c8153005e 0x62c0e480010022)))) (q (q (q (w 0x41c20340118026 0xe61598472805f 0xfc2030c0eb0789 0xf8413a8109029e) (w 0xf9c10683eb0392 0x17c07b40738422 0xf9c10683eb07e2 0x5841ed40798422)) (q (w 0x20403e806c8103 0x8c17a80790552 0x1cc025806107c2 0x534147821107ce) (w 0x754118841280c3 0x89411680b880e7 0x16603d805880f3 0xe2040c15b04f9))) (q (q (w 0x304093403985ea 0x1fc19a805f026e 0x2bc0cc409d849a 0x26400f84a904e6) (w 0x49421981a7016e 0xea200fc1170106 0x8ac21b40838212 0x129a056c02f020e)) (q (w 0x12a40ca800d013a 0x934123833504e6 0x27603f80c100d6 0xd5412d8251000d) (w 0x1e03f804b044e 0x372057c0e10751 0x87c14040b181c2 0x41d840b584fe))))) (q (q (q (q (w 0x83c02d4001875e 0x70413f81a30276 0x941bc405b841e 0x5ac24f40938126) (w 0xad404980c301a2 0x16c0bf820f0382 0x4039800102fe 0x5fc05280248003)) (q (w 0x96105844b02e2 0x1d402b821500cd 0x2d40ff80f300b7 0x940a8817f04be) (w 0x82c0e080a7075e 0x1ce0ff817e804b 0x5fc0aa825f08a9 0x92049c1d301e2))) (q (q (w 0x60008093056a 0x2012c0c70069 0xea2000c3ad0222 0x8241494035871e) (w 0xea415484b5075e 0x11ec23a83b90212 0x24c07483aa8127 0x18603083ec8127)) (q (w 0x8241eb811507d1 0x18415780e90422 0x83424d40a588f6 0xdfa05ac2a90426) (w 0xf5c1f280ff017a 0x294086812f016a 0x18407481090752 0x24c17a846d08f6)))) (q (q (q (w 0x24e08583a880c3 0x27609b805f0139 0x27200fc253003d 0x3fc21c409d849a) (w 0x2d611d8054814b 0xea205bc2ed0515 0x35c1d440bd81ca 0x14e065805281a3)) (q (w 0xea202ac0cb00a9 0x3b41d440d58606 0x38607183a881af 0xea2071c0cb01dd) (w 0x36c1d440e585f2 0x14602883a881b7 0xea2073c4850751 0x2ec1d4400b8016))) (q (q (w 0x3b60dc83a88177 0x2d2058c0b10751 0x99408040b58196 0xf0c10381548197) (w 0x3c60ea817e81df 0x262006c00d06a5 0x1094055805d0112 0xb0412783870712)) (q (w 0x8dc25f405d8646 0x342044c0ff0096 0x4fc03840998076 0x58c002800c8157) (w 0x89c213400582d2 0x364042811c801b 0x97c131817e81b3 0x82c100807281e7))))))) (q (q (q (q (q (q (w 0x16e065801d00b6 0xa1416e84150385 0x9e41108421057e 0xee4079805b0776) (w 0xebc0c88139056a 0x52c077820b0382 0x840b4405b83e2 0x92c13c83990352)) (q (w 0x130411081d10756 0x81425b82bf064a 0xeb409780f3027e 0x9ea010c30f00b6) (w 0x840bc82c5031a 0xedc1da829f0776 0x8602d83ad0072 0x80c03a804b087d))) (q (q (w 0x9f41d782ef01aa 0x63409e844502ae 0x99402d8179031e 0x4a4042826680e7) (w 0xc040bd81bb04b2 0x16c1328073027e 0x772039c039076e 0x8421082990442)) (q (w 0xafc0c283b90776 0x4fc10280f3050a 0x1ca010c05b088a 0x11341d54073812a) (w 0x2240c780f9073a 0x12c02a837f020e 0x3541d78193027e 0x4bc03980210602)))) (q (q (q (w 0x860c283b900b6 0x3cc14a81410375 0xadc1d3812f027a 0xeb401c83b70042) (w 0xfc0bb403980b6 0x26024800900f2 0x7e40f081cb0171 0x2600483b902fa)) (q (w 0xee403c805900dd 0x12400483ab009e 0x6c40b281950292 0xe41d7813f0302) (w 0xa9c1d383b50046 0x4bc010829d056e 0x2602d83ad04d6 0xe9c1da81450529))) (q (q (w 0xacc15b82a7076e 0xa6c1da4021825e 0xedc14a8141028a 0x8409783a701d2) (w 0x8405380090762 0x103c00483b1075a 0x74401081d88073 0xeb41d580630772)) (q (w 0xaf41db4021881e 0xe400483b10042 0x99c0bd817e8043 0xeec15e83b7010a) (w 0x4f401c83010042 0x11140a6813e8043 0x441db82b305ea 0x241d88021075e))))) (q (q (q (q (w 0xe9c23881648013 0x6bc0a08399052a 0x241d9812f0536 0x73c06081468043) (w 0xe603f805f049a 0x13040e880a70755 0x6141dc82a5074e 0x12dc15f840f075a)) (q (w 0x3ac1d3403f853a 0xedc03083b50546 0xfe20783ad007e 0x1260f1804b01a9) (w 0x1084027c2bf050a 0x4bc01f83af044e 0x6141dc80090766 0x13c1fe403f853a))) (q (q (w 0x4bc0f483af044e 0x6141dc80090766 0x13e14e803f0146 0x3a41d584b50179) (w 0xee400483b3075e 0x13c1db8395030a 0x125c1d34055853a 0x15420783ad0546)) (q (w 0x28c02783b705ea 0x43c1d8403f807e 0x1841da812f05ee 0xe9c20783ad0566) (w 0x12d4072404f81d6 0x13c1d780e90756 0xecc15981850772 0x3e404c404f8012)))) (q (q (q (w 0x89c24581e300ab 0xeaa02cc2270966 0xdc1ce808b08d2 0xe9c0c7817d04e2) (w 0x3ec16180ab075a 0x241d983b90322 0x12402c405b875e 0x4bc1d7805b044e)) (q (w 0x82024c0090766 0x103c1d6803f054e 0x8602783b70092 0x11c00c812d06a5) (w 0x5dc1bd80d1007a 0x1304114822301f2 0xec18782cd0842 0xeac08d812a80b7))) (q (q (w 0x18602480f903a2 0x64136800f00d5 0x5dc1bd800506a6 0xcb409a82290446) (w 0xe74030832705c6 0xe6401e8043008e 0xafc02d83bb035e 0x103c1d68021076a)) (q (w 0xecc01f80490602 0xe9a002c12f0012 0xeac25280bf01ce 0xe7409a809306c2) (w 0x8ac114822305c6 0x3e41968121064e 0xc0415f800501a2 0xeb401083b50076)))))) (q (q (q (q (q (w 0xecc01f8049081e 0x7ea002c12f0012 0x24c02b83ab08fe 0x8ac136839d062a) (w 0x103c1d680090766 0xca2007c3a70092 0x34407c800f03fa 0x3e02481d30602)) (q (w 0x88c188848d0701 0x11c1a9838b02ee 0x5240d6800f007a 0xa540d883b10286) (w 0x12dc15b83a7021e 0xec01083b5000a 0x12420783ad025e 0x13c1db80090766))) (q (q (w 0x6c41d34005807e 0x17425b8187056e 0x3f41dd8421057e 0xe6421c810500c2) (w 0x12420783ad035e 0x2b41ce812f007e 0xda00cc0090766 0x5a2023c1b104da)) (q (w 0x2a400a806d04da 0x11c1d382b7018a 0xeb40d783990032 0x4bc01f8049081e) (w 0x124200cc0090766 0x3141d580a90116 0x2ec1d380d7056e 0xcb2023c22b008e)))) (q (q (q (w 0xa141d582bf03a2 0x16e18082b701da 0xec40438051001d 0xe9c08781b1006e) (w 0xed400c804700b6 0x4bc0d780210732 0x12420783ad007e 0x1600280090766)) (q (w 0xb7c016803305a9 0xeaa007c0c7043a 0xe640d4800f003e 0xeec01481af0362) (w 0xb0c11983a7037a 0x141dc816f01f6 0x103c1d6803f025e 0xedc00483b30092))) (q (q (w 0xee40388005809e 0x3e0e280248013 0x2a00cc0d50511 0x30c1d3400b800a) (w 0x8615b83a6803f 0xe9a012c0e1074d 0x26c07140298152 0x14c05a81e4805b)) (q (w 0xce1808103040a 0xa4201fc2f50511 0x103c1d640478042 0x1102027c2a50093) (w 0xcb4193822105ce 0x146180828b057e 0xeea02dc0210031 0x90c02b802b00ca))))) (q (q (q (q (w 0x1c1d98001006e 0x1e1d5804b0012 0x362015c2b3007d 0xedc003811f005a) (w 0x9a003c0050056 0xecc01480f304ae 0xeac1108227003e 0xb1402580cf084e)) (q (w 0xa1c15f804d073a 0x240038021000a 0xecc079822108aa 0x12c15f8427044e) (w 0x1414382c50012 0xaa003c0070042 0x25c1da4027800a 0x3f406682a7013e))) (q (q (w 0xc040288289020a 0x140118037007a 0xebc027801b03a6 0x9c1db8009000e) (w 0x11c00383af0092 0x1fc00383af000a 0x140e980328037 0x1c1d7801b0766)) (q (w 0x6840788480800f 0x1411d80910232 0x1c06983b08037 0x29200dc01b073a) (w 0xe740f380430442 0xeac002800900a6 0x3240f340298036 0x6c1d580290476)))) (q (q (q (w 0x6e00383b1000a 0xa600384310761 0x3c018802105c1 0x8c1cc801f038a) (w 0x19c034807b002a 0xec401483ab00be 0x6c10783ad000e 0xb6c04083b4801f)) (q (w 0x71c144828b08ae 0x244098830103da 0xeb400383b1000a 0xe7401d801b041e) (w 0xed200fc00f0086 0x1440e383f708ae 0x3fc10783ad000a 0x6c00383b10012))) (q (q (w 0x83c098827d048a 0x6c003801f0756 0x23c15d83988043 0x6fc07880508053) (w 0xeac07f8005036e 0xa40108009003e 0x10c1ce801f0756 0x6c10783ad001e)) (q (w 0x2da007c0070762 0xb9c050832b057e 0x10141d583bb005e 0xe740218107014a) (w 0x3c110823b04ee 0x3e00480050036 0xecc003849d0761 0x1fc0d5401b801e))))))))) (q (q (q (q (w 0x6c114809d0072 0xecc00383b10012 0x4cc1d9400f801e 0xebc00383b10022) (w 0xac1db4007801e 0xeda003c005000e 0x74262400f804e 0xe74007815d0002)) (q (w 0x1ac02b806d008a 0xeaa000c0ef075e 0xcf4089811701b6 0x91413283bb061e) (w 0x48a008c009000e 0x44c1d5803700aa 0x37406f80b1004a 0x1c008820305de))) (q (q (w 0xa5200dc001075a 0xebc06e80250166 0x4400d84430282 0xeb4036806b00ae) (w 0x3c00380090002 0x14011805a8003 0x5ca008c001000e 0x441d681c10416)) (q (w 0x60008015000a 0xe741cc80930119 0x4003807700f6 0xeaa008c007015e) (w 0x6000801100fa 0xca400481d1075d 0x2400582f3061a 0xebc0e9800703ae)))) (q (q (q (w 0x1142008c0010766 0x2c0f983bb015e 0x2400380010766 0x32005c0110756) (w 0x16414582bf0166 0x24003800501aa 0x600580010766 0xa7400380050031)) (q (w 0x41d8800f0026 0xdc001806a8013 0x8c03e8041002e 0xeac01a816c8007) (w 0x43c0b381830006 0x8c04183b5028a 0xebc027840f075a 0x14003805b0012))) (w 0x780010762 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885740 : (runProg 5 (evenMask 217) (s1885740,get4 s1885740 0) p1885740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h81 h91 h114 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u79 := (R u15 Z724 15)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885740 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2221 u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z786 15),(R Z2487 u128 128),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1515,(R u121 (R u114 Z2980 114) 121),Z1515,Z1515⟩,⟨Z1905,Z3689,Z1905,Z1905⟩⟩,⟨⟨(R u12 Z159 12),Z2329,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2656,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3158,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1986 101),Z3944,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u12 Z470 12),Z2371,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1225,(R (R (R Z2776 u50 50) u53 53) u56 56),Z1225,Z1225⟩,⟨Z1765,(R (R Z3258 u123 123) u128 128),Z1765,Z1765⟩,⟨(R u120 Z2054 120),Z4022,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨(R u12 Z521 12),Z2411,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u91 Z1421 91),(R (R u120 Z2910 120) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z1822,Z3517,Z1822,Z1822⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),Z4112,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u12 Z794 12),(R u114 (R (R Z2591 u82 82) u113 113) 114),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1521,(R (R Z3099 u123 123) u128 128),Z1521,Z1521⟩,⟨(R u37 Z1910 37),Z3816,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z2343,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u114 Z2675 114),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1643,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1643,Z1643⟩,⟨Z2011,(R u81 Z3984 81),Z2011,Z2011⟩⟩,⟨⟨(R u12 Z474 12),Z2385,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u114 Z2796 114),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨Z1775,Z3318,Z1775,Z1775⟩,⟨(R u57 Z2067 57),Z4035,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2425,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1427 91),(R u57 Z2928 57),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3598,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,⟨Z2166,Z4124,Z2166,Z2166⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2261,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z819,Z2610,Z819,Z819⟩,⟨Z1545,(R u57 Z3111 57),Z1545,Z1545⟩,⟨(R u101 Z1937 101),Z3866,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87),Z2356,(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87),(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87)⟩,⟨(R u21 Z1080 21),(R u120 Z2679 120),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1723,(R Z3207 u128 128),Z1723,Z1723⟩,⟨(R Z2035 u56 56),(R u81 Z3998 81),(R Z2035 u56 56),(R Z2035 u56 56)⟩⟩,⟨⟨Z504,(R u15 Z2391 15),Z504,Z504⟩,⟨(R (R Z1336 u82 82) u89 89),(R u120 Z2838 120),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨Z1796,Z3325,Z1796,Z1796⟩,⟨(R u57 Z2080 57),Z4048,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u21 Z1449 21),(R u121 Z2940 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1869,Z3639,Z1869,Z1869⟩,⟨Z2170,Z4152,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z2276,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z946,(R (R (R Z2642 u83 83) u113 113) u123 123),Z946,Z946⟩,⟨(R u15 Z1569 15),(R Z3129 u53 53),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u37 Z1961 37),(R u81 Z3899 81),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u1 Z420 1),Z2367,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u21 Z1133 21),(R u114 Z2687 114),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u114 Z1750 114),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2046,(R u81 Z4014 81),Z2046,Z2046⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z2399,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R u120 Z2889 120),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3417,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2117,Z4072,Z2117,Z2117⟩⟩,⟨⟨(R u15 Z781 15),(R Z2482 u128 128),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1500,(R u121 Z2976 121),Z1500,Z1500⟩,⟨(R u101 Z1889 101),Z3661,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2222 u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u15 Z787 15),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1516,(R u121 (R u114 Z2981 114) 121),Z1516,Z1516⟩,⟨(R u37 Z1906 37),Z3756,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u12 Z161 12),Z2332,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2657,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3178,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1995 101),Z3946,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u12 Z471 12),Z2374,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u120 Z1226 120),(R u120 (R u114 Z2790 114) 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1771,(R (R Z3260 u123 123) u128 128),Z1771,Z1771⟩,⟨Z2055,Z4027,Z2055,Z2055⟩⟩,⟨⟨(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),Z2413,(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R u91 Z1422 91),(R u57 Z2923 57),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z1839 u44 44) u164 164),Z3521,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,⟨(R (R (R Z2143 u44 44) u58 58) u170 170),Z4113,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2254,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u12 Z796 12),(R u114 (R (R Z2592 u82 82) u113 113) 114),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1538,(R (R Z3100 u123 123) u128 128),Z1538,Z1538⟩,⟨(R u37 Z1911 37),Z3817,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2345,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u114 Z2676 114),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1656 u128 128),(R (R Z3183 u58 58) u190 190),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2016,(R u81 Z3988 81),Z2016,Z2016⟩⟩,⟨⟨(R u12 Z475 12),Z2388,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1288,Z2806,Z1288,Z1288⟩,⟨Z1782,Z3321,Z1782,Z1782⟩,⟨(R u57 Z2070 57),Z4038,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2435,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1429 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z1865,Z3602,Z1865,Z1865⟩,⟨Z2167,Z4131,Z2167,Z2167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2266,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z823,(R (R Z2615 u59 59) u179 179),Z823,Z823⟩,⟨Z1553,(R u57 Z3112 57),Z1553,Z1553⟩,⟨(R u101 Z1938 101),Z3871,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z402,Z2358,Z402,Z402⟩,⟨(R u21 Z1081 21),(R u120 (R u114 Z2684 114) 120),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1727,(R Z3208 u128 128),Z1727,Z1727⟩,⟨Z2042,(R u81 Z4000 81),Z2042,Z2042⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R u15 Z2392 15),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R Z1337 u89 89),(R u120 Z2840 120),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨Z1799,Z3327,Z1799,Z1799⟩,⟨(R u121 Z2093 121),Z4049,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R (R u15 Z745 15) u143 143),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R u15 Z745 15) u143 143),(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1452 21),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z1870,Z3641,Z1870,Z1870⟩,⟨Z2188,Z4153,Z2188,Z2188⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R u37 Z2278 37),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z989,(R (R (R Z2644 u83 83) u113 113) u123 123),Z989,Z989⟩,⟨(R u91 Z1586 91),(R u121 Z3132 121),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z1969 37),Z3903,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z459,Z2368,Z459,Z459⟩,⟨(R u21 Z1144 21),(R u114 Z2688 114),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u114 Z1752 114),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u120 Z2047 120),(R u81 Z4016 81),(R u120 Z2047 120),(R u120 Z2047 120)⟩⟩,⟨⟨(R u12 Z516 12),(R u15 Z2400 15),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u120 Z2897 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3493,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2135,Z4077,Z2135,Z2135⟩⟩,⟨⟨(R u15 (R u12 Z782 12) 15),(R Z2484 u128 128),(R u15 (R u12 Z782 12) 15),(R u15 (R u12 Z782 12) 15)⟩,⟨Z1504,(R u121 (R u114 Z2977 114) 121),Z1504,Z1504⟩,⟨(R u101 Z1891 101),Z3665,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2250,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u12 Z789 12),(R u114 (R (R Z2589 u82 82) u113 113) 114),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨Z1518,(R u121 Z2982 121),Z1518,Z1518⟩,⟨(R u37 Z1907 37),Z3769,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z2335,(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨(R (R Z1036 u82 82) u83 83),Z2667,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1996 101),Z3960,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u12 Z472 12),Z2382,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u120 Z1227 120),(R u120 (R u114 Z2791 114) 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1773,(R (R Z3262 u123 123) u128 128),Z1773,Z1773⟩,⟨(R u120 Z2057 120),Z4032,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R u12 Z576 12),Z2414,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u91 Z1424 91),(R u57 Z2924 57),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3524,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩,⟨Z2164,Z4115,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2255,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z817,Z2594,Z817,Z817⟩,⟨Z1539,Z3105,Z1539,Z1539⟩,⟨(R u101 Z1932 101),Z3823,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2346,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u21 Z1077 21),(R u114 Z2677 114),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1658 u128 128),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2022,(R u81 Z3994 81),Z2022,Z2022⟩⟩,⟨⟨Z478,(R u15 Z2389 15),Z478,Z478⟩,⟨Z1305,Z2823,Z1305,Z1305⟩,⟨Z1785,Z3322,Z1785,Z1785⟩,⟨(R u57 Z2074 57),Z4041,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2450,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1431,(R u121 Z2931 121),Z1431,Z1431⟩,⟨Z1867,Z3613,Z1867,Z1867⟩,⟨Z2168,Z4139,Z2168,Z2168⟩⟩⟩,⟨⟨⟨Z141,(R Z2272 u76 76),Z141,Z141⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2618 u59 59) u179 179),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u15 Z1556 15),(R u57 Z3117 57),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u37 Z1959 37),Z3872,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z404,Z2359,Z404,Z404⟩,⟨(R u21 Z1085 21),(R u120 (R u114 Z2685 114) 120),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z3210 u128 128),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u120 Z2043 120),(R u81 Z4004 81),(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z2394,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R (R Z1338 u82 82) u89 89),(R (R Z2858 u87 87) u117 117),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3328,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u121 Z2096 121),Z4067,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z777,(R (R (R Z2461 u44 44) u64 64) u176 176),Z777,Z777⟩,⟨(R u21 Z1455 21),(R u121 (R u114 Z2974 114) 121),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z1875 37),Z3645,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R (R Z2191 u44 44) u59 59) u171 171),Z4166,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R u37 Z2287 37),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2647,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R u121 Z3137 121),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u37 Z1970 37),(R u81 Z3942 81),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u12 Z462 12),Z2369,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1187,(R u120 Z2692 120),Z1187,Z1187⟩,⟨(R u114 Z1755 114),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2048,Z4017,Z2048,Z2048⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R u15 Z2401 15),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u120 Z2906 120) u128 128),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨Z1818,Z3495,Z1818,Z1818⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z4078,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u15 (R u12 Z783 12) 15),(R Z2485 u128 128),(R u15 (R u12 Z783 12) 15),(R u15 (R u12 Z783 12) 15)⟩,⟨Z1507,(R u121 Z2978 121),Z1507,Z1507⟩,⟨(R u101 Z1895 101),Z3668,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2217 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2251,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u12 Z790 12),(R u114 (R (R Z2590 u82 82) u113 113) 114),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨Z1519,Z3052,Z1519,Z1519⟩,⟨(R u37 Z1908 37),Z3810,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z2341,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R (R Z1037 u82 82) u83 83),(R u120 (R u114 Z2674 114) 120),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z2000 101),(R u81 Z3982 81),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R u12 Z473 12),Z2383,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u120 Z1228 120),(R u120 Z2793 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1774,Z3317,Z1774,Z1774⟩,⟨Z2064,Z4033,Z2064,Z2064⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2416,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1425 91),(R u57 Z2925 57),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z1843 u44 44) u164 164),Z3560,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩,⟨Z2165,Z4122,Z2165,Z2165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2260,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z818,Z2600,Z818,Z818⟩,⟨Z1542,(R u57 Z3106 57),Z1542,Z1542⟩,⟨(R u101 Z1936 101),Z3854,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R Z323 u5 5),Z2348,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1078 21),(R u120 Z2678 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1712,(R Z3205 u128 128),Z1712,Z1712⟩,⟨Z2029,(R u81 Z3996 81),Z2029,Z2029⟩⟩,⟨⟨Z484,Z2390,Z484,Z484⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2837 120),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R Z1788 u33 33),Z3323,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u57 Z2076 57),Z4043,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z723,Z723⟩,⟨(R Z1446 u76 76),(R u121 Z2933 121),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z1868,Z3632,Z1868,Z1868⟩,⟨Z2169,Z4140,Z2169,Z2169⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z2273 u76 76),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z943,(R (R Z2641 u113 113) u123 123),Z943,Z943⟩,⟨(R u15 Z1563 15),(R u57 Z3118 57),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u37 Z1960 37),Z3896,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u1 Z408 1),Z2366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1131 21),(R u120 (R u114 Z2686 114) 120),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3211,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u120 Z2045 120),(R u81 Z4012 81),(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨Z512,(R u15 Z2395 15),Z512,Z512⟩,⟨(R (R Z1339 u82 82) u89 89),(R u120 Z2888 120),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3385,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u121 Z2102 121),Z4070,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u15 (R u12 Z778 12) 15),Z2462,(R u15 (R u12 Z778 12) 15),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u21 Z1458 21),(R u121 Z2975 121),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3651,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R u101 Z2304 101),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2655,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1606,(R u121 Z3143 121),Z1606,Z1606⟩,⟨(R u101 Z1985 101),Z3943,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u12 Z463 12),Z2370,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1193,Z2753,Z1193,Z1193⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u120 Z2051 120),Z4019,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z2409,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u120 Z2909 120) u128 128),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨Z1821,Z3496,Z1821,Z1821⟩,⟨(R (R (R Z2140 u44 44) u58 58) u170 170),Z4107,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u15 (R u12 Z784 12) 15),(R Z2486 u128 128),(R u15 (R u12 Z784 12) 15),(R u15 (R u12 Z784 12) 15)⟩,⟨Z1513,(R u121 Z2979 121),Z1513,Z1513⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3670,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,(R Z2219 u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885740 ok1885740)
