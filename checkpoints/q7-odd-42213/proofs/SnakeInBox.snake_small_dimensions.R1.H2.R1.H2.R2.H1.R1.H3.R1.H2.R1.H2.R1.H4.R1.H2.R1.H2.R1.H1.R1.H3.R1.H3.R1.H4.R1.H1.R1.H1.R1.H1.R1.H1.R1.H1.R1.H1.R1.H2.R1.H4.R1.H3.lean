import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2739531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 1532067) (lf 62127843385361) (lf 9445818464107210014896)) (node (node (lf 110512261111943) (lf 15436374118) (lf 110512261111943) (lf 110512261111943)) (lf 1387141674136125476) (lf 14832853147) (lf 1720444884832075838)) (node (node (lf 6641530511650192507012) (lf 13422649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341871) (lf 1153045214564942032) (lf 3162411)) (node (lf 1335331) (lf 1477224663142137864) (lf 876643) (lf 3506533))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 132506252353681) (lf 2056419)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 16711590041) (lf 16980353243) (lf 141304224751857)) (node (node (lf 83573018345606) (lf 126458870415456) (lf 83573018345606) (lf 83573018345606)) (lf 1859779) (lf 1603340847750348836) (lf 3506487)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 1105927) (lf 11274616862) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 14832787605) (lf 140754200477928)) (node (node (lf 936845489248256136) (lf 126455917625396) (lf 936845489248256136) (lf 936845489248256136)) (lf 1548349) (lf 69825498701915) (lf 3416479)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (lf 8412634141899923931268) (lf 131407277777095) (lf 3408201)) (node (lf 56627600613383) (lf 14027432133) (lf 69826572574799) (lf 3441021))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 1540282755446259734) (lf 1711436586065690716)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 139100905971869) (lf 140202833862871) (lf 3408153)) (node (node (lf 6509813789) (lf 17047683198) (lf 6509813789) (lf 6509813789)) (lf 118211393151111) (lf 136904835915945) (lf 3473751)) (node (lf 11342766245) (lf 14027448519) (lf 9372022478413690945710) (lf 9664225296)))) (node (node (node (node (lf 548883) (lf 125354526933016) (lf 548883) (lf 548883)) (lf 4094042157) (lf 114912858284177) (lf 9445818463007429755056)) (node (node (lf 92919001325701) (lf 16107044899) (lf 92919001325701) (lf 92919001325701)) (lf 12148170901) (lf 16846119067) (lf 9445881521099734106334)) (node (node (lf 2080579607) (lf 138551887888456) (lf 2080579607) (lf 2080579607)) (lf 516157) (lf 140752589668560) (lf 3326251)) (node (lf 811043) (lf 128107132035271) (lf 1925347) (lf 3424615))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 1728595) (lf 1859763)) (node (node (lf 918828892453707908) (lf 11275165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 16644472984) (lf 16980386013) (lf 1157564759124410608)) (node (node (lf 1677910025) (lf 16644833376) (lf 1677910025) (lf 1677910025)) (lf 11953832472922519257092) (lf 1062977070778040516) (lf 3522875)) (node (lf 125906229502117) (lf 1695939) (lf 132507057627309) (lf 3391859))) (node (node (node (lf 4764917767) (lf 13422362654) (lf 4764917767) (lf 4764917767)) (lf 3288703017) (lf 14765670548) (lf 8389615675)) (node (node (lf 10134659219) (lf 16644472884) (lf 10134659219) (lf 10134659219)) (lf 4094074925) (lf 69825498701903) (lf 3547567)) (node (node (lf 6241361947) (lf 16107044971) (lf 6241361947) (lf 6241361947)) (lf 56630687899719) (lf 9076870068535266394310) (lf 3539273)) (node (lf 96218610196615) (lf 15906480325) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 1597475) (lf 40133852209157) (lf 40133852209157)) (lf 1080961229026328744) (lf 999917328870719638) (lf 141304224768221)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 1135011022429913244) (lf 1008928926708973774) (lf 3178789)) (node (lf 6509813777) (lf 8486430125394151096454) (lf 132506789388457) (lf 3244381)) (node (lf 11879653513) (lf 14966972615) (lf 1657386792662171696) (lf 126453501706256)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 123709085556937) (lf 811091)) (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (lf 846776247694688404) (lf 68725987057741) (lf 9445881518900173848766)) (node (node (lf 2080563219) (lf 126458199326806) (lf 2080563219) (lf 2080563219)) (lf 1597507) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 1859747) (lf 936859236700815496) (lf 62129722662989) (lf 3309933))) (node (node (node (lf 11074084997) (lf 10469859356) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 12470404365078690807826) (lf 16712130791)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 94905178124558541550665754) (lf 139103322218653) (lf 3187075)) (node (node (lf 10268893321) (lf 15301697636) (lf 10268893321) (lf 10268893321)) (lf 112713432342661) (lf 1062977070777794724) (lf 3473729)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 139104127393965) (lf 3539315))) (node (node (node (lf 11208302727) (lf 15435874334) (lf 11208302727) (lf 11208302727)) (lf 7583703081) (lf 1761367) (lf 17114833147)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 8389107741) (lf 69825364418639) (lf 3211535)) (node (node (lf 121508719730843) (lf 16912449643) (lf 121508719730843) (lf 121508719730843)) (lf 98530627489893313900199942) (lf 9076870068535266164902) (lf 3260747)) (node (lf 1384489) (lf 15906480269) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (lf 3557187603) (lf 9076798001593970114710) (lf 139104127525053)) (node (node (lf 86321931657349) (lf 16912449603) (lf 86321931657349) (lf 86321931657349)) (lf 516155) (lf 1144036915530088654) (lf 3227943)) (node (lf 6509797401) (lf 40136939708425) (lf 136905372803273) (lf 3375457)) (node (lf 10994736881380318609442) (lf 14966972559) (lf 141303419363565) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 10469228572) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 123709085556881) (lf 2056439)) (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 170428463366166) (lf 12839492374438441746460) (lf 141304359002337)) (node (node (lf 5838659591) (lf 16644751446) (lf 5838659591) (lf 5838659591)) (lf 811075) (lf 59930162274341) (lf 3359031)) (node (lf 29139809902597) (lf 1044949476249731208) (lf 68726792429645) (lf 3375473))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 14698602707) (lf 16577781975)) (node (node (lf 792713258540826760) (lf 109963242962996) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819325083) (lf 139103053652125) (lf 3293443)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 15369609413) (lf 1612349146651181094) (lf 3293509)) (node (lf 3154452519) (lf 7315529805) (lf 1957999) (lf 3219847))) (node (node (node (lf 11208417415) (lf 2031646) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 52232641372183) (lf 16846119099)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 105785658228184424664121374) (lf 3293461)) (node (node (lf 8117414155484147122316) (lf 16644964464) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 127008023060679) (lf 128108608659657) (lf 3277139)) (node (lf 1333091880732508196) (lf 5302181903) (lf 140203773452463) (lf 9663922192))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 12148170899) (lf 6376087635) (lf 1139548160517701820)) (node (node (lf 99516339626117) (lf 117661166649416) (lf 99516339626117) (lf 99516339626117)) (lf 1040447) (lf 1585320401457348688) (lf 3424553)) (node (lf 204817) (lf 12101424440460528091144) (lf 8855486620552901755048) (lf 3375461)) (node (lf 1925293) (lf 62127843434569) (lf 132507057856721) (lf 10939990040))))) (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 1925307) (lf 62128917192721) (lf 8892402629997261095088)) (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 1387141674136125460) (lf 16846151899) (lf 1720444884831944766)) (node (node (lf 1237015) (lf 15772221512) (lf 1237015) (lf 1237015)) (lf 8523341855) (lf 123709958095056) (lf 3195179)) (node (lf 303139) (lf 114912455614661) (lf 1007723) (lf 3539301))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 8855446076609906966728) (lf 2056403)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 16711491737) (lf 14832853149) (lf 141304224751841)) (node (node (lf 117657878806662) (lf 15033262176) (lf 117657878806662) (lf 117657878806662)) (lf 1613893) (lf 130307766132933) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 132507057823917) (lf 3506545))) (node (node (node (lf 4764803079) (lf 12080021534) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 14161584277) (lf 2056315)) (node (node (lf 936845489248239752) (lf 12080472116) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094124085) (lf 53332690001999) (lf 3449251)) (node (node (lf 119859250946194) (lf 16644882534) (lf 119859250946194) (lf 119859250946194)) (lf 1630279) (lf 128108608413863) (lf 3424585)) (node (lf 6912598055) (lf 14832771277) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 22541666164743) (lf 12080021539) (lf 22541666164743) (lf 22541666164743)) (lf 132503030833297) (lf 12617996332616565440534) (lf 1711436586065690684)) (node (node (lf 29139004465157) (lf 876611) (lf 29139004465157) (lf 29139004465157)) (lf 139100905906333) (lf 140202833862863) (lf 3473689)) (node (node (lf 253977) (lf 139654889193596) (lf 253977) (lf 253977)) (lf 127007486173319) (lf 128108608430249) (lf 3490135)) (node (lf 11879653543) (lf 14966989007) (lf 1974385) (lf 109960827043856)))) (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 132506252353743) (lf 1007715)) (node (node (lf 110511187370117) (lf 16107462768) (lf 110511187370117) (lf 110511187370117)) (lf 12685058213) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 516145) (lf 140752589652176) (lf 3457327)) (node (lf 1351843) (lf 114912455614601) (lf 2056427) (lf 3457383))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 6107619411) (lf 1728691)) (node (node (lf 9961593097067841052678) (lf 15771959336) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 16644374680) (lf 15101304989) (lf 1157564759124410592)) (node (node (lf 1677893641) (lf 138553498501216) (lf 1677893641) (lf 1677893641)) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 3375425)) (node (lf 125905692565637) (lf 1794255) (lf 139104127590605) (lf 3424627))) (node (node (node (lf 4765048839) (lf 14362001438) (lf 4765048839) (lf 4765048839)) (lf 62125695672361) (lf 14094467220) (lf 8523833435)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 4094074909) (lf 69825498701855) (lf 3383707)) (node (node (lf 51129237069845) (lf 16108052592) (lf 51129237069845) (lf 51129237069845)) (lf 47833655336967) (lf 9076870068535266394278) (lf 3162443)) (node (lf 127004935774343) (lf 13758931085) (lf 110621361574202983892762670) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 1335363) (lf 40134925950981) (lf 40134925950981)) (lf 1466419) (lf 1108007568553951382) (lf 139105067180253)) (node (node (lf 10268876947) (lf 16107724912) (lf 10268876947) (lf 10268876947)) (lf 1135011022429847708) (lf 1144037465621479638) (lf 3227941)) (node (lf 794655) (lf 8486466157489704943750) (lf 136904835899593) (lf 3293533)) (node (lf 15637815465) (lf 16040714439) (lf 13577312605488510795824) (lf 131951059927056)))) (node (node (node (node (lf 1597573) (lf 16644243480) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 132505178579145) (lf 811059)) (node (node (lf 110512261177481) (lf 16912769148) (lf 110512261177481) (lf 110512261177481)) (lf 170428463464486) (lf 68725987057693) (lf 9408965512754617893054)) (node (node (lf 5838659603) (lf 14362173526) (lf 5838659603) (lf 5838659603)) (lf 565315) (lf 15504023779) (lf 3424565)) (node (lf 1351717) (lf 8560226109437932765320) (lf 62129722662957) (lf 3211631))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 1761491) (lf 16712130775)) (node (node (lf 113261375774854) (lf 139649252048936) (lf 113261375774854) (lf 113261375774854)) (lf 12819341499) (lf 16980353229) (lf 3195139)) (node (node (lf 10268876937) (lf 15772450916) (lf 10268876937) (lf 10268876937)) (lf 15369576645) (lf 1892455) (lf 3522881)) (node (lf 8412526037914533249156) (lf 1679437) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 13355786375) (lf 876574) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 52232641470535) (lf 16980599003)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 68723570810925) (lf 52232641437727) (lf 3244303)) (node (node (lf 846763051944411276) (lf 16913358972) (lf 846763051944411276) (lf 846763051944411276)) (lf 118211393167559) (lf 9076870067985174806694) (lf 3293515)) (node (lf 26940786663461) (lf 1695823) (lf 140203907735759) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 14362001443) (lf 40134926082057) (lf 40134926082057)) (lf 483379) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 10537345173) (lf 16913031292) (lf 10537345173) (lf 10537345173)) (lf 8523341883) (lf 1843297) (lf 3309863)) (node (lf 237585) (lf 44535120453641) (lf 136905372803241) (lf 3408225)) (node (lf 1433773) (lf 16040714383) (lf 132507192107217) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 132506252353737) (lf 2023651)) (node (node (lf 7379454317793297612932) (lf 11274838056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1396149972701069334) (lf 15101305051) (lf 141304358969585)) (node (node (lf 84023517438318590189256710) (lf 138552827412566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1614019) (lf 1603340847750594628) (lf 3408183)) (node (lf 55528894308389) (lf 745549) (lf 68726792429613) (lf 3408241))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 14430134419) (lf 17249018103)) (node (node (lf 936828446616682632) (lf 117659824472116) (lf 936828446616682632) (lf 936828446616682632)) (lf 16845889723) (lf 9298167940976811278492) (lf 3318163)) (node (node (lf 102265051635858) (lf 139653278580836) (lf 102265051635858) (lf 102265051635858)) (lf 13758931077) (lf 1612345298024710182) (lf 3342661)) (node (lf 56628003282983) (lf 6241755205) (lf 69826572574823) (lf 3375485))) (node (node (node (lf 13355901063) (lf 16912449566) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 1540282755446358086) (lf 9372081034554964132026)) (node (node (lf 29138736029715) (lf 15301640259) (lf 29138736029715) (lf 29138736029715)) (lf 139100906021021) (lf 123710025195735) (lf 3211543)) (node (node (lf 990895282651824268) (lf 138554572243056) (lf 990895282651824268) (lf 990895282651824268)) (lf 118210990497927) (lf 136905372803303) (lf 3359063)) (node (lf 1333088032240467976) (lf 7449862223) (lf 131407143362735) (lf 9663963152))) (node (node (node (lf 110510650499207) (lf 15301640227) (lf 110510650499207) (lf 110510650499207)) (lf 837768498751226002) (lf 14967087323) (lf 1153060608667254972)) (node (node (lf 10537312389) (lf 123158724870216) (lf 10537312389) (lf 10537312389)) (lf 8523341871) (lf 141302345490653) (lf 3457321)) (node (lf 6509764625) (lf 12101424440460528091144) (lf 9150634525732254580904) (lf 3391845)) (node (lf 1433763) (lf 62127843418185) (lf 141303419347153) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 117657945423896) (lf 548869) (lf 548869)) (lf 1053944579064430754) (lf 123709085573321) (lf 9445818464107209818288)) (node (node (lf 92918464454789) (lf 1335403) (lf 92918464454789) (lf 92918464454789)) (lf 1387137825643986964) (lf 14967070875) (lf 1720444884026638398)) (node (node (lf 1677910035) (lf 131954818023496) (lf 1677910035) (lf 1677910035)) (lf 12819316910) (lf 140752589668572) (lf 3244331)) (node (lf 319523) (lf 128106595147973) (lf 1941739) (lf 3359079))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 8855378520966094717072) (lf 2056371)) (node (node (lf 112710479093893) (lf 125355600674856) (lf 112710479093893) (lf 112710479093893)) (lf 12080971928) (lf 139103053766813) (lf 141304224686305)) (node (node (lf 1253401) (lf 15772418144) (lf 1253401) (lf 1253401)) (lf 55530505183301) (lf 128108474179749) (lf 3359035)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 139104396091597) (lf 3539313))) (node (node (node (lf 1543626759) (lf 548894) (lf 1543626759) (lf 1543626759)) (lf 3288719401) (lf 14832672917) (lf 8523849851)) (node (node (lf 1543675923) (lf 15772057652) (lf 1543675923) (lf 1543675923)) (lf 8389107771) (lf 69825498701911) (lf 3482023)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 47834058006599) (lf 127008828350631) (lf 3457353)) (node (lf 6912532487) (lf 15906513101) (lf 69826438291535) (lf 3539325))) (node (node (node (lf 40133852209159) (lf 12080930868) (lf 40133852209159) (lf 40133852209159)) (lf 132503030800529) (lf 135804653068439) (lf 1711436586065559612)) (node (node (lf 10182728842672787832836) (lf 1925187) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 851282596235411612) (lf 140202699612375) (lf 3522841)) (node (lf 6509813785) (lf 127008023044231) (lf 136905372803301) (lf 3539287)) (node (lf 11342766217) (lf 16040730831) (lf 62129856946225) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 10201423896) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 123709085573265) (lf 1007699)) (node (node (lf 110512261111941) (lf 2031651) (lf 110512261111941) (lf 110512261111941)) (lf 12685058197) (lf 1810525) (lf 9445881521099733975230)) (node (node (lf 1677910023) (lf 123159664394326) (lf 1677910023) (lf 1677910023)) (lf 499761) (lf 1859683) (lf 3211569)) (node (lf 1368227) (lf 114912455598217) (lf 1941613) (lf 3506535))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 5839151123) (lf 1126035161941164210)) (node (node (lf 9961593105864873598982) (lf 131952670539816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228358203) (lf 139103322218701) (lf 1157564759124345056)) (node (node (lf 1261021641035644936) (lf 139653010145376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 13758963909) (lf 1044961022799544484) (lf 3408193)) (node (lf 125906229436549) (lf 1925327) (lf 139104127590573) (lf 3473779))) (node (node (node (lf 9597689991) (lf 15033171998) (lf 9597689991) (lf 9597689991)) (lf 7583703085) (lf 120960373522580) (lf 8523833403)) (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (lf 8389107765) (lf 69825364451415) (lf 3293449)) (node (node (lf 4093878293) (lf 2031723) (lf 4093878293) (lf 4093878293)) (lf 56630687948871) (lf 8781695141208057757862) (lf 3195211)) (node (lf 127005338427527) (lf 15906611405) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 1597603) (lf 22541666230281) (lf 22541666230281)) (lf 434227) (lf 1108003719927611542) (lf 141304224653533)) (node (node (lf 10537312403) (lf 2031683) (lf 10537312403) (lf 10537312403)) (lf 1135011022027194524) (lf 1144037465621479630) (lf 3309861)) (node (lf 1946361873) (lf 1646665) (lf 136904835899561) (lf 3211615)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 1657386792661942320) (lf 16644177936)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 114912724066449) (lf 679987)) (node (node (lf 110512261243017) (lf 17046683683) (lf 110512261243017) (lf 110512261243017)) (lf 170428463464470) (lf 12839366271999406604316) (lf 141304359002361)) (node (node (lf 2080563207) (lf 15772336214) (lf 2080563207) (lf 2080563207)) (lf 581699) (lf 8634112179769926238370) (lf 3473717)) (node (lf 29140078370853) (lf 1044945627757707400) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 1794259) (lf 17114783975)) (node (node (lf 1140973577) (lf 12080144436) (lf 1140973577) (lf 1140973577)) (lf 12685107355) (lf 14832738461) (lf 3227907)) (node (node (lf 84122707067016) (lf 131956697071716) (lf 84122707067016) (lf 84122707067016)) (lf 13490495621) (lf 61029808136231) (lf 3547567)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1925150) (lf 11208351879) (lf 11208351879)) (lf 7583703057) (lf 52232641470487) (lf 16980598971)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 68723570810909) (lf 69825364418591) (lf 3490065)) (node (node (lf 990878240020267148) (lf 17046683755) (lf 990878240020267148) (lf 990878240020267148)) (lf 127007486189767) (lf 132506789404901) (lf 3342667)) (node (lf 26940786647049) (lf 6376005711) (lf 132507191861423) (lf 83572547584016))) (node (node (node (lf 79791760533807327459983364) (lf 14362632278) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 417811) (lf 6376104027) (lf 1153060609606910140)) (node (node (lf 10268876933) (lf 17046683715) (lf 10268876933) (lf 10268876933)) (lf 516143) (lf 53332690051153) (lf 3375401)) (node (lf 6509797393) (lf 44535120437257) (lf 132506789159081) (lf 3514795)) (node (lf 1417379) (lf 8781650092566125265038) (lf 132507192074449) (lf 10200793112)))) (node (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 123709085524113) (lf 2023635)) (node (node (lf 9887797121271134789636) (lf 13087604776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148088985) (lf 139103322218715) (lf 141304358969569)) (node (node (lf 118207768879251) (lf 139652339056726) (lf 118207768879251) (lf 118207768879251)) (lf 1630403) (lf 1603340847750594596) (lf 3424567)) (node (lf 55528088969221) (lf 876621) (lf 110016382146554406048989228) (lf 3441009))) (node (node (node (lf 13221798021) (lf 286750) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 14698569875) (lf 16712130793)) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824091) (lf 1826911) (lf 3326211)) (node (node (lf 119857237680274) (lf 15435915366) (lf 119857237680274) (lf 119857237680274)) (lf 125907840311429) (lf 1612349146650951718) (lf 3227975)) (node (lf 2751782919) (lf 7315497029) (lf 62129856897103) (lf 3391869))) (node (node (node (lf 13356032135) (lf 17046683678) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 29139004465171) (lf 15302418532) (lf 29139004465171) (lf 29139004465171)) (lf 103915996946589) (lf 140202833862875) (lf 3293463)) (node (node (lf 2080612377) (lf 139654083887216) (lf 2080612377) (lf 2080612377)) (lf 127007083520135) (lf 132506789404873) (lf 3408215)) (node (lf 1333091880732508168) (lf 7449731087) (lf 8855513644349823500462) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 15302156388) (lf 92919001325703) (lf 92919001325703)) (lf 1482805) (lf 14832853203) (lf 2089087)) (node (node (lf 12147990677) (lf 125357748158536) (lf 12147990677) (lf 12147990677)) (lf 8523341855) (lf 141302345490641) (lf 3506473)) (node (lf 794649) (lf 1477220814650114056) (lf 893035) (lf 3424613)) (node (lf 1532079) (lf 62128917192781) (lf 141303419117745) (lf 98966247473176))))) (node (node (node (node (node (lf 548871) (lf 123155503644696) (lf 548871) (lf 548871)) (lf 3288703013) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 110510650499205) (lf 1925283) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136010772) (lf 14698569883) (lf 141304358887647)) (node (node (lf 47830433718291) (lf 16644636744) (lf 47830433718291) (lf 47830433718291)) (lf 4228358193) (lf 1153045214564942032) (lf 3309867)) (node (lf 417827) (lf 110514274869385) (lf 1958123) (lf 3408231))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 8855446076609906966672) (lf 1859795)) (node (node (lf 918828891648401540) (lf 126455112319016) (lf 918828891648401540) (lf 918828891648401540)) (lf 16644473000) (lf 15101305037) (lf 141303956250849)) (node (node (lf 1677910037) (lf 131956428636256) (lf 1677910037) (lf 1677910037)) (lf 55530236715013) (lf 130307497435301) (lf 3391803)) (node (lf 125905692598437) (lf 1794253) (lf 139104396091565) (lf 3359091))) (node (node (node (lf 2617434119) (lf 1597470) (lf 2617434119) (lf 2617434119)) (lf 7583703087) (lf 14765670596) (lf 8389615707)) (node (node (lf 5570207763) (lf 131953475846196) (lf 5570207763) (lf 5570207763)) (lf 68723570860085) (lf 53332690001951) (lf 3514795)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 56630151028807) (lf 131407143297191) (lf 3490121)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 548899) (lf 22541666164741) (lf 22541666164741)) (lf 797232803100295312) (lf 1108007568553951430) (lf 1711436585126035516)) (node (node (lf 86321931657363) (lf 1597547) (lf 86321931657363) (lf 86321931657363)) (lf 1135011022429913260) (lf 140202699579599) (lf 3195163)) (node (lf 253969) (lf 7896134315035445444742) (lf 132506789388489) (lf 3178845)) (node (lf 11342749833) (lf 14027448463) (lf 1657386792662171728) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 15771828248) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 132505178595473) (lf 1007667)) (node (node (lf 92919001391241) (lf 2031779) (lf 92919001391241) (lf 92919001391241)) (lf 12148056213) (lf 68725987057755) (lf 9445881521099197104318)) (node (node (lf 5838675991) (lf 125358687682646) (lf 5838675991) (lf 5838675991)) (lf 175926021685296) (lf 6913040483) (lf 3375413)) (node (lf 1466531) (lf 1044949476249747652) (lf 68727060930661) (lf 3539303))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122137102) (lf 6107586579) (lf 17114800375)) (node (node (lf 113809185431687) (lf 16644374568) (lf 113809185431687) (lf 113809185431687)) (lf 4094124083) (lf 123709890863261) (lf 3162371)) (node (node (lf 10268893333) (lf 126459138850916) (lf 10268893333) (lf 10268893333)) (lf 125907840344261) (lf 1062975421309026468) (lf 3440961)) (node (lf 6641602578041397330052) (lf 1794243) (lf 130307497500845) (lf 3506547))) (node (node (node (lf 10134560903) (lf 15301640222) (lf 10134560903) (lf 10134560903)) (lf 3288670225) (lf 14765555860) (lf 8255135803)) (node (node (lf 14161191059) (lf 13422362691) (lf 14161191059) (lf 14161191059)) (lf 8389107757) (lf 52232909938719) (lf 3178765)) (node (node (lf 6241361941) (lf 2031851) (lf 6241361941) (lf 6241361941)) (lf 56630687883271) (lf 9076843046387410583718) (lf 3244363)) (node (lf 783718705347707014) (lf 14832738445) (lf 132507192058063) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 13422362659) (lf 40133852274697) (lf 40133852274697)) (lf 3959857203) (lf 1108007568553853078) (lf 141304224522429)) (node (node (lf 12147925139) (lf 2031811) (lf 12147925139) (lf 12147925139)) (lf 1564735) (lf 1144037465621446862) (lf 3211559)) (node (lf 237593) (lf 44535120453701) (lf 128108474212521) (lf 3318163)) (node (lf 385069) (lf 16040845519) (lf 1657386792527724592) (lf 138548129792016)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 132506252353741) (lf 1666398938913718322)) (node (node (lf 6198790635083801870468) (lf 17046986878) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 170427658059798) (lf 12839492374438441861148) (lf 141304359002353)) (node (node (lf 5838725143) (lf 131955757547606) (lf 5838725143) (lf 5838725143)) (lf 680003) (lf 1876069) (lf 3522869)) (node (lf 55528357437477) (lf 1044949476249747592) (lf 68727060930605) (lf 3342703))) (node (node (node (lf 13221601413) (lf 16644276252) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 1728659) (lf 17114783959)) (node (node (lf 82209907429028706310520840) (lf 13087703092) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12819325107) (lf 16980353181) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 16644866148) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125907571875973) (lf 1612349146651181126) (lf 3227973)) (node (lf 1368103) (lf 6241787981) (lf 9298226494919463764140) (lf 3187075))) (node (node (node (lf 13355835527) (lf 16107044894) (lf 13355835527) (lf 13355835527)) (lf 91882494582086001678942224) (lf 47834326425623) (lf 17114816731)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399665309) (lf 69825364353055) (lf 3178773)) (node (node (lf 990895282651873428) (lf 17047576702) (lf 990895282651873428) (lf 990895282651873428)) (lf 113812943986823) (lf 136904835916005) (lf 3359055)) (node (lf 10920688686960707141640) (lf 7449731143) (lf 140203773452495) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 12550840499) (lf 6241869907) (lf 1153060609606779068)) (node (node (lf 12147957909) (lf 17047249022) (lf 12147957909) (lf 12147957909)) (lf 516127) (lf 6510338141) (lf 3408169)) (node (lf 794653) (lf 1477224663142154308) (lf 136904835670185) (lf 3228003)) (node (lf 1532077) (lf 1712209) (lf 141303419363537) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 132505178546321) (lf 2023603)) (node (node (lf 86321394720901) (lf 109962437656616) (lf 86321394720901) (lf 86321394720901)) (lf 16711590057) (lf 123709890977949) (lf 141304358904033)) (node (node (lf 118207768879239) (lf 125359358771296) (lf 118207768879239) (lf 118207768879239)) (lf 1728707) (lf 1603336999258325028) (lf 3473719)) (node (lf 55528894341157) (lf 876635) (lf 139104396091621) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 1335326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 14832787653) (lf 17249018089)) (node (node (lf 936845489248256140) (lf 125356405981236) (lf 936845489248256140) (lf 936845489248256140)) (lf 16845856923) (lf 53332690034775) (lf 3350935)) (node (node (lf 119859250954395) (lf 15772467302) (lf 119859250954395) (lf 119859250954395)) (lf 15369543813) (lf 13208364209366475784230) (lf 3375433)) (node (lf 6912548903) (lf 7315628109) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 11274616867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318390276241) (lf 1540278906820018198) (lf 68726792364093)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 139100905971885) (lf 123710025162959) (lf 3375385)) (node (node (lf 253981) (lf 16913465468) (lf 253981) (lf 253981)) (lf 127008023109831) (lf 136904835915977) (lf 3424599)) (node (lf 1333091880732491784) (lf 100949364644900102929432590) (lf 9372026984762365821102) (lf 98965710602256))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 33538661834789) (lf 16846135515) (lf 1720444884832075870)) (node (node (lf 12147925125) (lf 126457259802696) (lf 12147925125) (lf 12147925125)) (lf 8523341883) (lf 141302345474257) (lf 3522857)) (node (lf 794641) (lf 1477224663142154248) (lf 909419) (lf 3457381)) (node (lf 1925295) (lf 62128917192777) (lf 9445818464107210014928) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116a4b2c34908b5 0x1a0a4b3c34d0986 0x25ae18189698c8a 0x25b610c821b02a5) (w 0x7a4b7c60d0d05 0x1dea4b8c07f0116 0x25ce3cd877b8f7e 0x119a4bac3cb014d)) (q (w 0x1d6a4bbc63709ce 0x25ee39f89798f92 0x1c8429d8613052d 0x1d8c36286c70f16) (w 0xd240df84610ec2 0x25f63e487188d8b 0x1ef24bfc4cb12d5 0x1dce3b989818f7e))) (q (q (w 0x6e414949838cc2 0x1c140d181f10602 0x1ad435886b70dd2 0x152a4c2c00b0d5e) (w 0x1a024c3c61f0c52 0x188c34449898b76 0xec1a0498b8c3a 0x19cc22384490b3e)) (q (w 0x50a4c6c4350ca6 0x5540ad898f856a 0x264e30782949323 0x1f3439089958d06) (w 0x1d7c3b186c30d8e 0x266630a845c932f 0x112401d80ed003d 0x188c224499b888e)))) (q (q (q (w 0xa524cfc673133b 0x268e08b89a184da 0x11aa4d2c6510ce5 0x1f243e349a78c6e) (w 0x11ba4d5c7bb1353 0xd4c234c4690c3a 0xcd4225446f89be 0x1e6a4d7c0ff135b)) (q (w 0x179c33089b19302 0x26d606f82829367 0x19ca4dbc6951349 0x143c29b49b98c32) (w 0x26f607b84489377 0x1d324dfc7bf0e59 0x194433b49c18f72 0x1b2c3d386169387))) (q (q (w 0xa7415088ae8f4f 0x271e34a8640938b 0x17a389c7b50e25 0x1e843b0405f86b6) (w 0x25f438749c98f16 0x20242b588129397 0x15bc29449cd9006 0x27464df8710939f)) (q (w 0x274e36087110509 0x19fa4eac35908d9 0x276622d89d78c1a 0x23224edc32d088d) (w 0x27164e288990546 0x1a0a4eec6510ce9 0x12a428049df85f2 0x278e3e4872a93c3))))) (q (q (q (q (w 0x1b9a4f2c41b072d 0x25f439546e78f72 0x20dc151881e93cf 0x27ae07b882093d3) (w 0xa4a4f6c32d089d 0x106c28549ef8e32 0x18bc319891c93e3 0x27d63e4879893e7)) (q (w 0x167c33d49f78f0a 0x1aee35d86dc93f3 0x17ba36ec0f71199 0x1dbc3a949fb92e6) (w 0x27f60f883a10e0e 0x27624ffc0ef003d 0x7a1ecc3d907ba 0x1afc38443dd86b6))) (q (q (w 0x3cc09a470983e2 0x2806219844893b3 0x147a501c96f08b5 0xb8433b4a058c26) (w 0x27ae07989ea940f 0xec2504c4b70891 0xe5a505c4a3096a 0x1c42506c3950782)) (q (w 0x23bc00f4a0f8f7e 0x169433d48ef911e 0x3b42274a118972 0x1f1a509c32d096a) (w 0xc741ee49e393c6 0x28563e4878487bb 0x192c3414a178ef2 0x286e50b853a9433)))) (q (q (q (w 0x140250ec6530915 0x1c1c0f84a1f895a 0x228c15189288e0f 0x27d64fa87c69443) (w 0x1412511c6850bda 0x27d43404a258902 0x28a62588a06944f 0xec2515c3c90bfd)) (q (w 0x122a516c47b078e 0x117209cc43d0272 0x47400f443d92de 0x211c00f4a2f823e) (w 0x47c08e8847907e 0x5c44134a319096 0x1c4e38987c09467 0xb543328a358506))) (q (q (w 0x266a51bc0df0926 0x1ed43e04a0b9416 0x28ee38986649473 0x113a4ffc0ff13fd) (w 0x7c25a832d01f6 0x282c21a84370762 0x28fe25a89ec947b 0xcb41cc83c3089d)) (q (w 0x10d421b83b112e2 0x16dc30186ac92e3 0x11ec250847f0d26 0xcb419983830762) (w 0xc744b8844b0892 0x3d4075801e92e3 0x25c618e89711483 0x12ea521c16b1095)))))) (q (q (q (q (q (w 0x1124505833b08fe 0x9ec3168a458896 0x10cc2354a47945e 0x4bc08e8a469493) (w 0x112c5168448948f 0x25f43dd4a2d9482 0x292e0af87f49483 0x28b42354a4d8fe6)) (q (w 0x29041494a4f8866 0x294632282f90cca 0x10cc0978a45145d 0x9ec334862c945f) (w 0x293c097811d0892 0x7f40ff86698866 0xbe41494a45839e 0x163c295880894a7))) (q (q (w 0x5dc3f94a558b1a 0x26fe4df87bc94af 0x296638887bf0ded 0x66c128828103b2) (w 0x118c364876494b7 0xd544b84a5d8e46 0x151c2a1805d031a 0x1b5c3db870092e3)) (q (w 0x14b252fc0e503e2 0x19643164a618666 0x299636487c494c7 0xa92533ca3b0501) (w 0x28f452b4a6983a2 0x1740c6831d06aa 0x32400f4a6b901e 0x111c224846b0076)))) (q (q (q (w 0x29b6219847f0906 0xa4c537c2f70fe9 0x19943dd86cb0e32 0x190c0db826d059a) (w 0x2952538c7fd102a 0x9440ec85ef0326 0x5ac3fa4a7387fe 0x123425b8a7094eb)) (q (w 0x63418e86231336 0x266e0bb87f300ba 0x17241d089c10f25 0x27060a181568f27) (w 0x282a538c19303b1 0x63418e83670866 0x1d8c5014a0b80ba 0x1c8436186c70f9a))) (q (q (w 0xbe426282930e3a 0x95406087d49407 0x1c64365872b061e 0x204417782cd0526) (w 0x1a5434d8693102a 0x78c1368a03102e 0x201453487fb03ca 0xfb41f0835f07d2)) (q (w 0x5dc3f9899b1416 0x151c0db83430ffa 0x18c43208a6b101e 0x1234223499b8a86) (w 0xddc191866114d3 0x1b0c52a87bd0e86 0x1e6c3ce81930d82 0x9441ff8a7303b2))))) (q (q (q (q (w 0xc8c147844a94e7 0x1d1c2f7837714aa 0x1bf436186c70f3a 0x188c3218a730df2) (w 0x20541a183e90d26 0x1b0e408825107fe 0x1b0c363ca0b14ad 0x203c0db86950d36)) (q (w 0x8e43fd86411006 0x1740c6829f039e 0x1b1e40786c68d87 0x1f343afc7b50ebd) (w 0x277c539c45b14ab 0x1314501860f0c2a 0x20141af86c69407 0x266c36188171406))) (q (q (w 0x150c0db86310686 0x1b0e53585450a8e 0x198a363c7b50e85 0x1a224cdc72314ca) (w 0x1ed438e4a658ca2 0x1a0c149871d8f9a 0x29de4bf87f494d7 0x1ad253cc0710fa9)) (q (w 0x29ee00587050f66 0x14a4296821d0b69 0xb7e16f820494fb 0xb7a37cc7b50df1) (w 0x260c27c42df85b2 0x29fe2ca84911307 0x2a0636087bd0cc9 0x29f23b9c7730cc9)))) (q (q (q (w 0x9b41404a83867e 0x2a1e305851c950b 0x14a2544c4c508b5 0x9b41494a8b8b56) (w 0xb6c1718204951b 0x2a3e0cd851e85c7 0x1eea35ec6bf0d79 0x1dd43b146bf92f2)) (q (w 0x762549c7211523 0xbe45464a958336 0x2a6617c8a6a952f 0x29aa54dc6450cc9) (w 0x2a7632284cb0606 0x17fa54fc7bb0cc9 0x1182550c607042e 0x18c43204aa39526))) (q (q (w 0x16da553c543154b 0x73a550c5ff1542 0x1182118c23103c6 0x2a4c14b4aa9821e) (w 0x43c13684611557 0x2abe2cb8662955b 0x1bf43a3c7750e8d 0x2ace0ee837f1563)) (q (w 0x198a55ac25107fe 0x1b243724ab78bca 0x1adc35a800a8dcb 0x1ade36589ee8d6b) (w 0x6ba4f7c43914c5 0x1b2437f4a63807a 0x1c8e36487228dff 0x1b2438b4ab98526))))))) (q (q (q (q (q (q (w 0x29ee53d81f09577 0xa4a382c70503e1 0x182c28d4abd8c26 0x1d3e3a783a0957f) (w 0x2b0616e82d70409 0x24ea3cfc7a10f3d 0x256a561c9390d2a 0x2572562c6950d36)) (q (w 0x2b1656289630d42 0x1b82563c6250521 0x1d02564c7110f7e 0x94454a4acb8ef6) (w 0x2b3e3bd86f6959b 0x1ccc2f786c90f49 0x26e018809a8d93 0x1b8c3a2c7a10e89))) (q (q (w 0x2b462d6852a8dc7 0x1a0a569c1090531 0x1abc0054ad58c1e 0x1e8437d46af8d62) (w 0x2b5e555845e8d63 0xa6256cc10f04da 0x19443454adb85ee 0x8c60c6823095bb)) (q (w 0x36456fc48d0891 0x1b0e0be86c295c3 0x2b8e22f8615052d 0x2b8a572c33f0a59) (w 0x76a3adc7190eb6 0x28f41b34ae38336 0x28f602e818d063a 0xa0c573c60f0cc9)))) (q (q (q (w 0x1b0636087110f7a 0x1ef651e83591415 0x1cac36587191519 0x28f619f844e8d97) (w 0x2ba645084c51165 0x210a575ca8f1275 0xb443334aed82be 0xd7c3344aef8b1e)) (q (w 0x7f44668a031176 0x232c46281cf0d2a 0x6dc32082a10546 0xc741a18631031a) (w 0x1b0c2a2854300ba 0x2bc604180ba8cd3 0x2a62579c0711569 0x1f2437a4af584da))) (q (q (w 0x291238cc71915ef 0x6341af86410546 0x150c02e831d0c62 0x19a413e86c30a8a) (w 0xd0c5018a428cd3 0x2822334c669036e 0xbdc42e4a45886e 0x2bee0b5885c95f3)) (q (w 0x18c433486410d2a 0x5ac42d46698a86 0x216a334c66915fb 0xbdc5464aff822e) (w 0x2c0e2c786609603 0x19a432281b715e9 0x2c1e5248914960b 0x293e18e835f149d))))) (q (q (q (q (w 0x174318818d1096 0x12f42628b070d86 0x2bd2582c631160a 0x290c32281b7098a) (w 0xd7c2198a4695eb 0xa8c0e781fd15ea 0x17418e8631031a 0x197436184f30a8a)) (q (w 0x291e582827d0cd2 0xaf615f82bd0c59 0x2a72523c855148d 0x291c33481b704da) (w 0x27c5784a4795f6 0x2c1615a82e695eb 0x2c1e14d8a9308bd 0x1f64584c0610181))) (q (q (w 0xd9c1f08af3156a 0x215c18e834306da 0x2c2c4b888489617 0x7cc0ff82391082) (w 0x6dc1518231039e 0x13cc02e8631031a 0x2c2e523869b0d86 0xa8c585823b039d)) (q (w 0x5ac361805d031a 0x198c3d087c29617 0x296c566860f0df6 0x1a4a37dc58f059a) (w 0x8e45278a2d145e 0x10cc15181cf03fe 0x17418e8631031a 0x19a432e84f30a8e)))) (q (q (q (w 0x2c2c2a3c35f0d86 0x9ac54e4693948e 0x233451788430c5a 0x23142198547149e) (w 0x6340db835f0542 0x151402e831d0c62 0x19a432e86c309e6 0x2c243ef45478d26)) (q (w 0x22e41f08af3156a 0xd0c0db897106ce 0x2314279805d063a 0x280c466869b118e) (w 0x73c0f9823b0472 0xa8c4e282311176 0x18c40c681b70542 0x1a4c361805d0686))) (q (q (w 0x7dc176423b8a8e 0x27d42f442e985d2 0x8ec32042ed8cfe 0x247a11dc5430c62) (w 0x198c2c6858f0a56 0xb343ad87c90f76 0x201c48688bd021e 0x19a64e582828a8f)) (q (w 0x2472349c16310b9 0x11241af842915b2 0x37c41d84ab0f7a 0xd0c0db828301b2) (w 0x1a8c4b182cd12ae 0x9b4553823b125a 0x1c6c580885c8d87 0x6dc36187110f7e)))))) (q (q (q (q (q (w 0x25c657c830e8d87 0x64c29683c90a55 0x1cb43df87110502 0x1a8c4b182cd12e2) (w 0xa8c459825104da 0x14aa388c6a712ba 0x1c442da8a7d14c6 0x22cc0f986fb1276)) (q (w 0x6340db82a3039e 0x1a8c4b1895700ba 0x205c13e86a712ba 0x24b42a285430d86) (w 0x113a361caa70476 0x12ac41d47118646 0xfa41f0850292e3 0x20ec3de89f58956))) (q (q (w 0xa8440b895702de 0x8ec49686c3119a 0x1ef62c685e88d87 0x213417b86cb061d) (w 0x24ac0db88bd059a 0x1a54150892704a2 0x1b0c34e823b0d36 0x58c42646cb954e)) (q (w 0x1b2c517c807145b 0x2a9c361869d0476 0x291e085884c8d97 0x112a527c2f71099) (w 0x1b2c5104a638866 0x8ec55386c30d3a 0x18340c985469443 0xb341368ad90502)))) (q (q (q (w 0x1d6c3e4870f117a 0xa7c4868807021e 0x150c1a181b71442 0x24ac34d89270a8a) (w 0x1a7436588a30d2a 0x150e11d8aa70d86 0x1516415815f1099 0xd7c34e89251416)) (q (w 0x2a9c361854306b2 0x1f243bc45438476 0x1b0e309851c8a8f 0x1c5c3be86cb850a) (w 0x1f143e087350f6a 0x1d6e03981dc8e2f 0x1182505ca270bd1 0x14da510c34909aa))) (q (q (w 0x19fa513c45f0c22 0x151c3e34aa78b76 0x1f1e3da87cc8a8f 0x18c42ab85130a9d) (w 0x2bce2ec820495b3 0x198c51cca390ef9 0x2c2626f846695f3 0x2c2e21c84db08cd)) (q (w 0x1f8a586c43308d9 0x177a036c07300da 0x86c0ad4b0f87d6 0x2c4e308853a9623) (w 0x1e724ffc31d13fd 0x1e242f4879d8f6a 0xc0426689fc962b 0xf541dc859705fe))))) (q (q (q (q (w 0x17b42f486810cfe 0x1f243da87990f9a 0x6fc29e87850f12 0x17b21eac5bb0c8a) (w 0x2c5429c4b178f32 0x2c6626a896a962b 0x1d8414d861508c5 0x25cc2f4429b8e3e)) (q (w 0x1dd43c6853a9637 0x14da3b1c7630c26 0x1d8c5834b1d8c16 0x135414d476388be) (w 0x142a14dc303022e 0x1ed43be4b078822 0x240c2b8894a8efb 0xdce1b985ec9207))) (q (q (w 0x1e2258fc58d0ce9 0x1d8422d47c78f8e 0x1e2e3d0878a9643 0x1422591c40b0a11) (w 0x1412592c40b09be 0x2bdc3c24b27893e 0x2bde2c786628f0b 0x6dc2dc83430aa5)) (q (w 0x2cae1fb850a9653 0x216a596c5b90d11 0x2cbe48d896309aa 0x112a3bfc7a10efd) (w 0x1e743a14b318066 0x1c420083810bde 0x1e76589845e8e87 0x147a599c4a90cf5)))) (q (q (q (w 0x167c33a4b358646 0x2ce6029854e966f 0x17ba59dc0f70895 0x1a0259ec6611362) (w 0x18843454b3f8f96 0x2d0e2198b3a9683 0x2a5a2c3c50a15 0x136c23446bd8d7a)) (q (w 0x2d263228b3c968f 0x1d8a5a5c4e108d1 0x45c42b47638692 0x2d3e0fe82ea969b) (w 0xe5a5a8c50f0a71 0x340914b5386ba 0x18742244123801e 0x94412787ea96ab))) (q (q (w 0x1cce39a873296af 0x56a5acc4010bdd 0x143c29d4b5b806a 0x190c33c4b5d8692) (w 0x14402a80b896bf 0x2d8e3e3868496c3 0x11223c4c7b50f11 0x12f42824b658952)) (q (w 0x2da6289854896cf 0x1a025b5c5230ce5 0xb444174b6d8c8a 0xbbc3464b6f928a) (w 0x183c321829516e3 0x1a3c30c869096e7 0x1a4626a89688d1f 0x2dd601a821b0361)))))))) (q (q (q (q (q (q (q (w 0x2dd24bac03712e9 0x63c13d4b758316 0x196e2c5865a84f7 0xdaa2f0c5870bc1) (w 0x161c2ee436b863a 0xda618e83688bbb 0xd9a28ac3210a29 0xc6c1a04367863a)) (q (w 0x73e0c681ce8683 0x16ca2efc5870bbd 0x16142da45b38b0a 0x16de2c285b68b6b) (w 0x6ba0d8c18b0361 0x62c0d941af8316 0x6d60c581b48367 0x2c3a5bbc6330c81))) (q (q (w 0x15f42ce4b0f8b0e 0x71e0c281c68b3b 0xcaa218c3170861 0xc541a8432b8626) (w 0xca6189832886a3 0x17222e5c57f0b95 0x160428845c98afe 0x68e0c181a28a23)) (q (w 0x28820d2c1830349 0x45c56d4a218216 0x26361d7898c96f3 0x29b21ecc4d107b1) (w 0x94c3a14a6d875e 0x26160c189848e87 0x2a35cc6b90015 0x1c040f8400b8d66)))) (q (q (q (w 0x7c638181f08d67 0xac2117c70b045d 0x1c9c15847018e4a 0xac639482b08e07) (w 0xe82385c74b0741 0x1d441d047258e9a 0x1ca63a983a08e4f 0xf7a1d0c7550741)) (q (w 0x1d6421843df8eae 0x14463bb85108863 0x185a3a5c7a90c2d 0x1ec430b474d8f56) (w 0x1d4e3d786168ea3 0x1c0230bc7ad0c2d 0x1f241ef47018f92 0x1c0e3df870287bf))) (q (q (w 0x8ba3a5c7bf0e95 0x1ed43a6422f8f42 0x1b563ba86d48e9b 0x1aca158c7350561) (w 0x1edc38546b38f6e 0x2e3dc800a8e17 0x1c920f8c7b903e1 0x1ecc37547258f72)) (q (w 0x1bc63d986f08dd7 0x1cf239ac7b30e6d 0x1ecc28847378f66 0x1c9e3ca87268a23) (w 0x1b62366c76f0d99 0x1dbc39c46d98ede 0x1cf63b7876a8e73 0x1ca235cc76f0d71))))) (q (q (q (q (w 0xea400f47298ede 0xc7e18f801e8753 0x7a18dc31b003d 0x239c00f475590d2) (w 0xc46188801e8eaf 0x7a18ec31d003d 0xe9400f43218642 0xebe1d7801e874b)) (q (w 0x7a3acc89d003d 0x234400f476b91ba 0x1dd6479801e8edf 0x7a3bbc8f7003d) (w 0x235400f479591d6 0x1ea6470801e8f43 0x7a3d5c801003d 0x22dc00f47ad91b2))) (q (q (w 0x7e412801e8f5f 0xec200ec01d0761 0x4c1d847b190da 0x6600c83b08027) (w 0x14521d8c8870f61 0x6043aa45158322 0x1d5644287568303 0xc82188c86b0621)) (q (w 0x62428843218322 0x1d5e43087588a23 0x1dba3acc87d0ed5 0x224c3ba476b90e2) (w 0x1dd644b87768edf 0x1e823bbc88b0f29 0x22043d4479590ea 0x1ea63fc87aa8f43)))) (q (q (q (w 0x1eba3d5c8790f59 0x207400f47ad90ca 0x1ebe1d3898c803f 0x1b2a3d8c61914d9) (w 0x4c18f46cb8336 0x262c2e987b38032 0x66c29047b5886e 0x66c50282808f6f)) (q (w 0x1ed427187b28f73 0x10dc21a85850b4a 0x1ece2548449133e 0x1ed616582cd1071) (w 0x1efe138826f14f5 0x106c2b383330731 0x283c3bd87b88f93 0x6400e88ee8f73))) (q (q (w 0xa02400c94f0026 0x1f0455d877d0d86 0x66c2c786630f8a 0xbdc08b82948d87) (w 0x21a63918294904b 0x138c00c486d8fa6 0x88433b487189ba 0x188c44ec5b3110f)) (q (w 0x112422788b78792 0x268a468c4a9133e 0x3d43ab48d58606 0x163c5ac48d981d6) (w 0x15d41cb48dd84aa 0xd2446048e18836 0x8fc18248e79172 0x23ae3288a650d1a)))))) (q (q (q (q (q (w 0x1184216834b0d69 0x133c39448f388ba 0x16ec46044cf89a6 0x9b441244d3918e) (w 0xb34168882091ef 0x227644e8672931b 0x2816271840b0a01 0x2272536c2f71091)) (q (w 0x268a5acc4470792 0xbdc5bdc26d0cd2 0x1c543bf851c96fb 0x1b0c140860b16ff) (w 0x19ea5c0c58f0336 0x12dc33b4b83896e 0x1b0c3078b80970b 0x2e061ff83808d87))) (q (q (w 0x29ea5c3c21d0b65 0x1a320e0c1bb0382 0x41435a4b898ca2 0x16ec0df85389717) (w 0x130450c4b8d8a1e 0x16cc31286788983 0x2dd405080a30522 0x6fc5a84a1982b6)) (q (w 0x15f42bf85e8971f 0x6140c181d89723 0x2e5613a82949727 0xf342d94105820a) (w 0x2e662728800972f 0x11225cdc6550ced 0x2e7e25b8b9d81fa 0xc425d0c1bf0a75)))) (q (q (q (w 0xe425d1c0ef01fe 0xf3433b4ba586ae 0x2ea61a98976974f 0x11225d5c4b313b5) (w 0x16ec29b4bad81fe 0xa4a5d8c50f175f 0x6f414b4bb38c1e 0x4c00c8774976b)) (q (w 0x147443d4bb792ae 0x2e2a5dcc1830312 0x42414a410d821a 0x26564d489949717) (w 0x23c45ddc58f0a35 0x2ef6189831911b6 0x15f42c1866312a1 0x2f063228af6977f))) (q (q (w 0xd025e1c0d90891 0x56c22683cb006e 0x160c3304bc581fa 0x2f262198b9c978f) (w 0x1cea5e5c0d90895 0x29925e6c3290d7a 0x160428e4bcf8d2e 0x2f4e309853a97a3)) (q (w 0x76a5e3c57d178d 0x14ea5eac1850306 0x8945a840498092 0x11c0244bd78452) (w 0x2f66287851a8093 0x2f6e14886250ced 0x2f762c1857f0cfd 0x198a5e8c57d17a1))))) (q (q (q (q (w 0xf418d4bdf957e 0x2f8e01481da97c3 0x4c00e80190eb1 0x67403381de97cb) (w 0x2fa621989d497cf 0x1a025f0c18b17c1 0x174c532464d8c9a 0x2fb600e831c97d7)) (q (w 0x7400980190f29 0x7441554bef922a 0x26564be899497e3 0x111a5f9c78503b9) (w 0xc9c1be4bf58c46 0x28e651c851a97ef 0x143c5c783d70a75 0x16e433f43d7837e))) (q (q (w 0x101c209880097f3 0x25fe38e897e97f7 0x112422583c70681 0x2ffe00780ef17fb) (w 0x11ac233805b0242 0x482600c6330866 0x300e235846700b6 0xf1c602c0130681)) (q (w 0x1e3a603c4490896 0x1adc37a4c098e46 0x302e567851e8d6f 0x2ede4ab801d176d) (w 0x2dda606c2f7109d 0x1a6c5bb4c0f8ab6 0x277634a89dc9823 0x153a609c58f0bdd)))) (q (q (q (w 0x7a238c4710c4e 0x260a60ac0fd01fe 0xd6c5f64c178c8a 0x643bb4bed86a6) (w 0xa5260cc94b003a 0x26ba60dc72b12fa 0xcc41cc4c1d8866 0x307e32386608663)) (q (w 0x3052610c07b072d 0xbe44ca4c1581de 0x152411e81ce932b 0x107c1cb4c238a9e) (w 0x109a613c07b184b 0x1452614c397141a 0x3bc2254c2b8b12 0x30be11f85dc985b))) (q (q (w 0x2c7a5d3cba713b9 0x302414c4b1f8582 0x196e23f865a9863 0x14745a881d30bd1) (w 0x10ec18f4c338f3e 0x30de322867e986b 0x269261cc5d31541 0x190261dc5a50966)) (q (w 0x30fe3178c3d8d36 0x31065ba862b0521 0x177a4e3c62f138d 0x166428d4c4387ca) (w 0x1bc40e34c45864a 0xbdc14a46f18e0a 0xf241a04c478212 0x312e0e581ec9893))))))) (q (q (q (q (q (q (w 0xa4a025c04b06a1 0x233a1a8c2f50386 0x313618a831306ee 0x313e060802d017d) (w 0x2b6a628c4e508cd 0x150c2a54adb8212 0x18bc33e854918a7 0x315e166866298ab)) (q (w 0x15062a083eb06d1 0x126c06480130639 0x16c223844b094e 0x316e19981b098b3) (w 0x1f2a62ec4050a11 0x19141764c5f8e96 0x177434542ed8b76 0x260457b4c618c5e))) (q (q (w 0xfa41b54c638f96 0x163c3228a0a98cb 0x319e35286729417 0x19ca634c4a9089d) (w 0x148c44e4c6b8b3e 0x31be2c78bde98db 0x2ce2638c5410d11 0xb346374b3980a2)) (q (w 0x31ce306845c98df 0xb342c78a390ccd 0x191454087ca9473 0x31d602987569503) (w 0xda263bc07f063d 0x31e6236846b07d2 0x14da63dc6330876 0x1a121a3c5bd068e)))) (q (q (q (w 0x14940d84c7d8b76 0xcd462d4c7f807a 0x32064fb853c98b7 0x14aa641cb1312c9) (w 0x2d222d1c5a30352 0x8ec2a54c858b1e 0x144c295423b8a92 0x155c2898528990f)) (q (w 0x316e62d844e9913 0x322e07f80ef0ead 0x8ea646c7c70a71 0x323e31885570a26) (w 0x17041a283d907bd 0x14da1a2c9a912f2 0x143c5dd43d99392 0x2eee4e4853a87bf))) (q (q (w 0x111a648c359071d 0x18bc5c44c938866 0x325e1998446992b 0x289e4bc8a15144d) (w 0x1a0264cc41b0c11 0x143c28e4c9b8f8e 0x327e20d8508993b 0x32860c281870525)) (q (w 0x18b2651c10f08bd 0xb343614ca58a26 0x111c01d8448994f 0x32ae5d184489953) (w 0x1354656c99708c5 0x11240658310995f 0x32c624084871952 0x32ce26282f9132d))))) (q (q (q (q (w 0x328c087869511ea 0x226a65ac315062e 0x156c2b988df1742 0xc541bb83ff11d2) (w 0x1e2c3a283190626 0xc3c55b8680996f 0x1e9c39687cb0f76 0xc5c13682cd0e96)) (q (w 0x2ade17c86450632 0x140265cc3031089 0xcd42274cbb8836 0x4244224cbd81f6) (w 0x191447a863716e6 0x32fe165882296e7 0x1522660c16b1089 0x330e31a85d706aa))) (q (q (w 0x331631a85cd0d11 0x9b416687a7153d 0x264254fc319062e 0x10142814cc7814a) (w 0xc546574cc989be 0x1a3a657c117062e 0x33362e98ccb89c6 0x333e00e80130621)) (q (w 0xcdc1c84cd18816 0x335631c846c99a7 0x335e18c8313151d 0x275266cc21d035d) (w 0xc545d049d58c72 0x105c6684cdb8632 0x3376199844a99a3 0x328a66fc4b70cf1)))) (q (q (q (w 0x2ebc46f4ce192f2 0x21a64348764975f 0x19da671cabb0505 0x1a5425b898f931e) (w 0x265a672c13d0ca2 0xc540878a89098a 0x12dc09e4ce7862e 0x339c46984331952)) (q (w 0x339447a82f90622 0x32a4311898e99cb 0x263e18886a30952 0x226c22f87b90eb9) (w 0xa8c1608103116a 0xc540ad81350542 0xdc46d8313062e 0x113c469833f0066))) (q (q (w 0x4f407a84b71402 0x263c46b8ce50ffe 0x157c46f498f8622 0xc5c32187a699cb) (w 0xb409a4ce78632 0x263a016c0f102b6 0x14224c7c8ed1962 0x2aec3c14ce9881a)) (q (w 0x11ac1f4846c99d7 0x33be319846a99db 0x30fa678c4a911ad 0x33046784cf38ae2) (w 0x35606580d50892 0x33c63d3870f0505 0x2e2a67ac4b31401 0x1c8c4d14b8b84da)))))) (q (q (q (q (q (w 0x325267bc4630eca 0x157c5524c958d2a 0x35606a898e99f3 0x263e22483c70895) (w 0x147a67dcc3f11e9 0x1ffa67ec7150efe 0xd7c4bb4cff82fa 0x330666088d69a03)) (q (w 0x2c02681cbbd11d1 0xa8444d88b5037e 0x23946684d058546 0x1a32683c50919a3) (w 0x277a684c2bf0572 0x33442814d0b8c8a 0x2adc54f88e9091a 0x343632282a1116a))) (q (q (w 0x234c17b811719ed 0xc5c18a84e1108a 0x317c6854cf7897a 0x12f467b88f50c8a) (w 0x317e1368319062e 0x1d2c187864316e1 0x336c3c787870e66 0x236c320855711be)) (q (w 0x341c47482510d86 0x343447a862f0d3a 0x22d413682cd18be 0xc5c15182a11136) (w 0x1f1c29b4b718632 0xc6418a85bb1312 0x23c46588b709a0f 0x3564768cc101aa)))) (q (q (q (w 0x19025b8ccd71135 0x34363188cb18ab6 0x2a92687c4ab1045 0x12342814d118aae) (w 0x1f0c2f7866107ee 0x2ef43bd877f0f36 0x344e47888db0b1e 0x1ffc68ac1631089)) (q (w 0x118a06ac0d51a2f 0x346618b8315021e 0x1d4a68dc3031715 0x191418c831704da) (w 0x3476253844e8ea7 0x1a7468fc62f0c81 0x340e2ab8d029a43 0x16e429b88df0b9a))) (q (q (w 0xa5432182ef0d16 0x1c8c3bd874b0f16 0xc543b2875d0ec2 0x348e3178319062e) (w 0x34965de8a1719b5 0xc540878d231945 0x190c5964d23862e 0xc5450a87a70a6e)) (q (w 0x1d2a596c319062e 0x1e3c3c3872316e6 0x2ef42b6889b19b6 0xc6418b8b2d0ef2) (w 0x348c46984e10c5e 0x1a7445a826d11e2 0x12ac5004b738ffe 0x348e06c80df1046))))) (q (q (q (q (w 0x33865de8ce10ef1 0x94466d81bf17e5 0x15942ab88e911be 0x1c8c56d88449a4f) (w 0x34a666d81bf0f1e 0x11aa695c43308cd 0x50a696c46700b6 0x15ac2af8515057a)) (q (w 0x18cc6968485002a 0x237c2ad8d029a5f 0x1cfc3bd8a1519b6 0x233c039837d0e82) (w 0x239418a84331a5e 0x50a681c0d50626 0x10cc69682bd090a 0x34c628a8633002a))) (q (q (w 0x340c44d856d0ac2 0x4f2681c0d511ca 0xd8400c898f01e6 0x10cc696846d090a) (w 0x239468187ff023e 0x340e31980d5002a 0x50419c85150579 0x33d425980f3088e)) (q (w 0x11b41b283610032 0x34b42428015023e 0x35215ec6330866 0x349a698c8e51a62) (w 0x34c42b6889b00e6 0x1ffc2198d2f119e 0x239406a8d03057a 0x349e1e485b2857b)))) (q (q (q (w 0xafc25b8cdf088e 0x50c09e81f7056a 0x121415e855b0aae 0x35400a84331a5a) (w 0x11a215ecd030c66 0x10cc6964d0386c2 0x2cb447a4d2f8c66 0x1e3c06c8ce2965b)) (q (w 0xb3400c8cdb131e 0x11b445a836104da 0x18cc472811f0542 0x235a698cd170866) (w 0x22d262fcc5f02fa 0x317e62f8d33853e 0x226c62f82a30ffd 0x317e69784851a62))) (q (q (w 0x16ec17c8b630a6d 0x1a8434a88e911ea 0xc6418a86411a63 0x341a69ac4bd0c66) (w 0xc546984d3785f2 0x34d44784d318632 0xaf406a8d2f18be 0x7341f785de98bf)) (q (w 0x6269ac54f0a92 0x11b423483e30872 0x1643198397141a 0x1a9c3204a0d80a2) (w 0x345a69dc6331a73 0x18cc313846d023e 0x34ec69a4d3d86ca 0x153c02c8b4b08d2))))))))) (q (q (q (q (q (q (q (q (w 0x2c3269fc63306ca 0x167c2954d418c66 0x153c02c8d409a87 0x317c46f83651a7a) (w 0xaf631980d5057a 0xc1262fc05908d9 0x1224344868d0bb2 0x35400a8d090286)) (q (w 0x1f82244c69d0c62 0x12bc285841902ce 0x12144388845027a 0x122434e801511ca) (w 0x329c45a448981aa 0x342615182a11136 0x236c6848ce10ffd 0x33864788317062a))) (q (q (w 0x14b469ec5af035d 0x12262448cc09a83 0x157c4678cb71641 0x22d2590c317062a) (w 0x2dc445a47538ea6 0x323c15082a311b6 0x1a1408785b90ffe 0x1dec3e882f9132e)) (q (w 0x2a24262875d1522 0x32de18b831516e3 0x328a660c2a11a2d 0x1cc6a2c37d12f6) (w 0xa7c150889b0ffe 0x351e1898317062a 0x2adc6a4ccc11169 0x1a8c35388f111d2)))) (q (q (q (w 0x32de47a8cb711ae 0x19043bc85571779 0xc5c47886450f4e 0x352e13686310632) (w 0x16cc0fb84b70281 0x19dc33a8481079a 0x2aec67382810582 0x66c54787830ef2)) (q (w 0x15842ab889b11b6 0x18c418c83130c82 0x351c45a8d4b04da 0x32c447441418bc6) (w 0x32dc67c88cf0282 0x35400a848911ea 0x50631882bd11a6 0x34da244c77f1779))) (q (q (w 0x23d447888e90c8a 0x32c634e86a30d4e 0x187433b828d16c9 0x32de25486410c32) (w 0x1902145c28b0a55 0x267c634861d0a46 0xf8c20b801899cf 0x34de282850b090a)) (q (w 0x5424084ab0279 0xae4630413d91ae 0x50c27881fd057e 0x142c69b848507c6) (w 0x32c409e80150a0a 0x4f646f88d711ca 0xae63448c2f0d19 0x1c8c52942bf8c5e))))) (q (q (q (q (w 0x14fc3078c2f8f1e 0xc6418a85bb1a0e 0x226a630c2f9037e 0x15c42bb88e91a4a) (w 0x4f406a4d078ad6 0x336a06ac141057a 0x118c3b0813d8f16 0x45c18a8317098e)) (q (w 0xa7c47b88b49a4b 0x1d943918d251136 0x211408b84c708c6 0xaf44698317062a) (w 0x35606a814111be 0x23d40a0c4c51a15 0x23c45448a550d36 0xc5434d86a111ea))) (q (q (w 0xa8c67f42bd862e 0x349613682829513 0x313269bc0d90505 0x2eaa6a5c8cf07fe) (w 0x275446f4d4d8866 0x35460798a089a9f 0x101c1cc4d538866 0x121c24084489aab)) (q (w 0x18643118d2c890f 0x12162428a249aaf 0x334206ac0d511d9 0xccc2274a258032) (w 0x35a6acc0f719a3 0x47407482790876 0x356e270850081d3 0x333a6aec4370891)))) (q (q (q (w 0x23945124ccf8032 0x23946674a258816 0x340e08f8d02999f 0x33726afc2230b69) (w 0x137c6674d61886e 0x195c2454d6389b6 0x191454f4d6589ba 0x45c52e88d4953f)) (q (w 0x29761e0850a91ab 0xf1422386230ce5 0x10d450e4d678782 0x22d250ecd67199e) (w 0x23a455b8d698542 0x1a8c35388f511e2 0x2adc4744d6b8d3a 0x1a8c35388f511e2))) (q (q (w 0x22d42858d6d8d3a 0x2ec26b7c4a70542 0x236c474871f0f16 0x15b42b98b8b11be) (w 0x18cc32088450ac2 0x23d417c8d6d062a 0x43c4344b8b99ee 0xa92434c26d1a32)) (q (w 0xbe443488d31716 0x1ffc13e8cf711ea 0x142a434c4bd11da 0x35bc68b4b8b894e) (w 0x93412886f099ef 0x1e00388e310ce 0x23b2378c2cf155d 0x336c46f4aaf99ee)))))) (q (q (q (q (q (w 0x5bc3ff4cf78ab6 0x358c2808d0f0542 0x157c4678d4711a6 0x343e50a8cdb11be) (w 0x32fc6b7c4ab0a15 0x66c3c18abb0502 0x343c45a826d151e 0x336c46f855711b6)) (q (w 0x2abc47683190626 0x2ec45964d0f942a 0x236c1368869165b 0x15842b688b511be) (w 0x343c44d82a3053e 0x343e50a88ed062a 0x18bc3188baf11e9 0x23b418c83151a1e))) (q (q (w 0xbe414a4baf942a 0x43c6b8c26d1a1f 0xa7c3ff88b51ae7 0x14fc0df889b0546) (w 0x23d446988df0b76 0xc5431786330c62 0x2ebc320853f8632 0x2ebe476897d142a)) (q (w 0x14fa6bacaa511d9 0x1d443a587230f0e 0x9b418c83170c8a 0xc6418a85368a7f) (w 0x343a6bbcd7511be 0x35e615187ff021e 0x35e46bdcc611135 0x9b46bb878f0e46)))) (q (q (q (w 0x23b4320863311a6 0x35de6ba88df0b76 0x35ee45a829f1af5 0x35d446f88ed1aee) (w 0x35d431788f49aeb 0x35de4768d758c82 0xa7c3ff8d291135 0x2c044224d298542)) (q (w 0x336c3c78723116a 0x35f64768d29037e 0x2dcc32884a91139 0x35f444d82a30ada) (w 0x178c55788f51a52 0x32fa5b9c8ed1aee 0x14045de82830962 0x1ffc46988691a46))) (q (q (w 0x1c3c151856d1af2 0x1c8c4768baf0ef2 0x2dcc2dd85370f1e 0x9b418c83151aee) (w 0x6fc65c8a8c997f 0x1e3c3918cbf1136 0xc545b985bb0a6e 0x2dcc4768d7b0632)) (q (w 0x234c6b18c0096e7 0x2a3c45a8d470542 0x158446788db1136 0x2dcc46f855f0aae) (w 0xc4c5d787791aee 0x2dce55788ed0632 0x235647a88d51089 0x12f418b831509ba))))) (q (q (q (q (w 0x333c27188d4975f 0x12f418b8315175e 0x33ea46acd6311a6 0x1e2c14c8cf705f2) (w 0x34643b287610e46 0x226c3ff81bf021e 0x235445a829f0542 0x235625e8d6311a6)) (q (w 0x23c454fca9f11e9 0x23b424684a9187e 0x285c5474c01916a 0x15cc46d889b19b6) (w 0x34a445a8c010aca 0xc6418988d50a02 0x2dcc4748d0d11be 0x16d246ac8ed155e))) (q (q (w 0x35b46a44aaf8442 0x122a46ac8ed11aa 0x1d4c47a4b738936 0x1d1c21a8d651956) (w 0x354189831506f2 0x23541fb80730936 0x300621c8d2c8ea7 0x234c651897b06f1)) (q (w 0xc5403987531802 0x23541fb8313062e 0x22d46b6850486f3 0x23b424d8435137a) (w 0xde646783790ffe 0x19023a9cd0719c9 0x345c32e87531ad6 0x237a1bcc8ed06f2)))) (q (q (q (w 0x77466d81b70aa6 0x1d2439f86ff142a 0x1f84129807106f6 0xf941f088e9119e) (w 0x333c5128405081a 0xfdc189831506f2 0x2b645de437991aa 0x77466d81b711be)) (q (w 0x1cfc37f877b142a 0x1c41bd87490e82 0x23a446787e104a6 0x2894202840d07c2) (w 0xfdc1898315199e 0x189c5b9497b8cba 0x25ec06a83790c42 0x2dca1bcc8ed11aa))) (q (q (w 0xde406a86190c3a 0xde646a88ed12f6 0x2b642a986211139 0x77466d81b711be) (w 0x1d2439f86ff142a 0x1f84129807106f6 0xf941f088e9119e 0x333c5128405081a)) (q (w 0x1a8c1fb8313062a 0x25ec1d58a1c92f7 0x1a8c46a80d50952 0x25ee476837911e2) (w 0x16ec66d89f70bd5 0x103447487e104a6 0x122c2c68ccf144a 0x1a8c1fb80d50ce6))))))) (q (q (q (q (q (q (w 0x1c45f945eb91da 0x233c3f0825319b6 0x2894202840d11d2 0x6fc2f5849d199e) (w 0x18bc31888f511be 0x23c44bd86190c3a 0x94e46a88ed06f2 0x23d44228303195d)) (q (w 0xf8c4698ccf09ba 0x94e46a82531ac6 0xde614f8baf1169 0x19022f5cd6311a6) (w 0x25ee47686a70ae6 0x2adc478849d1139 0x23a41d582bf11ea 0x194c2448616943b))) (q (q (w 0x15842b68a1d0c86 0xa7c45a826d0c82 0x25ec4748319062e 0x94c44d88ed0bd6) (w 0x17ae6b68d328913 0x94c44d88ed0912 0x1cfc50a8b2c8913 0x1ffc136806f06f6)) (q (w 0xc5414f82a3116a 0x237c2b688db0626 0x1f842f586410ac2 0xf8c20688e9119e) (w 0x12246678a25080a 0x226c46a83f711da 0x1d1c626406f84a6 0x14dc2f5c78d0913)))) (q (q (q (w 0xc6418a836d0c2f 0x237c31788f50b76 0x1274478497b8c62 0x22d4667853f0916) (w 0x25ec467829f080a 0x226c46a83f701aa 0x23d430e861904a6 0x14fe476806f0c5e)) (q (w 0x14fc4748b731449 0x187430c88d501aa 0xde4667453f80de 0x18cc469853f07c6) (w 0x23b4129889b00de 0x21a445a406f91aa 0x94e476829f0546 0x2ef41bcc3c31acd))) (q (q (w 0x285466d88df1912 0xdec3a0873f0ef6 0xc54129889b00e2 0xf041fb88ed0626) (w 0x23a420888cf078a 0x1bc20c87e1082e 0x1bc1e1850511aa 0x3224689425391aa)) (q (w 0x191412a8cb111be 0x1a8c27e88f511e2 0x23a43f082530d3a 0xf0420b83c50832) (w 0x1be47688d500de 0x1e1c3bd8cd71a91 0x226c46f88db19b6 0x94e2bb855f0ad6))))) (q (q (q (q (w 0x233c1ff85eb19b5 0xdee03788d704a6 0x236c54784890f01 0x22d41bd88df0aae) (w 0xffc18c83131982 0x1bc46b8253119e 0x1bc54488d684a7 0x94e129889b06f7)) (q (w 0x234a244c2510bd9 0x94c6ba453f96ee 0x31845b888de84a7 0xc5c18a82a31136) (w 0x19f43568cb50ffe 0x94c03788d70bc6 0x33c59c83108bd7 0x316c22383990072))) (q (q (w 0x29f410e83cd078a 0x2a241998a611912 0x338428985e311ca 0x1a54317806f11ae) (w 0x17ae12985eb11ea 0x352a3c0c2cd0501 0x235c3b087450bd6 0xc54590845b00de)) (q (w 0x17ae03788d7062e 0x2a243b0813d1135 0x235c18b831508b6 0x4f62f588df00de) (w 0x235c09e84c71089 0x65452f413d80de 0xa0c0bb82f105ea 0x2aec2f5c30f0502)))) (q (q (q (w 0x94462687490e66 0x9b416682a31136 0x34543ff82a1116a 0x2400288e310ce) (w 0x17aa434c06f11ae 0x238c433872b0e1e 0x1bc46b8009000a 0x353a002c2cd04da)) (q (w 0x3374422812f1a0a 0x494002897d0866 0x234c44d82a504a2 0x2a24434827d027a) (w 0x333a004c06f11ae 0x14c469683cd09ca 0x3374223828f1746 0x18cc21983331752))) (q (q (w 0x17ac00488b48bd7 0x21a409e88d30d5a 0x94c2f1806f0cba 0x236c6848cfe8013) (w 0x1d4c03788d70012 0x2922004c65d10d2 0x1ec4272862d01a6 0xd6c66785150622)) (q (w 0x2ea41968333066a 0x24c2198399072e 0x23944358125054a 0x100c3f083f70c66) (w 0x4f446987530d5a 0x235c00483ff119e 0x94c2f1806f0cba 0x285429d45159982)))))) (q (q (q (q (q (w 0x226c12881bf000a 0x22d428a87ff0546 0xc6418a88df1982 0xe5c0488cfe800b) (w 0x233c3a9800506b2 0xfdc20183ff0fc2 0x1bc46b865d0012 0x2752002c13d11a6)) (q (w 0x28342a740098876 0x157c1ac86331846 0x26543bc8cd68807 0x119c46d8103097a) (w 0x100c313851313aa 0xa8c150889b116a 0x23941ac8d150ffe 0x23c434a88f50c66))) (q (q (w 0x4f44698253000a 0x17ae25e8d308a2b 0x237c319843308ce 0x1447882530a2a) (w 0x122a3a9c13d11a6 0x333c32984a10bd6 0x3534219875306a6 0x234c06a851511be)) (q (w 0x94c00288f1027a 0xc542dd861681ab 0x1c529413d8632 0x19342f6860f048e) (w 0x3522003c2f90d02 0xc4c1bd889b151e 0x16e464788db0632 0x26a43a387a3000e)))) (q (q (q (w 0x1dec3a487230e7e 0x4f446f8c4d0e82 0x1bc46b88cf07fe 0x23c434a88f501aa) (w 0x100a002c253000a 0x1a6c54f40078a26 0x1dec5478d6881ab 0x226c18c8cf70f0e)) (q (w 0x23a42b288db0ae6 0x280209ec313000a 0x124c411825381e6 0xa8445a80d5091a) (w 0x1a84478806f11ae 0x234a06ac00511d2 0x1bc46b80d5057a 0x1904002c00511d2))) (q (q (w 0x6fc50140d5827a 0x18c447a88df057b 0x235c18a80d50c5e 0x14fc151889b00de) (w 0x23b468b813d000a 0x1be199838e800b 0x3561a984070ace 0x15ea09ec5d50c01)) (q (w 0xd541cb431383a2 0x124e03f813486f7 0x280228ac36908cd 0xccc649453f81ee) (w 0x17ae21c846a8bab 0x14a230bc6270a51 0x189c39fc52d19b2 0x1d4e20d83988e93))))) (q (q (q (q (w 0x111a3d1c0eb1ac1 0xe9c27647b18952 0x1ffe2718bea8fc3 0xe42411c21b035d) (w 0x102c61c4845810e 0xa5a433c69f0746 0xd9461a48699332 0x233e31c846908d6)) (q (w 0x191452884f714d5 0x8dc2ef44f785f2 0xfac029836a91ab 0x152246dc38f0732) (w 0x11d41d048df8c6a 0x18e45f448e3877e 0x23c601e81ae91d3 0x25ee29585290432))) (q (q (w 0x167c4fc86730c42 0x5ac3ec4a038d42 0x5f453a4a0d82fe 0x6400e87a8943b) (w 0x62512c80f0026 0xa5252fc4050822 0x25e44be810f1332 0x88415982049513)) (q (w 0x306254fc6770ce6 0x9ea590c94b0026 0x238a144c0cd0512 0xa0c33180290d7a) (w 0xa0a471c2810cca 0x10e462847bf8f7e 0x129c4ed4b2d8c6e 0x4645da81a293b7)))) (q (q (q (w 0x1c1c38286b90dd6 0x7cc0fe82e696e3 0x294c38c8b9285cf 0x2dce444889504a2) (w 0x61c0c286a70d3a 0xbe4262843c9747 0x2ef62c7851c975f 0x2e8c5f4c17d10ed)) (q (w 0xa7c42f82a10fee 0x25f456d883c9747 0x9445c98beb8dea 0x2fce0c285711112) (w 0xd0c4448c250fb5 0x14ec5c6824f00c2 0x1ac43c58b9303b6 0x225443f8a530e3e))) (q (q (w 0x2fcc320862f0c62 0x60c0c381851746 0x217c15087f70312 0x1e145c94c19853e) (w 0x22241a482510a76 0x6142ab856510fe 0x61c3c04c258312 0x61454e47818306)) (q (w 0x4d254ec83d030e 0x1c7c35881d700c2 0xa8c42f825114a6 0x30d60c18187030a) (w 0x9443ed808f10bd 0x30d4444408f84aa 0x36454e88910d42 0x75c52c8780953b)))))))) (q (q (q (q (q (q (q (w 0xa84151886310be 0x1840478183030a 0x1a54448869b1112 0x36409a8a9d112a) (w 0x222461a8894811f 0x23c43b86a70d3a 0x1cac187408f81b2 0x30d61508862953b)) (q (w 0x2244351816b10ed 0xa6438d8a0f0f02 0x40c41e818505ee 0x14ea047c08f186a) (w 0x6240c28c358692 0x155c5de887a9873 0x2ee25decc3910fe 0x9442c78b93159e))) (q (q (w 0x15842ab885f10f6 0x2cd659a844c959f 0x302626c4bd08b9 0x275c22e4c518842) (w 0x31861288b9293af 0x2222655c4a90a7d 0x20f2657c86f0ae2 0x1a645b94cb1822e)) (q (w 0x32d60c381850d4a 0x1bd44be8b791079 0x740c04cb9830a 0xf3c23d80130032) (w 0x30c284850b07e2 0x93c3ed842118a2 0x2e4c44480610486 0x220c65c8c6117aa)))) (q (q (q (w 0x21cc14e885f196a 0x1a8c44641819956 0xf3e68f8894853b 0xa76446829d196d) (w 0x1fdc14e8bf31119 0x2fac0ed429d8302 0x61414e886f00e6 0x6060c087f70306)) (q (w 0x217a14ec10f052d 0x6064468181053e 0xa843edc17d0fed 0x2b420c0c18110ee) (w 0x306443d48838352 0x30e44374beb8ad6 0x2fce2ad857110fe 0xa5a60cc2a10fed))) (q (q (w 0x2b7444a4c519962 0x32842dc85bb05de 0x10cc66e4ca18a72 0x32d63138a609963) (w 0x19e20c0c1811119 0x308a65bc58d0582 0x217a65cc63f1a6a 0x1c9c2184cbf98c2)) (q (w 0x26242dd8c8c8863 0x2dca393c189030a 0x61c0c286950d42 0x2d8e5b1853896e7) (w 0x2b3e2ad8acf1111 0x22445678ba30c81 0x1c9a567c6330302 0x2254444864505f2))))) (q (q (q (q (w 0x604448869d0d4e 0x22541a18b4a8e4f 0xa5c529853b0206 0x61c0c2897d142a) (w 0x9446574b4b8312 0x76c5d1cb9300e6 0x1c9c3208b4b0dea 0x60c0c28acf10fe)) (q (w 0x1fdc14f885f0c66 0x1c7434047278542 0x2fa25a5c2f9159f 0x1c9e15087f70e4e) (w 0x20f25f4c72318a1 0x224434e88951632 0xa5c39187d30302 0x21cc15087f7021e))) (q (q (w 0x32360c381850e4e 0xd0c03089e510dd 0x222429d8bd51872 0x1904318887f1312) (w 0x22440c4864505f2 0x1ac414f885f0302 0x1c8c3e9871f0f16 0xa843fb810f052e)) (q (w 0x61c0c2872710e6 0xf3e64683cf191a 0x1ac41e78ba317a9 0x1fdc08782970e3e) (w 0x61414f82a110be 0xf3e3938873030e 0x1c7c3bd878b1779 0x27960c481830e36)))) (q (q (q (w 0x21cc0c3818518a1 0x22444f28ba38e4e 0x21bc39388730302 0x1c8c5d149e597d6) (w 0x156c43f8c390f1e 0x1c9c43989e51112 0xa724f2cbeb10de 0x19fa14ec187030a)) (q (w 0x30625d1c645098a 0x318437a897d053a 0x1c9c439829f10be 0x19142628a98977b) (w 0x61c0c28c3f112a 0x22244f2872710e6 0x22441e78877177a 0xd9a0c0c88d0302))) (q (q (w 0x1c9e2a583cf87d6 0x6044318a0f0f01 0x2ee42c7888893cb 0x2a662b6857310f6) (w 0x2ef60c0878110c5 0x2f560e5835d0a9d 0x2fae4f2871b0539 0x22225f9cbf3187d)) (q (w 0xa8c42f8bf318c2 0x218c54b8895111a 0x1fdc3c386f70302 0x6144f2871b17d6) (w 0x30661e2852897d7 0x225261cc5cd18a9 0x2aec1404c61952e 0xf4411185b2991b)))))) (q (q (q (q (q (w 0x3096612886e995f 0xa1c387897d152d 0x112444a82c101b2 0x186430e862f0cee) (w 0x61435184a90c82 0x22440c088630306 0x12dc40d4cc197d6 0xa0416082cb0cee)) (q (w 0x2254529871b141e 0x61c0c286190c5e 0x22440c088630306 0x1132667c64117d6) (w 0x206c25b8cdf0c46 0x32cc3e98bae99af 0xa7614e810f0e46 0x225266cc0d90e21))) (q (q (w 0x22446678695053a 0xa76660887717d6 0x61452989d30e35 0x6044318183030e) (w 0x225414e87f7011e 0x2fac4488ccf0d2a 0xa742b58c24853b 0x16341918cd693a7)) (q (w 0x147c06c80df0582 0x1dec14282811772 0x2d743c787871576 0x1584437887b10fe) (w 0x61c0c285770ada 0x60443181890306 0xa7614e8beb1122 0xa745dcc2a30fed)))) (q (q (q (w 0x61c0c28be8853b 0x25f45f98c6097d3 0xa0452d870f1112 0x61431186750582) (w 0xa7442f8b73030e 0x16343c78beb1122 0x6245f487830a3a 0x2dce0c088630306)) (q (w 0xa14387897d18a1 0xc8c5b9844b01b2 0x6145f487830a3e 0x218c0c48183030e) (w 0x274c43d4b738302 0xa7614e885f16e6 0x1d2a4e9c3e30a15 0xa744464b738c96))) (q (q (w 0x2fa62ad8c38853b 0x22545f5c2cd09ed 0x1a9c34d889110ee 0x218c0c381850d42) (w 0xdc429d48958302 0x1ac43bf81db0a3e 0x6143878715142a 0x206a5f9c1890306)) (q (w 0x224416580d91412 0x2fcc3c08281050a 0x156c43d886f10fe 0x22545bb85650ae2) (w 0x6044318183030e 0x1e0614e88730866 0x34ec15187db10ed 0x21cc3c0885f0ae6))))) (q (q (q (q (w 0xc8c5e54781853a 0x20f60b1883c8fb7 0x23c650486f9772 0x1c542ab828710fe) (w 0x1ac443d897d142a 0xb2c5c98a5b0dea 0x206c437885f04a2 0x60c0c381851aa2)) (q (w 0x18cc0c088630312 0x21cc21987811112 0x61641e87f7053a 0x61e0c28bbd1121) (w 0x1c543bf8a99197d 0x22244f286f7030e 0x6160c288910f02 0x22441658d511035))) (q (q (w 0x218c0c18bbd050e 0xa7443984330302 0x1c543588b928303 0x23c42f82510302) (w 0x1fdc0c28b770546 0x222414e8873107a 0x474004408f8f02 0x18241f285e08013)) (q (w 0x12cc33941818c02 0x61621989ac8307 0x2d920c3c4210a11 0xf2c1a041898866) (w 0x1e063e38aa6853b 0x1442047c08f1119 0xf446af43198632 0x1fde2198cee8a23)))) (q (q (q (w 0x8ea40dc69f1409 0x18c4652423b8c62 0x1ebe25087ae907b 0x2e9a42fc01518f5) (w 0xeb443348638ca2 0x1ece34f87b2875b 0x13ba1a2c4d10689 0x1542275c4eb0756)) (q (w 0x2ffa277c54d0c36 0x1a54431454d886e 0x218e2b28a028aa3 0x2a3a1a2c3f90689) (w 0x267450348678a1e 0x200a437c4b701fa 0x56a036c06d14f2 0x12453d4873995e))) (q (q (w 0xa0411382ad018a 0x2a3414b81d9050a 0x9b439186ff1576 0xa02113c08f037e) (w 0x2aec11381d90412 0x8260df826d0dfe 0x2f5c11686b703b1 0x1ae2113cb8f037e)) (q (w 0xa5c0158049018a 0x1dec4be82850a3e 0x9b437b86f5141e 0x6fc0cd850f000a) (w 0x8c1424049811e 0x141368abb0412 0xdc41de83288413 0x1e0c28f851d004e))))))) (q (q (q (q (q (q (w 0x1ce402481db0412 0x143c0df853b0e0e 0x15fc0cd826d044e 0x1d42024c08f171e) (w 0xca2113c64f085e 0x10be1de874f0e6a 0x12421782271799 0x14741b883bd0416)) (q (w 0x1410487830a3e 0x7645c7857f07ae 0x6fc29d81db0086 0xa12021c08f0a1e) (w 0x1a6453242098342 0x5640078142844f 0x281a1b8cb750362 0x19ea1dec653094a))) (q (q (w 0x25e443443d78792 0x1074285442f92fa 0x10b4083845e8c9f 0xa1235bc349020f) (w 0xabc149473999fa 0x2af429c42ad855a 0xf42928340855f 0x21a61a485368a4b)) (q (w 0x43c09648778a1e 0x21fe11b8c4290f7 0x1dd2444c93317c9 0x1362446c11f023a) (w 0x117a392c7250eda 0x302414b48918692 0x9d414b489596ba 0x131c48e49e58226)))) (q (q (q (w 0x131442e44cb8996 0x10f2265c4cb1096 0x280e08b84d50606 0x2062502ca8715ed) (w 0x1f5a53cc7d902ea 0x5a653c816102d2 0x18d42a9858715e5 0x29ee1368bea94f3)) (q (w 0x29924e9c9d30a09 0x12c433c4a998d2a 0x1b2e3bd86ca957b 0x9b4579cc1b061d) (w 0x11c08d4b9385f2 0x11a25d3c2950526 0x11a25dcc05900ba 0x2c2a5dec04f00a6))) (q (q (w 0xa62585c63906b2 0x21125e5c303022e 0x133433f4845866a 0x13444fe4bcd8c96) (w 0xc3a5ebc08f099a 0x4a5f2c7c50e66 0x19025f5c419081a 0x2ffe3198bf38d42)) (q (w 0x7021eac08f07a9 0x23c35741c1811e 0x2e047800a8d5f 0x1ad235ec08f0d79) (w 0x23c35c46b5811e 0x1c1e04787068d73 0x1c12384c08f0e11 0x23c3594705811e))))) (q (q (q (q (w 0x7c604781f08d67 0x27f2479c08f11e5 0x23c08649fd811e 0x1efe04787be821b) (w 0x2dc2471c08f11c5 0x3b43ab408f811e 0x306e6a9883496e3 0x2502612cd53105d)) (q (w 0x71a61cc5c10b8a 0x13b2379c6b90de6 0x1ae43834c5188f6 0x243c0cd88a098c3) (w 0x874109860298f7 0x68c35c86ec9943 0x32be3178a98994b 0x251a2f6c3ff0bd9))) (q (q (w 0x1eaa65fc62f0c62 0x249400e80130032 0x333e35e83a09983 0xa5c66bc6130a71) (w 0x2b3c5464cdb942a 0x33860e185c70602 0xa121ebc3c707ad 0x8840ad4ce58336)) (q (w 0x2ef402f4cef8446 0x125202fc11f1772 0x3292385c70b0ece 0x1d9e14082830052) (w 0x2ee60f981fd05c9 0x130e26184bf0e9d 0x329619a80f5089d 0x1a040ec86f90f99)))) (q (q (q (w 0x33de32285bb037e 0x33ee136810f0529 0x19d267ec1cf0aa5 0x152a67fc5850b16) (w 0x66c0ef4d058aaa 0x152c02e85489a0f 0x344e2c485871a13 0x2a3268accff12a5)) (q (w 0x4646674d17837e 0x6fc5694d198226 0x347e322898895a7 0x1452691c5bb1415) (w 0x14563198d2f0866 0x21a2694c59713f9 0x18bc3454d318c26 0x8440244d3392ae))) (q (q (w 0x9b468b828105fe 0x1bd450a897d141e 0x66c37b877b0a3a 0x351e0ec82118a1e) (w 0x9b40ef8a590501 0x337c4194d498336 0x163c2f44d4b92a6 0x14ac47885289a9f)) (q (w 0x16242c281f911e3 0x358e19f852e9abf 0x73a6b3c11308b9 0x10842ff4d6980b2) (w 0x161c11d89250d4e 0x21526b5c5890b0a 0x32c18e4d6d82d6 0x32cc230403b8076)))))) (q (q (q (q (q (w 0x35ac4a740cb898a 0x7fc0fc826904ce 0xb041668d149ad7 0x35ac2ad894e9a2b) (w 0x35ae0ff81f904d2 0x162c16682cb1a95 0x152a6a5c2c10b0a 0x253c318856103c6)) (q (w 0x78e6b585890b0e 0x32a26b5c4330f61 0xa626bac4a90866 0x5f4407445988b2) (w 0x253c6bcc2a31aef 0x35f634e86409af7 0x253c3178d7b124a 0x26a44b789649af7))) (q (q (w 0x27441874d7f92f2 0x2e4c084885493a3 0xa7c12188c51a96 0x4264a78d7b12ae) (w 0x253c08482a3101d 0x352e0be89248213 0x203c6bdc6410d4e 0x36060ff81f904d2)) (q (w 0x351e0df819b1a8d 0x18ec2ff84211a95 0xa844078d811b07 0x161c4998d47118a) (w 0x9a413382430b0a 0x78c49f81ff03f2 0x161c6c14d819156 0xa844078d7b0b0a)))) (q (q (q (w 0x9a41338d811abe 0x7026bdc1ff03f2 0x35ea138c26f04e2 0x24ca6bdc94f0212) (w 0xc126c0c2810336 0x320a6c1c20303fe 0x4643ce4c838692 0x30fc4a7479d869e)) (q (w 0x4241348d7b12ae 0x1a2a084c1ff03f2 0x162c3178d7b9b06 0x3f42274d838b0e) (w 0x361e37587049b0b 0x253a6c4c16310a9 0x35b66b689250d3a 0xa4a6c5c1170d89))) (q (q (w 0xc143454bd397a6 0x162c6b6894f0c5e 0x35b610181ff0b0e 0x90c1508d471189) (w 0x35b44ab81e3127e 0x9a42b289331156 0x363608481ff03f2 0x1bd44be8ad310a9)) (q (w 0x1cc0df82f903ba 0x178c4818d8d101e 0x7fc0fc88ab04d2 0x4240f1893f0486) (w 0x4240f58d6d12ae 0x78e03981de8213 0x1162084c109129d 0x17462f41eb8e46))))) (q (q (q (q (w 0x25e450a8c8288b3 0x240e384879690ab 0x14aa569c5bf13f9 0x2d4262fc5890b0a) (w 0x73a6b6ca950f0a 0x344e318854b1a26 0x12c449f823b1249 0x22ac46282e51a2e)) (q (w 0x161c0fc82a30542 0x24520fcc5890406 0x94454e420396ee 0x7e4455891592fa) (w 0x20ca0fcc2c10546 0x5f40b789250962 0x255c17c81f9101e 0x254c67f86731b06))) (q (q (w 0x424300894b0b16 0x1220fcc5850b0e 0x285e0cd8c9d142e 0x16240ff85871a25) (w 0xb4c1638a1683ff 0x357c499858f0d86 0xbbc17c8d32942f 0x2d5254ec5870b16)) (q (w 0xa0c06c86410956 0xa7c46282cd04da 0x5bc4198d79124a 0x20ce151880f03f2) (w 0x1c3c4be8cfb0405 0xa7c40788c51066 0x2312101ca9d0546 0x203a419c8ab142e)))) (q (q (w 0x20cc1508a179b12 0x7e410181ff127e 0x161c08486011296 0x351c49941098b0a) (w 0x22ac6af88c504a2 0x1a544ab82a30542 0x8ec49f86a11296 0x161c08486a3124a)) (w 0x1f98b12 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,75264266387694584629633192),(4,1040449724912705683),(5,1769950938648330244),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(22,8117414155484080029829),(29,7342691439533838475398),(33,7261835529744121292993717613133828),(36,108202661339683947062591529),(37,12027664488512367419431),(47,8191322753158112985223),(54,900803498021822473),(55,1044961021591625926),(71,3456759802112935745219127364654724322785640452),(77,7379454324941129851014),(101,572010484829044758),(106,1085493418707771593),(116,968373436022988947),(130,170428463259667),(131,1540278906014343187),(132,140754200387816),(134,1787965337627713540),(145,14362534021),(156,9224371956933029240979),(158,77380144848956864486310063),(160,1720444885033295959),(180,10470162529),(192,633902075796053850299794063534),(193,1153060609606910157),(194,118210990080133),(195,1153054010859307153),(196,139103322169492),(209,10773348923201055662084),(210,10773348927599370608644),(215,810742502202318980),(216,1026915284316102788),(217,1026919682362613892),(218,1026919682631049348),(224,2150190453584585897409895756611588),(227,10847144907794660253702),(231,95668787273862),(241,10920801280799883427865),(245,15975308257630592942118),(248,1769972931565568044),(252,1139547610694877337),(255,1121525515402666152),(260,11363649242107861958661),(264,10957937993567776972841),(275,9408979023553500029150),(279,128452426897000134244352014),(280,11879637126),(285,9187550532977523703905),(297,120960708747417),(312,2150190453584401461496005454520324),(317,102266662445202),(324,12483715221),(325,8707908163813707849909),(333,15643410979491829563423),(334,1026930679424852100),(342,170428396429350),(343,13209264933140576059430),(344,130870721258093759498174490),(348,633902378359595187678180262094),(350,4685936918815998263337),(351,633902378359608698477062373582),(367,9335106447525834768546),(369,9335106447525364908189),(371,138551150149807),(372,138551150149788),(374,38388006967749042118574128),(392,80273342496835),(393,9150634525732254580777),(396,218259904036963),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(404,1459208065542299652),(405,1459221259950268420),(408,8560226111637156855941),(416,1026932878649892996),(418,15237582624165011775561),(419,13208377720165357969481),(424,170431214927919),(435,963883583378350214),(436,1035941177416278150),(437,1035945575865442438),(440,37887460549781589250162963966414004372),(441,111225344864142638381924361),(444,140754468610253),(445,8560329696078257004680),(464,15053020595190753755202),(466,923326993851793540),(468,932334193106534532),(470,77078319244940828349309135),(471,986377388634980484),(472,119860593524899),(478,1153060607526084765),(487,1076477972109123718),(490,21104030014092485154287791127778426921),(491,1153060606586691772),(492,1544795152240623686),(494,7933005284632488460420),(495,13134644792563942072388),(513,75264266387692935362191528),(535,1860038328989302806),(536,262470492332655769768214151186),(542,115465033918152339079282710),(556,1108003719927357575),(564,122060220711062),(567,1013428127551529110),(568,609136625549340423124380074134),(578,140752589643931),(579,14698111124),(580,1657386792661942313),(585,905307647808536711),(608,1720444883154198590),(609,119687567288493311217205314),(613,139652338819167),(615,122407650373614628820762655),(617,8855473082259450224692),(629,139653010940118),(631,1071984270166769830),(635,4686035998005988311078),(648,138554573168781),(650,9187514498681872695496),(658,1049450876786745509),(671,120960708944025),(672,1076488417469587590),(673,1121523314164293758),(674,15033663584),(675,3137893),(678,125357748822163),(680,1148557009912176828),(718,13429734148748914294828),(721,8892375604550803300525),(729,1080994217999302828),(730,1135039063399170220),(731,1135037413527748780),(740,13503521126143398363182),(741,13503584176538181550126),(746,125908847091913),(750,1080995317645164718),(751,1144046262788145326),(752,1144045712428351662),(757,1108007568822427798),(758,13577312605487772540976),(779,1062977070777917636),(806,1720444884026376251),(807,1153045214430568593),(813,1144052860663341242),(820,1400652473018236948),(839,1153061708313116862),(840,14093884498192089202719),(841,17046683673),(855,1751936540138848260),(856,3481897),(857,1751958533056086060),(858,1787965337157812228),(859,12618036865012607426579),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,3121495),(864,15385147558008749203476),(865,4612194980714644938793),(866,3800452665382795550742),(867,3449161),(868,1445717610041311280),(869,126041880375618785197236244),(870,3318025),(874,3514641),(876,3318037),(878,1143998427991883828),(881,2695449),(882,3547417),(883,3219739),(885,3252517),(888,1711436586065731629),(889,252559716987521837668862312452),(892,3449129),(893,4612194980714175078438),(895,3547433),(896,124826092160020613624643610),(897,126035017979635242799349786),(898,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(901,262472305979671133941301526556),(904,14765162565),(905,3121461),(907,14056905428455328612372),(908,2548009),(910,3137847),(913,3547447),(914,2555846082366163931527589801771038),(915,4990047236500344315685013342699654),(916,14942340130748496445506),(921,3547457),(922,3252549),(923,3252551),(924,30528992813381748808515604),(926,3318109),(927,70126147164355531113824388),(929,4169450589554852831249),(930,3481929),(931,3514697),(932,70126147096801536703266948),(933,1878068121400131634),(934,1896082519909613618),(935,14610298737421724516418),(936,1945622115810689074),(937,8892375602350102446216),(938,80273342496875),(939,756685010740740136),(940,1026900988382969956),(941,10920801280799883444249),(943,3449175),(945,31133049957880832490520598),(947,51177306242105847302383458256748167174),(949,900800198816596040),(951,1134987379439861884),(953,1589839396126556220),(954,1143994578694602878),(955,1080944183911415920),(957,3416421),(958,3449189),(959,3481957),(960,13245334269153927553118),(962,2941225),(964,3449191),(965,3481959),(969,2271904730338006202848682145497134),(970,963850593599782998),(974,13209409044479287279623),(975,3481969),(976,1035908187637710950),(977,125907571515539),(979,1860053722890649650),(980,684627416702812184),(981,1008886589873487968),(982,810728206269186100),(983,1153060609002791112),(984,139103322128580),(985,9408979020803848028308),(986,138548934582325),(987,13134568224770857803817),(988,15385039458423552778281),(990,1657454962584436784),(991,51177427936563469212387987540404125700),(995,3137895),(996,1085493419378811016),(1005,14093426709),(1008,1144037465621381325),(1019,136904097587350),(1023,77380661434359820882550991),(1024,136354073264332),(1037,1148550411231920335),(1041,810740302977540228),(1042,170430141186079),(1049,71032952002349965538893927),(1054,9224493560170953719986),(1058,936859236700397701),(1059,80273342496798),(1066,15237474527328594370598),(1071,9187514494832574906515),(1073,76473745654667421699965096),(1075,13134545706772720951337),(1076,13208364209366475923529),(1078,210560637878294),(1079,140754468380829),(1080,9408893443614701092999),(1081,72544293960510362747117716),(1083,13208364209366677250121),(1085,1261055726097432584),(1087,1144046262788169905),(1089,9335097462319832539309),(1091,9445872513899875238061),(1092,1026940575633997924),(1094,9371914347487110922366),(1096,12618036865013211799574),(1098,31133566489232893689511958),(1102,77380587633869427754893516),(1115,633901773527709959895014596805),(1127,8523395679379461947524),(1128,9445872508401713160340),(1130,1144046262788145329),(1132,756688860038086696),(1133,72241878047169870420320452),(1134,13577366650332836864017),(1135,9408911461862038323398),(1136,8892344063958369771656),(1137,34714098371530974360876913147404806476809793323014),(1139,8486403092793753395252),(1140,127008023060630),(1141,9445881522749001416890),(1143,136349240836228),(1144,71335183677961894102401192),(1145,983027757818548728225922727940),(1147,170430141210655),(1153,1652879341253935148),(1162,1400681610680434729),(1202,12618036868861838114889),(1203,12618036870511105556559),(1204,1720444885033271358),(1205,1720444885033271327),(1206,779213455781740692),(1207,1720444882952806462),(1208,1144038015242321948),(1209,3023205),(1210,108313439240333),(1211,1148536116574019782),(1212,3383639),(1213,71335183677961894706446504),(1214,3383607),(1215,1400689311489990687),(1216,3416445),(1217,37783433354953239219109968),(1218,3456788386828941772213592664506104151971774468),(1219,1071984270166614182),(1220,14093884496544566927422),(1221,1153061708313116883),(1222,98966516506685),(1223,14094540948),(1224,8117549263472565567628),(1225,170432557203478),(1226,227057674731542),(1227,1544804497485185046),(1228,1540282755446104086),(1229,1400688211777126460),(1230,16846127252),(1231,1153060608667254932),(1232,170428463489046),(1233,1396163717401845791),(1234,1153061709319864540),(1235,1148539965200285846),(1236,3383679),(1237,3137917),(1238,115462211010693),(1239,115462211281029),(1240,3121521),(1241,37783433377478385121067088),(1242,11363464594523139842073),(1243,1148557009912430812),(1244,1153060609405583580),(1245,1612349146651205702),(1246,120960373399705),(1247,3121473),(1248,66498963705999737037684882),(1249,1153061709319733436),(1250,10268082216),(1251,140204713124072),(1252,2941271),(1253,2548021),(1254,1049422282772512792),(1255,8707894651363880632489),(1256,169878707732528),(1257,140752589652175),(1258,1040449725517078678),(1259,115465033918161135642271766),(1260,86321931665544),(1261,123709152665801),(1262,1148557009912430780),(1263,210015244730462),(1264,1153060607929073872),(1265,3137857),(1266,170430141087763),(1267,2629943),(1268,85772174950428),(1269,84122639171612),(1270,120960038019220),(1271,9076816018191838306482),(1272,1153054010859290825),(1273,136905774579798),(1274,123708951290013),(1275,3023207),(1276,9445872508951536042172),(1277,1607847196626649136),(1278,262470492037476332793191841836),(1279,896315842521899142),(1280,14765711508),(1281,1720563082667417631),(1282,940942028867029695485570416676),(1283,9445872513898734067869),(1284,139102315061396),(1285,38388006967750141495722032),(1286,1179745),(1287,3416373),(1288,9445872508949925167261),(1289,112713432014995),(1290,3383655),(1291,1925272),(1292,42041703709569996652487871197143531665),(1293,1607841698397339686),(1294,1245281),(1295,9445872500154973159629),(1296,103367843513964111937658905),(1297,38387564232372776082063408),(1298,981897982155882520),(1299,15237506057473788264470),(1300,9445872513899069612189),(1301,77380144857964063808397509),(1302,15033171993),(1303,15033630816),(1304,689133764974657566),(1305,900805693891215385),(1306,1715904446934171668),(1307,37783433305389451108917273),(1308,37783101282035264676986933),(1309,1391681012522254396),(1310,125908846542981),(1311,112713432014996),(1312,3121463),(1313,14362091606),(1314,139098758217875),(1315,1008859098927800343),(1316,135254830145686),(1317,10200784920),(1318,10470227992),(1319,15033172031),(1320,4686035995257209241638),(1321,170432825540646),(1322,3137879),(1323,85772108308504),(1324,2531625),(1325,34155880916661281571020838),(1326,1153045214430601413),(1327,8634089656273023344775),(1328,1044961022799585444),(1329,14430011540),(1330,9445881522749001547998),(1331,37783433282875301464260644),(1332,14094467165),(1333,4686022485557972975654),(1334,13422362687),(1335,10201063448),(1336,1333156202632519718),(1337,1724930340168548422),(1338,10201341976),(1339,14093997089284835516440),(1340,631419243840446821342454792354),(1341,572025878662783014),(1342,623994323983129723818510745796),(1343,37783433377471237355864141),(1344,1724948484660625468),(1345,623994323983129723818510745733),(1346,169328817643556),(1347,1603349094557589540),(1348,1860038328989499417),(1349,9335097462319832735940),(1350,170428463489062),(1351,13134536697924198768681),(1352,3514711),(1353,2810167),(1354,10920927384338698674214),(1355,170432825565222),(1356,9408979025203304448222),(1357,1711437685778513980),(1359,633901773896631326170330546338),(1360,5192920853161189796119410466488524),(1361,1400671166997774358),(1362,140754200363239),(1363,14093884496544566927454),(1364,1540282755446259737),(1365,188569599918102),(1366,3468379737511440990233),(1367,1135039063399170237),(1368,2695465),(1369,24181209932205710035435528),(1370,34155733401264832295256072),(1371,572025879736639541),(1372,238048428572710),(1373,3547445),(1374,9335178530961348853917),(1375,1603349094557589572),(1376,8633927506343123763357),(1377,9482747975546707083364),(1378,1157562001888608368),(1379,1130506872711053460),(1380,2531609),(1381,2924873),(1382,10920981453922841731110),(1383,1400689311288770622),(1384,9335097462319832473764),(1385,18777597050402363529304283675741339692),(1386,1720444882952634419),(1387,3210102802481169088534),(1388,1121523316177813670),(1389,170426852696089),(1390,9445881522749001547966),(1391,14094073949),(1392,14093623317),(1393,10920927384338228887560),(1394,1044961022799282309),(1395,1711436584052031539),(1396,9371909852130196578344),(1397,881490083173019089726008107049),(1398,12080021533),(1399,14020088508101866258461),(1400,7674534665130284777605),(1401,279256165601640470),(1402,7674552683927042113669),(1403,14020088513050473963580),(1404,1607853794636169276),(1405,17046683745),(1406,16912449633),(1407,138546787311639),(1408,170427859386399),(1409,14020088513050473963612),(1410,1135011022027194523),(1411,1153045214430601417),(1412,9076811512392852299974),(1413,1040455223679312073),(1414,135254360244374),(1415,1144046262788087982),(1416,8117414164280978415764),(1417,1612345297018077222),(1418,34156213174254881468710950),(1419,1855545176266244144),(1420,1720444885033213983),(1421,1607847196761096240),(1422,1612356293946564678),(1423,1153060609605869629),(1424,1080983771162443888),(1425,1153054010859307215),(1426,1153054010859249871),(1427,1153045214564933789),(1428,9076838540031285583911),(1429,140752589652049),(1430,140202431144134),(1431,1144052858179518559),(1432,115458654150789),(1433,1153060608667295932),(1434,107602515458931721138618404),(1435,9445872513900143747260),(1436,9076843046387410083975),(1437,115461875736729),(1438,37783433377477284535599152),(1439,1873567272162672702),(1440,9445881518900173889726),(1441,118210654806169),(1442,1153051811836035277),(1443,1013430327111630998),(1444,38388006967749041380261936),(1445,170982581944430),(1446,131948912238615),(1447,1135011021691650204),(1448,1612349146651205670),(1449,8560329696077853819015),(1451,131951059410985),(1452,633901773896658357116427010258),(1453,8117414159882394960005),(1454,13208332683068834390054),(1455,1139540462862303355),(1456,792725353370058887),(1457,38387453520385336395939878),(1458,139103322128532),(1459,140752589652063),(1460,9076870068535266418886),(1461,77380587633865579531305157),(1462,1720444885033402430),(1463,1135033560404377661),(1464,6198813155830516449320),(1465,15385156568508619440178),(1466,125355601207437),(1467,140754200363223),(1468,170430141087775),(1469,3210012724991264808980),(1470,391846156487090196),(1471,1391671665264181284),(1472,12101573072442572177416),(1473,1153060608666992797),(1474,1153060609606516893),(1475,1080994217999302821),(1476,9445881522749001416894),(1477,140752589553869),(1478,13208440776058035019817),(1479,1612349146651205673),(1480,202317723689008),(1481,571990141582049302),(1482,170428463235091),(1483,1080994217999442092),(1484,9408956492909435797708),(1485,1153060607593251003),(1486,120960373399709),(1487,139102315258013),(1488,1612345298024710185),(1489,14093884498193632993367),(1490,7674777890300112208007),(1491,767606847874518218509843103762),(1492,1148536116574019785),(1493,139102315454665),(1494,120960373399685),(1495,14094852773212156780566),(1496,13208440776058035019846),(1497,170432557203494),(1498,1396143375027191815),(1499,1144034165945630846),(1500,103915929854108),(1501,1544791303614152742),(1502,122060220211335),(1503,208924121587772),(1504,14020097521898996146236),(1505,14765670421),(1506,68916889231292180689494173),(1507,208915598762076),(1508,120960708944029),(1509,1396185709312000031),(1510,1720444884026613847),(1511,9408979023553701462238),(1512,195720251220004),(1513,13209264929290070769702),(1514,74357498236005667703169159),(1515,2576128491667288936085707345477676),(1516,1603340847884836932),(1517,77380587498732848476881044),(1518,210015244607582),(1519,114861087508179586625601596),(1520,108312969494662),(1521,10920657160112907026437),(1522,209461126332464),(1523,10920927381589449711621),(1524,1148554810352263394),(1525,8634089656273022886021),(1526,579421832775745762476176982148),(1527,981902380337037398),(1528,16644243497),(1529,1139547611433148648),(1530,16846127300),(1531,12101519016052702380037),(1532,1720506457818873950),(1533,1117025213370474697),(1534,1026936177184374916),(1535,1139547611097530583),(1536,1108007568822427783),(1537,9076798001593969737874),(1538,70730573144651400432124101),(1539,70730573144653599589597332),(1540,2941239),(1541,1337624621243465764),(1542,15301640255),(1543,1153058409979633879),(1544,1148554810352271575),(1545,13577366650332836921392),(1546,99515802632220),(1547,38388006945224996063772752),(1548,8560320698774741164228),(1549,9335133483415370596380),(1550,118210990350469),(1551,1711436585126035547),(1552,8560226109437932347527),(1553,74357498236005667501834374),(1554,9335088447419096809500),(1555,8892375589155761168519),(1556,594281344819589377503037358216),(1557,15436906723),(1558,115461875736723),(1559,197370860421158),(1560,197366498246678),(1561,70622499260159227230391533803200593961),(1562,13208332681419566948390),(1563,1720444885033402462),(1564,1080990362929848399),(1565,1153061709319905485),(1566,1148554810687889640),(1567,140204444623080),(1568,68916557090809215412502669),(1569,1144046262788169902),(1570,13134644785966536564809),(1571,170427658002457),(1572,1067478469435760772),(1573,70126220726137000102527111),(1574,1540353673946349590),(1575,936845489248256133),(1576,1144037465621504206),(1577,616568497283720817802066059390),(1578,9408961004756541432034),(1579,1711436586065690677),(1580,579423948211471653439678988439),(1581,8117472710526579810452),(1582,1153045214564835529),(1583,129208187396260),(1584,262463237744553761983627837444),(1585,14130768977492731273276),(1586,1035950524204638342),(1587,9335178533710866424028),(1588,139103322013844),(1589,9445872513900143747292),(1590,5192923331761425261500518847054021),(1591,114861087508182335404671029),(1592,5192928283521803745930055792517254),(1593,1540298698834763798),(1594,7342560826347343609896),(1595,63778253305456582278062212),(1596,74357424376962982666748038),(1597,8412679160296561352741),(1598,14093884491596093440062),(1599,1049447026616762533),(1600,1661888742552027174),(1601,108211478892378172974243878),(1602,38388006967745193089564720),(1603,1062977070912282788),(1604,1121526065091354820),(1605,815243901531111464),(1606,1950091627557437476),(1607,1121527164602982497),(1608,8560329699926614810820),(1609,14765711556),(1610,1148557009912316094),(1611,125908847050953),(1612,77380144848956865694474416),(1613,1616862093402554430),(1614,1603340847884836900),(1615,1153054010859307209),(1616,8892402627796626940069),(1617,1540278906820018201),(1618,120959769190533),(1619,563012082606710825),(1620,14765670533),(1621,1139534415212748953),(1622,38386863152508585948725270),(1623,1148557009912447198),(1624,125908511432852),(1625,1544804497686716438),(1626,1044961021792952484),(1627,1139548159443050557),(1628,42706601713198247298825772161629208744),(1629,9445818456959444811977),(1630,120959769223301),(1631,136905774579814),(1632,1008926177124515936),(1633,9408884439714182586569),(1634,9445881521099398504670),(1635,66498963782544987180384389),(1636,1013430876867518665),(1637,9445881514501254799550),(1638,9445881516150522241214),(1639,262470492037476332790507159556),(1640,125908846977172),(1641,8449545644995674964101),(1642,1040449725517054102),(1643,1612349146650796070),(1644,14764515349),(1645,15238406781248626540566),(1646,125908175888532),(1647,1139548160517439645),(1648,572024229797994543),(1649,1950091627557437460),(1650,11363649242107862130708),(1651,633901773859715322775500120212),(1652,1153045214564835473),(1653,2924853),(1654,1108003719927685270),(1655,1067474069576982676),(1656,36875853429412795251048468),(1657,140204444623049),(1658,139102650998932),(1659,314474553079777612494146969636),(1660,140754200355017),(1661,1396163717401845785),(1662,609138438938087850119192182918),(1664,1148544913002610895),(1665,999917328669024391),(1666,74357830308926942525276326),(1667,10920927384338698674184),(1668,9076870068535266394247),(1669,210015244755038),(1670,140754200436967),(1671,170432825540630),(1672,140754200355045),(1674,140753259438133),(1675,1396172513494868009),(1676,262470492369526738817313333252),(1677,1396185707030241305),(1678,123708817047700),(1679,14093884498193834369086),(1680,140204444549345),(1681,38388006967746293205024816),(1682,169328817643540),(1683,1080994217999245484),(1684,20771479616327491572077834781940203566),(1685,135254830145734),(1686,1108007568553951367),(1687,136904097587335),(1688,13208364209365737611315),(1690,5152341178370962201361577613508743),(1691,1387190602873348146),(1692,1121531563320606945),(1693,1121528813937500375),(1694,71637304344289428509073540),(1695,75264192600716641195188359),(1696,4807505549463016331527576549130372),(1697,9335137996365948010660),(1698,26297162171447533184950280),(1699,4685936921012739637289),(1700,3726512548007251353608),(1701,15772418073),(1702,139102650998985),(1703,13577366650333441073200),(1704,139102315061401),(1705,139102650605721),(1706,8892375592454497796232),(1707,138003609215111),(1708,1031445274437263513),(1709,9445881507354093740240),(1710,14765162643),(1711,1058473471150293160),(1712,125907571474579),(1713,1062975421308764293),(1714,9408852908469007302810),(1715,1540282755446358035),(1716,95668787273879),(1717,139103322169540),(1718,33249260523574189116170278),(1719,140752589553821),(1720,170432825565206),(1721,1396185709312122905),(1722,139103322169477),(1723,15771828321),(1725,9445881521099734106347),(1726,1148554810687815905),(1727,124826276812127629019258942),(1728,93095959106894793888120873),(1730,120959433875613),(1731,1319612968828518444),(1733,3800452665382795550751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739531,get4 s2739531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32cc4cc886d0d09 0x80e262810f05f2 0x7e440786a31a95 0x1a6c4ab41f98212) (w 0x20cc0df894b14f6 0xa8c15088ab118a 0x16242c3823b127e 0x16160fc89530212)) (q (w 0xa0c14a80c50ecd 0x2bdc0e2826d1a2e 0x19141668a970de2 0x26043e98abb0e46) (w 0x180617c8d1f0f96 0x24fc30082a11189 0x252c34e89570c62 0x254c2c289250d4e))) (q (q (w 0x20ce472810903f2 0x161c2a581b7152d 0xbe468f4a9d8b12 0x1f143918a9d127e) (w 0x191457b87bb1352 0x2314166869d12ae 0x1a9c4a588330542 0x7e44a98585124a)) (q (w 0xa8c6af45858212 0x161615085851266 0x29aa419c9791121 0x32cc06589990a6a) (w 0x43c17c8203098a 0x203c34e8d4a8197 0x35da101c1090b0a 0x94469145358b0a)))) (q (q (q (w 0x7fc45582f9127e 0x255c0fc8953053e 0x2494353894b0406 0x24fa2c2c1090a6a) (w 0x1c8c54e880f8c02 0x23141668af70f8a 0x191431d88e50b0a 0x7e44a9820312ae)) (q (w 0x14d449286a71296 0x94467b45858212 0x7fc45582f9127e 0x255c0fc8953053e) (w 0x2494353894b0406 0x317c0c981090a6a 0x203a0ffc5851266 0x23146af81e10a96))) (q (q (w 0x16144998c5f03fe 0x14d449286a71296 0x254c31d820312ae 0x16242c3810903f2) (w 0xd04223410991ca 0x74c29c41e19952 0x7e63bd8789193a 0x1f0c50a877d1865)) (q (w 0x7fe28787bb0f82 0x2bdc2f483071311 0x1e2c4c087990f9e 0x16ec2c78787142a) (w 0x27dc43442038c8a 0x146c56583768a6b 0x112c07984ba8b0b 0xdbc2f34589888e))))) (q (q (q (q (w 0x203e27482be86df 0x16462c9859113f9 0x265c436c99910d9 0x249608788e59a16) (w 0x29cc553495385f2 0x2a76160830e94e7 0x1f34308878910d1 0xd242dd8aa714e6)) (q (w 0x2b2e4e5828094e7 0x255a5aac26d1a2e 0x42431f863d1af6 0xa022c3c5870b16) (w 0x155c6c0458b8336 0x25f45078d17127e 0x18f6187872b0e5a 0xc3a4abcbe515ed))) (q (q (w 0xda24f1cd1f13c6 0x66c5654be580ae 0x159449f89331a2e 0xbe415188ab0ab6) (w 0x42431f8d150b0e 0x285c15088c504da 0x252c128863c9267 0xbe468a826d1266)) (q (w 0xa8c15088ab118a 0x42431f8587142e 0x161e2628aa88213 0x132626485c50cfd) (w 0x171601480c518c1 0x18f626684d10e9d 0xe02326c2f30c99 0x107428148ab80e6)))) (q (q (q (w 0x1c140de86b4918b 0x24fe128830e9267 0x2a9a4a5c1bf0531 0x9341874a178c8a) (w 0xbcc3834aa9859e 0x4244a74acb85f6 0x253e58e89888213 0x3ec51e4c338b76)) (q (w 0x317e3058538947b 0x215267bc5bb154e 0x26644124855837e 0x1ad24ccc4c7022e) (w 0xbc43824cff8232 0x1abc36b80e49a27 0x1e760e2879c9a2b 0xc3c54681d30501))) (q (q (w 0x348e39987231576 0x7b2699c1bd0d71 0x53418741b5836a 0x352e34c8b88829b) (w 0x25226afc6490cc5 0x9440ee4d778bce 0x35ee1628d5e9af3 0x77a5f1c02317c5)) (q (w 0xa1a6c0c0230052 0xe826c1c1950592 0x6544c2464b8c96 0x237a4c2c19b04da) (w 0x237e2aa85cd0a26 0x208a6c4c60f0cc1 0x17346824035806a 0x14f2411c6350a26)))))) (q (q (q (q (q (w 0x18842944d05837e 0x363e2aa85289b1b 0x6ba5cac1131729 0x144c6c74d918b5a) (w 0x81608482049b1f 0xb8a541c1091505 0x42456042e38212 0x29f60848a7c9583)) (q (w 0xb7a550c1091541 0x42400942df8212 0x6608480188027 0x21c200ec1090039) (w 0x42460348718212 0x30160848c04980f 0x2fb262cc10918b1 0x42454f4bed8212))) (q (q (w 0x100e0848402953f 0x297a003c109000d 0x4245f54a5f8212 0x192413987a68213) (w 0x364e00987ac97d7 0x1c1a6cac2510bdd 0x33bc2d94d9785ea 0x1dba1e8c67907a2)) (q (w 0x297c0098d99803a 0x56a6cdc411080a 0x10145db43d187a2 0x643d04d9d8822) (w 0x1a226cfc013003a 0x646c94da18c42 0x743ab4d93803a 0xb343334da38026)))) (q (q (q (w 0x4c00c8d989b4b 0x1d9c103830e9b33 0xb2438347678502 0xb4440f4da78586) (w 0x1f5e0bc87d69b53 0x326228fc50f0a3d 0x98410245758aea 0x1ba40d1425b84b6)) (q (w 0x1f74462889e84c3 0x2b741f784e89b57 0x6400f4dad9712 0x19da6d7c013003a) (w 0x67c1404db185be 0x16fc2f442c98592 0x368e00c8da29b67 0x1a02115c22b038d))) (q (q (w 0x182c4c44db58b86 0x83e10782809b6f 0x31ac2b4859f1b19 0x36e61db83769b1b) (w 0x1c9e2b087270a9d 0x22426ddcb0f0a95 0x17f435649c99392 0x270e34a89c29b7b)) (q (w 0x2f5a568c1a715a1 0x10644004dbf84e6 0x2eec6514dc1881a 0x370e210850a9777) (w 0x1f44774dc58d4a 0x371e3528c6a80fb 0x14aa58ec5bb1639 0x8126e4c59f0ad2))))) (q (q (q (q (w 0xd0c23145ad8b5a 0x2afe55f8b029b97 0x259c1d0879d0d79 0x259e1e485b48f3b) (w 0x373e2968dcd8a56 0xf146e8c4f10a01 0x227433983a3074e 0x15442d989dc9ba7)) (q (w 0x37562dc854a8b67 0x17a26ebc71b0529 0x28543ce4207840e 0x70c29c479d92f2) (w 0x16546944dd98b7e 0x175c31a82269a53 0x168419785309bb7 0x137427188009bbb))) (q (q (w 0x1e2c69882949bbf 0x22443b287610e46 0x2a6417785b91a63 0xdaa54cc62f192a) (w 0x37861ca839907c2 0x2ec26f1c5b909dd 0xd2c6674de58692 0x1ccc55d87669bcf)) (q (w 0x37ae30d852c9bd3 0x1f4a5a8cc9b16a1 0x182c1ec4ded9bd2 0xf66539834912ca) (w 0x28926f7c4170a15 0x18c43934df1895e 0x1f1e3e38c7c8e4f 0xc3a6f1c3431bc5)))) (q (q (q (w 0x2dcc3e546c98d92 0x97c12c820496e7 0xbc417a8c6084bf 0x365e1788d9698c3) (w 0x323a6f9c2fd18f9 0x16ec1ec4df5961e 0x37de151880a87b3 0x222a6fcc2e30ced)) (q (w 0x8ea6e4c18b1b92 0x28540214bf997f2 0x26160cc89849bf7 0x116a555caab08b9) (w 0x157c3204dfd9522 0x156c2b2892e9bff 0x1de437f8dfa9c03 0x143c0cd851d0f06))) (q (q (w 0xfbc5c44dfb84da 0x18b2345c6510d16 0xf3c61142b7856e 0x2e262b58640879f) (w 0x13ba563cb75158d 0x26141424e038b9e 0x2b26564812c9c0b 0x2aaa703c219035d)) (q (w 0x14b2704c119037a 0x14b26c8c5291b22 0x153a705c337035a 0x190c5354e0d80b2) (w 0x28544d48cf69c1f 0x38466dd854e99ef 0x7400980190ed5 0x380e1aa8e029c27))))))) (q (q (q (q (q (q (w 0x812545c32f1515 0x2b541424e158b4e 0x385e67988b895ab 0x2cda03ac17f00e9) (w 0x167c30c861b12f6 0x20aa4bdc5650d42 0x340d74e1982de 0x23c4109852a9c37)) (q (w 0x378e0db8de29c3b 0x321a70fc3490579 0x177456e4c878aaa 0x19cc5a2889c8bbb) (w 0x2c6e58d8c9c95bb 0x30c05d823504d1 0x2f742a38bd0968b 0x2b3438c8a8c8a8f))) (q (q (w 0x16b25eec2f50372 0x12e433945ad8caa 0x1c7463e44b98b56 0xa02711cd171c43) (w 0xc42964985930a 0x2d40554e258066 0x1c7c358822f03ae 0x1b4c2e181b9152e)) (q (w 0x94435c86b51b4e 0xf1444e40ab85f2 0x19dc2d6867a816b 0x1a2c2ee41d785c6) (w 0xb9615982e4845f 0x24f205ac0b50ce5 0x15fc2c08b910a6a 0x16064b98d948a6b)))) (q (q (q (w 0xfe41a285c1162d 0x36045588b80868b 0x12c40eb40238046 0x17762de8ad28b5b) (w 0x262a369c1950501 0x27441414ab18bae 0x23ba569c26d05f2 0x159c6ee4b1780ee)) (q (w 0x37762ae8e029723 0x37223ffc6990ffd 0x1a9c64f4dc98322 0x11c631c8470993f) (w 0x1642694c57d1a51 0x15fc2ee45918afa 0x10e0cd80428bbb 0x21ea701c6a319f1))) (q (q (w 0x12f464f487b80e6 0x1f4c3098ab89c4f 0x2ae62dd8c7d16c6 0x25025b1ce1f123d) (w 0x368a63ec9271c3e 0x195470a4e29881a 0xb8e17186770cf6 0x273640b89cd1a41)) (q (w 0x3856329849d1ba5 0x10a715c9cb1a2d 0xe5a716ca150d62 0x302429d4e2f80fe) (w 0x172e48185ca9c63 0x1bd44d48a0f15a9 0x2b560cd89038dee 0x1fca62ec4e318b9))))) (q (q (q (q (w 0x2b5a719c17702fa 0x2eee0878bbb0c26 0x30c60df8c311719 0x2f745668d331b4d) (w 0x28661708a189a67 0x315271ac0830269 0x38de28985570bae 0x2f6c32a821d06e1)) (q (w 0x1d8a1b8c3bd0cf6 0xacc18243bd837e 0x281a3b1cbb9045e 0xdc617084b106e2) (w 0x21cc0ad8ac71579 0xdc435282e10962 0x1c8c3c58bd286e3 0x1c7a503c7650ec2))) (q (q (w 0x317c4c44abd8f3e 0x2b1e3508d0c9313 0x8125e9c7231ae1 0xc825cdc2df1736) (w 0x2f6e00c801d0026 0x2fce2ae8bf3111d 0x1902365ca0f0d95 0x58c42c4e398d46)) (q (w 0x38f60b188429c77 0x316a71fc6531139 0x364410e866d0072 0xccc53086410a52) (w 0x12842598da298b7 0x29160768a449c83 0x2b94721c039089d 0x221c4d24e45867e)))) (q (q (q (w 0x156453048878ca2 0x7cc0da4e478a26 0xd9c27741b591aa 0x12842598dae9c93) (w 0xd02726c4b71c97 0x378c4eb4e4f8782 0x2162217c587085e 0x18c471c45878ac2)) (q (w 0x58c2c3885913af 0x378e0be8a2c8b0f 0x209442c45878b0e 0x26a42174e5184da) (w 0x10be262810f12f2 0xa92501ca0310b1 0x10b470245878b0e 0x1426282ff08ba))) (q (q (w 0x38161368297037a 0x37fe3188dff113d 0x204a729ccf911f5 0x15841524e558b0e) (w 0x201a72bc6311c72 0x395472b8e5994ea 0x12dc6fc45878b0e 0x109408483409bf3)) (q (w 0x113c45b899e9cab 0xc6a45bc4b71412 0xce41d88019003a 0xc7c2264e57867e) (w 0x640098c05003a 0xc946f34e5b8762 0x116a1c0c38106fe 0x2eba18ac315062e)))))) (q (q (q (q (q (w 0x654047445b821e 0x3444468408f8336 0xec418e4baf8d46 0xcd41968437086a) (w 0xe64224835506ba 0xc7a6f3c55f072e 0x10dc2a78b39031a 0x113c01983870c4e)) (q (w 0x18c42af8de70892 0x32cc38e843c9bcf 0x397626282f91ae2 0x395a5d7cac7175d) (w 0x58c40c4e5f886a 0x14136808e9cc3 0x9b4623884c811f 0x5ac42c4c478e46))) (q (q (w 0x24b40b2885c9cc7 0xe8c1d384e89ccb 0xdc01980ba9ccf 0x1172735c3411cd3) (w 0x3452736c4cd0856 0x10b46b34d15800a 0x8e01580229acf 0x46406281771a29)) (q (w 0x39be1288e5d0046 0x2162738ce6711d5 0xfc42814e7382be 0xcfc0848e5b15e2) (w 0x10d4227833b006e 0x9543ee41098892 0x9b467143f184a2 0x1d943e98a0295e3)))) (q (q (q (w 0x25844f482cb15e2 0x7442c380d901e6 0x22403e4a03854e 0x280c5b28437026a) (w 0x1f64648587054e 0x3cc044ce73106d 0xf041f280189407 0x1354548845c95e3)) (q (w 0x258472888590e42 0x161c5018b650852 0x1f6464807d0206 0x24a2501c1191769) (w 0xc6c3d8407d80fa 0x4c00e83b1063e 0x274c3d784170032 0x12a44f88bb58a16))) (q (q (w 0x33641434ce38d4a 0xd043d84e518f72 0x374c1bc86231ceb 0x380c07a85570a16) (w 0x2ebc71c84a90d46 0xa1a73bcac70c62 0x16409a4e7994b2 0xd8c0538ad900ee)) (q (w 0x1eac6608cef10e6 0x188c01b83cb19be 0x3544522844f090e 0x3cc25b815702b6) (w 0x2b1c16082cb1056 0x2e4c08b884c80b3 0xa8c451825100b2 0x22f44968ac7124e))))) (q (q (q (q (w 0x161c228807d1cee 0x21ce4e8858a80fb 0x1224e8c26d0b15 0x185c66e4e7b942a) (w 0x185e2cf83330ace 0x128473ec435088d 0x3a0607587769cff 0x1e2c67280e30085)) (q (w 0x1c6c38f8a0f0d62 0x3646924e8384da 0x2f0c5bd4e858582 0x1c84548845d0852) (w 0x268a5bdc1171346 0x3a1e18181171546 0x2cd621486111669 0x9b408b8aa31049))) (q (q (w 0x25f44bc89989547 0x20dc0b088589333 0x18b2745c86f1d13 0x6441d88e8d886a) (w 0xc7c15b4e8f831e 0x74009801911d6 0x36b43288e8f09d2 0x21046fd884e856f)) (q (w 0xef2274cb7b10a2 0x210c4608899022e 0x312401084e91c2e 0x181422784290b1a) (w 0x8cc25b80f31aa2 0xb0415983051772 0x19042b285710ae6 0x12f41778ac70c5e)))) (q (q (q (w 0xd245514233995e 0x209a274c841113e 0x2a44641884902c2 0x345c38f87210f16) (w 0x162a0b0c4e9037e 0x38044cc82cb0e1e 0x584428882f114e 0x5862b8857304da)) (q (w 0x210c4608d8b1131 0x19dc25b81611c2e 0x32bc25e83e30466 0x36b417782b70ba6) (w 0x15c42b287af1856 0x11443208ac70ae6 0x30ec317865109e6 0x169c10a860482c3))) (q (q (w 0x45c08787f48467 0x7cc0fb8304856f 0x23ae17285b289d3 0x18b422680cd04f5) (w 0x32a46248446889b 0x2f8c6724b7b8ce6 0x32743c186ff1576 0x6fc136819b1bf6)) (q (w 0x37ee2b886409b17 0x2a22700c97b0c81 0x283c4be89791c0a 0x162a544c6e10dbe) (w 0x2c7c2c54e059576 0x2b8a58fc26d1b16 0x2dea70bcb5d0f0a 0x395a5bdc6190c3a)))))))) (q (q (q (q (q (q (q (w 0x36366358d8d0ca6 0x2b5c14b86111c61 0x1314544887a9c63 0x185454c4a89821e) (w 0x6fc3628e31097a 0x159461f46c58692 0x6445f488809533 0x2eec30a8e309d1f)) (q (w 0x22741e4844e9777 0xa1a4d2c651134a 0x13746624ceb99d6 0x2d760df8b5c998b) (w 0x3a4625084b31981 0x2b4412d813d0409 0x15a42cf86210caa 0x96e26a8e86827b))) (q (q (w 0x1ebc4cf85a51cb5 0x384c61d890a8ad3 0x32a473a4ad18f5e 0x4f46c64e5b8952) (w 0x2eee0878bba827b 0xd245dd4d8d837e 0xc6c2234e75837e 0x7341b185529d0f)) (q (w 0x10ac6674e938bb6 0x1ade44886b7068e 0x402667c4050a01 0x10442804e958192) (w 0x19a63348cfa9d2f 0x22f406c8b7d1099 0x32ba74cc2a1134a 0x22f45cd85d91cce)))) (q (q (q (w 0x43c36289211a92 0x114474c880700e6 0xb04443891f10f2 0x249c45182510aa2) (w 0xa8427488ea8d8b 0x38625cdc62f0d16 0x18841454e19896e 0x167c63589f910c6)) (q (w 0x1a2c660428b8aca 0x27e61608d3690c7 0x12a473b865115b9 0x39de3118e5a9ccf) (w 0x312474cc6230f61 0xa3407f8b330cee 0x227c6c588b89893 0x3a7609282a49d37))) (q (q (w 0x15a625489d30ad1 0x39da74fc4a91891 0x3a8625480b506f2 0x31ac751c6191c71) (w 0x2d92752c4a90aca 0x39fa673c4a919ce 0x3a625b5c65316d6 0x12a459986770a46)) (q (w 0x3a9e1d8831e9d33 0x12a433b8e991d45 0x1e3c55d8b1e9d33 0x3816702878e9d47) (w 0x14226edc4e31bb5 0x38ac58f4ea989c6 0x19dc25b882e9c57 0x229c2c582c10596))))) (q (q (q (q (w 0x3ab60bb88189d57 0x10f2757c4d51099 0xc0c08b899710da 0x21b60b58eac887b) (w 0x210212ec25d0409 0x359c68a4ead82d6 0x85610a82689d63 0x9a6539860d07b1)) (q (w 0x33da1eccbf50ced 0xbbc3454a73837e 0x2fd626a843c8d17 0x31040ad4cf7909a) (w 0x12dc1e84c41978a 0x16f41a689ba87a3 0x12dc07e8a189377 0x19fc11685c89433))) (q (q (w 0x17262ac8398845b 0x2eda33fc0f3089d 0x2122759c4150812 0x16ec5e64eb5898e) (w 0x3a0607a8e809d6f 0x217275cc0291a29 0x15bc1cc49999332 0x33fa75dc333012a)) (q (w 0x15fc6bb4cff8226 0x9c1954d778afa 0x130a75ec37f06ee 0x20ba261cebd0e6a) (w 0x1cd644081771bf2 0x1af21bdc40906f5 0xe4a6fcc0e101b6 0x14da1c9c56f0666)))) (q (q (q (w 0x2982229c61108a6 0x9c2904ebd8ade 0xf042944521804a 0xc7a211c423078a) (w 0x3abc1344ebf8026 0x3b0607a87489d5f 0x12a4328869915b9 0xe64029838e95bb)) (q (w 0x1b7636e88169d87 0x3b1620384130025 0x2f625fbc06917ed 0x4f46e34cd999b2) (w 0x4f62f18dc90952 0x249a267c3fb099d 0x1a9409e4dc79d5e 0x26a46db8868827b))) (q (q (w 0x3af2434c5bb142a 0xe626dbcc970c4e 0x18a46114dc983ce 0x32dc3db4eaf8c3e) (w 0x158c5ea47b78f72 0xa422b1c6270c3a 0x2f5633c8b87970e 0x34521e8c62307a1)) (q (w 0x149c1484cb7818a 0x358e0d68d629d8f 0x24dc4a18d8b1191 0x3a8c5ae4ec9915e) (w 0x3b2e0bb881e9d47 0x362c49d4ecd9146 0x362c5b14ecf928e 0x24840bb882e96c7)))))) (q (q (q (q (q (w 0x2d8e7668ecf16c6 0x2264768ce1f1199 0x2d8c769c8c1117a 0x23fc74d88fc96c7) (w 0x190430e8d5116c6 0x2c7a5b1cec9138e 0x258455d8e9b8ca2 0x23245ae8e1f0f1e)) (q (w 0x241c49b88af1286 0x387c49d4ec99252 0x248276acea3123e 0x18647668ed50e6a) (w 0xbe47154ed39da6 0x23f444f88b91216 0x2ee47698ed791fe 0x186430e86751aa2))) (q (q (w 0x163476489c70c82 0x2b344ac4b6396c6 0x25843c786970dfe 0x232470f8b5d037e) (w 0x241c49b88af1286 0x9a44594ec99252 0x228c4538ae9115a 0x1e145664ed388a2)) (q (w 0x6fc49d8ac516ba 0x247c1088acc8f0b 0x6fc3c28e1f18fa 0x77c03580aa8f0b) (w 0x44c1a28ad30157 0x94421e89030232 0x66c17c8e5d1cde 0x24bc4a38941098a)))) (q (q (q (w 0x143c28921127a 0x230476888bc8f0b 0x388a3c2ced30f0a 0x242c48284c505f2) (w 0x23fc47d889f1172 0x3b2434a86a10f0a 0x1e16092865d16c6 0x228a2c0c5811939)) (q (w 0x582481c6a102c2 0x3a8c48f493d8d42 0x1944350893d1242 0x24f40b088bc927b) (w 0x38aa0b0c6a11206 0x227c45c8ad10d16 0x18bc0b088ff11fa 0x15e4350867d0ca2))) (q (q (w 0x13020b0c7850af6 0x3462345c42b16e6 0x368c0d0832507a6 0x16342d2851d17b2) (w 0x3b32481c50f1152 0x27e44cf493d896e 0x1a2c481893d0cf6 0x39746bf870f0ef2)) (q (w 0x2294459850f05f2 0x114445188a715d2 0x5dc41d468b84da 0x188c49ecd511207) (w 0x277a4fcce1f1daa 0x1c544d4877f150e 0x19ac5e14a878e1e 0x2a1c7558ce50c46))))) (q (q (q (q (w 0x19ae0cd826d0b1a 0x19d425b8bb90e69 0xb2c64647358ce6 0x35444ef882f0fa6) (w 0x19ac39a86230c86 0x24bc4a3819b098a 0x2a5a335c26d13f2 0x24b40df8b5d1812)) (q (w 0x1a2c3358921123e 0xaf4466466b800a 0x230445e889911ce 0x15e435087af0cd6) (w 0x19ae0b087850af6 0x9b417c84c51c1d 0x22e44858ed7037e 0x19ac47f88fb113e))) (q (q (w 0x15ec2bc86a102c2 0x131413441618f0a 0x5860b082a48af7 0x2272335c10f1cb9) (w 0x15ec408468b8d8a 0x204c34a86a1102e 0x1cd60b588488d8b 0x188c72d83a309e1)) (q (w 0x3a8470a8dd30a02 0xdd424444f18952 0x1dec3cc81df10ce 0x1e3c3c38a150dfe) (w 0x66c2dd82511bca 0x24dc457896112b2 0x114456e84f10d46 0x13c65bd864086eb)))) (q (q (q (w 0xdd60b08ce306e9 0x2dec71c8ce30af1 0xdd44a187858d46 0x241a1bac1610952) (w 0x58425483750f0a 0xdd43c288c886eb 0x25820b0c1610952 0x3a2c4944375857a)) (q (w 0x27e652b88068f0b 0x295e0b082a110de 0x18542298c090529 0x36340be88a288a7) (w 0xd240b0878514ae 0x24a41ba88ae8f0b 0x1e141a486a10d2e 0xddc28c8d9486eb))) (q (q (w 0x1bfc3a3879903b2 0x2d743c7878d142a 0xffc1288349037e 0x24a449b88af12b2) (w 0x1b14403474786ea 0x1a5476982a11b1a 0xd243c283750e8e 0x5f4405437582c2)) (q (w 0x250c49082a10d8b 0x31ca1bac16106ea 0x131408780cb1966 0xa840be88028197) (w 0xdd447d890702c2 0x3a7c2b488d086eb 0x2d7a0b0c37502c2 0x2b2c18786810582))))))) (q (q (q (q (q (q (w 0xfe42c685930e52 0x12242f48bcd07f6 0x1e2c39987990f9e 0x16ec6f2878f142a) (w 0x250c4ac896104a2 0x25344838937115e 0x1a8c352869911da 0x5861ba84a902c2)) (q (w 0x11721bace631251 0x34340b0445d966a 0x38ca2b4c3750d42 0x39c23a3c58710de) (w 0x194444e867705b2 0x1d1e3a3816085b3 0x201c4968e1905b1 0x18c422885870e8e))) (q (q (w 0xb662b4816106ea 0x1a2c25b8b9b1d21 0xdd40b085691ca6 0x23ac6d6468b8ca2) (w 0x22744d283a701e6 0xa842b48451110e 0x19440b083750c62 0x2e6c0bb8e4a8e8f)) (q (w 0x15a43458747096e 0x3cc45b468b86ea 0x24b40bb883b0e8f 0xb662b482d90d16) (w 0x1a2e43787470b0d 0x2b5408c81130155 0x10f41368e6f10e6 0x209c1a282f91cba)))) (q (q (q (w 0x66c2a38251000a 0x2ae0928177098a 0x2ae05581771041 0x2ae05581771059) (w 0x3b2c05581771069 0x5842b4868b0b0e 0xa8471940ab85b2 0xdd42b4868b0156)) (q (w 0x5bc40340ab82c2 0x10f634583459056 0xbe42a3c26d10e5 0x10f415088bd0596) (w 0x94448f868b1056 0xb6405588a3124e 0x2ae2b4816106ea 0x9b417c805910e5))) (q (q (w 0x247c0b082a1117a 0x249c1288695125a 0xdd405588a30ad2 0x1f9450c882a80b3) (w 0x161c403817902de 0x1662b4816100b2 0x2f5216cc2f91165 0x188c3158cdf0792)) (q (w 0x3f41708b9f089e 0x1a2e719843d896e 0x288a3a3c1610b0e 0x18fc11d85b905f2) (w 0x1e16262862707fe 0x1e1445bc16b10ad 0x94445b47859aa2 0x2ca42f647858f0a))))) (q (q (q (q (w 0x1d043cd8a9506ee 0x1eda1bbc3ff0dee 0x233412883770ef6 0xc8c3c28ac51586) (w 0x354422786230c4e 0x197425b80f3087a 0x3ab443686950c62 0x15a402c874702c2)) (q (w 0x16439a83750156 0x3a7c733858680b3 0x11443518baf1a1a 0xaac055c05902c2) (w 0x12a4750850a86ef 0x204a39ac0590ad3 0x338c02c47479c76 0x2fd44b047358e6a))) (q (q (w 0xdc4044478590b2 0x1641bb80ab01ee 0x13cc39a869900fa 0xa0202cc16100b2) (w 0x1bbc0d081f10586 0x46416481c70de6 0x2aec5468b95052a 0x29220b0c26d0e46)) (q (w 0xffc6bb41c789c2 0x156c61f43719292 0x1cd662b88c286ef 0x32823dbc5cf16d1) (w 0x7cc1d184130bc2 0x9cc694866291d7 0xa84576882091db 0x24ce0dc8932934b)))) (q (q (q (w 0x19940a587010526 0x2604395897d000a 0x3741408199032a 0x1cb4507826d0506) (w 0x2a3250cc251061e 0x37450c86491266 0xa0c395897d000a 0x9b41408199032a)) (q (w 0x944187872d141e 0x19142c68c569433 0x1a74289883b0a56 0x2864415882d105e) (w 0x18fc1408bbf0326 0x2604507826d10e6 0x1cac4be8d170e5a 0x216c3da8251061e))) (q (q (w 0x57c41c4a19934a 0x44426b88e29447 0x19146b88d0b022a 0x1a7441d411184da) (w 0x2efc088815f1056 0x283c4c08a191446 0x1cac396897d1352 0x1ed40028251061e)) (q (w 0x1a9c41a4111934a 0x1a9c4ad41159056 0xac44c244d79256 0x51c0de87231576) (w 0x53c54d8a510f8a 0x51e322826d01ba 0xefc0a4870113f9 0x2a6c62b847507b6)))))) (q (q (q (q (q (w 0x26a43e28d0b0d02 0x1c3c55d82450492 0x19140a3828315a6 0x1a9c4a4895d028f) (w 0x24b20a4c26d0d3a 0x248c493869b028e 0x44408a84d70292 0x269413687b5000a)) (q (w 0x1a042f28c568223 0x1c3c55d89a90f8a 0x1914136828315a6 0x51e0a78a9a822b) (w 0x2a5c6da80470de5 0x1eec39189a91ae2 0x37407181470f8a 0x22b43228601022a))) (q (q (w 0x228c34e86a71166 0x1408888b1103e 0x4464d287b50546 0x1c8c55d808f0501) (w 0x3484426414784da 0x52631f811105ee 0xac62278ec1088d 0xbe417b814910b9)) (q (w 0x52643681118222 0x14e40c9850d0a55 0x1c06358878b03b2 0x24ac49c87c91211) (w 0x21dc0cf85dc930b 0x1d843bd878b193a 0x1834323845f0eba 0xd242c786631abe)))) (q (q (q (w 0x117e3dd8779188a 0x384499810d052d 0x2d42086c26d01b6 0x73a43bc3010386) (w 0x28662a5854900ba 0x4ea52bc61b14f9 0x12742824a878402 0x63c0c8862c95a3)) (q (w 0x5e40b187d8831f 0x2a1e00d8a868fb3 0x119a569c4db15a1 0x86c4784ad586a6) (w 0x2dfc6724ae98a56 0x2b5626f8ad495db 0xda2113c637044d 0x35aa594c3e10032))) (q (q (w 0x137c6744b358636 0x2d7e006812096a3 0x2d8e199856f0a61 0x2da60e2834f1775) (w 0x2dce16782c517ad 0x2dfe20f82630185 0x352a579cd9715e5 0x15225cdc63709c2)) (q (w 0x2ebe31885130aae 0xbb43e581f90f99 0x163c2878a170b76 0x237c02e882283f3) (w 0x1b4e16986d285db 0x27f25ddc62b131d 0x17bc0ec83b7041a 0x123c1d04bcd84a2))))) (q (q (q (q (w 0xc7418f846697ab 0x1734340877497af 0x1a9c6074c738b72 0xbe43228956981f) (w 0x31f62ab852c92af 0x323632486471a51 0x117a640cc810bd9 0x9b4334445f8a1e)) (q (w 0x2ce42ab83408cd3 0x4d40ad87ad0796 0x12ac079802d089e 0x189c30e82c1131a) (w 0x1a9c6864ca1886e 0x20860af88209967 0x1c1239fc5650e7d 0x389c43c47378e6e))) (q (q (w 0xbe41368a7b14d6 0x2ffc3d688930c8a 0x16ec3bb85710542 0x346600b80110036) (w 0x14b4295832f0b69 0x271c4498ca710fa 0x222c0c8818b03ea 0x224c5078e9a9a97)) (q (w 0x1d6454a86fb0dee 0x9446a5856b0c7e 0x33cc3d0888b037e 0xa843ab84030f5a) (w 0x4400d81910546 0x6fc68c46fb802e 0xa8c3ab84030f42 0x64400b80110036)))) (q (q (q (w 0x345a37dc6fb112e 0x1eb43d082f9159e 0xa8c15087570806 0x4400d81910c8a) (w 0x222a567c6fb002e 0x21f42b58bff1312 0x1c8c3c587d3171e 0x1e840df8d170e3e)) (q (w 0xa843d6840305f2 0x4415187570322 0x2b3c449801b002e 0x38aa567c6fb112e) (w 0x8bc3ac87a105de 0x15ac2af87570f5a 0x1a5415182a10ae2 0x4400d8651138e))) (q (q (w 0x346631981fb002e 0x352e2b58c3f1a95 0x352c3ac8e05171d 0x100c13682cd0f42) (w 0xa8c15087570f5a 0x64400b80110036 0x1bec5678d191126 0x21f42ab8dce8df7)) (q (w 0x62c0fa865d194e 0x63a567c88b0322 0x2b3c44986510866 0x1d5c31988811d1e) (w 0x5c15087ad0546 0x21f20c7c01b0022 0xbdc1178e2b0aca 0x271c34a8847060a))))))))) (q (q (q (q (q (q (q (q (w 0x18cc10081fb0ca2 0xa843d682a30eae 0x14cc00d80170022 0x24fc4454201831e) (w 0x1cac2c5887d0aca 0x2c0438d897d141e 0x20fc166826d05ee 0xa843d682a30eae)) (q (w 0x20fe00d80170022 0x14b42958c3f12cd 0x1c6c507858b10fa 0xb3441f88471602) (w 0x63c0df82011126 0xa843ab87ad04da 0x6440c581f50546 0x63e00b80110036))) (q (q (w 0x21ac3008d3b0eed 0x4400b82a10f5a 0x303c70841f58036 0x5ac43c81f51102) (w 0x7ec0c8818d108e 0x6c319818f112e 0x1bca0fac0170022 0x80602380c50052)) (q (w 0x2a1414181d3044a 0x1c8c55d830f1ae2 0x29ec63987d30e66 0x4400d82f904da) (w 0xb34322886b002e 0x2d520e9c8791102 0x20fe0cd86f385f2 0x15942b987590eae)))) (q (q (q (w 0x4400d86010eee 0x259e166886b002e 0x156c2b08acf0ead 0x4400d89671102) (w 0xa844324967802e 0x63c44b81f512ce 0xb2c6a9881c83eb 0x1eb413682f910e6)) (q (w 0x1d5c44582510542 0x6c00b80110546 0x6346fa8ad892cf 0x2af42444b5583f6) (w 0x2d543d085bb1a2e 0x5c008801b07fe 0x2d56445889705f2 0x1e7c0ee83730a79))) (q (q (w 0x345c38f86b10f16 0x34443d085bb037e 0x21f45aa88790d46 0xbe4445825112ce) (w 0x1d5c15087ad112e 0x6c00b80110546 0x188c6a8881c86e7 0x1d6468b8e2b1d06)) (q (w 0x2ffc56385650f42 0xa8c3ab83730d42 0x7d444982a10f5a 0x1dac0c7889705f2) (w 0x5c008801b0df6 0x345c6048b5c831f 0xdce151886083eb 0x924161878b0091))))) (q (q (q (q (w 0x345c6a386f30e3e 0x6c15187570336 0x225c17c80170022 0x4400b82a10f5a) (w 0xb340a346f38036 0xbc43c7811300d6 0x225470b889305ea 0x1dac05581f516ba)) (q (w 0x1d5c13681bf1bf6 0x1bcc317869b0546 0x145c0c78875110a 0x4400b82a10f5a) (w 0x32cc0e941478036 0x3a3c44b8bf31126 0x223c318855b0a96 0xd9c440818d0322))) (q (q (w 0x156c2a7854b0b9e 0x6340a388810c62 0xa843d6818f0322 0x6c0088017111e) (w 0x17c467c8366828f 0x18c456c854b0b9e 0x1594295818d002e 0x21e20e9c1910316)) (q (w 0x225c13681bf09ee 0x190461f87570d4e 0x5c008801b0546 0x14ac2cf8893059a) (w 0x13de0c8818b0aca 0x2e5468b81c50ecd 0x1ccc3918abb152e 0x191413686630f8a)))) (q (q (q (w 0x13dc317889705f2 0x224c16681d30f42 0x1594295858d0b3e 0x6440c5814710fa) (w 0x1eb40c7887510d6 0x4400b888f0542 0xa8c44741478036 0x1e2c3e989888317)) (q (w 0x6fc68b871f0e46 0x16ec17c818b0eae 0x4400b82a10f5a 0x223c0a3888b0036) (w 0x74e166830e8317 0x32bc27bc4bd1905 0x14f42dc81d31126 0x21f46a5876b0692))) (q (q (w 0x1e2c548872b159a 0x1c7c390897d0d62 0x1dd40c788751a2e 0x223c15087ad0316) (w 0x4400d8251037e 0x1bce0a3888b002e 0x1bee3178695045d 0x6643828cff1c61)) (q (w 0x1bd438781d90da6 0x6fc136888510d6 0x1d9e1a482f105ea 0x14f42dc84f70d1d) (w 0x13de1a48979142a 0x34a43ce84911679 0x259455a84bf00d6 0x182c308887907fe)))))) (q (q (q (q (q (w 0x14f429d869d0b7a 0x25e450a84f713ca 0x1dac1a4876712fa 0x224c653887d1a96) (w 0xbbc17a82f10df6 0x7ec0df82510de6 0x51c445888510d6 0x1dd40c788750a66)) (q (w 0x223c15087ad0316 0x5c008801b0ff2 0x62e44787f906e6 0x33e42af86951c21) (w 0x18c40fd8191031a 0x2b644e38dba86e7 0x224c1b980ab0aae 0x18c41518757159e))) (q (q (w 0x1eb40a3818b1102 0x223c0c788750542 0x1fe40fd8191031a 0x2ae00b80110036) (w 0x36e20a3c98d1535 0x1384113418b8776 0x63e1288956831b 0x1464227848d0ccd)) (q (w 0x123458141918646 0x89e1f0836883f7 0x1d5a1b9c4a7160d 0x40422544bf9cea) (w 0x14e4025853689ef 0x1c3c71687148097 0x58c423451984da 0x4600b80110036)))) (q (q (q (w 0x2c3a29bc4ab089d 0x155c56c854b1a42 0x137c69545398c62 0x2bdc4d88d4e8a7b) (w 0x4405546f384a2 0x1d9e2b086408023 0x1e7626d849b0a09 0x119a3fcc4ab1791)) (q (w 0x4459a481d8c66 0xc7440e88ee90d7 0x23ba43cc011063e 0x2d0c3d6487d8c66) (w 0x342c3e987231ae2 0x289443e846d0206 0x13843ba884702c6 0x21ac3b78879097a))) (q (q (w 0xea418e831b075e 0x21ae008831f074a 0x4418f831d08d9 0x5ac5128a3110fa) (w 0xebc4358cc102fa 0x114400883a50752 0x21e634a8b7690d7 0x177a43ec165108d)) (q (w 0x22162a78549047a 0x308a445c4e11039 0x15ac53e488f8abe 0x20046538889112b) (w 0xc6c1d783210bc6 0x197400883a50752 0x259e255844692cb 0xc6c4b287b10edd))))) (q (q (q (q (w 0x2bb24b2c011063e 0x1c5c5818d890c16 0x22543ac858f0336 0xe9419085e30cba) (w 0x111c246844b01b2 0x1c5e008831b063e 0x1dbc25b8177003d 0xc7c18d84470e2e)) (q (w 0xe941d489651982 0x384c4778011075e 0x441d283a9075e 0x42e08588468e2f) (w 0x2596008831f1d0d 0xe3c1ca8093084d 0x2ad62bb88ee9463 0xc7418d85e31462))) (q (q (w 0xe941d483af1c26 0x28c638b87570022 0x40404a8ab50729 0xc6c2258a310956) (w 0x9f4709831f063a 0xea44b287170eae 0x1c5e00883af074a 0x23bc38b829f0f59)) (q (w 0x1e842af854e92cb 0x153e19081b7037e 0xc7c18d82890895 0x190c31682770022) (w 0x18bc38b87ad063e 0xe941d483af1002 0xa5a144c3210022 0x1c1c1398beb08ae)))) (q (q (q (w 0x65c0ce89e50d72 0x16fc29d851d069e 0x7fc3918a150efa 0x2c0c3e287bb0f82) (w 0x223c3d082890a1e 0xc443aa862f0a9e 0x163c4b28757063a 0x197440088950eb2)) (q (w 0x178c190831b1c26 0xe941d4886b17de 0x223a0ffc011075e 0x2e343d082898c62) (w 0x191458187bb142a 0x1d5c18e81ff0eea 0x200444a875912ca 0xea41d78e130cba))) (q (q (w 0xc84008831b074a 0xc7c18d8a690bc6 0x5c466041ff8022 0x2cec3d88c150f52) (w 0xc6c0ff876f0896 0xe941d483af063e 0x7fe38b87ad0022 0x115e4bc8a150d6d)) (q (w 0x2bba2a7c56d14f9 0x155c37087591302 0x1e843188c2310f6 0x1dbc06c8c15097e) (w 0x111c3d8844b091a 0xa7c3ab831d0642 0xc6c18f8b3b0f52 0xea44358bef03fe))))))) (q (q (q (q (q (q (w 0x12fe00883af074a 0x2cec35bc87d0f51 0x12fc660831b063e 0x441d783a50752) (w 0x163c6448888897f 0x86458847178b1a 0x223e677852f10fb 0x1d2c64e827f0cc5)) (q (w 0x37943c3877b1302 0x9fe287858f0c8a 0x26043cf836f18dd 0x2b5c38d871f0ef6) (w 0xa8c3d4810f052e 0x6dc2a4826d0b72 0x2fbc18e87270ac2 0xdb41d783a910d6))) (q (q (w 0x163c0ff84bf0f5a 0xe9432e854f0eb2 0x178c19080110636 0x117e419845e86df) (w 0x117c08582a31449 0xc44317836f0f42 0xebc1d4886b17de 0x19742a7875903fe)) (q (w 0xc84008831b074a 0x12fc3d682cd0bc6 0x1e84318836e8217 0x1d64085877504fe) (w 0xc842f1865d0a9e 0xea44358bef0636 0x7fc00883af074a 0x161a085c4bf0f5a)))) (q (q (q (w 0x7f4226427f8546 0xbbc3ba86fb0ca2 0x36bc67d8d73096e 0x328c3b2816f0e46) (w 0xc842f182a30f52 0xd243d6831f0636 0x42c3b7827f0f42 0x21ac5f781ff097e)) (q (w 0x441d783a50752 0x11363d88cc086df 0xdbc31787750af6 0x42c3b7827f0f42) (w 0x21ac5f7831f0636 0x441d783a50752 0x13da085c4bf03fe 0x115a13fc2a312ce))) (q (q (w 0x1ea4363838100ca 0x1eec3e085bd08aa 0x19844d9898301e6 0x111c225848d0976) (w 0xc7c18d83110eaa 0xc94215842d0c1a 0x33041ff8585064e 0xea44358bef0692)) (q (w 0x163c00883af074a 0x9fc0ff86110ede 0x178c190854f0eb2 0xc6c18f84bf0216) (w 0x179a192c011074a 0x43c1ff8297157a 0x16e413f87a91982 0x15840db85490546))))) (q (q (q (q (w 0xc943d086310e4e 0x1dbc2a787590b1e 0xc7418d83210bc6 0xea44358bef063e) (w 0xdb400883af074a 0x42c30a84bf03fe 0x113415186b68217 0xea418d83af0216)) (q (w 0x42e008831f074a 0x7e00f815f108d 0x4418d831f12ce 0x1c5c534898284ff) (w 0x155c02c876f0c8a 0x13143d08631110a 0xc842f187750af6 0xdb418f831d0636))) (q (q (w 0xffc4358bef0216 0xe941d4827f1982 0xc960ff8011075e 0x1b2c3d486e110f5) (w 0x21ac5f780d901e6 0x441d783a50752 0x1d5c25f87ad03fe 0xb546d7844b0216)) (q (w 0xea418f831b0d86 0x1eb400883af074a 0x163c0858757097e 0x16246c687a886df) (w 0x29f42ab87a10692 0x178c32e836f1112 0x9fc18f831b0642 0x1d5c0ff886b17de)))) (q (q (q (w 0xebc1d483a50216 0x155c407436f8022 0x16432886951b22 0x9fc192836f0ede) (w 0xc842f184bf0216 0xea44358bef0636 0xdb400883af074a 0x7fe477810b83fe)) (q (w 0x34b213fc4df1a59 0x195c746432589b6 0xe0634c8ad086df 0xe3c216cc1914f9) (w 0x115e07a844a889b 0x2332005c0db0015 0x4c085445f9b0a 0x104452f801d1642))) (q (q (w 0x14144e9850b09ba 0x5bc41d410b8d3a 0x112a27bc4ab097f 0x162a292c98f0a4a) (w 0x153e507898115ce 0x2eda2c2c60b0cc9 0x2342308c40d0832 0x31b432046c799ce)) (q (w 0x267c30e86230792 0x2332365c449089e 0xd7c3db47178542 0x251c73a890a8e4f) (w 0x84c10e81808f63 0x5f440b418183e6 0x205a407c7170427 0x258438b88338d26)))))) (q (q (q (q (q (w 0x334401e81b28e2f 0x1d2464b4847889e 0xe40d9856b0666 0xf47214847908e) (w 0x260e199874892cb 0x2e20c0c5650301 0x33721f3c0c307ce 0x2e0c41d49839306)) (q (w 0x26ce16682cb12c6 0x8644d981931509 0x26ce13e81af043a 0x2574518c25103b1) (w 0x26cc38a86b10302 0x64c6888947037e 0x9f40d781b31166 0x6fc1a48e308303))) (q (q (w 0x26ce65389628367 0x1a8c25489650301 0x74a0c0cafb125a 0x32cc4ae8a6984a2) (w 0x25f43968d17128e 0x21743878a0f05ee 0x6044b182cd150a 0x64c4598afb125a)) (q (w 0x6064b082a312c2 0x1f0c140860f15ed 0x32743c1877f1576 0x58c40b4ab58b1e) (w 0x60638b885d0302 0x142424d84a71651 0xfa472b47178a0a 0x10cc467846d08f6)))) (q (q (q (w 0xfbc2334abd8c72 0x20ea567c6390a92 0x38346114ad78946 0x12d4251801295cf) (w 0x18e41af8b0895db 0x2c1e2538dee95df 0x54e06480d102a5 0x3342584c4371859)) (q (w 0x2c140ad4b118956 0xed4195415582aa 0x2c162b98568876b 0xaa415286a316ee) (w 0x2cd626d85ea8553 0x2cf620586a70a01 0x115a5aac51318f9 0x3cc41d4457866a))) (q (q (w 0x2fae25184489707 0x143c43381bf1435 0x20ec6a889629437 0x14625f9c2cd0596) (w 0x9b42c58a1b064e 0x3374313852c864f 0x380250dc3330ad6 0x14da607c5650d42)) (q (w 0x12ac281453781e6 0x10dc07784489833 0x31b62b88bfe985b 0x144c65f8c53175d) (w 0x22c2e4836a98a7 0x25b40d745c9801a 0x1e2c589846292db 0x22c40df829b140e))))) (q (q (q (q (w 0xa6e1a4811709aa 0x11b2503c0b315e9 0xeac25d4af5823a 0x15ac0374b138746) (w 0x2fb41a9801280df 0x31be079882097db 0x129c6378a5d089d 0x1a7427188431b26)) (q (w 0x42414e4a5d886a 0x1f7c4f5853702b6 0x237416082d1131a 0x1f3c4c0879f0cc6) (w 0x22fc2c788b90f96 0xa7658c88428213 0x1f2c084898103f5 0x29744668645053a))) (q (q (w 0x7ee21988bb117e 0x278a52ec3391a39 0x2a0468549e385f2 0x361c0d24a81931a) (w 0x941068351058a 0x7740ec8d890cce 0x1e6c39186ff1302 0x6fc1288d950f4a)) (q (w 0x37643098350841b 0x940d286e90d66 0x1bfc50a81dd03b2 0x9443d287990e46) (w 0x10346c94c6f837e 0x11414c4c738832 0x2dc0b38309015a 0x1bd437e897d0daa)))) (q (q (q (w 0x1160d2809d03b2 0x59c3098c350235 0xc240df82930532 0x437a897d142a) (w 0x1c402281dd0006 0x2e2445c8c730fbe 0x1b4436d86cf0dd2 0x11cc0f886b30c5e)) (q (w 0x17742de85bf119a 0xb1463784890b76 0x94428b88c3116a 0x210a000c3f7037e) (w 0x1374593404582ce 0x233402287df18e6 0x16542cb800113c6 0x145c46183f7041a))) (q (q (w 0x34444608251028a 0x138c55c88cc8003 0x12f44218d9305ee 0x142c28484af093e) (w 0x230409281bf0002 0x1c745e540019a22 0x233445d8b1900e3 0x15944218d211a76)) (q (w 0x23041518899037e 0x36cc359409d9a22 0x69400086e90cbe 0x2aa401282c5131a) (w 0x1cac0ee81d9061e 0x1c7c4be86b10f3e 0x23040df85171186 0xa8c44c82511a22)))))))) (q (q (q (q (q (q (q (w 0xae2012c565118e 0x188c4c5854106c2 0x40c270846b08d2 0x945bc82991176) (w 0xa8c44c81bf05ee 0x15ac2b28d111182 0x2012c8430c5e 0x263425e8505091a)) (q (w 0x233417c89e31572 0x22640df8251004a 0x231c68888c10546 0x57c4f540018aca) (w 0x446586c71086 0xf8423440018aca 0xf540f587d2804b 0x231c1288d1f1572))) (q (q (w 0x6fc46188b5013a 0x344446082a31132 0xbe432086331176 0x2760008d21119a) (w 0x231c42184d51571 0xbe404e88cb181e 0x348431988cd1176 0x22640df80010c82)) (q (w 0x668882a31182 0x16ec0df8cd714a5 0x276c1998894813b 0x2712056c61d0c36) (w 0x1c8c3e68789013a 0x232c17c8d1f0fa6 0x231c34e88cd0d46 0x56a04ec0010d4e)))) (q (q (q (w 0x1f4c0518733153a 0x12f409a8d0b0132 0xbe443588cf01ce 0xcf444781548133) (w 0x26407880a5814a 0x219459a8d93095e 0x226412885131196 0xe9c2578cc68133)) (q (w 0x14ac557815a816f 0x29f424f8be1006e 0x4bc43580b71b26 0x308c1af8099023a) (w 0x1a9c4638d3f0806 0xa8c318869d119a 0x23044d285570a26 0x26600086a3013a))) (q (q (w 0xfac2da81f31431 0xcdc5f083670a56 0x144c573805b14fa 0x12bc05240b7801e) (w 0x54a052c513016e 0x14ac1e48511155e 0x1eb4068896d16aa 0x2b9c097805b014a)) (q (w 0x144c15186310d4e 0x27446089a50aae 0x29604c80010d46 0x308c1c389f506cd) (w 0x1a9c53e89d91672 0x155c28982a30c62 0x1a8c04e88c1134a 0x2de05280990002))))) (q (q (q (q (w 0x23c402e81f30a71 0x155c19783c906ce 0x3222068c3a30a26 0xe8c44280d11a82) (w 0x434e86a7016e 0x144c2ab82a30c62 0x604c809d1182 0x40788e250269)) (q (w 0x155c28989a5014a 0x2d22000c09d1182 0x12343ef88b90802 0x4d401680830116) (w 0x11d45e6402d81e2 0x1e7c3e98b031a16 0x1c7c39189810d62 0x163c32282990e36))) (q (q (w 0x17042e18957058a 0x26617c82511416 0x2c0c23b83bb0e15 0x1dec4c0874b0a36) (w 0x9d428682950e36 0x2640db89330a96 0x16e42e0802d0206 0x163c16082c5059e)) (q (w 0x5144ab8a0b0c8a 0x269417c82511196 0x233446388990d46 0x348465982a3154a) (w 0x22fc27988c3116a 0x8631880210002 0x2e3a016c2410165 0xf34285409d9936)))) (q (q (q (w 0x1f7a052caa10bfe 0x29421080b382ce 0x2742dc865d1086 0x233432289c505f2) (w 0x22fc01088c11a42 0x27426986a70002 0x445f89c505f2 0x233432280211182)) (q (w 0x12a465440219a42 0x232c35186410c3a 0x329402c40218042 0x41518d751176) (w 0x29646584a91196 0x2de42184ab1041 0x19144b589ab1605 0x46e05b8ca481a3))) (q (q (w 0xa720a9c69d1561 0x54c46686450212 0x7ec19d88bb1b26 0x3d42278433086a) (w 0x15e405b80a51952 0x46c010800103a2 0x18cc69540a58bc6 0x29605289c48213)) (q (w 0xbe408b88e71959 0x32a421484331176 0x156c421811b016e 0x12f401080a5118e) (w 0x46c0c380b28237 0x29446386a71086 0x364c32b86888237 0x206c28084170bea)))))) (q (q (q (q (q (w 0x13746f78d92834b 0x2334317881b034a 0x29446386a70236 0x142a010c021016e) (w 0x233434e80b318e6 0x138c4218d93094e 0x232a052c8cd09ba 0x12f425484ab1502)) (q (w 0x318a059c48d014a 0x22fc3228d0b131a 0x46e05284bd0002 0x297c0fc8de71181) (w 0x10d40fd89c50f5a 0x22fc0798449086e 0x2cc25e80210002 0x1f7a052c11b014a))) (q (q (w 0x231c3538dc3008a 0x232a022c0b3014a 0x364a052c04519c6 0x274c05a83790ca6) (w 0x1a8c05980010a16 0x11605280451196 0x29602280b70a09 0x2ce08f811d0f59)) (q (w 0xd0c46082031761 0x21940598469119e 0x80c5c689c48167 0x231c35188cb1182) (w 0x233400088bf0d4e 0x357205ac0a50d3a 0x210c26a80d1091a 0x2cc45d87ad01ce)))) (q (q (q (w 0x13cc0888021008a 0x1a7446686a31196 0x1a9c4638001117e 0x328422440b7814a) (w 0x4440a280b513d6 0x1a8c465895709e6 0x27141288001117e 0x1a9c463869d119a)) (q (w 0x13cc08884ab014a 0x124a073c0a50d46 0x44405b80e701e6 0x2de05286a309e6) (w 0x152c068862715bd 0x26442181b709aa 0x16e405b8103025e 0x18fc12882f91416))) (q (q (w 0x22ec05a8631138a 0x231c46688cb0166 0x294353869d0d46 0x445f8021008a) (w 0x210a000c8c3116a 0x600088bd02d6 0x1ff2010cda10aa5 0x162000c0011c7a)) (q (w 0x2ecc04e404599f2 0x2e3c3c78723037e 0x2963508dfa8133 0x2e82059c00d0201) (w 0x1e2415740b58686 0x89c28440b78e46 0x18cc26f827f103a 0x39e2b98d3a81a3))))) (q (q (q (q (w 0x13e208dc5651a41 0x2d0411d41a58ee6 0x2dc3e641eb8c5e 0x249205bc6810fa6) (w 0x17411841f9898a 0x27aa0fdc5490a96 0x120c3164203828a 0x33606480cd08d6)) (q (w 0x11fc55e80d30c59 0x10cc06684490896 0x1c9a069c5130c72 0x16846c7420d8c72) (w 0x34a13ace570483 0x30041b4429d801e 0xfcc01642af965a 0x237c1768366805b))) (q (q (w 0xcde4c589768613 0xcda1b0c0011191 0x1a021ddc3e507c2 0x189c44a43d585f2) (w 0x252a200ccdd0666 0x136c28a447385ee 0x26a44a744778756 0xe3a249c5bb142a)) (q (w 0x127e6a6833317da 0x31da257c99307a9 0xe8c3f044d38116 0x139c31b8bce8a2b) (w 0x155410645418ba6 0x8b61168682841b 0x10c22cbc6971875 0x3352063c479018e)))) (q (q (q (w 0xd5c1c9443186ca 0x3d459843938102 0x111c28a834088f3 0x32418e45159952) (w 0x17d60848d2f0fee 0x122a059c0150165 0xae201dc4470076 0x8fc53242b98cae)) (q (w 0x18b6328868d153e 0x10cc65485f51401 0x1a0e34b862c8cbf 0x16ec05b860b1629) (w 0x26045ef469785f2 0xa8c40a46cf8ef6 0x38400546d19162 0x2e9c06282848017))) (q (q (w 0x9b438f87151ae2 0x9c19446d585f2 0x1b6e4c2895a8653 0x3372327c4ab0c9d) (w 0x1bc30e835713fe 0xe6c24b46e99712 0x3bc148439b8932 0x14ac1108290892f)) (q (w 0x2b9418d42218352 0x7fc3bb44998a5a 0x126624c81ad0dfb 0x19e2393c1790fd5) (w 0x35e448b474b8966 0xdbc00c47739142 0x2d5c0ee436f8bae 0x59c426406d80da))))))) (q (q (q (q (w 0x395c29447778fca 0x111c25180b28f5b 0x2d523efc4350896 0x144c72b87ad1a7a) (w 0x3d41d447e18aae 0x129c6d147eb81d6 0x17240d747fd8936 0x1bf42ae83948b93)) (q (w 0x314a2aec31d0636 0x18dc0e3481d8aae 0xa541158296838f 0xc3c10586628457) (w 0x129c400420b859e 0x26fc54d42cf8936 0x208617c82d1061e 0x2072421c4a91d21))) (q (q (w 0x13741c0481d8a66 0x21962538e968703 0x3a62435c6a319cd 0x15543db488f8d46) (w 0xc9621c83248aab 0x2bd2363c6a30d8d 0x138c0a947b78876 0xeee27383ba82a7)) (q (w 0x2daa300cab70c01 0xd7c56748958942 0xcde27383369133 0x2dea021c26d0085) (w 0x144c29c463b8c76 0xc5618a88f28a73 0x310245ac9cd1025 0x1d8c17448b981fa)))) (q (q (q (w 0x55410c815a8ec7 0x33bc0aa4035806a 0x25d40aa42198a22 0x1cd62be873482ab) (w 0x3312120c32f0481 0x2a8245dc69f0cae 0x4c37e48bd9456 0xe84266822c917f)) (q (w 0x2d3a116c64b0f2e 0x11d433243a183e6 0x310c1c7464b8c8e 0x157c11d83550bb6) (w 0x1e5e3228b028bb7 0x1eaa460c2d51369 0x1552461c11d023e 0xc7c00c8a7d06c6))) (q (w 0x112c58483cd086a 0x30c22aac513089e 0x106470948c785f2 0x138469648c9881a) (w 0x129c70948cd8c6e 0x8df8936 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711581748),(2,67),(3,9187519006129790722216),(4,1040449724912705683),(5,14499438108649850052614),(8,163),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(16,633902378211985201343145492646),(17,34155733401252737667211269),(18,999917328803684502),(22,16040190086),(26,76170444013854373186871444),(29,5071152112789361013403091452731526),(33,108209781791927237704228868),(34,77380587629360880324771927),(36,108202661339683947062591529),(37,886463599641378489965073776712),(44,1139536063473451095),(47,8191322753158112985223),(54,89469365989441437534855206),(55,1121522215256924358),(56,1724948482110046239),(58,79792683087188193097859076),(62,9372085527155850346583),(68,2031772),(71,51509734987502575367690101888523583492),(76,4685968447312864198697),(77,7379454324941129851014),(78,38387896273771052065603625),(82,1139547611433148617),(85,1335320),(86,76171514226791410088812745),(89,810733705035423879),(90,1612398074918617129),(91,4686022494356817559590),(99,262472003489930288054682533909),(101,572013784035155993),(102,74357276821027540949966995),(104,633900564232901413448623710408),(105,69823915677937120580886660),(106,1085493418707771593),(115,1121528813467656361),(116,968373436022988947),(130,170428463259667),(131,1540278906014343187),(132,136904097587398),(133,9408961005855583207625),(134,65969227100266819955268136196873854997),(136,9482761497892474789984),(138,38388006967723750465118228),(141,1148554810352247009),(145,14362534021),(156,9224371956933029240979),(158,1139543212245655721),(160,1720444885033295959),(163,14020336229722616733788),(164,1157563659410702489),(166,1441185968840482837),(169,9408961000907780808911),(170,623988277988738370696794767504),(176,71946615459846855299177081501678682152),(180,10470162529),(192,17047003262),(193,1153060609606910157),(194,118210990080133),(195,1153054010859307153),(196,139103322169492),(197,1477231810236194886),(198,1148557009174143191),(199,4686036006804832878633),(200,114853413662641073013882917),(209,10773348923201055662084),(210,37783433305411993916276796),(215,810742502202318980),(216,1026915284316102788),(217,3800421132487279058966),(218,2832521351001025697565294186248716243516326020),(224,2150190453584585897409895756611588),(227,140202833797270),(231,95668787273862),(233,1441220604396478512),(235,77380587539282836839481501),(240,1026941675414061256),(241,10920801280799883427865),(245,633902378322665666335762530401),(248,1769972931565568044),(250,31133566489232894494941225),(252,4686035998007800348697),(253,9076870068535266394289),(255,80273342496881),(256,252559716987521837670137520149),(257,86321931657268),(258,102266259734690),(259,13577312605488510509093),(260,11363649242107861958661),(261,14020966716627682312237),(262,1085494519158989007),(263,11363685274753373192237),(264,10957937993567776972841),(265,139648178307169),(266,1080967826297438376),(268,76171182140351088638009492),(272,70126147164347284642439316),(275,1035942826683719814),(277,93702598165043754723098630),(278,67798375979969928268801065987965812802),(279,633902378470275652120437309614),(280,11879637126),(281,77380587593335930254500013),(285,9187550532977523703905),(288,1085494519158907081),(297,120960708747417),(301,572004986129915935),(302,8892168410377017901201),(303,837766848812695697),(304,14315123785353289572356),(308,4685981958111276752969),(312,2150190453584401461496005454520324),(314,8892371100950639263949),(317,102266662445202),(319,9076811512392852299911),(324,75264155684696749931561094),(325,77380587629366377950445736),(333,5111583206361390863820424969961503),(334,8523427206779433664659),(340,76472970819351033937297560),(342,170428396429350),(343,631423777459952433327421112520),(344,70126147137333933349601433),(347,10201260055),(348,633902378211994207992644591822),(350,4685936918815998263337),(351,633902378359608698477062373582),(356,1387164214124494893),(359,136354543149262),(364,139649251532840),(367,1139514621721690274),(369,77380587593326032367927453),(370,860291444757594268),(371,138551150149807),(372,138551150149788),(374,1148550411634647175),(388,77077913371533560258347208),(392,80273342496835),(393,9150634525732254580777),(394,119998505593084561550655492),(396,218259904036963),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(402,1108009218089869447),(403,31133566426180850310094889),(404,1459208065542299657),(405,1459221259950268420),(408,8560226111637156855941),(411,9445881514500583710918),(416,1026932878649892996),(418,123155772538976),(419,13208377720165357969481),(424,170431214927919),(432,1474612),(435,963883583378350214),(436,1035941177416278150),(437,1035945575865442438),(439,631423777792034362898391646343),(440,1657456611449118793),(441,140752589529289),(442,2031840),(443,140204444623079),(444,140754468610253),(445,8560329695528098078856),(448,140204712927451),(457,8449545648294411444359),(461,1567320846489067548),(464,138551150108828),(466,923326993851793540),(468,932334193106534532),(470,77078319244940828349309135),(471,986377388634980484),(472,119860593524899),(474,1459221260285812740),(477,1153061706769506511),(478,31133049957880832490545174),(487,4990064567963310287404148496597126),(488,76473413554717402019897492),(490,210015244730478),(491,1153060606586691772),(492,1153060607593316540),(494,7933005284632488460420),(495,13134644792563942072388),(499,932341889620869256),(504,92368641335345),(512,76171514195260163705348244),(513,9187519004480523280552),(529,594281345004146902877802709192),(534,76171182117838041390915780),(535,124830151204862002941583385),(536,1040449725516660871),(542,1139542662422372509),(550,623994323909329235073845215428),(553,33249260496571285398601750),(555,115462211051653),(556,1108003719927357575),(557,14094852773212156780569),(558,7221384636383246640998920344600598),(559,9371936889125150375988),(564,122060220711062),(567,1013428127551529110),(568,70126220933327874010955926),(569,1396172512085401622),(571,9187514500331408646344),(572,115458989695109),(578,140752589643931),(579,14698111124),(580,1657386792661942313),(585,15237582624166085443646),(587,846776247694688403),(588,594281345004146879235148103814),(591,626467786025530756280291500194),(599,14094708658024953135126),(604,9445872513899338244253),(607,139648446742553),(608,1720444883154198590),(609,446468079699696563647250176208109058965570),(612,14093884496543895789647),(613,139652338819167),(615,8214655695967844510660144619077663),(617,7785431311701242953865),(619,9482761497890326970464),(628,1564845),(629,139653010940118),(631,1071984270166769830),(632,77380587629361430081011912),(635,1144038015242321945),(648,138554573168781),(650,76775202269755490992537800),(652,11400551763843016368132),(655,1603338098971279396),(656,1603340847749865477),(658,1049454175321366676),(666,8486011239493997764656),(667,123708212748441),(668,75264487748623469815120038),(670,1108009217821368518),(671,120960708944025),(672,1148557009375387855),(673,1121523314164293758),(674,15033663584),(675,3726521559055132393513),(678,125357748822163),(679,126035128835757662777286697),(680,1148557009912176828),(682,343045504424681907401763277617015179870340),(686,69822882403525879189782660),(689,1040447525889581191),(692,9445872508401713160392),(698,77380144848953015792959657),(701,4685981958111478079561),(704,34156139364759487774007332),(706,1711436584522055740),(707,139103724535960),(708,76170591758966841065111705),(709,11363649245956354228265),(712,279807395833728110513388732462),(715,140204713058509),(718,13429734148748914294828),(721,8892375604550803300525),(726,77380587539285585618550941),(729,77078356174462170833584300),(730,1135039063399170220),(731,1135037413527748780),(738,2150098843603384418180325745795078),(740,2553726641501947237528776414671633394313765017),(741,311994441502579288907440308268),(746,125908847091913),(749,5152348606011160997626634615423073),(750,279808000370424893023302664236),(751,1144046262788145326),(752,1144045712428351662),(757,1108007568822427798),(758,13577312605487772540976),(762,9187478466033005797508),(768,572025879736934453),(776,9371959419221404950654),(779,1139543212245459092),(790,77380661434359819607441570),(797,9335174033409237024968),(798,119688342092276803664707650),(805,1711436584253612092),(806,210015244632123),(807,1153045213155139729),(813,1144052860663341242),(815,1121518367771648162),(820,3210012724991264759828),(821,572010484828905497),(831,120959433679001),(833,77078356160951921304895650),(837,9335133490564075552865),(839,1153061708313116862),(840,14093884498192089202719),(841,17046683673),(843,4685981960860659482662),(855,1751936540138848260),(856,3481897),(857,1751958533056086060),(858,1787965337157812228),(859,684627416702812257),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,3121495),(864,15385147558008749203476),(865,4612194980714644938793),(866,126454038577249),(867,1139547611030364308),(868,4169450593402741030960),(869,9445872513350320750740),(870,3318025),(871,15385147566807593812028),(872,1135044003616849944),(873,11363757328498919055401),(874,1049857178344326023271753695256),(876,3318037),(877,76167344708617620161298504),(878,1143996227424518168),(881,2695449),(882,3547417),(883,3219739),(884,633900564195931359708888604834),(885,3252517),(888,1711436586065731629),(889,37783433377478384651042857),(892,3449129),(893,77078356174462170967818414),(894,131951194325124),(895,3547433),(896,8620608459376649271554172371935270),(897,126035017979635242799349786),(898,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(901,262472305979671133941301526556),(904,14765162565),(905,3121461),(907,9445768917363543572679),(908,2548009),(910,3137847),(913,3547447),(914,2555846082366163931527589801771038),(915,131951059927065),(916,14942340130748496445506),(921,3547457),(922,1711466822836895851),(923,1472735356159115308),(924,30528992813381748808515604),(926,3318109),(927,616566985794377865346520776836),(929,4169450589554852831249),(930,3481929),(931,2031768),(932,70126147096801536703266948),(933,1139548160517578940),(934,1896082519909613618),(935,14610298737421724516418),(936,1945622115810689074),(937,8892375602350102446216),(938,80273342496875),(939,756685010740740136),(940,1026900988382969956),(941,10920801280799883444249),(943,3449175),(945,633902378211994207990429679772),(947,1153058410315178153),(949,900800198816596040),(951,1134987379439861884),(953,89469366052500624518725640),(954,1143994578694602878),(955,15033565280),(957,3416421),(958,3449189),(959,3481957),(960,13245334269153927553118),(962,17047683159),(964,3449191),(965,3481959),(969,2271904730338006202848682145497134),(970,963850593599782998),(971,14020097521898996146268),(974,140752589643991),(975,3481969),(976,1035908187637710950),(977,125907571515539),(979,1860053722890649650),(980,684627416702812184),(981,1008886589873487968),(982,8707908163813708087502),(983,1153060609002791112),(984,76775275948592059533041689),(985,9408979020803848028308),(986,138548934582325),(987,1108003719121936531),(988,15385039458423552778281),(990,1657454962584436784),(991,51177427936563469212387987540404125700),(995,13245334264205454065726),(996,1085493419378811016),(1003,85771570872345),(1004,1179673),(1005,14093426709),(1007,986396082614501511),(1008,5050891988826462662457761843183748),(1013,932334193576419462),(1019,136904097587350),(1020,123709488013469),(1022,1013431426019033128),(1023,9408979023553701355727),(1024,136354073264332),(1031,1144051203006275636),(1037,1148550411231920335),(1038,1121527164602982526),(1040,572025878327197725),(1041,1148550411634647206),(1042,170430141186079),(1049,17046896766),(1054,9224493560170953719986),(1055,4685936921013209440297),(1057,139103053660256),(1058,936859236700397701),(1059,9187469451138377777317),(1066,15237474527328594370601),(1071,9187514494832574906515),(1073,5192928284428498070106432272318560),(1074,1153045214564819145),(1075,13134545706772720951337),(1076,124826276857168573095288894),(1077,1139547610292166804),(1078,1278049),(1079,140754468380829),(1080,1148541615004549255),(1081,30527664611779644701933609),(1083,4686022494356817879087),(1084,1148557009912398039),(1085,10330568534579856220180),(1086,990887036851560596),(1087,1144046262788169905),(1089,9335097462319832539309),(1090,628947897750361596845895565510),(1091,1153061709319733421),(1092,1026940575633997924),(1093,9408960997608574828742),(1094,9371914347487110922366),(1095,1139547610292166844),(1096,12618036865013211799574),(1098,1153060608466002139),(1100,8560329705974398599375),(1102,77380587633869427754893516),(1109,12101424440460393652249),(1114,8301719449588602568728),(1115,16107044961),(1116,68916889186249586876154013),(1117,1148550411634614491),(1118,633901471333153050184327495877),(1119,8855419053362740609158),(1120,11363757328498918924313),(1121,8265109703064537825376),(1122,1013431976714641553),(1123,4685981958111746138134),(1124,8302016732800453058632),(1126,1148541614467727495),(1127,8523395679379461947524),(1128,9445872508401713160340),(1130,1144046262788145329),(1132,756688860038086696),(1133,72241878047169870420320452),(1134,13577366650332836864017),(1135,1013431426019295304),(1136,8892344063958369771656),(1137,34714098371530974360876913147404806476809793323014),(1138,4686035996358532907030),(1140,127008023060630),(1141,628946386297930151885490462885),(1142,63140865403075485482535979445863735342),(1143,136349240836228),(1144,71335183677961894102401192),(1147,170430141210655),(1153,139648446742625),(1162,1400681610680434729),(1177,262463237744544753136515039236),(1182,9372085515609166561377),(1183,1441214007326769193),(1193,572025878461734937),(1195,4686036006804832878640),(1202,14765301893),(1203,123709152592029),(1204,1720444885033271358),(1205,1720444885033271327),(1207,1720444882952806462),(1208,1144038015242321948),(1209,3023205),(1210,108313439240333),(1211,1148536116574019782),(1212,3383639),(1213,76473745681695617137934504),(1214,3383607),(1215,1400689311489990687),(1216,3416445),(1217,70126147051756743531069572),(1219,1071984270166614182),(1220,945894393560868001294238335014),(1221,1153061708313116883),(1223,14094540948),(1224,8117549263472565567628),(1226,227057674731542),(1227,1544804497485185046),(1228,1860126292537253975),(1229,1400688211777126460),(1230,16846127252),(1231,1153060608667254932),(1232,170428463489046),(1233,1396163717401845791),(1235,1148539965200285846),(1236,3383679),(1237,3137917),(1238,115462211010693),(1239,115462211281029),(1240,3121521),(1241,76776087272057784441937961),(1243,1148557009912430812),(1244,1153060609405583580),(1245,13208377720165559361615),(1246,120960373399705),(1247,3121473),(1248,66498963705999737037684882),(1249,1148557009912299708),(1250,10268082216),(1251,140204713124072),(1252,13245226163519336554518),(1253,2548021),(1255,8707894651363880632489),(1256,1387164214594281513),(1257,140752589652175),(1258,1040449725517078678),(1259,1139547610493542625),(1261,123709152665801),(1262,1148557009912430780),(1263,210015244730462),(1264,1153060607929073872),(1266,170430141087763),(1267,2629943),(1268,85772174950428),(1270,120960038019220),(1271,9076816018191838306482),(1272,1153054010859290825),(1273,136905774579798),(1275,3023207),(1276,123155772538904),(1277,1607847196626649136),(1278,262470492037476332793191841836),(1279,896315842521899142),(1280,14765711508),(1281,1396163716596441095),(1282,940942028867029695485570416676),(1283,515045322442602434675325583493),(1284,139102315061396),(1286,1179745),(1287,3416373),(1288,9445872508949925167261),(1289,112713432014995),(1290,3383655),(1291,14093884498193834369118),(1292,74357719601440902301991080),(1293,1121522214786859156),(1294,1245281),(1295,9445872500154973159629),(1296,103367843513964111937658905),(1297,138548935098399),(1298,981897982155882520),(1299,15237506057473788264470),(1300,9445872513899069612189),(1302,15033171993),(1303,15033630816),(1304,1333127614860410916),(1305,900805693891215385),(1306,1715904446934171668),(1307,37783433305389451108917273),(1308,37783101282035264676986933),(1309,1391681012522254396),(1310,125908846616709),(1311,112713432014996),(1312,3121463),(1313,14362091606),(1314,16979828883),(1315,1008859098927800343),(1316,135254830145686),(1317,10200784920),(1318,10470227992),(1319,15033172031),(1320,4686035995257209241638),(1321,170432825540646),(1322,3137879),(1323,76171440408285519812329668),(1324,2531625),(1325,34155880916661281571020838),(1326,125909182554260),(1327,1013429776953188487),(1328,1044961022799585444),(1329,14430011540),(1330,9445881522749001547998),(1331,37783433282875301464260644),(1332,11806479219254102499369),(1333,4686022485557972975654),(1334,13422362687),(1335,10201063448),(1336,1333156202632519718),(1337,15237582624166085640233),(1338,10201341976),(1339,14093997089284835516440),(1340,631419243840446821342454792354),(1341,572025878662783014),(1342,76171182117838041390874820),(1343,37783433377471237355864141),(1344,6641530497904686121052),(1345,76171182117838041390874757),(1346,169328817643556),(1347,10940022939),(1348,2576128492271751832375075084115988),(1349,9335097462319832735945),(1350,170428463489062),(1351,13134536697924198768681),(1352,3514711),(1353,2810167),(1354,10920927384338698674214),(1355,170432825565222),(1356,140204444623077),(1357,1711437685778513980),(1360,633901471333153050184327495884),(1361,423386198426689567),(1362,140754200363239),(1363,14093884496544566927454),(1364,1441220607819104301),(1365,3468379744108309430294),(1366,3468379737511440990233),(1369,24181209932205710035435528),(1370,37783101291044111051563044),(1373,3547445),(1375,940942028867029695485570678852),(1376,851279847053607069),(1377,9482747975546707083364),(1378,1157562001888608368),(1379,139104932995303),(1380,1391626030229389320),(1381,1819524075560099884),(1382,10920981453922841731110),(1384,1153060607929073883),(1385,1153060607929049303),(1386,9076811512392852299977),(1387,1144035816084848668),(1388,1121523316177813670),(1389,170426852696089),(1390,1148557009308385505),(1392,14093623317),(1393,10920927384338228887560),(1395,74357498236005667501834391),(1396,71335183677961894102368397),(1397,881490083173019089726008107049),(1398,121509860581509),(1399,1040455223410835663),(1400,1076480171736342663),(1401,122105418761064641724776470),(1403,14020088513050473963580),(1404,1607853794636169276),(1405,17046683745),(1406,16912449633),(1407,138546787311639),(1408,170427859386399),(1410,633901773859733338823612498089),(1411,140753663434957),(1412,13154820243),(1413,1040455223679312073),(1414,135254360244374),(1415,1144046262788087982),(1416,1031448023216136340),(1417,1135030266232430748),(1418,34156213174254881468710950),(1419,9150274191577006022788),(1420,1720444885033213983),(1421,34156213174254881670037540),(1422,13208440781556264263750),(1423,762648444787428043440544718889),(1424,1080983771162443888),(1425,1153054010859307215),(1426,1153054010859249871),(1428,8486484173537817460935),(1429,140752589652049),(1430,140202431144134),(1431,1144052858179518559),(1433,1153060608667295932),(1434,1108009218089869462),(1435,9445872513900143747260),(1436,9076843046387410083975),(1437,115461875736729),(1438,9187564039927511089359),(1439,1873567272162672702),(1441,118210654806169),(1442,72543223797123918272233608),(1443,1013430327111630998),(1445,170982581944430),(1446,131948912238615),(1448,1153045214095073425),(1449,8560329696077853819015),(1450,1121523316177797284),(1451,131951059410985),(1452,633901773896658357116427010258),(1453,8117414159882394960005),(1454,13208332683068834390057),(1455,83573018345605),(1456,792725353370058887),(1457,1062975419631083684),(1458,139103322128532),(1459,140752589652063),(1460,56630687506439),(1462,1720444885033402430),(1463,1135033560404377661),(1464,6198813155830516449320),(1465,2576175536713622981926657091674158),(1466,125355601207437),(1467,140754200363223),(1468,170430141087775),(1470,391846156487090196),(1471,8892235962170593083528),(1472,12101573072442572177416),(1473,1143998427991883804),(1474,1153060609606516893),(1475,594282856124428834031961260180),(1476,1153058410315161801),(1477,140752589553869),(1479,1612349146651205673),(1480,1085493418036633764),(1481,571990141582049302),(1482,170430141284371),(1483,1080994217999442092),(1484,9408956492909435797708),(1485,1148557008301646014),(1486,120960373399709),(1487,139102315258013),(1488,1612345298024710185),(1489,14093884498193632993367),(1490,7674777890300112208007),(1491,767606847874518218509843103762),(1492,1148536116574019785),(1493,139102315454665),(1494,120960373399685),(1495,1121527164602982598),(1496,13208440776058035019846),(1498,9445872508951267606728),(1499,1144034165945630846),(1500,103915929854108),(1501,13758783636),(1502,122060220211335),(1503,208924121587772),(1504,14020097521898996146236),(1505,14765670421),(1506,68916889231292180689494173),(1507,208915598762076),(1508,120960708944029),(1512,195720251220004),(1513,238052790673430),(1514,1010196854899879905402200621122),(1515,74357129229031411410845828),(1516,1603340847884836932),(1517,124809201172684),(1518,508962286787223593),(1520,108312969494662),(1521,1333088032240345093),(1522,1035941177416278159),(1523,10920927381589449711621),(1524,1148554810352263394),(1525,120410617389204),(1526,8043748802220925706402),(1527,981902380337037398),(1528,16644243497),(1529,9371891829487295766581),(1530,8523538463),(1531,12101519016052702519301),(1532,7748497032860723172618638663098462),(1533,1117025213370474697),(1534,1026936177184374916),(1535,1139547611097530583),(1536,1108007568822427783),(1537,9076798001593969737874),(1538,8412697195593711812805),(1539,8412697197792869286036),(1540,2941239),(1541,1337624621243465764),(1542,15301640255),(1544,1148554810352271575),(1545,13577366650332836921392),(1546,99515802632220),(1547,38388006945224996063772752),(1548,123709957996701),(1549,9335133483415370596380),(1550,118210990350469),(1551,1711436585126035547),(1552,8560226109437932347527),(1553,74357498236005667501834374),(1554,9335088447419096809500),(1555,8892375589155761168519),(1556,594281344819589377503037358216),(1557,15436906723),(1558,14765432979),(1559,197370860421158),(1561,115465624213973144219205694),(1563,1720444885033402462),(1564,1080990362929848399),(1566,1148554810687889640),(1567,140204444623080),(1569,1144046262788169902),(1570,13134644785966536564809),(1571,1950181790396620825),(1572,633901773084934054531067977877),(1573,70126220726137000102527111),(1574,1540353673946349590),(1575,936845489248256133),(1576,1144037465621504206),(1578,9408961004756541432034),(1579,1711436586065690677),(1580,68009825913684786888851607),(1581,5132066198220934963634022787743912),(1582,1153061707440578761),(1583,1612356293946564646),(1584,32038969473756369778688004),(1586,1035950524204638342),(1587,9335178533710866424028),(1588,139103322013844),(1589,9445872513900143747292),(1590,1139547611097391305),(1592,5192928283521803745930055792517254),(1594,7342560826347343609896),(1596,74357424376962982666748038),(1597,8412679160296561352741),(1599,1049447026616762533),(1600,279807698139001512914401493030),(1602,38388006967745193089564720),(1603,1085497268072390820),(1604,1121526065091354820),(1605,815243901531111464),(1606,37783470270965980770877486),(1607,1121527164602982497),(1608,8560329699926614810820),(1609,14765711556),(1610,1148557009912316094),(1611,125908847050953),(1612,77380144848956865694474416),(1615,1121528813467713737),(1618,120959769190533),(1619,563012082606710825),(1620,14765670533),(1621,1139534415212748953),(1624,125908511432852),(1625,136905372786913),(1626,1044961021792952484),(1627,1033125767164584837124),(1628,42706601713198247298825772161629208744),(1629,9445818456959444811977),(1630,120959769223301),(1632,1008926177124515936),(1633,9408884439714182586569),(1636,1013430876867518665),(1637,9445881514501254799550),(1638,9445881516150522241214),(1639,9445746397716005118153),(1640,125908846977172),(1641,8449545644995674964101),(1644,13135072631779763200021),(1645,15238406781248626540566),(1646,125908175888532),(1647,1139548160517439645),(1648,572024229797994543),(1649,16980517089),(1650,11363649242107862130708),(1652,1153045214564835473),(1653,1607818055877165076),(1654,1108003719927685270),(1655,1067474069576982676),(1656,36875853429412795251048468),(1657,140204444623049),(1658,139102650998932),(1659,123153825923159),(1660,140754200355017),(1662,609138438938087850119192182918),(1663,1787976885251268612),(1664,1148544913002610895),(1665,999917328669024391),(1666,1612349146650951721),(1667,10920927384338698674184),(1668,9076870068535266394247),(1669,210015244755038),(1670,140754200436967),(1671,170432825540630),(1672,140754200355045),(1673,1783483730783223852),(1674,1033125766064871882756),(1675,1396172513494868009),(1677,1396185707030241305),(1679,14093884498193834369086),(1680,140204444549345),(1681,15975159623998274682921),(1682,169328817643540),(1683,1080994217999245484),(1684,309519165997544756919495245870),(1685,135254830145734),(1686,1108007568553951367),(1687,136904097587335),(1688,33249260460539738929479702),(1689,49183728018800916076889621381783896068),(1690,5152341178370962201361577613508743),(1691,1387190602873348146),(1692,1121531563320606945),(1693,1121528813937500375),(1697,9335137996365948010660),(1698,26297162171447533184950280),(1699,4685936921012739637289),(1700,3726512548007251353608),(1702,139102650998985),(1704,139102315061401),(1705,139102650605721),(1706,8892375592454497796232),(1707,138003609215111),(1708,1031445274437263513),(1709,9445881507354093740240),(1710,14765162643),(1712,125907571474579),(1713,1062975421308903557),(1714,9408852908469007302810),(1715,188022797295635),(1716,95668787273879),(1718,33249260523574189116170278),(1719,140752589553821),(1720,170432825565206),(1721,1396185709312122905),(1722,139103322169477),(1725,208915598770235),(1726,1148554810687815905),(1728,1333091880732368901),(1729,1387137825308483604),(1733,486445391383273513),(1734,463918595072925721),(1738,1657386792527724585),(1739,222108462866476),(1740,1135026966690889852),(1741,9298172442926567202940),(1742,9371959419221405409406),(1743,1035947774888738918),(1745,981897982156013608),(1746,1711436585126035509),(1747,1819512527668027438),(1748,756690507694317608),(1749,68010268698575899948548112),(1751,981897982155915292),(1752,77380587633858429484122274),(1754,14093884496544566591535),(1755,1031445274437165220),(1758,9482770506745560834225),(1759,2576128491667288936085706875715628),(1760,1117016417277452433),(1762,1139543211977179281),(1763,72543813890236556329541705),(1764,8560226109437798326437),(1765,12618469214426065682454),(1766,623994323909329235073576566948),(1768,633902075205685974649395609806),(1770,9076843046387410321519),(1771,228702579736598),(1773,1148557008704381135),(1774,1085494517682479270),(1775,1148554259522642124),(1776,70126184003803232857030790),(1777,1835033),(1778,108203546837467422882717769),(1779,9187519001181518635156),(1780,71946493676245762537683182017566621702),(1781,1112516666678870180),(1782,63638818702590038332034387890814468102),(1783,1153054010859290829),(1784,68010231796101449700802584),(1785,14093884491596093440031),(1787,1121522762394681368),(1788,15089733919008555704326),(1789,1153058410315260105),(1790,1932095923027591238),(1791,9445854489051373568040),(1793,1139547610426384585),(1795,851279296895164548),(1796,3468379744108309454855),(1797,8560320698774204096645),(1800,628947897750361596845895303334),(1803,255046176679795866753950859272),(1805,810742502202318983),(1806,71335183677961894102442152),(1807,4685936918815998287913),(1808,11474446833129337110590),(1812,68010121075103512023670824),(1813,633901773896041289189545123881),(1815,8560226109437932413063),(1816,3800421130838011592726),(1817,10470228065),(1818,689133216293068933),(1819,1148554809681158351),(1820,1139547611433074913),(1821,2031641),(1823,77380587588826833874542796),(1824,1139532215585407016),(1826,1044961022799741061),(1827,127008962584740),(1828,589329584920738304981307015302),(1830,139103053660188),(1831,1026935627428962436),(1832,1032535088169139764695795048484),(1834,4868342873544436110257308260958405),(1835,125908712800453),(1836,15033630744),(1838,572010484828905494),(1839,125908243038405),(1840,10469212185),(1841,2031713),(1842,139653010145305),(1844,936857034120347781),(1845,68916446482412814499717262),(1846,1540300897656692758),(1849,2031645),(1850,463918595274252313),(1851,9335183030162929844424),(1852,1337602078234935316),(1853,124825391359385098214801449),(1854,14765744324),(1855,16980336836),(1856,1080948033208762480),(1857,11474338740137854574621),(1858,169337475473461),(1860,16644276321),(1865,9076838540037728886919),(1866,6641530511650326749316),(1870,12080971801),(1872,77380587588826834210005192),(1874,9445872513350387933409),(1875,65894242622850078675615876),(1876,1153061707440586959),(1878,11275083816),(1879,8560329690578819547270),(1880,846779399837820634627183788036),(1881,9371927889075674161278),(1882,900773258164101192),(1883,14093884491596093415511),(1884,1365185175439622160390),(1885,1031438677367398553),(1886,1031448572972048548),(1887,65894242622850079749456006),(1889,1044949476249731207),(1890,1085487370991116421),(1891,71637304308265030409142420),(1893,92369446510632),(1895,76775276074692850508800041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3572473c6a51665 0x159469d48f381da 0x252e20c8d9e924b 0x252a4a7c0f30549) (w 0x7240f6494b881a 0x253c293825f00f2 0x16b444a867305b6 0x194c73f83af111e)) (q (w 0x1b2c4a58ea101f6 0x193c4378dc511e6 0x22044a186a30a16 0x59c428425f8962) (w 0xda212fc25f0fd2 0x14046ab84670822 0xb6e31186190746 0x1d21b4c2c11421))) (q (q (w 0xed41be407582fa 0xa8400043b586fe 0x193e2558a228003 0x22061e085371445) (w 0x10d422480f31445 0x220442d89d31b32 0x1782327c85b0c9e 0x15d41f785b703e6)) (q (w 0x238403781e91542 0x18744ed841b1a1a 0x216a2bac5730c82 0x15c469d488182c6) (w 0x8440df8acc912b 0x157c49c88b1128a 0x1422108c56b0aee 0x2054270869d0c9e)))) (q (q (q (w 0xa4427482ea9297 0x252e440894a85d7 0x253e28283c30a11 0x25b620884170af1) (w 0x114e17c84531a61 0x1e2c39187cf095d 0x20e2257c2f90f1e 0x2636255898582de)) (q (w 0x2e2a4c9c8810da1 0x36640b188150c9e 0x1a7427184dd10b6 0xd0c5d78340934b) (w 0x16e4231809f0796 0x1a144b7815b0fde 0x3cc29b84ab02ce 0x1c8c16087b50fa6))) (q (q (w 0x94447b8b93132e 0x32cc150895b1196 0xa6c4a282f91326 0x264c0e8885b15fe) (w 0x258c17c84bd06da 0x94443947ef934a 0x7d44a28cb312b6 0x265e13682f91326)) (q (w 0x1fbc440c8811029 0x269634e85048fdf 0x34444a2829b10b5 0x1ed408889971272) (w 0xbe44c981d109e6 0x251214dc2a11196 0x14ac2a4893903ea 0x366410c83e107ca))))) (q (q (q (q (w 0x189c21a86a70c7e 0x140c28283c10c3a 0x12ac29b8449006a 0xa84465829b01e6) (w 0xbe43f7899303a2 0x129c6cc429b9102 0x142428584e309ba 0x4cc66e49978c9e)) (q (w 0x1b6e48489390db6 0x1b6c6728be30085 0x37cc4ad8dfb0c3a 0x1f4c67c8945037e) (w 0x1c8c50786b10f16 0x268c484871b0e3e 0x13cc48d8b2f0536 0x265c4b183031326))) (q (q (w 0xa84465826d10b6 0x2254108895a8607 0x366457780d08423 0x844285849b094e) (w 0x258c2198b770c9e 0xc0c15088cb132e 0x1a5c2c6870081a3 0x8462dd81bf04a2)) (q (w 0x24244a28d9b1bcd 0x246c49c829b1a8e 0x280431384350a56 0x12ac2248219006a) (w 0x44431f88cb01e6 0x1a9c4b182510542 0x13cc068869d09ae 0x366a068c99303a2)))) (q (q (q (w 0xc0e6f38449086a 0x193e068898d1029 0x193c18180fd1309 0x20544c981d1054a) (w 0xc0e14d890901a2 0x24e438f856b0421 0x25140df88c70532 0xa6c08789090606)) (q (w 0xbe406888151326 0x246c3fc89848423 0x34415288150422 0x3662108c99303a2) (w 0x2c1c592889508ee 0x13cc26b895b1a1a 0x1ba41f78aa08607 0x27c464f849b1b32))) (q (q (w 0xa6c48485710836 0x135c58383031236 0x13cc449821112b6 0x264c0e880d1054a) (w 0x251473a89088423 0x141214dc37719e6 0x246c34e87ef131a 0x205410889631296)) (q (w 0x3aa46cc430381a2 0x42c24d84a71b36 0x246c14d83031212 0x8444b1869d1296) (w 0x34606888151326 0x10a04cc5bb0131 0x1c6c5078ce501c2 0x84638f878b0d62)))))) (q (q (q (q (q (w 0x325a14dc4ab1979 0x179a181c4350936 0x2845bf44d78b22 0xd9e1b38c228143) (w 0x7ae34d85cd03d5 0x257a327cbf510b5 0x126c4de46978542 0x3444af46db886a)) (q (w 0x2e1c66f46e99256 0x112451f86230c56 0x1c0607e84b705c2 0x36523f7c9730a35) (w 0xd7461048939656 0x232e2af8c90918f 0x163c1fd89fb1889 0x25ce2ad8d389297))) (q (q (w 0x42a4c2c4c512a5 0x12f44a9498d8956 0xcee19d844e9327 0x5540fb821f1381) (w 0x9720aac44f1322 0xfac550421f84c6 0x3b14046833084bb 0x18fc63842638026)) (q (w 0x10cc2fa8bfc8663 0x111c4238cb49323 0x1d240188a60908f 0x27245d049978c4e) (w 0x268e0d986130c2a 0x113410e83c50b91 0x17265aa8c8914fa 0x51a078c0f11c69)))) (q (q (q (w 0x51e60c8503091a 0x124427c83b90cc1 0x13e617a86b28773 0xae2330c2f51a51) (w 0xfb45f242b98756 0x26d61d88bec8d67 0xf144e0c3e117dd 0x27362718b229393)) (q (w 0x276626e84e317dd 0x6f429083ff00e9 0x1e7c0ec81df1b2a 0x5ac36a86b10efe) (w 0x369c35d86cd0336 0xbe4128826d10e6 0x3392290cbdd1226 0x1c8c55d8295018a))) (q (q (w 0x17042c884c10fa6 0xb0c69980750bda 0x9b44398da70d9a 0x6f40ef8bdd05f2) (w 0x1d60cd825103b2 0x36045d389cb0411 0x1ac43cf80750006 0x66c469816b0daa)) (q (w 0x9b44398da70d76 0x2f7448982f904a2 0x9fc00c40038a42 0x193c48d4075864a) (w 0x77e3528a1e83b3 0x3945ca82f51a25 0x68c37686eb0db2 0x139c5cc41a38052))))) (q (q (q (q (w 0xc9658e8aa68413 0x10c219dc4a70675 0x2fd442b44c1823e 0x3ec07686fc8a43) (w 0x298401c873e8d77 0x1b362b8833319ba 0x1b5613682111a2d 0x346a2e6c5cd1039)) (q (w 0x4e41ee46d992fe 0x25aa09cc65709ca 0x3ac232bcd1b0e3a 0x61437e46eb8052) (w 0x61608f811d1d02 0x27b2376c49b1641 0x244e07b88d3894e 0x23ca4b5c357071d))) (q (q (w 0x10cc4ed497f8956 0x14f61a9853c93c7 0x27ae284847b0a15 0x32ea4f6c1f30b6d) (w 0x1a5c40a49f589b6 0x284601783a89417 0x155c2898dcd16a9 0x14aa511c1af143f)) (q (w 0x12ac0798219006a 0x15546444a2b8222 0x391c1998e0b051e 0x15562ab85130c62) (w 0xd961b28ae70861 0x2a760e989bf18ad 0x2a7e2ef81f311e1 0x2a0c19f83cd1911)))) (q (q (q (w 0x2a0e2ab85131c8a 0x2f82478c5b511e1 0x1a8c56940d381a6 0xcf619e8012954f) (w 0x24aa557c60f18ad 0x11f441e4ab181a2 0x145432f447d8cb2 0x32f447981fe8a2b)) (q (w 0x379c21a8a5e8cb3 0x3f425586590892 0xe5419a81fe956f 0xd64004811f0262) (w 0xcda098c55f11d2 0x142a0ffc5d706be 0x12c433d43378832 0x23a655782828cf7))) (q (q (w 0x215a557c4191b45 0x283c7284ab982c6 0x12342a74abd8336 0x16344ee4acf957a) (w 0xbcc43949dd8582 0x246a137c26f0586 0x260450242f3994e 0x2752502c58f0ef6)) (q (w 0x37c428549d58c4e 0x27b430149eb93d6 0x27b611881cf0c07 0x13ba569caed1951) (w 0x310a56fc5cf06be 0x8f402883970bee 0x8f62898ad90512 0x24c2fbc1790fe1))))))) (q (q (q (q (q (q (w 0x2b9615188170127 0x1ab44ed849b176d 0x7b40bc87f104ca 0x60467c854306aa) (w 0xa8c14f8587102e 0x99621b8ae50abe 0x13fc57acafb1259 0x157c67c8265072e)) (q (w 0x17f4625426595ca 0x13fc19a86ad0aba 0x36f257fc397072a 0x7b419a839909fe) (w 0x2bfc1ae85430aba 0x33e40c0889704ca 0x157c151829f0b0e 0x3674356426595ca))) (q (q (w 0xcd473e839904c6 0x225c1ae83550aba 0xa8c14f858719f2 0x98e1328ae50abe) (w 0x7b427785fd10fd 0xe5419a855d0396 0x60444b8263072e 0x98e5728cf90abe)) (q (w 0x99413188f3097d 0xa92131c2a3102e 0x10dc616844901d6 0x25f447b885c84cb) (w 0xa0448e85438e1e 0x9b40cd8bf30012 0x10dc4598361054a 0x17f627f8e648013)))) (q (q (q (w 0xd545db849b1cc9 0x205c4c785fd072e 0x10dc00482a101de 0x391c49d826304ca) (w 0x2667c855f0302 0x25743568ab7097d 0x17f6150881719f2 0x205c2fe8cb31cc9)) (q (w 0x98c132866f0542 0x37745db45fd99f2 0x73c25184b512ba 0xd8417382e9194e) (w 0x5433789630bfa 0x24ec13188b304ca 0x99667c81811c8e 0x3522173c279092d))) (q (q (w 0x2fcc04887f1049e 0x22cc723893b054a 0x24030843704c6 0x60413282e706c2) (w 0x21c03d87748013 0x9b40cd873880c3 0x93e0b8883a810f 0x364043817d0db9)) (q (w 0x1ab428684a10892 0xc8c4428435125a 0xe542048eb3083a 0x33e41ae88c7184e) (w 0x391c49d86310abe 0x21e13188b30302 0x3acc20e8e7f0d59 0x157419a8399083e))))) (q (q (q (q (w 0x33e42af8897010e 0x3fc15240878012 0x24b2132cca5089e 0x20ec27f82e982ee) (w 0xd542ae826515da 0x225c1cc839506ba 0x2edc1748ad6892f 0xba627f86ad080e)) (q (w 0x24b22fec4b71205 0x21e04387f102fe 0x163c28687ef1b29 0x1014068895d110a) (w 0xfdc0438e031966 0xcd42ae835d072e 0x157c44b84970646 0x391c49d8cf90c62))) (q (q (w 0x2413188b30302 0x13fc73e8d9c810f 0x189c59c831e892f 0x18c42af844704ca) (w 0x144017877484cb 0xf9431384ef0896 0xba405284270bb6 0x125c49682650786)) (q (w 0x33e444b838b071a 0x21c03086310abe 0x205a131c2630012 0x1dd4045826582f2) (w 0x1fc42af838f06ba 0x98c004808700c2 0x1dd403f82648117 0x1843f8808b066a)))) (q (q (q (w 0x2572004c009010e 0x2448580731702 0xa8c1094061925a 0xc7a045c8b3010f) (w 0x84e09a80f100ee 0x18442858cb90a05 0x35140bc83430fe2 0x189c21a881700e6)) (q (w 0x1124150891d0852 0x2448586311402 0x98e659829f1166 0x98c07e84bf0db9) (w 0x98e57a832304fa 0x329c4b186a30a15 0x395c602893b0782 0x225c32f8aef09b6))) (q (q (w 0x2bd4659895d0012 0xba6221826306c2 0x74449d80591365 0xe3651582a4866b) (w 0x144c2ab8d111c72 0x744174891d066a 0x257427980090c62 0x98c1b08af51966)) (q (w 0x125e151883285d3 0x3442174c2e91166 0x22cc19a8557071a 0x1b1c48e8627092e) (w 0xd841748a010892 0x13cc659895d04c6 0x1ab2131c00915ea 0xba613184f30bfa)))))) (q (q (q (q (q (w 0xe3624d8aef180d 0x11141c682e91259 0xba61318009087e 0xb342c78a350ccd) (w 0xd842c3826d12c6 0x98c24682a3053e 0x1dec4c08abe892f 0x12ac088455d8b1e)) (q (w 0x21ec40b86ad09e6 0x1644b1855d0dc2 0xba448e84971166 0xc8c004890b1276) (w 0x125e4ae8263091a 0x2f415082650fe1 0x308c00a8b3904f6 0x2f42fb42658c62))) (q (q (w 0x99415181e5102e 0x196c56c83f3107a 0x85c6218b0f0bbe 0x14442da81f303ee) (w 0x155c40e852b0cda 0x10fc0c084970a26 0x18224bc263078e 0x1d0440b816f12e2)) (q (w 0x329c1b0855d0542 0x2574131848d0646 0x12dc481892c80c3 0x1842aec9630d8e) (w 0x158449d88b30bb7 0x111424b8aa51a22 0x321c575449784c6 0x199c332858d0c16)))) (q (q (q (w 0x1c5455d877f0f8a 0x203c13682cd0506 0x24b456280871166 0x125c2f18cb31a1a) (w 0x98c24683230302 0x20742f8852a810f 0x125e2ad81810a26 0x1dfc3e28585151d)) (q (w 0xb342c587151576 0x22c49d880f04da 0x34344968ac5092e 0x123419185e31966) (w 0x37c40b408b84c6 0x22cc25582a31076 0x257432e8ca70d5a 0x21c13184450aba))) (q (q (w 0x1644b144978116 0x22cc1748061123a 0x24ec24b8361053e 0x25c2030c0090116) (w 0x205c1b086ad01be 0x20f413282a3053e 0x2c3c2ef865b07e6 0x7cc0fb82171886)) (q (w 0x14ac33685110b6a 0x1842898557103a 0x98c1e3843f0302 0x176a030c08b010e) (w 0x344449d808b088a 0x18455285611166 0x117c25f406184c6 0x205c0be892d09ee))))) (q (q (q (q (w 0x257419a83610542 0x21c3b388b2810f 0x1845aa80090c62 0x1d2043cd0d0302) (w 0x3fc4968775094e 0x494152817d1612 0x1dd2045c91d0866 0x3ac07a888d0862)) (q (w 0x1584045881704c7 0x10cc5318b771926 0x1843188087123a 0x22e2198262810f) (w 0x21c64984fb1cc9 0x184531808b102e 0x2d5400488971322 0x93a131c0610302))) (q (q (w 0x22c40b826301f6 0x2eda045c06114c6 0x24b4577849b094e 0x1842198c930116) (w 0x18429b81108117 0x20cc04386a309e6 0x1c3a131ce65010f 0x9b40cd82811332)) (q (w 0xa841b082cd1166 0xa8c48e805912c6 0x24ec0458087125a 0x24030818116aa) (w 0x2ff2004c263102e 0xb34692406195a6 0x22e14f8360810f 0x68a131c2a31021)))) (q (q (q (w 0x934185824702c2 0x11820d1c723000a 0x692132c1190696 0xe5a0d2c48f0c8e) (w 0x72c1ca84ef15e2 0xba632c835d0102 0x896187822502c1 0xf5219ac2a314e9)) (q (w 0x6dc4d4854b0b72 0x191454d8a510f76 0x53c0d18280878f 0x9b43998abb061e) (w 0xc642ca863c8347 0x1d445e086631a16 0xf1c0d187c50fa6 0x1429984290c4e))) (q (q (w 0xbe408a864504da 0x11546b841a3859a 0x1eec28687230f4e 0x2a6c1e38a810f8a) (w 0x68c224848d0956 0x45406c864504da 0x68e1b082cd05f2 0x28044c7849b1449)) (q (w 0x68c402843315de 0xb3417c811501b2 0x1a744088ab10012 0x201c65986410d46) (w 0xa7c4068361066a 0x15840e886310546 0x46401486b88347 0xa0414182c91b2e)))))))) (q (q (q (q (q (q (q (w 0x2aec546829713ca 0xc6613680050e46 0x35c219ac2f90229 0x12f408186850e3a) (w 0xf1e17c846708da 0x2a5c08181b708e1 0x47c37e44559ae2 0x344462482a488bf)) (q (w 0x1a8c70184a90d8e 0x29bc36444719966 0x1fcc168850b07ee 0xd842c7825101fa) (w 0x32cc4088809194e 0x2892247c1a30ff6 0x10d44e9850b0782 0x123e2478449089e))) (q (q (w 0x243ea84e319d1 0x1fcc512882102e6 0x123424d84ab094e 0x68c3fd8251091e) (w 0x22e20b9ccb31022 0xb0416887f30956 0x5cc34e800912ae 0x2024653836104a2)) (q (w 0x68c3fd8cb31022 0x24168895682e7 0x157c55b8d210fe6 0x2024653836102e6) (w 0x1fec659881104a2 0x29c450f41738346 0x28642a581f3036e 0x26a437c86810b72)))) (q (q (q (w 0x144c318872b0e5e 0x103460c448f8aae 0x8841b189751a6a 0x1264243862b1cae) (w 0x55c224815b089e 0x1fcc25580fd11e6 0x123c18782c105a2 0xa9400482f90c8a)) (q (w 0x5cc28985571a42 0x20441288471102a 0x1fec05586311966 0x190c37941578346) (w 0x5ce347868d0b72 0x220abc157100d 0x175c665422185f2 0x2ac47018058890f))) (q (q (w 0x210442b884b194e 0x215a247c4e1109e 0xb34427884102e6 0xd842478c951562) (w 0xddc68882f70542 0x293c17786310d3a 0x5ce0ab81a30442 0x218a110c2510a8d)) (q (w 0x15442d984a509d2 0x20ac11082c10cee 0x1a54328863102be 0x249c48f8ca71562) (w 0xd844518377109a 0x1ef429542218542 0x283c3cf82810326 0x74c166872d0e62))))) (q (q (q (q (w 0x20744e385b91562 0x9b411085130aae 0x249c12882a106c2 0x55c33e88a306ee) (w 0x2110c1a302e6 0x12960ab8497859a 0x255c48f85570c81 0x178c12886ad094a)) (q (w 0x19740d188a30c62 0x348a252c2210012 0x21cc2ce44f784da 0x1e4c3c881ef048a) (w 0x11d41df83db0e52 0x7be3318d0b0d02 0x13dc3e287d31536 0x14cc150836104da))) (q (q (w 0x248c0b98157000a 0x2432281a31146 0x55c24b84a50442 0xefe6a9882a848b) (w 0x243415083610596 0x157c2ab805887b7 0x84c02d8ae688eb 0x33bc01b80a7063e)) (q (w 0x189c66f83c902b6 0x23cc6a8844f0c46 0xb2c41580f3096e 0x18c423a82a106c2) (w 0x2053c3db0582 0x3222109c1031ae2 0x233c19e8cc10b56 0x1154109835f0bd6)))) (q (q (q (w 0x155c31882a106c2 0x6dc6ea86848427 0xf26150807c867b 0xd8425e833d152d) (w 0xf2448682a10426 0x2431885130aae 0xc3c39589a912fa 0x29c563892704a2)) (q (w 0x274400042139146 0x1cb45078213123e 0x249c12880a7061e 0x91455888a3158e) (w 0x55c05581a30442 0xfc418740a782e6 0x2b1c70185688427 0x245a110c6a31a22))) (q (q (w 0x1414270848f11ee 0x24d44e8870f12fa 0x7ba122c69d06ee 0x1f143e98a9b177e) (w 0x9b4002864509ee 0xf8401041ef859a 0x14244a786ed0bae 0x13845a689168043)) (q (w 0x2a3414a81b70042 0x24d44e8870f12fa 0xb341368631048a 0x7bc00483770d3a) (w 0x5cc0d182211562 0x1a7468880a70a66 0x2ac429981ef0012 0x860b980a70442)))))) (q (q (q (q (q (w 0x18c401089731159 0x233a010c1a3014e 0x84000424588be 0x6f4471402182ae) (w 0x342c1ea8a970b82 0x3142be897d141e 0x1cac39687c50fa6 0x29a427b8b93153a)) (q (w 0x9b4322800504a2 0x44219ec2cd022a 0x155c688852b006a 0x163424688a50a26) (w 0x191462b86651782 0x2ac41508361059a 0xa046da8200806b 0x2aec4d48d71152e))) (q (q (w 0xd43e287bb0e46 0xb3408a80d9067a 0x1914150836104da 0x2ac401080050a66) (w 0x55c0b980a70442 0x1ff428240358346 0x58445084e116a2 0x2a743e283f1048e)) (q (w 0x22a4166800515ee 0x11c2e241618b1e 0xa541408283048e 0x2aec1878aa9151a) (w 0x9b400287330e46 0x13745574047859a 0x806282850b13a6 0x8043ee88dd1bfd)))) (q (q (q (w 0x1e943e28da5091a 0x163c0b08649008e 0x344429988a9114a 0x11e34e82a106c2) (w 0x2a3414a80c51265 0x58613680050c92 0x1c0c36b814b01c9 0x6f406289330d5e)) (q (w 0x5840028a8d052a 0xb3414182810332 0x25f41368a0f0da6 0xa0c0cc81610cca) (w 0x283c4c086d30502 0x1cac396893112fa 0xb340238a690d86 0x3444150836104da))) (q (q (w 0x8401a80090d3a 0x68c0b982211562 0xc6a010c157014e 0x32a409780eb0862) (w 0xd62198a011926 0x182c28689a917f1 0x36467287390e1e 0x9b422384490646)) (q (w 0xa842e440478336 0xccc053c5130abe 0x7dc13d40e59c6e 0xa842d78e1a8297) (w 0x32245aa8a7d06ce 0x18c428985571c6e 0x91408e88ce82af 0x5ce3438a8302c3))))) (q (q (q (q (w 0xd546ee8e2f13d9 0x305a100c5cf080e 0x33418d4221898a 0x39141b288991cae) (w 0x18c42198c931402 0x9162ab85130346 0x82123c27d0549 0x10d45f5433d94ea)) (q (w 0x1b3c0c88a048793 0x28920c8c9810b1e 0x85c70e43db84ea 0xfc617c81ee842f) (w 0xa8457485f10a21 0x10c62ab851319f2 0x288c0a5c14b06dd 0xa8432085f10d5a))) (q (q (w 0x13cc0d186310a56 0x8464785570a26 0x26a40a04455802a 0xb3414080090e1e) (w 0x9ec1b0836f04da 0x144c31881f70352 0x64c00a8021191e 0xdbc15081ae86df)) (q (w 0xdbe32e81a308aa 0x315222acb3916a5 0x2222fc631079e 0x280c630447586ee) (w 0x9b4002872309ee 0x2b645b08c28891f 0x144c3188b3906ba 0x2f450644978aae)))) (q (q (q (w 0xa240168383070e 0xcbc4788217092e 0xa843568e37014e 0x13cc0d18cf90862) (w 0x155c289833d0cba 0x1f82016c021191e 0xa841d183a70346 0xb41e7800d06de)) (q (w 0x144c19e81a30c62 0xb60108c8f0aae 0x2102053c2a10679 0xd8410bc16b03de) (w 0x2417c80a706df 0x144c01685e317d2 0x197401081a30a66 0x29e0b5884e805b))) (q (q (w 0x5ac4258021005a 0x5ac010402d8042 0xbe40f580088707 0x7ae2ad802105de) (w 0x207a177c3831095 0x3dc1b0438381e6 0x22dc6538eac81ef 0xcf40d180210002)) (q (w 0x8921c3c5e3005a 0x7bc3e988a90e66 0x1974002814114f6 0x68c2998475059a) (w 0xe1c177802d0042 0x215c19e800103d6 0xb6010838702d6 0x108c0b0800d140d))))))) (q (q (q (q (q (q (w 0x1ab471b85d90d0e 0x155c64780071a22 0xd84653884f0a26 0x210440c8a0d0542) (w 0x13cc0d187f510ae 0x5dc016865d0156 0x19741f840078042 0x8964ea84028283)) (q (w 0x1e010816b000d 0x116411886031ad1 0x173c56f840f19da 0x3f44c783c9144a) (w 0x5dc0bf87f30faa 0x68c31882a10866 0x156c01680210cba 0x1a118c517000e))) (q (q (w 0x85c00442ef86ee 0x14cc118836105de 0x178c010865d0346 0xdba10bc00703d6) (w 0x19740d185330542 0x1c0f585e30042 0x9dc4f783da8463 0xd842d185d1040a)) (q (w 0x7bc2898c8f041a 0x14cc11887fb1012 0x19740d180ab0c62 0x156c2f1802d0042) (w 0x11d410b800703d6 0x16340c14007800e 0x19442a882c10d92 0x3004198402d84a2)))) (q (q (q (w 0xb20c1cb2d09ca 0x60c0ff8889181a 0x194467c88fd07fe 0x24d44528ac3138e) (w 0x68c01086311272 0xb61bb867d000e 0x323c68889c702e5 0x841bb802d0aae)) (q (w 0x540a5402d8156 0x55c22f8a230672 0xa844e380e51506 0x155c28981a30c62) (w 0x19f42e68021191e 0x243c561804481cb 0x68c01680e51272 0x2892016c67d000e))) (q (q (w 0x8142a8827708fa 0xa9444182df1b62 0x38dc32886950bb2 0x20542898557191e) (w 0x840d1802d1012 0x213a016c0070156 0x183c14981b715b2 0x1e6439189a90d02)) (q (w 0xfac17c85ed0f4a 0x24010825102d6 0x5ac42485b9005a 0x840d18ead0042) (w 0x11601085cf116e 0x840228c8f014d 0x243c2598034808b 0x68c49c888900b2))))) (q (q (q (q (w 0x11419e80070156 0x19b41e6858881cb 0x91472b87ad0866 0x144c055802109e6) (w 0x2a7a0a5cd110aae 0x52c19e4157958e 0x1f820a5c0e5008a 0xd9c00680190542)) (q (w 0xcf40d186310296 0x3942ab8513008a 0x144c1508156808b 0x316c6cc40e58aae) (w 0x2a2c12086ac8297 0x344411e83eb0296 0x68c3188513191e 0x157c003802109e6))) (q (q (w 0x55e05380208297 0x11419e82a10296 0x1b3453e4045805a 0xe9c199843518b6) (w 0xcf40d186310542 0x55c2ab8513008a 0x7f413d883c8297 0x2b1c32985df086a)) (q (w 0x1c15081d90756 0x323c19e802d0012 0x52c1b380150042 0xeac0ab85130aae) (w 0x52e31881a3008a 0x2ac072866d0069 0x323c02283ab005a 0x52c68881a30042)))) (q (q (q (w 0x34a01ac157067a 0x17c42958c89007a 0x34441b280350d5a 0x155c647814b0872) (w 0xb402281570a26 0x8427981a30c62 0x2bf4010402d8156 0x73453c4035800e)) (q (w 0x34e34a862c808b 0x3962198d5110d9 0x20a20a5c0350042 0x145c02c80f302ee) (w 0xd401680210346 0x12dc41441578296 0x84365817702e7 0xc00041cd958e))) (q (q (w 0x245c0e686950012 0x52c0ab80591142 0x68c0108035158e 0x33b201ac02d0a2e) (w 0x128400680130242 0x153467a8a0117fa 0x10cc31882a5051a 0x1c40a8059100a)) (q (w 0xd40d1802d0a2e 0x8427985148297 0x16440284330156 0x20540d1802d0a2e) (w 0x38ca0abc035000e 0x1c40a8157096e 0x28920abc0350042 0x1a542a881ff0306)))))) (q (q (q (q (q (w 0x52c0ab88790ca2 0xd440a8059100a 0x145c00381a30c62 0x1a2c1524035805a) (w 0xb428b81a30042 0x52e01a8631014a 0xe4508003122d 0x39346d78435008d)) (q (w 0x1a54004802d0042 0x52c150836119f2 0xe62023c0350abe 0xdec023832d082a) (w 0x157c01081690122 0xf42023c14b006a 0xb040238d5101e6 0x84128817710e6))) (q (q (w 0xbe4052802d0a2e 0x9b467c86950012 0xd40a582a106c2 0xf9411d40478c62) (w 0x189c1968de70032 0x19fc07983c90cb2 0x157c01084b71aa2 0x11c765814b006a)) (q (w 0x131445b81a30042 0x1a5400480a50042 0x11e318803519f2 0xc11281310309) (w 0x52c1508361008e 0x68c05286950012 0x33e4318802d0042 0x8046cc4003806a)))) (q (q (q (w 0x20e407983c9147e 0x157c28b802102ee 0xc0168815006a 0x2b32023c0070346) (w 0x112c0db83231816 0x175c313850d09de 0x28fc6cc8cc306aa 0x5dc41c80f30792)) (q (w 0x66c023895b0d5a 0x2054458869706c2 0x13cc0d18cf90006 0x157c01680070042) (w 0x2f9c4994003806a 0xa546da88ec800f 0x1cb44be89a91302 0x1914002830f0e56))) (q (q (w 0x231c3ec402185f2 0x13ec27e8c2d0dfa 0x10743ec402d935e 0x177c2778051072e) (w 0xd7400a813b03fa 0x1884224848b01fa 0xd7400c88850936 0x32cc690802d13b6)) (q (w 0xd842af8cf90c62 0x126c00e402d8006 0x32cc01686fd185a 0xb61b089af13b6) (w 0x20b401ac2d1127d 0x1ccc4c08797114a 0x73a023c7d30f96 0x4c627783f50162))))) (q (q (q (q (w 0xf54023816f1069 0x16e4023c64505f2 0x123427d84ab0262 0x49437e8097185a) (w 0x34467c829f0006 0x32cc0088e030aaa 0x10141cb8d210012 0x11a0a5c3550abe)) (q (w 0x55e2dc848d0956 0x14427783ef0a06 0x10141aa83970296 0x34400189af005a) (w 0x32cc0088e030aaa 0xa7c2af8d210012 0x3fc18f402d86c2 0x157c31884551bce))) (q (q (w 0x3afa028c4370c4e 0x52e208840514be 0xa2425383550025 0x52c22a8051063e) (w 0xb43138435086e 0xd8414f86310022 0x4c753402d8abe 0x5a60be800280a3)) (q (w 0x22c20c1ca2d0005 0x5a40c141859b52 0xf0c03d84268347 0x68a0e6c38f072a) (w 0x5f43d5402d805a 0xb7416b804483b3 0x50a00bc0171582 0x5641488c7f03ee)))) (q (q (q (w 0x113c1a083cb002e 0x5e0068c2d01fa 0x1b2022c17d0305 0x110c76341438d62) (w 0xa3c5aa41598c56 0xa3c50f41eb889e 0x14e421a81f30892 0x12641b1805d1cae)) (q (w 0x32cc0088c2d0a26 0x7ae2ab89d703d6 0x2ebc69a83e50a05 0x126469081eb110a) (w 0x30b431885130aae 0x7ae0d18cb30022 0x1f4c39982130e4d 0xa4416083d505f2))) (q (q (w 0x23540f980bd0362 0x1742a58e110b72 0x18fc59c888500ae 0x3400480030c62) (w 0xe8c1e083cb1ba2 0xf2431586270682 0x3f43fc8bfd089e 0x2432281eb1966)) (q (w 0xc09284711562 0x340d184f3053e 0x1d6c162800680af 0x20b45548bc104a2) (w 0x209c4188835103e 0x4140b782f9000a 0x1ccc39186ff1302 0x1e17c87d30f96))))))))) (q (q (q (q (q (q (q (q (w 0x41625e805d9a16 0xc09284711562 0x32cc281800909e6 0x15c0d1829f03d6) (w 0x20a20f7c361005a 0x18fc282420182de 0x111c3138d090427 0xf542dc86310646)) (q (w 0x1c68584bd0c8a 0x4942388ab10012 0x85e65984f30006 0x22aa112c16f0005) (w 0x207c414887b0dc6 0x26441fb8225104e 0x240038d0b097a 0xc09284711562))) (q (q (w 0x32cc008800d09e6 0x393c22780d9042e 0x7ac006805703de 0xd8401681a3053e) (w 0xf94109854880af 0x7be31883e107c6 0x2ac400189930a05 0x63c48b421389e6)) (q (w 0x84c450818f921e 0x13cc5588cb3053e 0x1440f782c10012 0x10d4219833b0522) (w 0x3fc4b2862b0c4e 0x30b402b86fd175a 0x49423881eb1966 0xd840d1829f0006)))) (q (q (q (w 0xe8c0a981e080af 0x26420f0c1eb0346 0x58c42541ef89c2 0x85e00184e10427) (w 0x393c22780fd0401 0xc10b89910a02 0x68c34e81eb0022 0x189c6e58016842f)) (q (w 0x3f45fe8bbb0852 0x1e644bc816f1cc2 0x163c4494017821e 0x12f426e8871002e) (w 0x8c60b1884e802f 0x26940d14017802e 0x8f60b188408477 0x348434e829f002e))) (q (q (w 0x13cc558821703d6 0x32cc61686fd0006 0x32cc11d8ab90346 0xa7c001812508e2) (w 0xcec60240178346 0x2eb407f8435089e 0x68c02b81e1002e 0x5e1b0802d03d6)) (q (w 0xfd438f840d0285 0x154c0db80550532 0x254c34084bd0b72 0x191409282f9000e) (w 0x207a02bc10f06c6 0xecc5b9414382de 0x6441a88310b86 0x254c02b82d10d02))))) (q (q (q (q (w 0x191400282f9000e 0x786168882880af 0x2c6440c405780ae 0x17d40f0800705a2) (w 0x1e008800301fe 0xb441f680bb0fad 0x15c0288c230136 0x10cc220829116ea)) (q (w 0x126c092862b0c4e 0x15e16084ab094e 0x1b614b871900d9 0x7ec1f681b70172) (w 0x9ac3148eaf130e 0xdc087829102ae 0x784006803d0066 0xe345fe844b180e))) (q (q (w 0x18c431f8057000e 0x13ec27f849b024a 0x1a7400481430a9a 0x12a425584f31562) (w 0xb046598003053e 0x261c0db806c800f 0x39ac31f829104d6 0xce001812517c2)) (q (w 0x26c0fd80bd0fb1 0x189c148863f16ea 0xfb4019844b0c56 0x4c14f81250c62) (w 0x43c659854d0dfa 0x10cc1c640338006 0xfd405787d880af 0x126c00c836302ae)))) (q (q (q (w 0x2427d84ff094e 0x12a42798ab10d3a 0x1b66598003053e 0x13340b780211069) (w 0x86087895316ae 0xa7c1f6863f0261 0xc22580211cd2 0xf4c2a686fd01fe)) (q (w 0xcc1d082148043 0xa7c0a183f5189e 0x1bf400980ff0006 0x33f2019ccb30a9a) (w 0x18c401983ed0162 0x153437e8013053e 0x8431387d91966 0x4c02b818f02ae))) (q (q (w 0x1c03686fd01fe 0xa7c001854d0286 0x12ac253849b1966 0x1a7400484fb09fe) (w 0x1e27984a91562 0x286441e81fd0cb5 0x18c437e83cf04f2 0x1f62010c5570a26)) (q (w 0x2ce400180a9168a 0xce31885570a26 0x14ac11180bb0fb1 0x2ce41f980330352) (w 0x395c57780211a12 0x155c5418a7d087e 0x1a7427f80070a26 0x32cc14f80030c62)))))) (q (q (q (q (q (w 0x12a425584a70936 0x175c0238008800f 0x13cc55880030b72 0x5e43f340219a22) (w 0x208464288348067 0xfdc2068b570066 0xcc08285088067 0x2ac400180090286)) (q (w 0xc12023cd1109e6 0x1a2415d86211d26 0x18c40238871090e 0xbaa023c48d0042) (w 0x1a2429282bb0c4a 0x2a943188153090e 0x1bf407f829f0042 0x866598d110a9a))) (q (q (w 0x240a180330a11 0x32cc14f80030042 0x8668884f31562 0x12f4271805d0011) (w 0x123400180470042 0x12ac2538cb3053e 0x344427984a91562 0x6445f4021800e)) (q (w 0x34442a680210067 0x129c24d8cb3000e 0xd8400b8003008a 0x740194007805a) (w 0x8607e8360802f 0x2762016c01900a1 0x21d44db862d0b56 0x49c14b40338d46)))) (q (q (q (w 0x1bd4507897d19ca 0x1cc1368ae30dee 0x11e5648ce4808b 0x14625084b3002d) (w 0x9f400181250b0d 0x57c4144057800e 0x794152405d9096 0xfbc1f184ef072e)) (q (w 0xc003827d024a 0x18c41ac84670abe 0x26e33e84ea80db 0x2ac2054c17d124d) (w 0x2f602b80b982d2 0xcb464983c31195 0x19145a58d7081fb 0x13bc0da85de820b))) (q (q (w 0x72c04083ab0606 0xa6c32c82e906ba 0x26045e041318956 0x234c200871b105a) (w 0x45441480d91ae6 0xb34659827d0262 0x348400482f902de 0x15c0d180d10abe)) (q (w 0x1bf2098c003000e 0x23cc06c84490ac6 0x20d433484ab0536 0xbe40b78131122e) (w 0x34841528009059a 0x9f400181251966 0x15c0d180d10abe 0x32cc00b4131800e))))) (q (q (q (q (w 0x2c2c07e843300da 0x5a036c1310346 0x19c02340fd8822 0x395c602406781c2) (w 0x197c62c849b094e 0x1b43188d2b1492 0x4c62198aef0022 0x220abc073008d)) (q (w 0x12f427088190cae 0x63e00380030262 0x68e3e2812717a5 0x195c42b82cd0669) (w 0x12f427080d90012 0x12ac0988cb31402 0x2ac40018007031e 0x5a40018a2d00ae))) (q (q (w 0x68c08a4131844a 0x348400482f91782 0xc17988a10ac2 0x32cc48b8007059a) (w 0x63e09880571236 0x45434080db1bd9 0x74432282f90b72 0xa9400480411a12)) (q (w 0x155c51e8d210f2a 0x245c0c7890f0a26 0xb3425588f31966 0x9f409280050c62) (w 0x894414800304da 0x1c02b81311236 0x63c0b4890c831f 0x1c4c69241318262)))) (q (q (q (w 0x9f474e8002831f 0x78a0d1c1d1000e 0x92c0ca86d314b2 0x37c56488c0832b) (w 0x4142f2899a8353 0x43c1668b931ae6 0xc00381b58c8a 0x35f400441cb8262)) (q (w 0x229448f85610396 0x68e0b481a30c62 0x21342ab86311af9 0x68c0b181b50012) (w 0xc098800702d2 0x34840da80088347 0x4c400181690306 0x8f40014183800e))) (q (q (w 0x60e0c181cb8ac2 0x14144e984dd002d 0x12545e341e1866e 0x1dfc3cd87c306e2) (w 0xe741cf8bd10ef6 0x36c35a89330ed2 0x55c0d482c7037a 0x1b0c022819500ce)) (q (w 0x68c0c180730336 0x4c4087826d000a 0x11600385e30006 0xc033c1631091) (w 0x15c05c806d008a 0x4345498314808b 0x38408780050e0a 0xc54549822a80af))))))) (q (q (q (q (q (q (w 0x196087806900ca 0x6dc2dc83d31c91 0x1f445568ba3045a 0x1ad454880410696) (w 0x14cc3848705062a 0xbfc0878451000a 0x1eec1dc81f90602 0x10bc3b884c50c8a)) (q (w 0x198a05cc0e101b6 0x4b2086c2d3041e 0x43c29980b900ca 0x1bbc38286df098a) (w 0x1eec387810d03e2 0xc041368645085e 0x34e2032c1f905fe 0x15c54440b98c62))) (q (q (w 0x1eec3878065021a 0x10bc42982ff0602 0x9b426286d903f2 0xc0038a2d0c8a) (w 0x24022813100da 0x23ea02bc0b9017a 0xc05c8057130a 0x2405e813100da)) (q (w 0x2402281310a42 0x2a44255845c80af 0x1c8441a80d90ef6 0x66c02389270e36) (w 0x1b6468d84d502ba 0x241442b893500e6 0x15c2ad85570396 0x1b4003826d0012)))) (q (q (q (w 0x1140018131021e 0xf0472a4009817a 0x113c224850b02a6 0x1b434e84ab0792) (w 0x2f40d488350012 0x1c1368131021e 0x215a023c0450006 0x11c054405782ca)) (q (w 0x24d4039815701b2 0x9b42ad85570396 0x4c4022810f000e 0xddc00440038006) (w 0x1c6be8926800f 0x114318800302d2 0x156c61e40038012 0x1140048003120a))) (q (q (w 0x200a001c63100da 0x34842bb82a300ce 0x264d58bc0800f 0x5bc6fb4045942e) (w 0xd840018601105e 0x2172023c29f01a2 0x1c023883b02be 0x2a6c0a78282808f)) (q (w 0x22c032c2d104da 0x1f4c3e58abb1302 0x11c4ae88351a16 0x11e06884bd000e) (w 0x342a033cab904c5 0x3364141406d8012 0x1f143e08abb0efa 0x15420e80c08173))))) (q (q (q (q (w 0x90c12a81ed0fe2 0xedc2ee40558102 0x64205ec5e90bde 0x1e943cd8abb1a6e) (w 0x35ec3238055017a 0x196405c8c570cce 0x2ad40c9819f0956 0xc2c7806d128e)) (q (w 0xb341368577000a 0x13ec0c08db680ab 0x15449d80ad1712 0x12f406880670116) (w 0x2c42036c047000e 0xbe408a892f01b2 0xb3402a806d0c02 0x12f400380030116))) (q (q (w 0x11e033804701a2 0x23fc02ac6010115 0x1c023890b0006 0x200a023c06701a2) (w 0x346c42440678546 0xbe434287d30e46 0xa8c14f880306c2 0x23fc482890b0b76)) (q (w 0x1b625e80070006 0x2b664b8bab1139 0x38846b940b98952 0x187405c411585f2) (w 0x1b42bb86410c32 0x27c2023c0470d46 0x3262036c6a70952 0x2e611b81f30b6e)))) (q (q (q (w 0x181c45e81e90ea5 0x2e42f041318836 0x276c04087c90262 0x15d430e8c6507d2) (w 0xc036864116ee 0x11c3538573000e 0x12a409e863a8173 0x1c8c3e98d0b1562)) (q (w 0xa7c08783611ae2 0x13cc3208b7711f2 0x242c3538573097a 0x2e41518803000e) (w 0x2f0c3344047808e 0x190447c84ab0c3a 0x15cc35380e7104e 0x1804166890502de))) (q (q (w 0xa7c1b0800311fe 0x2e6003890b05f2 0x140446481790fc5 0x2ac435184a915a2) (w 0x19c02384f30172 0xc02a8df680cf 0x21946678a2480ab 0x1a8c2548ad10546)) (q (w 0x11c27980551562 0x327c408405580ce 0x19c02380550546 0x2e62878a3880ab) (w 0x1c02a82a3102d 0x367424d8e7c80ab 0x1c03385770732 0x12a412e8bb681cf)))))) (q (q (q (q (q (w 0x106c4708cbb0936 0x1c2a098c5770d4e 0x28e462b83b70c8e 0x90c1b0816f0bde) (w 0x26ec0db81ed053e 0x28543cd87c30a76 0x2f643bc877b0efe 0x278209ec50f0b1e)) (q (w 0xd0c09e8ab10d46 0x251c2bb84f3072e 0x6044aa88f50006 0x1a8c568413d92ba) (w 0x163c4fd8bd882a7 0x1fc412a815301a2 0x25741fb841d1b3a 0x2fb20abc003128e))) (q (q (w 0x24740b4c65f0936 0x4c40ab8397027a 0xc8c19683331276 0x1542bb804701ce) (w 0x24c003889700ce 0x1e003806700aa 0x4244ed801102d1 0x35cc10040938866)) (q (w 0x24c0a387c50e46 0x126c00b84050956 0x11c02a8361094e 0x39e14f8067000e) (w 0x4c6462816f0fad 0x283c4c088e312a5 0x41438d80db1872 0x245c0878d730cd2)))) (q (q (q (w 0xbe416686451292 0x6d4488413d84da 0xa7c1b0813d0c02 0xa6c47986fd0082) (w 0x15400180e70262 0x19c0498005000e 0x11c0338c9f008e 0x333c65d8016800f)) (q (w 0x1a8c254815310ca 0x11c27980071562 0x37245c8400780ce 0x2c6a020c413065e) (w 0x11e1268593033e 0x1ff2033c1bf1461 0x228c34e810b18ba 0xbc427c40938bc6))) (q (q (w 0x3784006898281cf 0xc22584d30542 0x42e3d183330ad6 0x194c250803b0891) (w 0x1f4c3c78c328263 0x51e2728da2827b 0x111a007c00f16bd 0x4220a9c7fd1cae)) (q (w 0x14f20abc0030e2e 0xe9c71f41698c66 0x18bc26e82b88307 0x12840c141918006) (w 0x65672b8c928307 0xfac53241a380a2 0x6a631b84e712ee 0x4b20dac0f3147d))))) (q (q (q (q (w 0x1ff2034c06901c2 0x386284850b09c6 0x1ff46d184dd0a09 0x4b658380e10816) (w 0x6f62c982070a39 0x51a07dc0fb16e1 0x21842a086830b2e 0x391463a41478c6e)) (q (w 0x10dc313838f0732 0x38a20e5c333088e 0x3cc19c85030792 0x207c3fd85370956) (w 0x59c0af81630fba 0xccc15841e39146 0x7a60af881e83cb 0x10cc22481eb8956))) (q (q (w 0x3cc0f441fb9082 0x1fea0f4c84103f6 0x7ee0b1815f0706 0x820fec7f906c1) (w 0x61632e8185059a 0x229a100c16b1145 0x22b435485bb0006 0x12b46f742079166)) (q (w 0x2cf2107cb251b46 0x105c0ef421589be 0xeac27282ae83bf 0x8962d288e6842f) (w 0xd82115c1170365 0x9f4080422d8522 0x3e607c83608203 0xd82077c0ef06c1)))) (q (q (q (w 0x3fc1b04237851a 0x8ee147836081ff 0xd82120c27706c1 0x6b41b0424585ae) (w 0x92e13e82a6835b 0xd820d7c27d035d 0x26f41b0424d85c2 0x98e59d836084bb)) (q (w 0xd82135cb4306c1 0x2f141b04277973e 0x9ee2a6836084f3 0xd82144c9af06c1) (w 0x30541b0428d9916 0xa465148360851f 0xd8214dcbc906c1 0x3a41b0429f9ab2))) (q (q (w 0xa86655836081d3 0xd82152c27d0e91 0x14fc1b042a7983a 0xac64378360855f) (w 0x2ee215cc9ff06c1 0x9f44bd42bb84fa 0xb1e7058360858b 0xb9216bc27d0ec5)) (q (w 0x9f403e42dd84fa 0xb7e6b1836080fb 0x3a52170c27d0e7d 0x10f41b042e584fa) (w 0xbae616836085d3 0xd82177c27d1c0d 0x9f415442ff9612 0xc0613e87348553)))))))) (q (q (q (q (q (w 0x1f7a187c49906c1 0x9f4059431584fa 0x86613e82188167 0xd82198c6db06c1) (w 0x9f442343358d2e 0xcee13e8996866f 0xd820aac27d02a9 0x282c1b0433d8e02)) (q (w 0xb9e17383608697 0xd821aac27d1305 0x5641b0435d9226 0xd865ce836082b3) (w 0x12a0f2c27d03c9 0x5a025c50f0b76 0x1bd213ec4a3096a 0x191451b43639cf6))) (q (q (w 0x234c62e8a2486cb 0xd9e409869d0322 0x1ee03d884511dd 0xd9a1b7c16f106d) (w 0x5e43f643679c76 0x317400b4377918a 0xd9c34e88d30322 0x3f620280fc86cf)) (q (w 0x90612082450459 0x337209fc481027d 0x14c15c830f0c4e 0x14e17f838f0732) (w 0x2d940648d2d17ad 0x138431b84331aea 0x67c55a4245838e 0x5c441b42b985a6)))) (q (q (q (w 0xc3e136836482e3 0xd9623d83c31001 0x14ba1bdc4331751 0x113c31380f505de) (w 0x260447442ef888e 0xec00e4383941e 0x40423784690036 0x10cc30c8ca905ca)) (q (w 0x2384155401b93c6 0xaae1ad8bbd0077 0x48459a89b508d9 0x122a03acad500ea) (w 0x11bc54383b109b6 0x1d430c81210636 0x11bc5a38018870f 0x1aa4282438d86b6))) (q (q (w 0x7dc15a8d270cf2 0x332400b413b8276 0x1194155813b0916 0x32a42238387071a) (w 0x1d430c86330c6e 0x4ee4f185d50866 0x7426d801b0bd5 0x5417580c908de)) (q (w 0xe3200ac13b13c6 0x2ac223831b023e 0x10cc0928ca501d6 0x11941bb401b93c6) (w 0x18cc4f1838d1026 0x32f431988ef0036 0x1d400d801501da 0x10cc00d801501da))))) (q (q (q (q (w 0x56219844913c6 0x204c255815d106d 0x5a42378859023a 0x54253849b003a) (w 0x19340de87368037 0x26a43be879f0096 0x1eec3e087c3142a 0x16ec287879710ee)) (q (w 0x1fac04b404b8c8a 0x15bc5de802f00f6 0xccc66e844d0722 0x25844af804b126e) (w 0xdb4228894d12b2 0xdec1e980110866 0xe445de8a108097 0x12c4a14075888a))) (q (q (w 0x137c5778ad50c36 0x5c07e8bed02d2 0x12a424684330022 0x6c00a84a70936) (w 0x484027803a8097 0x11bc02588950036 0x26b41d4403b86a6 0x2ac1a9843300ea)) (q (w 0x137c01d81251a06 0x12c20d801b002a 0x540258895059e 0x12742568bec802b) (w 0xb142b28e388037 0x16842b385288077 0xa8c085404b865e 0x21d40bb882901e6)))) (q (q (q (w 0xe410e81ae80eb 0x18746f585290896 0x5cc48d407b8c36 0x1ba064c2cd0596) (w 0x64200840706ae 0x14a43ca866d079a 0x189c21a81ad0c82 0x337450d844f0c3a)) (q (w 0x1be19982ff0ad6 0x3dc414816f1009 0x3692037c06f0042 0x19b448d80c9031e) (w 0x19042c68447091a 0x29846f585310c4e 0x2702064c3330ad6 0xe641ca83150786))) (w 0xc15181e71bc2 0x243 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711360564),(1,2040039),(2,67),(3,136904298537032),(4,14130777986341253455932),(5,14499438108649850052614),(7,10201784453),(8,163),(9,119860593524869),(10,15101255881),(11,131956026753228),(12,119860593524871),(13,76472860120872193237770402),(14,119860593524883),(15,85771705958532),(16,10537312308),(17,34155733401252737667211269),(18,999917328803684502),(22,981900731069595794),(25,5172640921855763461068603751317590),(26,11806479219254102401053),(29,76473745654667422035410997),(32,8892375604549394178217),(33,108209781791927237704228868),(34,38388006967746293205286972),(35,4169459613248996679725),(36,108202661339683947062591529),(37,1085493419445952713),(40,139104328851662),(41,594281345004065825439253545012),(42,1121520013615366168),(43,131948912320537),(44,1139536063473451095),(46,14362574934),(47,8191322753158112985223),(48,8412661166796424061076),(50,14020912674531866746909),(51,1333127619021185060),(52,10330505473188882989061),(54,1139547611097473225),(55,9187509990683258306612),(56,1724948482110046239),(58,75264081843677256544428118),(61,9113736533433304547381),(62,9372085527150213128245),(67,169333179719700),(68,2031772),(69,16711491636),(71,51509734987502575367690101888523583492),(73,77078208384297208906514472),(76,4685981958111746310185),(77,123160269340799),(78,38387896273771052065603625),(80,8892235962171398430856),(82,1139547611433148617),(83,15301640289),(84,131956428636185),(85,1335320),(86,77380587633869427217940681),(89,702645114753835061),(90,1612398074918617129),(91,4686022494356817559590),(92,37783101291044113199169589),(94,61146779985817524549330004855967055916),(99,262472003489930288054682533909),(100,616563358463404091658530627604),(101,572013784035155993),(102,74357276821027540949966995),(104,138555177050236),(105,77078356174465468966076578),(106,1085493418707771593),(112,9445881507353288048680),(114,139102650572897),(115,213862125658156),(116,968358592548855860),(119,10000425012),(120,707149264204210309),(123,10268876852),(124,86321663090740),(125,756691059061342248),(126,1080987620258488521),(127,10000310324),(128,5756068780064155664437),(130,572025879535198230),(131,1540278906014343187),(132,136904097587398),(133,616563358463404093862654976148),(134,114859316620756203868667949),(136,9482761497892474789984),(138,38387564200847579160158233),(141,1148554810352247009),(144,41376927435067736043630730757794349109),(145,14362534021),(150,9445881516150521921576),(152,76472749431397802812129414),(156,5172559208745083154613084496306308),(158,15938558898967048405054),(159,121508518396059),(160,4686036006255144116265),(161,92369446043673),(163,77078356138422377825763368),(164,1157563659410702489),(165,68010121084113462272213138),(166,1441185968840482837),(169,69219305189670870863642664),(170,623988278763398025806288650293),(171,9445854485756463734984),(172,8744788131264694026292),(176,72544072572557129944342660),(184,136349911621657),(192,17047003262),(193,1153060608935755995),(194,756686659403620392),(195,1153054010859307153),(196,139103322169492),(197,1477231810236194886),(198,1148557009174143191),(200,9445881520549575532763),(202,1031445275578392782),(209,9335133491116314910926),(210,4612122919274396909628),(212,9445881522746920943823),(214,125905155432500),(215,774711505958502453),(216,1026915284316102788),(217,3800421132487279058966),(218,112713432015001),(224,2150190453584585897409895756611588),(227,140202833797270),(229,70126147137340531828654120),(230,4868352776762629605346744353718407),(231,95668787273862),(233,1441220604396478512),(235,77380587539282836839481501),(236,1008886589873487897),(239,1139543211977195725),(240,9445881515600766533777),(241,8449608677241670402079),(242,70126147137336681323241525),(244,1013428124933890088),(245,1013431423467847711),(247,631424684080543676603315798148),(248,1769972931565568044),(250,31133566489232894494941225),(252,4686035998007800348697),(253,92368976281631),(254,123709487816756),(255,1153061707843297487),(256,123156576927775),(257,86321931657268),(258,102266259734690),(259,77682855991268427694989352),(260,1148554259388358860),(261,14020966716627682312237),(262,1085494519158989007),(263,633901773564549399349011218472),(264,93997782959209305279373337),(265,14362001433),(266,9187564039927376830671),(267,9408947489558740263112),(268,76171182140351087094431797),(271,1085469776657268881),(272,38388006945224995929514064),(274,1139543211977056444),(275,1035942826683719814),(277,3800421132487279058975),(278,846774597487591476),(279,633902378470275652120437309614),(280,15301640217),(281,77380587593335930254500013),(283,12684795956),(285,11074183220),(286,11274616857),(288,842263300809064500),(290,1148557008301645986),(291,11275534389),(293,16644374581),(294,139100905775156),(295,1144000075715584025),(297,120960708747417),(301,572004986129915935),(302,120960373170228),(303,1139537164662710374),(304,14315123785353289572356),(305,115461875507252),(306,1540282755446284295),(308,4685981958111276752969),(309,118210654576692),(311,4685927890723740713001),(312,2150190453584401461496005454520324),(314,8892371100950639263949),(315,139102315061300),(316,68916889231292180689297460),(317,125357748543540),(318,131956228079773),(319,9076811512392852299911),(324,115462210887732),(325,77380587629366377950445736),(326,756686660007526440),(327,81922609283100),(328,9445872513899069415476),(333,120960708747316),(334,8523427206779433664659),(335,1031445274437034036),(336,1139534415212519476),(338,70126147096801535897665589),(339,118210989957172),(340,76472970819351033937068085),(342,170428396429350),(343,120960708714548),(344,140754468184116),(347,10201260055),(348,4612194981816908029997),(349,103915594154037),(350,4685936918815998263337),(351,633902378359608698477062373582),(355,8560320698774203703348),(356,1387164214124494893),(363,633902378211994207990429483061),(364,139649251532840),(365,633901168695811224612172914893),(366,860291444220592181),(367,1062975421308510260),(368,616566985794377865345715175477),(369,77380587593326032367927453),(370,5756068781163868618805),(371,103365100068916),(372,1139542662422175796),(374,1148550411634647175),(375,584376917663322629146930257973),(377,76170222351147474696445993),(383,13154541620),(384,1711436586065682485),(385,125909182669001),(388,77077913371533560258347208),(391,4686035998005518376985),(392,80273342496835),(393,9150634525732254580777),(394,986396080735313973),(396,130870131137938629734080550),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(402,115465624213973144219402310),(403,31133566426180850310094889),(404,1459208065542299657),(405,1459221259950268420),(408,123709756219444),(410,138548733771828),(411,616564265711256713582966276149),(413,574473397017020715467392753717),(414,9335133490565417771060),(416,1026932878649892996),(418,123155772538976),(419,13208377720165357969481),(421,138546787024920),(424,170431214927919),(426,70126147051750145118994485),(430,1013422629590343732),(432,120960373202996),(433,89766542590560852148322345),(434,1117015317967151310),(435,9408920465210988494996),(436,9445872508949924913213),(437,1035945575865442438),(439,16644276249),(440,1657456611449118793),(441,140752589529289),(442,2031840),(444,140754468610253),(445,140202162643145),(448,140204712927451),(449,15385147566804842225684),(457,8449545648294411444359),(461,1567320846489067548),(466,923326993851793540),(468,932334193106534532),(470,77078319244940828349309135),(471,986377388634980484),(474,99143871148959455724503044),(477,1153061706769506511),(478,31133049957880832490545174),(479,9335061425821332537372),(483,74356870952116171274305589),(484,14698127508),(491,1153060606586691772),(492,1153060607593316540),(494,7933005284632488460420),(495,13134644792563942072388),(499,932341889620869256),(534,76171182117838041390915780),(553,38387453520383686658826262),(555,115462211051653),(557,14094852773212156780569),(569,1396172512085401622),(571,9187514500331408646344),(572,115458989695109),(578,140752589643931),(579,9445881510652964102334),(580,1657386792661942313),(583,8782545827965852218809440375291908),(585,15237582624166085443646),(591,626467786025530756280291500194),(599,197370860912662),(604,9445872513899338244253),(607,139648446742553),(608,1040449725516685447),(609,446468079699696563647250176208109058965570),(612,14093884496543895789647),(613,139652338819167),(615,8214655695967844510660144619077663),(617,7785431311701242953865),(619,61146779990768680132836224800051904558),(628,1564845),(632,77380587629361430081011912),(635,1950092727538851881),(652,11400551763843016368132),(655,1603338098971279396),(658,1049454175321366676),(666,8486011239493997764656),(667,123708212748441),(672,1148557009375387855),(673,1391751931290640437),(674,15033663584),(679,126035128835757662777286697),(692,9445872508401713160392),(701,4685981958111478079561),(704,34156139364759487774007332),(706,1711436584522055740),(708,76170591758966841065111705),(709,11363649245956354228265),(712,279807395833728110513388732462),(715,140204713058509),(726,77380587539285585618550941),(730,1135039063399170220),(731,1135037413527748780),(741,311994441502579288907440308268),(746,125908847091913),(752,1144045712428351662),(762,9187478466033005797508),(768,572025879736934453),(779,1139543212245459092),(805,1711436584253612092),(806,210015244632123),(807,138546988941399),(815,1121518367771648162),(816,309519165997544756919495286842),(820,3210012724991264759828),(821,572010484828905497),(829,9445872506202488275101),(840,14093884498192089202719),(841,17046683673),(856,3481897),(857,126457260597391),(859,684627416702812257),(860,1823994134176776196),(861,131951932645510),(862,1842008532686258180),(863,3121495),(864,15385147558008749203476),(865,4612194980714644938793),(866,126454038577249),(867,1139547611030364308),(869,9445872513350320750740),(871,15385147566807593812028),(872,1135044003616849944),(873,11363757328498919055401),(874,3800484176834949619737),(878,1143996227424518168),(882,3547417),(883,3219739),(884,16912449632),(885,846779399837861169223054827526),(888,1711436586065731629),(893,77078356174462170967818414),(894,131951194325124),(895,3547433),(897,126035017979635242799349786),(899,1819512527466643500),(900,1842030525603495980),(904,14765162565),(910,3137847),(913,3547447),(914,2555846082366163931527589801771038),(916,14942340130748496445506),(921,3547457),(926,3318109),(929,4169450589554852831249),(930,3481929),(931,2031768),(933,1139548160517578940),(934,1896082519909613618),(935,14610298737421724516418),(938,80273342496875),(939,756685010740740136),(940,1026900988382969956),(941,10920801280799883444249),(943,3449175),(949,900800198816596040),(951,1134987379439861884),(953,89469366052500624518725640),(954,1143994578694602878),(955,15033565280),(957,3416421),(958,3449189),(959,3481957),(960,13245334269153927553118),(962,17047683159),(964,3449191),(965,3481959),(970,963850593599782998),(974,140752589643991),(975,3481969),(976,1035908187637710950),(977,125907571515539),(980,684627416702812184),(981,1008886589873487968),(982,8707908163813708087502),(983,1153060609002791112),(984,76775275948592059533041689),(985,9408979020803848028308),(986,138548934582325),(987,1108003719121936531),(988,15385039458423552778281),(991,51177427936563469212387987540404125700),(995,13245334264205454065726),(996,1085493419378811016),(1004,1179673),(1005,14093426709),(1013,932334193576419462),(1019,136904097587350),(1022,1013431426019033128),(1023,9408979023553701355727),(1024,136354073264332),(1037,1148550411231920335),(1041,1148550411634647206),(1042,170430141186079),(1055,4685936921013209440297),(1057,139103053660256),(1066,15237474527328594370601),(1071,9187514494832574906515),(1075,13134545706772720951337),(1076,124826276857168573095288894),(1077,1139547610292166804),(1078,1278049),(1080,1148541615004549255),(1084,1148557009912398039),(1086,990887036851560596),(1088,16912679036),(1091,1153061709319733421),(1093,9408960997608574828742),(1095,1139547610292166844),(1096,12618036865013211799574),(1114,8301719449588602568728),(1115,16107044961),(1117,1148550411634614491),(1120,11363757328498918924313),(1121,8265109703064537825376),(1126,1148541614467727495),(1128,9445872508401713160340),(1132,756688860038086696),(1133,72241878047169870420320452),(1135,1013431426019295304),(1138,4686035996358532907030),(1141,628946386297930151885490462885),(1143,136349240836228),(1145,14765236371),(1147,170430141210655),(1162,1400681610680434729),(1170,1121528813736173783),(1182,9372085515609166561377),(1189,37783101282035263670394928),(1193,572025878461734937),(1195,4686036006804832878640),(1203,123709152592029),(1204,1720444885033271358),(1205,8560226112736668975239),(1206,70428415521770479946408104),(1207,1720444882952806462),(1208,1144038015242321948),(1211,1148536116574019782),(1212,3383639),(1214,3383607),(1215,15100780691),(1216,3416445),(1218,572025878663061529),(1220,945894393560868001294238335014),(1221,1153061708313116883),(1222,9408961005855583051933),(1223,14094540948),(1226,227057674731542),(1230,16846127252),(1231,1153060608667254932),(1232,170428463489046),(1233,3800421132488621236246),(1235,1148539965200285846),(1236,3383679),(1240,3121521),(1243,1148557009912430812),(1244,1153060609405583580),(1245,13208377720165559361615),(1247,3121473),(1249,1148557009912299708),(1250,10268082216),(1251,140204713124072),(1252,8744738593318865789014),(1253,2548021),(1254,1153061708514468047),(1255,8707894651363880632489),(1256,1387164214594281513),(1257,140752589652175),(1261,123709152665801),(1262,1148557009911390269),(1263,210015244730462),(1266,170430141087763),(1267,2629943),(1268,85772174950428),(1269,77379554427031419207483416),(1272,1153054010859290825),(1273,136905774579798),(1274,77380144799410672321093833),(1275,3023207),(1276,123155772538904),(1278,262470492037476332793191841836),(1280,14765711508),(1281,1396163716596441095),(1284,139102315061396),(1286,1179745),(1287,3416373),(1289,112713432014995),(1290,3383655),(1293,1121522214786859156),(1294,1245281),(1296,103367843513964111937658905),(1299,15237506057473788264470),(1302,15033171993),(1303,15033630816),(1305,900805693891215385),(1309,1391681012522254396),(1310,125908846616709),(1311,112713432014996),(1312,3121463),(1313,14362091606),(1314,16979828883),(1315,1008859098927800343),(1317,10200784920),(1318,10470227992),(1320,4686035995257209241638),(1321,170432825540646),(1322,3137879),(1323,76171440408285519812329668),(1325,34155880916661281571020838),(1326,125909182554260),(1327,1013429776953188487),(1328,1044961022799585444),(1329,14430011540),(1331,37783433282875301464260644),(1332,11806479219254102499369),(1333,4686022485557972975654),(1334,13422362687),(1337,15237582624166085640233),(1338,10201341976),(1339,14093997089284835516440),(1341,572025878662783014),(1343,37783433377471237355864141),(1346,169328817643556),(1349,9335097462319832735945),(1350,170428463489062),(1352,3514711),(1354,10920927384338698674214),(1355,170432825565222),(1356,140204444623077),(1357,1711437685778513980),(1360,633901471333153050184327495884),(1361,423386198426689567),(1363,1139547610023682263),(1365,3468379744108309430294),(1368,138555176222816),(1369,24181209932205710035435528),(1372,16107044889),(1373,3547445),(1374,15385575404921151725609),(1378,1157562001888608368),(1381,1819524075560099884),(1382,10920981453922841731110),(1383,15385147562956551528489),(1384,1153060607929073883),(1389,170426852696089),(1390,1148557009308385505),(1392,14093623317),(1398,121509860581509),(1401,122105418761064641724776470),(1402,17047486590),(1403,14020088513050473963580),(1404,1607853794636169276),(1405,17046683745),(1406,16912449633),(1408,170427859386399),(1410,633901773859733338823612498089),(1411,140753663434957),(1414,135254360244374),(1417,1135030266232430748),(1418,34156213174254881468710950),(1419,9150274191577006022788),(1420,1720444885033213983),(1421,34156213174254881670037540),(1423,762648444787428043440544718889),(1426,1153054010859249871),(1428,8486484173537817460935),(1429,140752589652049),(1430,140202431144134),(1435,9445872513900143747260),(1438,9187564039927511089359),(1439,1873567272162672702),(1446,131948912238615),(1452,633901773896658357116427010258),(1453,8117414159882394960005),(1454,13208332683068834390057),(1457,1062975419631083684),(1458,139103322128532),(1459,140752589652063),(1460,56630687506439),(1462,1720444885033402430),(1463,1135033560404377661),(1467,140754200363223),(1468,170430141087775),(1470,391846156487090196),(1473,1143998427991883804),(1474,1153060609606516893),(1476,1153058410315161801),(1479,1612349146651205673),(1480,1085493418036633764),(1481,571990141582049302),(1482,170430141284371),(1483,1080994217999442092),(1485,1148557008301646014),(1488,1612345298024710185),(1490,7674777890300112208007),(1493,139102315454665),(1496,13208440776058035019846),(1498,9445872508951267606728),(1504,14020097521898996146236),(1514,1010196854899879905402200621122),(1517,124809201172684),(1521,1333088032240345093),(1526,8043748802220925706402),(1528,16644243497),(1530,8523538463),(1531,12101519016052702519301),(1533,1117025213370474697),(1534,1026936177184374916),(1535,1139547611097530583),(1537,9076798001593969737874),(1539,8412697197792869286036),(1540,2941239),(1544,1148554810352271575),(1545,13577366650332836921392),(1548,123709957996701),(1549,9335133483415370596380),(1551,1711436585126035547),(1554,9335088447419096809500),(1557,15436906723),(1559,197370860421158),(1563,1720444885033402462),(1567,140204444623080),(1570,13134644785966536564809),(1571,1950181790396620825),(1574,1540353673946349590),(1576,1144037465621504206),(1583,1612356293946564646),(1586,1035950524204638342),(1587,9335178533710866424028),(1588,139103322013844),(1589,9445872513900143747292),(1590,1139547611097391305),(1596,74357424376962982666748038),(1597,8412679160296561352741),(1600,279807698139001512914401493030),(1606,37783470270965980770877486),(1609,14765711556),(1611,125908847050953),(1619,563012082606710825),(1620,14765670533),(1624,125908511432852),(1627,1033125767164584837124),(1630,120959769223301),(1638,9445881516150522241214),(1640,125908846977172),(1641,8449545644995674964101),(1645,15238406781248626540566),(1646,125908175888532),(1647,1139548160517439645),(1648,572024229797994543),(1649,16980517089),(1650,11363649242107862130708),(1653,1607818055877165076),(1654,1108003719927685270),(1656,36875853429412795251048468),(1657,140204444623049),(1659,123153825923159),(1663,1787976885251268612),(1664,1148544913002610895),(1666,1612349146650951721),(1667,10920927384338698674184),(1669,210015244755038),(1671,170432825540630),(1674,1033125766064871882756),(1675,1396172513494868009),(1679,14093884498193834369086),(1680,140204444549345),(1682,169328817643540),(1685,135254830145734),(1686,1108007568553951367),(1687,136904097587335),(1692,1121531563320606945),(1693,1121528813937500375),(1697,9335137996365948010660),(1699,4685936921012739637289),(1702,139102650998985),(1704,139102315061401),(1705,139102650605721),(1706,8892375592454497796232),(1709,9445881507354093740240),(1712,125907571474579),(1714,9408852908469007302810),(1715,188022797295635),(1718,33249260523574189116170278),(1719,140752589553821),(1720,170432825565206),(1721,1396185709312122905),(1722,139103322169477),(1725,208915598770235),(1729,1387137825308483604),(1733,486445391383273513),(1734,463918595072925721),(1738,1657386792527724585),(1739,222108462866476),(1743,1035947774888738918),(1745,981897982156013608),(1746,1711436585126035509),(1747,1819512527668027438),(1749,68010268698575899948548112),(1759,2576128491667288936085706875715628),(1760,1117016417277452433),(1763,72543813890236556329541705),(1771,228702579736598),(1773,1148557008704381135),(1775,1148554259522642124),(1776,70126184003803232857030790),(1777,1835033),(1778,108203546837467422882717769),(1780,71946493676245762537683182017566621702),(1783,1153054010859290829),(1788,15089733919008555704326),(1789,1153058410315260105),(1790,1932095923027591238),(1796,3468379744108309454855),(1803,255046176679795866753950859272),(1807,4685936918815998287913),(1813,633901773896041289189545123881),(1816,3800421130838011592726),(1817,10470228065),(1820,1139547611433074913),(1821,2031641),(1824,1139532215585407016),(1826,1044961022799741061),(1830,139103053660188),(1835,125908712800453),(1836,15033630744),(1838,572010484828905494),(1839,125908243038405),(1840,10469212185),(1841,2031713),(1842,139653010145305),(1846,1540300897656692758),(1849,2031645),(1850,463918595274252313),(1851,9335183030162929844424),(1852,1337602078234935316),(1853,124825391359385098214801449),(1854,14765744324),(1855,16980336836),(1857,11474338740137854574621),(1858,169337475473461),(1860,16644276321),(1874,9445872513350387933409),(1878,11275083816),(1882,900773258164101192),(1883,14093884491596093415511),(1884,1365185175439622160390),(1885,1031438677367398553),(1886,1031448572972048548),(1889,1044949476249731207),(1890,1085487370991116421),(1893,92369446510632),(1895,76775276074692850508800041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739531 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc48684ab1051 0x13fc486413b82fa 0x2014099839900ea 0x1d619986410276) (w 0xe641ca89c90a51 0x39f422381e70c4e 0x3640648075066e 0x42c40240758666)) (q (w 0x286c22781210276 0x1bc199887500ea 0x1d617c809880df 0x1a8c35382f3122d) (w 0x3260df8a7a8133 0x4862b38ec50731 0xb34414867b1235 0x219a099c2c10596))) (q (q (w 0x1dfc013c1db004e 0x274438a85190d62 0x6fc6c5858d0266 0x24444508c7b0132) (w 0x2464151890f0006 0x347a04cc9190002 0x30bc62f40098012 0x4ce17c80b70c1e)) (q (w 0x1c7c05b878b18bd 0x4ee17c8a970b76 0x24744f984a90065 0x6fc01d89170276) (w 0xce00189111142 0x25fc72b840d02a9 0x3cc29b8d6f0956 0x247402e811b0322)))) (q (q (q (w 0x2d9a01dc0010066 0x2944535805d891a 0xb3401d82f90c8a 0x413680331236) (w 0x22840018911037e 0x6fc17c80b68067 0x19140aac5bb0077 0x1a9c48d891d122e)) (q (w 0x228401986a30d3a 0x246404c80031222 0x2ff2019c9190546 0x39c1304099886e) (w 0x576151891881cf 0x3394433802b0085 0xbc4024402b84da 0x25f450a8a8d0087))) (q (q (w 0x362c4e8859b0e1e 0x290c4864169837e 0x16d20c7c03302e7 0x3cc66e41bd8ce2) (w 0x14bc111803e84c3 0x15ac125403f8356 0x134c75d83330732 0x8b20d5c0110f46)) (q (w 0x6ac0d682df037a 0x1fac18e8cd1007e 0x189c31583a306ae 0x134c1cc85670722) (w 0xfe19987a30022 0xdac02d80f70269 0xe642ac8433007e 0x4426983330722))))) (q (q (q (q (w 0xe642b5824b0f46 0x4426983331d76 0xf0c25d403f8f46 0x6b674489288357) (w 0x6ac0f281bd8ad6 0x1e8c21a803f0296 0xf142da41e58022 0xa8c4e781a717f6)) (q (w 0x10d431383331d7a 0x5fc3f641a7807e 0xb4111c9290812 0x3cc51f810b8216) (w 0x4401f814b03ca 0x69c21987a3086a 0x7961f08012834f 0xe541e283e10059))) (q (q (w 0x189c199856f139e 0x1e8c00884d3086a 0x2a2c0f242ab807e 0x7963138395054a) (w 0x1441e282ef0e95 0xb1621a8623005a 0x5d63f68175106d 0x15ac2b382230589)) (q (w 0x134c19981a703ca 0x10d4008803f0296 0x42a0d3c2ab0f46 0x69c14f80f70786) (w 0x10cc01f814b0556 0xfe3d18011086a 0x129c52f8ba5002d 0x1fc64b83330606)))) (q (q (q (w 0xfc22b87a30dfa 0x52e5c481ac8217 0x295c0a581490359 0x42c1c483e100a2) (w 0x325c1e1833304c2 0x6f41ca414b807e 0x1bf4085807f0296 0xfc13084570f46)) (q (w 0x6f41cc414b8666 0x1bf403f810b0296 0x115c13083330f46 0x1fc18e414b807e) (w 0xb8203fc399071e 0x23bc1908395012a 0x98c3d18011063a 0x159c01f84570666))) (q (q (w 0x52432040958296 0x98413182a300f6 0x101c1e180190942 0x443d1845700fe) (w 0x52c2b3803f192e 0x98404a81ad0666 0x115c2b3807f0836 0x4419987a3007e)) (q (w 0x167c3d6403f8296 0x298203fc4bb17b6 0x5d204ac56703ce 0x52620f85fb1bf6) (w 0x5260a481e716c5 0x201a037c06f1231 0x52441587e502da 0x186c20f841b007e)))))) (q (q (q (q (q (w 0x33740178097012a 0x107c203807f086a 0xe541c783c30836 0x2562b3803f0666) (w 0xccc6a68e7f00fd 0x337206ac0d50ace 0xccc046802f0676 0x204c0b889288293)) (q (w 0x14c42fd8b770297 0xccc01780390732 0x546588567007e 0x20dc1878960805f) (w 0x269c409895f1252 0x4401782e50bea 0x10cc00a8cb1007e 0x23ac02081ae805f))) (q (q (w 0x52c5c8856719e6 0x6ac5c883990062 0x354017847b0976 0xfc199801506b2) (w 0x204a017c0950ace 0x37ea018c03f06de 0xdb400386a700f6 0x17fa003c5670666)) (q (w 0x1c589859f0d42 0x37841b5838b07d6 0x25401780310006 0x12ea003c5670666) (w 0x189c040804b0f92 0xc5466e861706aa 0xccc003800d0166 0x402003c567007e)))) (q (q (q (w 0x113c31384371c8a 0xfc1998007088e 0x355400c40078ace 0xa9418f804b0102) (w 0x28f44798627086a 0x159c1998011088e 0x101c1c9400d800e 0x10dc01682a5063e)) (q (w 0xbe2b383330022 0xc600c840712d5 0x298420f81e7012d 0xc741908395071e) (w 0x440178cdd01da 0x12d42518031007e 0xccc2b38007001a 0xbc0a48120805f))) (q (q (w 0xccc003800d0946 0xb1c1d440078ace 0xf24313802d0062 0x440108a3f19ba) (w 0xccc00382ff0ace 0x111c20d807e801b 0xe941d4831f071e 0xbfc2b38011063a)) (q (w 0x360068333000e 0xbe01884131d85 0xc616386270511 0xc4199802f0019) (w 0x14c2006c567000e 0x159c66e80398476 0x3421a8333000e 0x24a411089608083))))) (q (q (q (q (w 0x17cc344806f12be 0x39fc18180410b1a 0x3b0c1fb847f091a 0xc41d7861b1a5a) (w 0x11ec17f80110ace 0x10d41998007088e 0x17ec01c4041801a 0x3b0c66e80410073)) (q (w 0x442b38031075e 0x10d4199800705fe 0xe43204041801a 0xebc761861b0082) (w 0x337417f80110062 0x159c003800d086a 0x8ec53040318666 0x3421a8cdd0062))) (q (q (w 0xb2003c567000e 0x2162006c437086a 0x3b46b0402d97ea 0xa9c07786fc8063) (w 0x368a01cc0071962 0x3332020cb25160e 0x1504720404b8d3e 0xb9442f406f828e)) (q (w 0x3ec14688d90eae 0x10cc0018b651aea 0x6a40d1407b915e 0x25675688a280ff) (w 0x54100407b80f6 0x1ee420807b01ab 0x54a06ac0d51081 0x3ab44518aa704fe)))) (q (q (q (w 0x1ec45786330866 0x15e471c820081db 0x18cc420800301da 0x1fea076c0d5115e) (w 0x13b4676811f02ca 0x18cc03d8d2d09e6 0x1ebc420867d0866 0x3b406a88af0d42)) (q (w 0x3ec10788a281f7 0x22bc07686a10f5e 0x68c2bc40ed81aa 0x1bc10b887909ce) (w 0x34b406a80ed1166 0x18cc219800300f6 0x1a740ab406f915e 0x228c00a88b309c2))) (q (q (w 0x50a03dc8af1d5a 0x228c430865f0956 0x1fea06ac8af1d5a 0x3ab445180d503d2) (w 0x15e4353804081ab 0x35426f84db02a6 0x3ab445180150866 0x22020c8af0006)) (q (w 0x301c17e88a5030a 0x137c26d884102a6 0x22c42198003114e 0x34ec456807b002a) (w 0x1bc75688a30082 0x8f43fd4009915e 0x197c255811100f7 0x228c02086410012))))))) (q (q (q (q (q (q (w 0x2184319806f1d5a 0x3f42804009915e 0x22946f28daa8083 0x1f343c481e302ce) (w 0x22c445988ad1632 0x1414351869d0d4e 0x244508003114e 0x7ac42088af09e6)) (q (w 0x159402c406f9082 0x35635080a50c82 0x91a037c06f0129 0x164052861d1aa2) (w 0x12dc35082b10516 0x34e31780d281db 0x45445180fd00a5 0x39fc3fd88b30196))) (q (q (w 0x15ac199803f138e 0x228400188a710c2 0x178c03784bd0012 0x3f428540fb915e) (w 0x1a8c25481158306 0x3ee07d88af0bc6 0x3ec03780090135 0x41588e328137)) (q (w 0x22cc34a80fb1146 0x3b2a090c8af0136 0xb7437d4143896e 0x221c36580f30576) (w 0x48412381431386 0x228c04d88b30d2a 0x22bc2f1800301f6 0x223c74280008137)))) (q (q (q (w 0x4f44518abb0d8e 0x16445982d90af6 0x26c44f83490bc6 0xc45380091142) (w 0x3cc16b40fb915e 0x18bc00186c7111e 0x3ec00080950d2a 0x26c02c85e3115e)) (q (w 0x1ee03d80091142 0x207c0bb8ce31145 0x228403d88ad01da 0x1baa03dc8af0012) (w 0x1d7c692828100ca 0x1f340e28abb1302 0x25a453587d30f96 0x228445982d90c8a))) (q (q (w 0x229c03784bd0012 0x22c445782cd0006 0x15e2032c26d00f6 0x4b469088ad0126) (w 0xc092800100ca 0x1964578ead1146 0x1bc25e89531165 0x1fec049c0091142)) (q (w 0x19603d88b100ca 0x13746d1896d01c1 0xc0328d2109c6 0x22bc75688a300de) (w 0x1ec04988b080cb 0x1c8c5ca8de88127 0x342c53587d3038a 0x416c82cd04da))))) (q (q (q (q (w 0x22cc32280930ff6 0x22bc00188a71136 0x1bc25e80091142 0x19428b807b1162) (w 0x395c0fd844e8127 0x138c26e88410ffa 0x228c03780650126 0x15ac0e540659d5a)) (q (w 0x228c03284fb09fa 0x24e03788af1d5a 0x1141ef81850e21 0x1f2c3bd88ad09f6) (w 0x22cc3538207186e 0x3ab445180650d3a 0x1ec458806f097a 0x1ee4578003114e))) (q (q (w 0x22940498269113d 0x1a9c45988ad00f6 0x3ab445180650d3a 0x24450806f097a) (w 0x264578003114e 0x2ca2032c3f90bcd 0x188c233850105b6 0x1ee001847680df)) (q (w 0x138434c83810081 0x24e3c289188083 0x25640080031b3d 0x19dc311825d1025) (w 0xdba04dc08b0952 0x26e04d808b0562 0x26c35186990125 0x38604588588137)))) (q (q (q (w 0x20da076c08b1025 0x5bc07640fb8116 0x26e04d824d01f6 0x1a6446840ed82ba) (w 0x22c07b89610f66 0x49405580e117ea 0x13c204dc0ed0136 0xdb4070c6a3160a)) (q (w 0x206c40040ed8952 0x1ebc3c284a90b2e 0x135a07dc36d0d4a 0x140c3e783f70c9a) (w 0x13340e1878b0f32 0x16ec43484bd09a2 0x250c134813b1bca 0x1a644b0807d05f2))) (q (q (w 0x1407d89590ad2 0x24dc254836d09e6 0x38448c407d81da 0x26c1b684a900fa) (w 0x19dc1eb8e7680fb 0x142a04dc4a907b2 0x15e411b899f0bf2 0x1a8c278809b048e)) (q (w 0x12a402c89190006 0xca04dc07d06da 0x1f41b6809b00b2 0x16ec22982688067) (w 0xaec33b4059821e 0x2ec203ec651045e 0x2e5c33b409b8f02 0x26a44c440e18cea)))))) (q (q (q (q (q (w 0x1992076c5bb142a 0x188433a40fb95c2 0x167c2b286a10a56 0x1dcc09484ae8243) (w 0x3b401d86f518be 0xc48889170b76 0x74417c818f100a 0x4a60e8824681db)) (q (w 0x167c295861b0c81 0x22e0458008825b 0x50e0c782131009 0x23ba0a3cc091741) (w 0x247a0a4c11d023e 0x6fc559414b807e 0xc08e885e82a7 0x5765fa8850823b))) (q (q (w 0x34920b8cb590ce5 0x3ee507898101f6 0x21420bac33f14c5 0x1b0c00441838006) (w 0xc9c3ac405580aa 0x68e193891e830b 0x69e0cd8e791a0d 0xbe2508445005d)) (q (w 0x2fb20d5c0fb0e35 0xd6c2198d4d0262 0xa60148cb68263 0x1fca0dec16f1495) (w 0x28ba0dec1bd1cc2 0x38cc1a241c3943a 0x78e50687768397 0x79627284e7002d)))) (q (q (q (w 0xc6a0f3c69f1ab5 0x4bc23641e98022 0x7a453188ef0c66 0x4be008831f063a) (w 0x6fc7418a970ee9 0x111c3ac862f1c9a 0xa8c00482e101aa 0x4bc3ca8801012a)) (q (w 0xc7c0f483210dfa 0x441d283af0752 0xc7c0f482630ede 0x5f442140958022) (w 0x1ea418f81e9088e 0x441d4876f012a 0x35620d80fc812b 0xd9207ec69d0321))) (q (q (w 0x160c180412f87c6 0x7ae1d182748323 0xafa0fdc637042d 0x540ab42018006) (w 0x586008816082af 0x332103c57f0b95 0x4424f40cd819e 0x31e18b80c6819f)) (q (w 0x23a107c2cd0705 0x54154408f8332 0x7be00a81ee842f 0x2bca037c61900dd) (w 0xa8c004422184da 0x8be2b980088447 0x2211dc56d0011 0x964004423d8aee))))) (q (q (q (q (w 0x2160428008848f 0x2203cc0790011 0x72400440818102 0x23604680088393) (w 0x73a004c1ed0011 0x7440d841cf83a2 0x6be0e881ae8363 0x15e20f6c1d104cd)) (q (w 0x74404b425983a2 0x7460e8824a812f 0x14a4296821d035d 0x73e11c81ce843b) (w 0x1d6211cc22311dd 0x410e82cd02d2 0x1e8419081e9012a 0x5a611c88ef0006))) (q (q (w 0x2ac18f81e904c5 0x20fc3d0424b824a 0x5a42b287590006 0x92c04a82cd0dfa) (w 0x61212ec8ef0472 0x1dac00187a10692 0x92c04a82cd0ae2 0x1bf40b485650472)) (q (w 0x222c2c4416991de 0x9743ba8169031e 0xc7c18e83a5075e 0x7a409288ef0156) (w 0x762055c0950cba 0x7a4531810112ce 0x5a605587a90866 0x9c40e0864919e1)))) (q (q (q (w 0x1d043ae810717ee 0x9241a48e170a1e 0x1d640398abd034e 0x37ec2b2822f0ed6) (w 0x1e8430e84290c82 0xc4400186a712ce 0x5a43ca86fd0eaa 0x2ac3d48095059a)) (q (w 0x7c255844f01b2 0x1ada00fc8ef03d2 0x7e00f87ab0156 0xe3c04b8c65030d) (w 0x15c420d808b0732 0xc00f80ab03d2 0x22a039c6fd0d4e 0x26143ba4097803e))) (q (q (w 0x25c73a876b19e6 0x2ac3d486fd012a 0x22a04ac0030f42 0x1cc3b580979cea) (w 0x2ac3d480950f56 0x114400187a1003e 0x5bc147407391de 0x2ac3d481e914c6)) (q (w 0x7e00f80730f2a 0x1ce3e8878d0649 0x7a04ac22f1a75 0x4e00e80190026) (w 0x2fa00cc5bd00c9 0x32f200ec0c3009a 0x128c09c404d95da 0x1961bd804d165a)))))))) (q (q (q (q (q (q (q (w 0xaa05fc9cb13a1 0x283c3bd86b10f16 0x88a083c71b0e3e 0x4e6001864104b2) (w 0xbdc58089e714d1 0x18e03181dc830b 0x2060468081003d 0x1a5411e81290561)) (q (w 0x249a046cab1138e 0x148c0d141a799e6 0x88c000844f0582 0x271c25b89c3136e) (w 0x3cc00189211562 0x1ca467f82208347 0xbc404741c18e9e 0x7660c2884c811f))) (q (q (w 0x6fc17b891516f1 0x12d419c844e83bb 0x271c088864083d3 0x1dc00f41118c5e) (w 0xd44047806680ef 0x25f4358829313ca 0x6fc136870f0e2a 0x15940ec8926811f)) (q (w 0x24a40018921037e 0x1fe219807e83b3 0x28543e285851741 0x2c32110c70f1576) (w 0x345a027c35b009e 0xcfc1354239828e 0x92e1df892a8493 0xd0c25e87c71761)))) (q (q (q (w 0x9763198b0d0fee 0x8ba10ec6270439 0x99e5ff82618252 0xf1a138c43318f1) (w 0xac0a5405b80b6 0x283c3bd86b10f16 0x9b4529871b0e3e 0x248411181bf0002)) (q (w 0x329c0d3402b8006 0x2c7c04789268297 0x24ac328869519e6 0x24b401f891f0296) (w 0x248449180010056 0x2a52015c2230006 0xc9c183878f0dfe 0xd240df81f516ba))) (q (q (w 0x88c01588fb0297 0x7d600080031242 0x151213ac1450051 0x9d408841a38346) (w 0xb3404381d9150a 0x23c0d981190346 0x2a64493800104da 0x23ec1a481251246)) (q (w 0x247c00189210056 0x482088c22303ea 0xa1449582c10326 0x48613680870506) (w 0x53454281d50769 0x1af468a8da70e76 0x171c0908be30d72 0x1d143c5872b1a0a))))) (q (q (q (q (w 0x4640898a0f0d62 0x6cc38d871f12fa 0x9b454b891f124e 0x6fc0a582f90276) (w 0x24841a4892311ae 0x44449680010006 0x494111802b11f6 0x4466e389208057)) (q (w 0x2db2015c02b1251 0x4ea090c2fb0b8e 0x874223413b837e 0x14720a6c56b0666) (w 0x166c57c859b033e 0xacc070419385a6 0x7a070c30509d2 0x10ec02f84d319a6))) (q (q (w 0x12b424e801280bf 0x8cc0f68604833f 0x17c07041a38bc2 0x6a41dd823f0ca2) (w 0x13840c6819f07e6 0x2e6c00880410036 0x10601e81ae8037 0x2aec3dc87db050d)) (q (w 0x17e0cd878f0f0e 0x141a070c23503d9 0x4a0c6c49b09ba 0x16a4302419f8816) (w 0x2c1c00941d5882e 0x3520eccb250f3a 0x4a0f6c5050936 0x7b428441f589c6)))) (q (q (q (w 0x138c26e801283db 0x24020f6c37303da 0xac486421d86e2 0x28c05780168057) (w 0x5a00ec01d0182 0x5e00e8419081a 0x4a00ec1df0025 0x9cc38140af8b4a)) (q (w 0x1b9c0f881370c92 0x6a09bc2570e1a 0x191c05e401b8d32 0x39c2c78af71b4a) (w 0xa4205ec2f1059a 0xac40340e78ca2 0x7c620b801283bf 0x3e607c8b5b0459))) (q (q (w 0x39a119c4731015 0xbb40e740e78d32 0x9b436941cf9046 0x1ffc568801c846b) (w 0x7627086370d3e 0x13da11fc2cd14cd 0x4c46954257859a 0x4431b8d4d03ca)) (q (w 0x1e404286fc8263 0x2166d387be80f3 0x1941ee8a1317d9 0x136008837b009a) (w 0x2aa032c0110489 0x3dc4c740ab81ea 0xb2c12542458866 0x88c3fa424b859a)))))) (q (q (q (q (q (w 0x9fe1178b7684eb 0x5ac13a42818d42 0x1394057428582fa 0x442a089b701a6) (w 0x1f42d882dc815f 0x34c4e1869503ca 0x443198003136e 0x30ac066407d815e)) (q (w 0x3cc50e40af8026 0x1ab2066c86d1402 0x8f4320832d03ca 0x123406642878c66) (w 0x277c07d87ca819b 0x8340f588008517 0x66c675886683d7 0x20bc079880a841b))) (q (q (w 0xa3e5c18816851b 0xc148c16b10a1 0x1a5425c81e4853f 0x5c4008865101a6) (w 0x34e21986510d2a 0x4a2151c8671269 0xaa650082a581e6 0x18846a180410a51)) (q (w 0x1a842b2859f18d6 0xaae0ec891e8083 0xd0406c83690419 0x324c5008ca90646) (w 0x7cc0208c6d0866 0xaac00886a105c6 0x1a8417181f30082 0x97c49040418022)))) (q (q (q (w 0x1a84020827e83e7 0x247a020c00303e6 0x38e40e1425f842e 0x97213fc6330476) (w 0x16ec0238acb00b6 0x97c4968923124e 0x1aec069827f042e 0x7cc31984331402)) (q (w 0x10415482530006 0x123432e839b0e7a 0x2022020c145019a 0x2494023c84f02c6) (w 0x2a6448f405b945e 0x1a9c0ec40d3925a 0x16c106892103e7 0x324c500832301b2))) (q (q (w 0x1ea02dc2cd0006 0x7c413fc6a713ea 0x24b4322828a83e3 0x197c60884bd1a76) (w 0x4411782cd0866 0x24ea02dc25300b6 0x2ae4408428b841a 0xaae0b188508553)) (q (w 0x11c15480451016 0xa3a022c4bd059a 0x138472b80450d26 0x280451784df09b6) (w 0x514001865f1926 0x802022c0111562 0x140406a83bb00de 0x11e34e80fd09c2))))) (q (q (q (q (w 0x94c558805b0089 0x106066848d0082 0x11620684190025 0x11a02dc1bf0309) (w 0xcb405740478006 0x4041388ced0baa 0x280465480b305ca 0x18cc00184331926)) (q (w 0x178410f81d480df 0xaec0d18655040a 0x169420b822518ce 0x1f400182150026) (w 0x1f60088aa70d46 0x11c2808b3d03e1 0x1ba023c69d09c2 0x20d2037c041091a))) (q (q (w 0x395c2b440af8276 0x274c5538c93002a 0x1f603e80b38d46 0x1a9c13f8def0025) (w 0x83449a4101842a 0x136c19180d91cae 0x197c6498a0109be 0x616080813b0022)) (q (w 0x137c26d8e57125d 0x250432f8c93194e 0x2ac43da8101030a 0x442a2800300fa) (w 0x36472b828a80fb 0x280426f84db0646 0x251c165865f1926 0x11c001807d1076)))) (q (q (q (w 0x1bc11180110a8a 0x106066848d0082 0x1d1a023c6a503b1 0x27c00f406f8082) (w 0x5e03c83e7002e 0x5c06180a30025 0x1ba00bc0791b82 0x104044848d04a6)) (q (w 0x4c45d81fa8083 0x79c40d841b082e 0x1acc11380ba80df 0x136c26f819480fb) (w 0x38e411d8216813f 0x2ee51d8d248147 0x30e25a84a30025 0x812066c17d1251))) (q (q (w 0x443d941018022 0x6560088bec830b 0x75a0d1c0110b59 0x4414e41d58022) (w 0x79e00885f483af 0x7ba0f8c011043d 0x4402941ef8022 0x4600883dc80a7)) (q (w 0x1420ebc1d7003d 0x5d20b8c1710352 0x7ac0eb80f581ea 0x94a0d4c4330982) (w 0x1d1c04483750956 0x2a6c4df8a6883af 0x19020f5c2cd05fa 0x10cc0b842018476))))))) (q (q (q (q (q (q (w 0x1a5403f41718ca2 0xd0c623813c80ff 0x24b417c85bb078e 0xc11d8e391242) (w 0x2ec209ec4330c66 0x9741a18103095e 0x10cc31982f9078e 0x248449682058b76)) (q (w 0xc09e8217123e 0x28e31980a2827b 0x28c403813d124d 0x1a5403f8170827b) (w 0x75c001813d03f6 0x49c6eb413d943a 0x191417c80bb01f6 0x3692093c2cd04da))) (q (q (w 0x1f141a88347191a 0x2aec305871b0f0e 0x9b404380bb0d82 0x25c450040bb859a) (w 0x251c05d80d901be 0x142198003024e 0x5c631982010d5a 0x24ec05d87db0171)) (q (w 0xc0028127128e 0x2e655881710866 0x26a43fa82fd1a3d 0x205c1668a9b0f76) (w 0x2ac400180b91016 0x3c0f740b98552 0x71c690823b02e3 0x4f405c81d70386)))) (q (q (q (w 0x2e60eb8041143a 0x23fc05186011211 0x28e48589050006 0x1a741008171038d) (w 0x18cc05c88fb0146 0x79a051ca1d03ae 0x2e66ba84a9013e 0x137c04f84a70025)) (q (w 0x251c0f58850813f 0x28e09480a2827b 0x5c6051822303ad 0x2bea0f3c2211a49) (w 0x24b20f5c29f0276 0xc0f589210276 0x2ce25480b283d7 0xc059813d01a1))) (q (q (w 0x95c3e28a9a827b 0x21720f7c2f9059a 0x4ec05980d100b6 0x1040eb8171027a) (w 0x7ae0eb817103d6 0x8364ad81771835 0x249c00189410192 0x7bc068421592ba)) (q (w 0x25740b880410166 0x28c0f5821503ae 0x4e2059c17103ae 0x7ec319869500fe) (w 0xb340f3407f8006 0x2c344c7834301b2 0x5a4697811f03ca 0x5a6319843301ea))))) (q (q (q (q (w 0x79e00182911241 0x7ae426805b1255 0x216c6538169014d 0x1fc0f381eb02d6) (w 0x13840ab407f823a 0x1fe03f80a78d3a 0x29c03f88b7124d 0x75c05180410166)) (q (w 0x1ab45bb407f82e2 0xf8c08440a3847a 0x39fc02880cf032a 0x10cc5d583330baa) (w 0x29e14281d680a3 0x24b4102805104bd 0x8f400180a71242 0x1fc05181d700fe))) (q (q (w 0x14603f801503ae 0x5402880a91021 0xa1c223405180fe 0x3484026827d0212) (w 0x10cc1bd823d138e 0x1341a28e33009b 0x1fc028823d1a42 0x54496404d83ae)) (q (w 0x28e09d86c480a3 0x20444a086d51269 0xd8a051c2f90146 0x164c5668a5b055a) (w 0x24ec7678211037e 0x9b440b894712ba 0x4a402640a38146 0x29e00a8806809b)))) (q (q (q (w 0x132059c015124d 0x3092067c07f007e 0x251409e892102ee 0xc4a08223194e) (w 0x39ea09ec003125e 0x296c0abc6f50586 0x6fc49d8593159a 0x5a6136813b1d9e)) (q (w 0x33c0018223027a 0x4f602081d7009a 0x2cc11181ef0419 0x1fc026813d12ba) (w 0x2512059c04103ae 0x25044978ca70262 0x277442d413d8006 0x213c6538d8b14b6))) (q (q (w 0x4f413681bf02d6 0x6c55841718446 0x4f4427891f00b6 0x296c4ee8ab08037) (w 0x6fc1368ca71b16 0x88c0b8813d0036 0x12632480488037 0x153c11f859b0f0e)) (q (w 0x362c098895b059a 0x24d4111819b04da 0x33c059813d0036 0x10403f804d0446) (w 0x165c009401b83ae 0x49c558404d8a82 0xa040be807f925a 0x21a059c9250866)))))) (q (q (q (q (q (w 0x2aec6f48d71018a 0x71407d87c50e36 0x191413682f91536 0xa0436882cd14f6) (w 0x202c00285170866 0x205c49288070006 0x1fa059c1290166 0x8bc21982811a76)) (q (w 0x3114063407f82fa 0x6844b787bf0992 0x7143e58abb0efa 0x1f143e0823f0e9a) (w 0xbe453d8ce101f6 0x191454d819304da 0x10cc14086d1059a 0x143c406800508a2))) (q (q (w 0x31640180031016 0x20240628095100d 0x256059807f102e 0x2ce0eb82670035) (w 0x10405981ef1561 0x75c00d809503ae 0x24b204ac17d0082 0x75c00d809503e6)) (q (w 0x2ce53a809582fa 0x25405981f3100d 0x304204ac1d70036 0x75c00d809504c2) (w 0x104094807e812b 0x29a03fc1d70036 0x304404a807f14ea 0x6c0eb80950ae2)))) (q (q (q (w 0x8e43058a6a80ff 0x11b425e8343012b 0x29e0df826d08d6 0x2bf2059c1411289) (w 0x39457d80b30192 0x31611185e30006 0x247c07a88c3014d 0x345c38d8a0f13a2)) (q (w 0x248442682fd0496 0xc21981f3125a 0x29e06282230c66 0x216c49c81071601) (w 0x166c02440c7837e 0x66c6c5805f047e 0x31c166816b109e 0x134117829104da))) (q (q (w 0x7ec54c84331822 0x345a024c003014e 0x34c17b82cd017e 0x7cc4268ab11242) (w 0xc0fd867d009a 0x12605380490446 0x31b455881ef00a1 0x30441118049018a)) (q (w 0x6c03f80490ae2 0x24c00dc04103ae 0x12601689188083 0x26c039860d1bf9) (w 0x2242026c34d09a2 0x146215864b0d7e 0x2ec10787410315 0x1c943b685950016))))) (q (q (q (q (w 0x58c087805109b2 0x2e1a48b69059a 0x90c12a80170fd9 0x289c3dd401792b2) (w 0x17e52a8e6c80a3 0x260406d810d026d 0x1c6c3348229141e 0x35cc17c8b93020a)) (q (w 0x1914166826d021e 0x9b40df8e3080e7 0x6fc04a407f8692 0x2aa049c26d0692) (w 0x20c58b409581d6 0x359c01186b88107 0x280c11a80871b2e 0x1c8c55d825712f2))) (q (q (w 0x9b412887a50f32 0x21c0148a848047 0x9944be8a0f052a 0x29a43b2872b0e5a) (w 0x26e13682cd04ae 0x141428583c11bbd 0x25fc1e48016814f 0x29c34c895f03a6)) (q (w 0x23dc17b897d0e56 0x14dc079804110b2 0x22400d89190956 0x5e3a38e631252) (w 0x1065e08a411a1d 0x2c644b0869f014d 0x216447b87230fa6 0x12ac29b8ce312be)))) (q (q (q (w 0x6c48c8e73106e 0x5c73189290e8e 0x29e1a48152802f 0x61a00bc1d1002d) (w 0x2ae34f8b071bbe 0x190430c861d0159 0x2ee094823c815b 0x2fe40a803f1271)) (q (w 0x316405803f125d 0xd1205dc0bb138d 0x31e00d886d0056 0x2142067c18f1009) (w 0x202a069c00302be 0x179a06dc0030446 0xbe424987991656 0x26e440b858d0b76))) (q (q (w 0x88c01982010c5e 0xd2406d86a30952 0x34c00b40db81b6 0x1e64539885c81cb) (w 0x19cc2c68d9502be 0x12f443880130906 0x14144e983f706f2 0x1b1c09480950a16)) (q (w 0x36c07286a30952 0x33c27980171562 0x57c13a40db8036 0x182c0a7866481cb) (w 0x123c3c787c51742 0x1b4c14180dd01c6 0xd24165826d011e 0xc128853501a6))))))))) (q (q (q (q (q (q (q (q (w 0x31c00b80db01ca 0x34e00d816f019e 0x34e069815f1091 0x34c06dc15f10ad) (w 0x2b42b5811481a7 0x13cc55886a30952 0x37606980c7002e 0x22d2071c6011275)) (q (w 0x314071810b0c02 0xc690816f00aa 0x8f416a80c706da 0x36c06e80d3002e) (w 0x396092812881b7 0x213a075c10b0251 0x329c07280c500b6 0x10a07ac0170006))) (q (q (w 0xc642cd8d170f1e 0x24d40df8d8b1d06 0x3d44a08949122e 0x5c001801b01d6) (w 0x37416a80d3018e 0x1a745c4404381b6 0x8ec4e3883a81a7 0x20bc414803300b2)) (q (w 0x8f405640598006 0x1fcc02c8827015b 0x12a4351883513d2 0x21c202cc4f31562) (w 0x142c282883b06f2 0xc4178095015e 0x16409486c70d46 0x6c2798ab10952)))) (q (q (q (w 0x16602180c7002e 0x10c73089e90fe5 0x20bc02d8818812b 0x20d402c80950006) (w 0x2142021c0170086 0x91c004405982ca 0x4a004c23b03aa 0x189c21640958812)) (q (w 0x2be1998399088e 0x31e00b82230385 0x28e00180bb0145 0x248205dccbd0299) (w 0x3ada06dc0031cea 0x2c6c0dd859100be 0x66c137804d1ada 0x2ec496891f0b76))) (q (q (w 0x94406d88fb011a 0x24840a188d7024a 0x2ac425b801b0006 0x10c0be8a47002e) (w 0x136063801b0286 0x77c02fc29f002d 0x31c09d808d8036 0x1a5436540db809a)) (q (w 0x200c48580dd81e6 0x37405140eb896e 0x12dc05d800302d2 0x10c0ef80db01d6) (w 0x5c063804d011a 0x360c04240a38036 0x1ac2df8d150d72 0x29c089808f1902))))) (q (q (q (q (w 0x1412881bf0232 0x1fc035c3ff0692 0x2340518535010b 0x50c02181450006) (w 0x77c0638251002e 0x2512046c01b009a 0x514035800300fe 0x1ae4a88003128a)) (q (w 0x19c2c582c902ad 0x2fc0cd826d011e 0x25144a8806b1212 0x31c02681df011a) (w 0x5c0a180430006 0x19e054804d8036 0x24143bc803f0545 0x2d342628e1f132a))) (q (q (w 0x113c56283230446 0x19c40880f30d96 0x2504493895b096e 0x50c0218003009a) (w 0x22026c01b002e 0x259c212852700f2 0x26e44e9850b0972 0x8040e486190c3a)) (q (w 0x12c405685690346 0x1b1c35d8a450d46 0x13406886c7054a 0x9f2004c043002e) (w 0x2bc1ca8de106ae 0xc19980310102 0x26c410e4031847a 0x27dc00c404d8322)))) (q (q (q (w 0xfec19540199376 0xdfc1be873b0572 0xc2c0958df9017a 0x26840348087150a) (w 0x2aec4c087450f3e 0x1d743b087230dca 0x43c5b484610eca 0x8aa033c349059a)) (q (w 0x131c428406984da 0xbc4330406b8006 0x694011809b1b2a 0x7a400983d300d6) (w 0x23fc49783c907fe 0x140a28003051a 0x212011cca7059a 0x33c0268023028a))) (q (q (w 0x77c06380170012 0x1ae0218de30036 0xa670480291555 0x10ac0e083fd14fd) (w 0x2a140cc80290c1a 0x6fc0478235010e 0x4c1e98eb504da 0x51403588fd03d2)) (q (w 0x329c12882cd000a 0x8c53a80f30792 0x77c00480cf009a 0x5c0638de30036) (w 0xfc42740238086 0x329c062805b0252 0xc01180c70012 0x77a011cde3002e)))))) (q (q (q (q (q (w 0x378c011801b116e 0x1a740f087d88047 0x2444300891d0053 0x12ac00b80030036) (w 0x13600480430046 0x213c42e823b1a41 0x16e0b181830c02 0x1462bf80510321)) (q (w 0x16c005858f0031 0x144300800509e6 0x43c0b181830692 0x141a4805100ce) (w 0x21240b18183021e 0x5c011804d02c6 0x59c3ea400b8012 0x205c34e81e10fea))) (q (q (w 0xc40584ab0c02 0x5c00582230033 0x2e01180090086 0x6ba028c1250252) (w 0x274c31f852b10fa 0x189c1e48a3d1cae 0x4e202dc4ab0892 0x16c49781690d3a)) (q (w 0x14dc22482190c3a 0x12ac32e801901e6 0x2c0288003194e 0x10c01180170012) (w 0x24bc02089468017 0x64300885c8033 0x9b4026810f02c6 0x8f469082cd0006)))) (q (q (q (w 0x2c00d865d0062 0x2400b80430046 0x2ec65382308033 0x5c00580090032) (w 0x6602180230956 0x8f40188d2101c5 0x31432e80430036 0xb341b6802300aa)) (q (w 0xc00c800b0012 0x26340714031802e 0x15406280310176 0x2c1b68019059a) (w 0x12ac00b80090006 0x1ca005c0430046 0x58c4a984cd02f2 0x64014895c8033))) (q (q (w 0x20444a484ab028a 0x2c00d89170446 0x2400b80430046 0xa625580288063) (w 0x86402d814b1269 0x2ae440880f30a6e 0x2432e89050062 0x250402180230956)) (q (w 0x2c48b80170006 0x644ae40318036 0x8f41118d211022 0x215a020c949028a) (w 0x24d455e871b11ee 0xc416680410176 0x8c255800b122e 0x2402180170036))))) (q (q (q (q (w 0x24744f980d28013 0x6c0a1400b921e 0x2484510884c8047 0x1c8c3e9845b0006) (w 0x8c6b987211522 0x2e140e54031802e 0x10609282830582 0x36406f8a091055)) (q (w 0x230400c40418082 0x186430e80411562 0x248c01888fb1bf6 0x283c54887d308b6) (w 0x35cc38d87210e46 0x9b400485e3002e 0x5f449040318046 0x8bc61f8e648083))) (q (q (w 0xc601880170012 0xb346b986450355 0x31ac4f884f08087 0x8bc32084a90c32) (w 0xc400b80d10012 0x37c4b88448809b 0x2df442e405181b2 0x30fc30e804300a2)) (q (w 0x2411780230c82 0xc402682cd002e 0x10e3358ab08063 0x5f40b789230031) (w 0x1a9c35085e30086 0x5c01180090062 0xc4353869b1cca 0x132a00cc009002e)))) (q (q (q (w 0x39400c40238036 0x242c003893a8033 0x159469c88fa8063 0x1a9c6fd4043800e) (w 0x10c47e891f009b 0x23fc34d8dfa80a3 0x242a02ac003128e 0x2a12026c92d009a)) (q (w 0x16e13682831d72 0x19e001815d128d 0x33c11182b71cb9 0x1ae00b801b0032) (w 0xd240358aa310b9 0x33c265801700ce 0x17a033c01b0032 0x6406780671c3e))) (q (q (w 0x1594096406b8036 0x2b144b1814b1276 0x6c06780090bc6 0x640c08003128e) (w 0x13d42614073802e 0x8843a2849110aa 0x5dc02d870f0e2a 0x52c0d981130232)) (q (w 0xd244aa800504da 0x33c00b8003128e 0x1cc166801b0032 0x5a033c06700d6) (w 0x26400f406b850a 0x33c034884e80e7 0x17c54c801b0032 0x24033801700d6))))))) (q (q (q (q (q (q (w 0x6c00c80cf0296 0x258a033c05f00d6 0x12dc41640798c9e 0x16c1608b370cee) (w 0x1c6c3218a0f02ee 0x294c1a78a6b0226 0xc415e82f91cba 0x64067826d00ce)) (q (w 0x1a8403581bf0036 0x20fa02dc009002e 0x24f203fcd47061a 0x1fc48580a50c3a) (w 0x5c02f800900b6 0x19c03580230252 0x6400d80cf00f2 0xc05989468047))) (q (q (w 0x16e00485e3002e 0x14643c186f7004d 0x9e4e88319159e 0x3244aa80310336) (w 0x24166805b037e 0x197400c801b019e 0x8e03580670046 0x17e3288a6d1c55)) (q (w 0x17c48482cd004d 0x240447e819b037e 0x18bc54c8cf300aa 0x33c011867d0d36) (w 0x19c00b80090036 0x1fd2011c06b0032 0x34841a4881704b6 0xc111822f1016)))) (q (q (q (w 0x640ef8009019e 0x3a92013c0170036 0x2ac402ac0330d4e 0x640ef80170012) (w 0x174049405f8036 0xb3413682f914a2 0x16c034885d037e 0x1a9c00d8019019e)) (q (w 0x17c32e80170012 0x6401181df004e 0x272c47b405d8036 0x24bc42889d100bf) (w 0x6406780170006 0x52c42740678036 0x2ac4166806700d2 0x77c06780170066))) (q (q (w 0x9e013801b0032 0x165c3ff83810025 0x1a62428d6480cf 0x2402e8a99004d) (w 0x5a013c0170046 0x2cfa02ec00900da 0xb3432285b901f6 0x276c02e8ab11542)) (q (w 0x1c20d82f90c3a 0x8bc40188170c82 0x640ef86a70446 0x17600d80170012) (w 0x77c0048ce31561 0x1ae00b801b0032 0x1914529861d0355 0x5c004803100a2))))) (q (q (q (q (w 0x16c0df82cd04da 0x2742018c05d0cba 0xb34018883f0a86 0x174035865d00b6) (w 0x6c00c8023019e 0x17c4244031804e 0x2ac40cd82cd150a 0x33cc0338051045e)) (q (w 0x33c018862f187e 0x6c00c802303be 0x2600b8009004e 0x121a00bc417033d) (w 0x6634f8309039e 0x2f5200dc4150129 0x1c244fe8c1f0922 0x31a472f8b648047))) (q (q (w 0x2c1c0c68012804f 0x1084018c69f139a 0x17600489c480b7 0x13041af87b7003d) (w 0x24000405f8c72 0x24a46a98e8880cf 0xcd400480670542 0x93466f406b8012)) (q (w 0x4483406d8012 0x19c73140798012 0xef46ed894280ff 0x2fd408b82f712c2) (w 0x2d94483842910b2 0x1fc015886b004e 0x63c01f80f700ba 0x2419a806b0012)))) (q (q (q (w 0x9dc315822c804f 0x1ae0048021049a 0x1fe25b899d00d9 0x2202040c0090115) (w 0x13c1ca4085804e 0xccc01c835b0ad6 0x204a01cc0090c66 0x5d2027c0270102)) (q (w 0x5f4027408781fe 0x24a40fe836e811b 0x240278081011a 0x23605c8188809f) (w 0x13e027802717e1 0x13c13b808d0395 0x240428433004e 0xdba024c049009f))) (q (q (w 0x2584731892901ce 0x257c01388130092 0x8403f40498012 0x564227407f8012) (w 0x841268a0900da 0x844ce8009096e 0x223a036c009096e 0x236004886b046e)) (q (w 0x13c0138a7503bd 0x23e0428049011a 0x24e47f80cb11f5 0x23435082b10395) (w 0x5ec3f440958012 0x15ac0298e7f0036 0xc06588ff0666 0x5b43f240998012)))))) (q (q (q (q (q (w 0x1b473f882b0036 0x23ec199856b00a6 0x6e004808d0132 0x164262826900ad) (w 0x25400d81110006 0x50c0478003004e 0x214024808d009e 0x1b44e3824e8037)) (q (w 0xac451940278ad6 0x24013890b0d2a 0x18bc34a8b88804f 0x9c046892d11f6) (w 0x9c0048096804f 0x50c042808f0036 0x23c0208049009e 0x1240018085011a))) (q (q (w 0x9e02e88128037 0x35c0bf80830fd9 0x187c1168151026a 0xabc07b80c319da) (w 0x92024c0090866 0x149429385ff025e 0x5dc41b80c30092 0x250c0df80b70b72)) (q (w 0x3dc32281490352 0x9ac15782f9007e 0x2400d84330492 0x58402f8c50804b) (w 0x944ac81551286 0x19f421982af0492 0x2400d84f30c8a 0x13cc3558027031e)))) (q (q (q (w 0x9600d865d0cfa 0x2449481fd0111 0x204c0168025031e 0x1160228c18804b) (w 0x9241048149134d 0x240678433048a 0x11440b5802a8093 0x256401a88368057)) (q (w 0x1fb40558dc11832 0xd6004833102ce 0x1c1c23184cf0911 0x154c3788343040e) (w 0x6431a85d712b2 0x6fc0dc89430a26 0x183c30a8273036e 0x26043cf882516f2))) (q (q (w 0x1cb4398897d12f2 0x114400280350e56 0x25846ef82f7022e 0x2974198880107a6) (w 0xfc4a689070056 0x216400480f70036 0x9402e89610092 0x2404340199026)) (q (w 0x6671d8018804b 0x200a01ac4291899 0x2d458640498002 0xa6414981030c26) (w 0x1f4c3e687230f12 0x202c17c81bf14ee 0x2431980030002 0x15e0008816809f))))) (q (q (q (q (w 0x79469740598012 0x2408e8245003e 0x4027880680bb 0x64040801b124a) (w 0x554408404f8012 0x13c02fc0011016 0x204001801b0c8a 0x15a027c0090032)) (q (w 0x1b600480579532 0x9402c805d1cb1 0x64027806d0072 0x7c08e81bc809f) (w 0x1ec0fe809f1a5e 0x33c0128039009e 0x6f2012c0090032 0x240928de303fa))) (q (q (w 0x2404580188073 0x190430e8360809f 0x5f448686a70956 0x642b2816f1052) (w 0x2b6c425405d8012 0x23e43ad86f512fa 0x9440be890d0016 0x6fc02e891701da)) (q (w 0xe44888517009e 0x2e00c8003004a 0x9600481fd0385 0xe60048e1f0091) (w 0xe402ec0011015 0xd8201cc0090006 0x2934036c0090956 0x1a9c00086410c3a)))) (q (q (q (w 0x24228803903be 0x10c30e806c8073 0x1c00c80030126 0x20e73a815c80f7) (w 0xe40fc800300f6 0x6402780070aca 0x1ee17c800b0036 0x21673a816f104d)) (q (w 0x214043c16f105d 0xc005803900f6 0x642b28007009e 0x14c18180d48073) (w 0x2400c83330ad6 0x64001805e80f7 0xe400d8645009e 0x1ec493405f8012))) (q (q (w 0x1c8c3e98d1f120a 0x43c73a81bf0532 0x112045c01b03f2 0x20bc3f480210792) (w 0x254c0b78179097a 0x64001808b1242 0x2417c801b03f2 0x13c005803900be)) (q (w 0x2402b80188073 0x33740108e32808b 0x15ac029842d0c4e 0x6c32e803f0666) (w 0x12201fc0090032 0xd244d140498012 0x17e03382b680af 0x11401f804900ae)))))))) (q (q (q (q (q (q (w 0x2c00c804f0072 0x240008018807f 0x12ac4e980128003 0x3f434e802103d2) (w 0x1fd202bc0090032 0x15c3f982d103ba 0x77c0008811102e 0x2c228801b007e)) (q (w 0x17401c8045009e 0x600480190006 0x18bc73a817d0085 0xe400080070f62) (w 0x64001800b009e 0x1c3d8811b0082 0xe402780190006 0x2003c00b0002))) (q (q (w 0xd0c0e6403f82fa 0x3634010801f1626 0x189c66e8289088e 0x14c03d82ff085a) (w 0x6c32e83330ad6 0x336a00dc0090032 0xa4042404392fa 0xfc00d87b111f6)) (q (w 0x1c01c80190006 0x13c00580011cea 0x1c1558000800f 0x11b2000c0190006) (w 0x1e00f8011023e 0x82005c0090459 0x2407740118012 0x6e00482368033)))) (q (q (q (w 0x98a010c00901fd 0x2413540298012 0xfe00482768073 0x9ea022c00904f1) (w 0x2414d404f8012 0x15e00480e880a7 0xaba02ec009054d 0x2436e407b8012)) (q (w 0x22e00481fc810b 0xcf2046c00905d1 0x241a5408f8012 0x25600482e68127) (w 0xd8204bc00906b9 0x2419840998012 0x27e00480f68137 0x902051c0090405))) (q (q (w 0x2407c40a78012 0x4d407880768013 0x1c434840778146 0x1e603c880280e3) (w 0x7dc15a81b10129 0x403d8057027e 0x64010801e80af 0x7e01e81b08033)) (q (w 0x2ff2010c08106e9 0xf600084330022 0x1fd4685871d0465 0xc033817d0126) (w 0x840ca8109097a 0x444c783c9007e 0x2640618ced0206 0x1ee1ba86330866))))) (q (q (q (q (w 0xdd403d817d0091 0xdd40338e3280f7 0x3a03dc07b012b 0x184676837500ce) (w 0x10cc3198011007a 0x403d836d06ea 0x51c14c403d812a 0x11ac23381030686)) (q (w 0x1f4c4ef407b837e 0xa6403d8723097a 0x191408182f9037e 0xfc0618ab119da) (w 0x143c31984330132 0xc01e8921123e 0x86000802106ea 0x72a01ec06706e9))) (q (q (w 0x202a010c03d0042 0xf6000880900ea 0xfe2dd81bf0265 0x24da010c02102e5) (w 0x5f4013407b8002 0x19c40840958102 0x113c2d3801e8133 0x425b807f00d6)) (q (w 0x1ae0168020803f 0x40468011003d 0x1fe03387f2803f 0x186400d802f0ced) (w 0x20443508571014a 0x1fa017c09f0032 0x254049801f02ee 0x239200fc17d00d6)))) (q (q (q (w 0x8426282f900be 0xf200fc01f00d6 0x33dc010405f80ce 0x11c49a401f803e) (w 0x24e4000801f121e 0x6c5b240218002 0x14430c861d0cee 0x19c04088091cea)) (q (w 0x1ec00184a9125e 0x13cc49c86a50042 0x860008935003e 0x44048067126d) (w 0x5bc045882c808f 0x4487801f008e 0x6fc038884e808f 0xbe4001892f0102))) (q (q (w 0x8402389370002 0x57c41b40218002 0x2164033801f0116 0x962028c067008f) (w 0x2c944f5406b802a 0x59c3ea81bd0842 0x204440986a70fea 0x14600f80cf00a2)) (q (w 0x4219804f1805 0x6f4045801e80ff 0x142046c051024a 0x146046884b02c6) (w 0xca428f402d805a 0x1cec35c819d03b6 0x6c2046c7090e0e 0x56c004800b0436)))))) (q (q (q (q (w 0x142004c0010022 0x18ac004400b97ea 0xb2022c0450013 0xbc5b240958102) (w 0x19142dc803a805f 0x276c01780d11542 0x15c46fd880b0c3a 0x1a9c001841b00ce)) (q (w 0x404a801f005a 0x342c0908dbe805f 0x1914622820b14a6 0x1c8c3bd89810f9e) (w 0x1e1c3c580d10e66 0x6fc17c80550f1e 0x202c406850f16ba 0x84017807900ce))) (q (q (w 0xb4001805108a2 0xbe0028095003e 0x2d94254801b0ced 0xbe404e80868037) (w 0x34455086450b72 0x187403689db0036 0x106c2b88dfb0c32 0x25435380030042)) (q (w 0x400f802d005e 0x1a9c2548bb48043 0x6fc03888488077 0xec068800311fe) (w 0xc04182f9003e 0x25401680510042 0x2c42b4021805e 0x8601f800b8042)))) (q (q (w 0xb64098047019d 0xbe0008021125d 0x9440108b6f12ad 0x19c01640218016) (w 0xec01e80808077 0x38ec01680030016 0x2040358e38805b 0xc00585e301a2)) (q (w 0xee000801f0c66 0x24ba01ec0810059 0xfe000800b02aa 0x197400f808b0041) (w 0x1914001803d007e 0x860a1802d0076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,2040039),(2,67),(3,74356870952117822286872708),(4,990907929115992105),(5,1040496),(6,14161658060),(7,10201784453),(8,1286293),(9,14631420108),(10,15101255881),(11,132506252427473),(12,1220742),(13,1153060609606820050),(14,1148557009375469783),(15,1835135),(16,1040470),(17,517249969098023313576881591726301948264492),(18,14429692056),(19,16643325976),(20,14094467225),(21,123155570679839),(23,126452360839209),(24,140203907621072),(25,1139536065151549513),(26,1540353682267889686),(28,14430011545),(32,126458870415385),(33,1860047126156066838),(34,8412706199493357576233),(36,136902620020760),(37,1148550411231813822),(38,76775977132095667891339336),(39,15302459539),(41,14765711517),(43,7932802597359482601513),(44,139654687866904),(45,140203907621009),(46,14430052485),(47,9187514446448223920152),(48,8412661166796424061076),(49,10920688686960707051527),(50,140204712927447),(51,2039961),(52,9445881507354093773010),(54,15101214877),(55,1148550411231920343),(57,1026930676136460420),(58,572019281996062761),(59,707149264204218513),(60,13422362648),(61,2031716),(62,69520614221766711202349190),(63,1108007568553869464),(64,2039848),(66,139647976980504),(68,2031772),(69,15101255837),(70,2182495153372763480483007294213022221057247139542566322182),(71,1139542662422536349),(73,16912449560),(75,123708817088665),(76,136905304703000),(77,15101288601),(79,1253525),(80,8892235962171398430856),(83,102815344337044),(97,14832746653),(102,16644833305),(103,14362001432),(104,138555177050236),(106,123709689569481),(112,797231701709414441),(128,12483674284),(145,14362534021),(194,1148557009375469716),(196,139103322169492),(211,9408960997057878687840),(214,16644833436),(216,1026915284114505769),(218,112713432015001),(227,140202833797270),(229,15033663640),(236,140753663434967),(238,4169428079252760502303),(239,123159664394264),(241,1835152),(246,140754602959049),(248,132503634845841),(250,1148541615004664012),(255,1153061707843297487),(265,14362001433),(300,8855486620552901754921),(341,15435874329),(393,9150634525732254580777),(435,9408920465210988494996),(439,16644276249),(442,2031840),(445,140202162643145),(470,77078319244940828349309135),(484,14698127508),(572,115458989695109),(607,139648446742553),(628,1564845),(655,1603338098971279396),(667,123708212748441),(704,34156139364759487774007332),(731,1135037413527748780),(841,17046683673),(871,15385147566807593812028),(884,16912449632),(913,3547447),(929,4169450589554852831249),(984,76775275948592059533041689),(1084,1148557009912398039),(1126,1148541614467727495),(1133,72241878047169870420320452),(1135,1013431426019295304),(1189,37783101282035263670394928),(1195,4686036006804832878640),(1211,1148536116574019782),(1216,3416445),(1221,1153061708313116883),(1251,140204713124072),(1254,1153061708514468047),(1261,123709152665801),(1266,170430141087763),(1276,123155772538904),(1302,15033171993),(1338,10201341976),(1360,633901471333153050184327495884),(1372,16107044889),(1390,1148557009308385505),(1402,17047486590),(1411,140753663434957),(1418,34156213174254881468710950),(1454,13208332683068834390057),(1468,170430141087775),(1479,1612349146651205673),(1528,16644243497),(1530,8523538463),(1533,1117025213370474697),(1534,1026936177184374916),(1545,13577366650332836921392),(1548,123709957996701),(1657,140204444623049),(1664,1148544913002610895),(1725,208915598770235),(1760,1117016417277452433),(1777,1835033),(1821,2031641),(1836,15033630744),(1841,2031713),(1842,139653010145305),(1850,463918595274252313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739531 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x449b8003005d 0xb600089370102 0x82013c081004d 0xbe040885917ea) (w 0xcc03c808f0111 0x7c01084510bc6 0x17a010c0010016 0x1b201dc00b0006)) (q (w 0xb4441b84ab0012 0x8437489570582 0x94400f802d09e6 0xbc01d800b005e) (w 0x2c03a88508013 0xbc0b1802d0006 0x240b188590012 0x247404281888013))) (q (q (w 0x7e05880c08017 0x861bd80c300a5 0x9e0408e3b004d 0xb603680351831) (w 0xbe270863700fd 0x2440b806712c1 0xee0108906806b 0x29c08081f1003d)) (q (w 0x28409a81230362 0x4c0bf87ed0122 0x241c1e481b517f6 0x4013803b0022) (w 0xd40d689591026 0x15c003401f9252 0x9c219802100ba 0x1246798098800f)))) (q (q (q (w 0x306200fc035003e 0x26c04b80d503ea 0x181407083f48077 0x13a401485b7070a) (w 0x12c2e983ad1316 0x138c06a869f00b6 0x9c04d80970026 0x256404f81850002)) (q (w 0xd400f807900ce 0x20446798812803f 0x7e01a801f1006 0x18c046402982fa) (w 0x182413982f50486 0x16644f282970532 0x146c39181970b1a 0x1e3c37a87790a3e))) (q (q (w 0x236c5c780430646 0x276c0688aa10b72 0x187428781bf0036 0x1a9c2b889470c32) (w 0x43c4b08003009a 0x24ec47a8955003e 0x5448e895d0836 0x9c4858029125a)) (q (w 0x24a200dc0090002 0xf600d8029034e 0xa601e802911f5 0x7c0928cf317e1) (w 0x7c55c80270036 0x237c0068068803f 0xc44e68b07002e 0xa400d89050d3e))))) (q (q (q (q (w 0x2457a400d803e 0x25dc680807c8037 0x18423c8037023e 0xe4027807717fa) (w 0x216401580cf0866 0x78c008836d00ce 0x6b200fce590002 0x7c4fc801f00ce)) (q (w 0x9c0008044803f 0x6c00f800c8053 0x19c189401b9bc6 0x4c0ff83ad001e) (w 0x129c24d801900e6 0x71c00e806f119a 0x9c34f80cf0866 0x5c018400f8002))) (q (q (w 0x2de43fa40138136 0x6fc5ae878f0e46 0x202440980031016 0xdb401a800f0026) (w 0x4013801b001a 0x1ec40ec891c801f 0xdb44b080030d4e 0x6c0068009004e)) (q (w 0xbc1094013801e 0xaaa00bc36d024a 0x9c73a8e3b0006 0x4c007800d002e) (w 0x964320400f8036 0x4001862f0d3a 0x25744ac8013804e 0x341b6801b001e)))) (q (q (q (w 0x2402c400d8012 0x244b08693001f 0x8400381ca802f 0x77a003c0790c6e) (w 0x77c53a80671cc6 0x5f4003c017000e 0x456e8092802f 0xb440ee88588033)) (q (w 0x9c033803b106e 0x7634e81ec8037 0xd400c801b1026 0x1c03c8015019e) (w 0x22200ac00d0bc6 0x202a00cc0670076 0x5400c88130006 0x1e0038079006a))) (q (q (w 0x5600380171459 0x5e4858013120d 0x25841b3801106dd 0x3400381250bc6) (w 0x1a4a008c009002a 0x1c008801d0012 0x178c00a8017002a 0x3a003c009001a)) (q (w 0xdd40018259138e 0xdb400685e30126 0x460138001000e 0x24aa00ac0091cc9) (w 0x5e0be890d10f2 0x5c0138e750081 0x3340018259002a 0xdb400685e30022)))))) (q (q (q (q (w 0x460008027000e 0x16f42df8d7b0045 0x252c58a81971302 0x143c0df85810f36) (w 0x2034405858f1826 0xffc00282511012 0x19c4038001004e 0x4400383750006)) (q (w 0x944154005801a 0x248473a816f121a 0x9c001812502fa 0x16003800506ea) (w 0xca005c0090015 0x19400540118002 0x2e049801108a2 0x1448c808b0111))) (q (q (w 0x1dc081802c8023 0x1b3c3f6875d1b82 0xa419182c10e86 0x26c2c784ab0a6e) (w 0x4013836d009e 0x4403d88130112 0x14003800d0016 0x4c00740019c76)) (q (w 0x1c1b6800d0bc6 0x12fa005c001000a 0x494009891d004a 0xdb400680090bc6) (w 0x2c0008005000e 0xc00987b0801f 0x2c00780270012 0x1c1b680050002)))) (w 0xd0bc6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h79 h92 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1069 85),Z2030,Z2907⟩,⟨⟨Z177,Z4004,Z177,Z177⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,(R u27 Z1571 27),(R Z2482 u108 108),Z3517⟩,⟨Z830,(R (R Z1844 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3782⟩⟩,⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R u85 Z1111 85),Z2057,(R u121 Z2939 121)⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R u92 Z1436 92),(R u106 Z2361 106),Z3301⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4134,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u52 52) u58 58),Z3578⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),Z2791,Z3830⟩⟩,⟨⟨⟨Z88,(R Z3963 u79 79),Z88,Z88⟩,(R u85 Z1171 85),(R u106 Z2150 106),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z404 u80 80),Z4043,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1500,Z2385,Z3331⟩,⟨⟨(R Z669 u69 69),Z4150,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1761,Z2626,Z3653⟩,⟨Z946,(R u101 Z1932 101),Z2814,Z3876⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z1221,(R (R Z2195 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z473,Z4090,Z473,Z473⟩,Z1545,Z2414,Z3433⟩,⟨⟨(R u16 Z781 16),(R Z4166 u60 60),(R u16 Z781 16),(R u16 Z781 16)⟩,Z1809,Z2682,Z3721⟩,⟨(R u92 Z1017 92),(R u101 Z1985 101),Z2858,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3932,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1078 21),Z2044,Z2911⟩,⟨⟨Z181,Z4009,Z181,Z181⟩,(R u92 Z1317 92),(R u101 Z2322 101),Z3258⟩,⟨⟨(R u27 Z518 27),Z4112,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u32 (R u16 Z1609 16) 32),(R (R Z2486 u80 80) u108 108),Z3525⟩,⟨(R u21 (R u1 Z849 1) 21),Z1850,(R u101 (R u85 Z2745 85) 101),Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),Z2064,(R u121 Z2943 121)⟩,⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u92 (R Z1443 u91 91) 92) u96 96),(R u106 Z2367 106),(R Z3312 u96 96)⟩,⟨⟨(R u16 Z570 16),(R Z4138 u60 60),(R u16 Z570 16),(R u16 Z570 16)⟩,(R Z1734 u42 42),(R Z2588 u122 122),Z3596⟩,⟨Z927,(R u101 Z1894 101),Z2795,Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3969 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1193 32),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),(R Z4047 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1511 32),Z2390,Z3339⟩,⟨⟨(R u16 Z675 16),Z4154,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1773,Z2641,Z3660⟩,⟨Z968,(R u101 Z1937 101),Z2829,Z3881⟩⟩,⟨⟨⟨Z156,Z3990,Z156,Z156⟩,(R Z1230 u96 96),(R Z2218 u108 108),Z3187⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,(R Z1549 u96 96),(R Z2430 u79 79),Z3488⟩,⟨(R u16 Z786 16),Z1814,Z2686,Z3745⟩,⟨(R u92 Z1032 92),(R u101 Z1995 101),(R (R Z2881 u52 52) u64 64),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),Z2048,(R u57 Z2926 57)⟩,⟨⟨Z185,Z4013,Z185,Z185⟩,(R Z1339 u122 122),Z2343,Z3262⟩,⟨⟨(R u27 Z524 27),Z4126,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1659,Z2511,Z3564⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1866 u108 108),Z2765,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R Z2086 u42 42),(R u121 Z3027 121)⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,Z1470,Z2371,Z3318⟩,⟨⟨(R u92 Z599 92),Z4142,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1751,(R Z2593 u122 122),Z3617⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z2799,Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1200 32),Z2170,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1516 32),Z2399,Z3384⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,Z1787,Z2645,Z3666⟩,⟨Z989,(R u101 Z1941 101),Z2839,Z3885⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R u57 Z1245 57),Z2222,Z3204⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,(R u32 (R u27 Z1554 27) 32),(R Z2434 u79 79),Z3501⟩,⟨(R u16 Z790 16),Z1822,Z2690,Z3758⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),Z2887,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3940 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),Z2052,(R u121 Z2935 121)⟩,⟨⟨Z190,Z4017,Z190,Z190⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2355 u42 42),Z3293⟩,⟨⟨(R u27 Z532 27),(R Z4130 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3572⟩,⟨Z897,(R Z1870 u108 108),Z2770,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨(R Z400 u80 80),Z4038,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1487 85),Z2375,Z3325⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,(R u106 Z1755 106),(R (R Z2616 u52 52) u59 59),Z3639⟩,⟨(R u27 Z941 27),(R u37 Z1908 37),Z2806,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3978 u60 60) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,Z2188,(R u121 Z3150 121)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,Z1533,Z2406,Z3418⟩,⟨⟨Z722,(R Z4162 u60 60),Z722,Z722⟩,Z1799,Z2676,Z3703⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1971 37),Z2850,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,(R u121 Z1271 121),(R u37 Z2287 37),(R Z3209 u122 122)⟩,⟨⟨Z502,Z4104,Z502,Z502⟩,(R u32 (R u27 Z1560 27) 32),(R (R Z2456 u44 44) u64 64),Z3510⟩,⟨(R u32 (R u16 Z794 16) 32),(R Z1840 u44 44),Z2696,Z3775⟩,⟨(R u85 Z1064 85),Z2017,Z2897,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3928,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1073 85),Z2031,Z2908⟩,⟨⟨Z178,Z4006,Z178,Z178⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2316 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R u27 Z1572 27),(R (R Z2483 u80 80) u108 108),Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,(R u37 (R u21 Z2720 21) 37),Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),Z2058,(R u121 Z2940 121)⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,(R u92 Z1440 92),(R u106 Z2362 106),Z3302⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4135,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1712,Z2579,Z3579⟩,⟨Z906,(R u101 Z1889 101),Z2792,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3964 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u106 Z2152 106),Z3105⟩,⟨⟨(R Z405 u80 80),Z4044,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u32 Z1501 32),Z2387,Z3333⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4151 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1765,Z2630,Z3654⟩,⟨(R u27 Z954 27),(R u101 Z1933 101),Z2815,Z3877⟩⟩,⟨⟨⟨Z149,Z3983,Z149,Z149⟩,Z1224,(R Z2196 u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z476,Z4091,Z476,Z476⟩,Z1546,Z2416,Z3436⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4167,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,Z1810,Z2683,Z3722⟩,⟨(R u92 Z1020 92),(R u101 Z1986 101),Z2859,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2045,(R u57 Z2923 57)⟩,⟨⟨Z182,Z4010,Z182,Z182⟩,(R u92 Z1325 92),Z2325,Z3259⟩,⟨⟨Z519,Z4113,Z519,Z519⟩,(R u32 (R u16 Z1614 16) 32),(R (R Z2487 u80 80) u108 108),Z3540⟩,⟨(R u85 (R u65 Z862 65) 85),Z1851,(R u101 (R u85 Z2746 85) 101),Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R Z322 u5 5),Z4029,(R Z322 u5 5),(R Z322 u5 5)⟩,(R (R u92 (R Z1445 u91 91) 92) u96 96),(R u106 Z2368 106),(R Z3313 u96 96)⟩,⟨⟨(R u16 Z576 16),Z4139,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1737 u42 42),(R Z2589 u122 122),Z3614⟩,⟨Z928,(R u101 Z1895 101),Z2796,Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3971 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1195,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1512 32),Z2392,Z3341⟩,⟨⟨Z678,Z4155,Z678,Z678⟩,Z1774,Z2642,Z3661⟩,⟨Z972,(R u101 Z1938 101),Z2832,Z3882⟩⟩,⟨⟨⟨Z157,Z3991,Z157,Z157⟩,Z1235,(R Z2219 u108 108),Z3192⟩,⟨⟨(R u106 Z489 106),Z4096,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1550 u96 96),(R Z2431 u79 79),Z3491⟩,⟨(R u32 (R u16 Z787 16) 32),Z1817,Z2687,Z3747⟩,⟨(R u92 Z1033 92),(R u101 Z1996 101),(R Z2882 u52 52),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3937 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2049,(R u57 Z2927 57)⟩,⟨⟨Z186,Z4014,Z186,Z186⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2345,Z3263⟩,⟨⟨(R u27 Z528 27),Z4127,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3566⟩,⟨Z883,Z1867,Z2766,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3028 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4033,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1475 85),(R u106 Z2372 106),Z3319⟩,⟨⟨(R u92 Z605 92),Z4143,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u106 Z1752 106),Z2594,Z3619⟩,⟨Z933,Z1905,Z2802,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3975 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,Z2181,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1518,Z2400,Z3385⟩,⟨⟨(R Z718 u80 80),Z4159,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1796,Z2646,Z3668⟩,⟨Z990,Z1958,Z2840,Z3886⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u57 (R u27 Z1248 27) 57),Z2276,(R Z3205 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4100,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u32 Z1557 32),Z2435,Z3505⟩,⟨(R u32 (R u16 Z791 16) 32),Z1825,Z2691,Z3759⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z2888,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),Z2054,(R u121 Z2936 121)⟩,⟨⟨Z191,Z4020,Z191,Z191⟩,(R (R u27 Z1367 27) u59 59),(R u106 Z2356 106),Z3295⟩,⟨⟨Z534,Z4131,Z534,Z534⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3574⟩,⟨Z898,(R u37 Z1875 37),Z2771,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u92 Z3085 92)⟩,⟨⟨(R Z401 u80 80),Z4040,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1488 85),Z2379,Z3326⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4147,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u106 Z1756 106),(R (R Z2618 u52 52) u59 59),Z3641⟩,⟨Z943,(R u37 Z1910 37),Z2811,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3979 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R (R Z2191 u44 44) u59 59),Z3155⟩,⟨⟨Z462,Z4087,Z462,Z462⟩,Z1536,Z2409,Z3424⟩,⟨⟨(R Z723 u80 80),Z4163,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1800,Z2678,Z3716⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),Z2851,Z3898⟩⟩,⟨⟨⟨Z174,Z4001,Z174,Z174⟩,(R Z1282 u91 91),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z503 106),Z4105,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u32 Z1562 32),Z2464,Z3512⟩,⟨(R u16 Z795 16),(R Z1841 u52 52),Z2697,Z3776⟩,⟨(R u85 Z1065 85),Z2023,Z2899,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3930,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2042,Z2909⟩,⟨⟨Z179,Z4007,Z179,Z179⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u27 Z515 27),Z4110,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z2484 u80 80) u108 108),Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),Z1847,(R u101 (R u85 Z2736 85) 101),Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2060,(R u121 Z2941 121)⟩,⟨⟨Z291,Z4026,Z291,Z291⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2365,Z3304⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,Z1724,Z2583,Z3589⟩,⟨Z908,(R u101 Z1890 101),Z2793,Z3832⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3967 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1187 32),(R u106 Z2161 106),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z408 1),Z4045,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1504 32),Z2388,Z3335⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,Z1770,Z2636,Z3656⟩,⟨(R u27 Z956 27),(R u101 Z1934 101),Z2823,Z3879⟩⟩,⟨⟨⟨Z150,Z3984,Z150,Z150⟩,Z1227,Z2215,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z481 u42 42),Z4092,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1547 u96 96),Z2420,Z3439⟩,⟨(R u16 Z784 16),Z1811,Z2684,Z3724⟩,⟨(R u92 Z1023 92),(R u101 Z1987 101),Z2863,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),Z2046,(R u57 Z2924 57)⟩,⟨⟨Z183,(R Z4011 u60 60),Z183,Z183⟩,(R u92 Z1326 92),Z2329,Z3260⟩,⟨⟨(R u27 Z520 27),Z4124,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u32 (R u16 Z1620 16) 32),Z2488,Z3546⟩,⟨(R u85 (R u65 Z868 65) 85),Z1857,Z2753,Z3791⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z326 u5 5),Z4030,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1449 21),Z2369,(R Z3314 u96 96)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4140,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u106 Z1749 106),(R Z2591 u122 122),Z3615⟩,⟨Z929,(R u101 Z1896 101),Z2797,Z3839⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3972 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1197 32),(R (R u106 Z2168 106) u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z440 65),Z4049,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1513 32),Z2394,Z3357⟩,⟨⟨(R u16 Z683 16),(R Z4156 u60 60),(R u16 Z683 16),(R u16 Z683 16)⟩,Z1782,Z2643,Z3663⟩,⟨Z981,(R u101 Z1939 101),Z2837,Z3883⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,(R u57 (R u27 Z1239 27) 57),(R Z2220 u108 108),Z3198⟩,⟨⟨(R u106 Z492 106),(R Z4097 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1552 u96 96),(R Z2432 u79 79),Z3495⟩,⟨(R u16 Z788 16),Z1818,Z2688,Z3752⟩,⟨Z1038,(R u101 Z1997 101),(R (R Z2884 u52 52) u64 64),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),Z2050,(R u57 Z2928 57)⟩,⟨⟨Z187,Z4015,Z187,Z187⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2351 u42 42),Z3291⟩,⟨⟨(R u27 Z529 27),Z4128,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u37 (R u1 Z1672 1) 37),Z2537,Z3568⟩,⟨Z894,(R Z1868 u108 108),Z2767,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3957,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3036 121)⟩,⟨⟨(R u16 Z358 16),Z4036,(R u16 Z358 16),(R u16 Z358 16)⟩,(R u85 Z1481 85),(R u106 Z2373 106),Z3321⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4144,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u106 Z1753 106),Z2613,Z3620⟩,⟨Z934,(R u37 Z1906 37),Z2803,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1202 32),Z2183,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1519,Z2401,Z3397⟩,⟨⟨(R Z719 u80 80),Z4160,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1797,Z2674,Z3670⟩,⟨Z1001,(R u37 Z1960 37),Z2842,Z3895⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4101,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u32 (R u27 Z1558 27) 32),Z2437,Z3508⟩,⟨(R u16 Z792 16),Z1831,Z2692,Z3763⟩,⟨(R u85 Z1061 85),Z2009,Z2891,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2055,(R u121 Z2937 121)⟩,⟨⟨(R Z272 u5 5),Z4021,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 Z1434 92),Z2358,Z3296⟩,⟨⟨Z542,Z4132,Z542,Z542⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),Z3575⟩,⟨Z899,(R u37 Z1876 37),Z2776,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3961 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R u92 Z3087 92)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,(R u85 Z1490 85),Z2382,Z3327⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4148,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1757,(R (R Z2619 u52 52) u59 59),Z3645⟩,⟨(R u27 Z944 27),(R u37 Z1911 37),Z2812,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨Z465,Z4088,Z465,Z465⟩,Z1543,Z2411,Z3428⟩,⟨⟨(R u16 Z778 16),Z4164,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1801,Z2679,Z3718⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1974 37),Z2855,Z3900⟩⟩,⟨⟨⟨Z175,Z4002,Z175,Z175⟩,Z1288,(R u101 Z2307 101),Z3211⟩,⟨⟨(R u106 Z504 106),Z4106,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u32 Z1563 32),Z2469,Z3514⟩,⟨(R u32 (R u16 Z796 16) 32),(R (R Z1842 u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3778⟩,⟨(R u85 Z1066 85),Z2025,Z2905,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3931,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1077 21),Z2043,Z2910⟩,⟨⟨Z180,Z4008,Z180,Z180⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),Z3245⟩,⟨⟨Z516,(R Z4111 u60 60),Z516,Z516⟩,(R u32 Z1608 32),(R Z2485 u80 80),Z3524⟩,⟨(R u21 (R u1 Z847 1) 21),Z1848,(R u101 (R u85 Z2742 85) 101),Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2061,(R u121 Z2942 121)⟩,⟨⟨(R Z296 u69 69),Z4027,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u106 Z2366 106),Z3307⟩,⟨⟨(R u16 Z566 16),Z4137,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1728,Z2586,Z3591⟩,⟨Z922,(R u101 Z1891 101),Z2794,Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3968 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1191 32),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z415 1),Z4046,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1507,Z2389,Z3337⟩,⟨⟨(R u16 Z672 16),Z4153,(R u16 Z672 16),(R u16 Z672 16)⟩,Z1771,Z2639,Z3658⟩,⟨Z959,(R u101 Z1936 101),Z2824,Z3880⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,(R Z1229 u96 96),(R Z2217 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z486,Z4093,Z486,Z486⟩,(R Z1548 u96 96),Z2425,Z3443⟩,⟨(R u32 (R u16 Z785 16) 32),Z1813,Z2685,Z3742⟩,⟨(R u92 Z1029 92),(R u101 Z1988 101),(R (R Z2880 u52 52) u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),Z2047,(R u57 Z2925 57)⟩,⟨⟨Z184,(R Z4012 u60 60),Z184,Z184⟩,(R u92 Z1328 92),Z2332,Z3261⟩,⟨⟨(R u27 Z522 27),Z4125,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2490 57),Z3563⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1865 u108 108),Z2764,Z3792⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1154,(R u57 Z2083 57),(R u121 Z3026 121)⟩,⟨⟨Z333,(R Z4031 u60 60),Z333,Z333⟩,(R u21 Z1452 21),Z2370,Z3317⟩,⟨⟨(R u92 Z594 92),Z4141,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1750,(R Z2592 u122 122),Z3616⟩,⟨Z930,(R u101 Z1898 101),Z2798,Z3840⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3973 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1199 32),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z441 65),Z4079,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1515 32),Z2395,Z3372⟩,⟨⟨(R u16 Z684 16),(R Z4157 u60 60),(R u16 Z684 16),(R u16 Z684 16)⟩,Z1785,Z2644,Z3665⟩,⟨(R Z983 u91 91),(R u101 Z1940 101),Z2838,Z3884⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,(R u57 Z1242 57),(R Z2221 u108 108),Z3200⟩,⟨⟨(R u106 Z495 106),(R Z4098 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1553,(R Z2433 u79 79),Z3500⟩,⟨(R u32 (R u16 Z789 16) 32),Z1819,Z2689,Z3756⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R (R Z2885 u52 52) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),Z2051,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z188,Z4016,Z188,Z188⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2352 u42 42),Z3292⟩,⟨⟨(R u27 Z531 27),Z4129,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3570⟩,⟨Z896,(R Z1869 u108 108),Z2768,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3958 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3037 121)⟩,⟨⟨Z376,Z4037,Z376,Z376⟩,(R u85 Z1484 85),(R u106 Z2374 106),Z3322⟩,⟨⟨(R Z640 u5 5),(R Z4145 u60 60),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1754,(R (R Z2615 u52 52) u59 59),Z3635⟩,⟨Z936,(R u37 Z1907 37),Z2804,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3977 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1205,Z2185,(R u121 Z3143 121)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,Z1532,Z2402,Z3412⟩,⟨⟨(R Z720 u80 80),Z4161,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1798,Z2675,Z3680⟩,⟨(R Z1010 u28 28),(R u37 Z1970 37),Z2849,Z3896⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,(R u121 Z1268 121),(R u37 Z2281 37),(R Z3207 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4102,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u32 (R u27 Z1559 27) 32),(R u16 Z2439 16),Z3509⟩,⟨(R u32 (R u16 Z793 16) 32),(R (R Z1839 u44 44) u52 52),Z2693,Z3769⟩,⟨(R u85 Z1062 85),Z2011,Z2893,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),Z2056,(R u121 Z2938 121)⟩,⟨⟨Z284,Z4022,Z284,Z284⟩,(R u92 Z1435 92),Z2359,Z3298⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58),Z3577⟩,⟨Z901,(R u37 Z1885 37),Z2790,Z3829⟩⟩,⟨⟨⟨Z87,(R Z3962 u79 79),Z87,Z87⟩,(R u85 Z1170 85),(R u106 Z2148 106),(R u92 Z3096 92)⟩,⟨⟨(R Z403 u80 80),Z4042,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1493 85),Z2383,Z3328⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4149,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u106 Z1758 106),(R Z2620 u59 59),Z3652⟩,⟨(R u27 Z945 27),(R u37 Z1913 37),Z2813,Z3875⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,Z1220,(R (R Z2194 u44 44) u59 59),Z3178⟩,⟨⟨Z471,Z4089,Z471,Z471⟩,Z1544,Z2413,Z3432⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4165 u60 60),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1808,Z2681,Z3719⟩,⟨(R (R Z1015 u28 28) u52 52),Z1983,Z2856,Z3901⟩⟩,⟨⟨⟨Z176,Z4003,Z176,Z176⟩,Z1293,(R u101 Z2310 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4107,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u27 Z1566 27),Z2475,Z3515⟩,⟨(R u32 (R u16 Z797 16) 32),(R (R Z1843 u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3780⟩,⟨(R u85 Z1068 85),Z2028,Z2906,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
