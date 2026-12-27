import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2742109 : Store4 := (node (node (node (node (node (lf 57349) (lf 34638307680279) (lf 62129722662989) (lf 57349)) (node (lf 1543675923) (lf 17114325167) (lf 1121531562716496056) (lf 1543675923)) (node (lf 1318945) (lf 1728595) (lf 3260711) (lf 1318945)) (node (lf 1532079) (lf 6510338139) (lf 117657408552976) (lf 1532079))) (node (node (lf 13221568645) (lf 136901614297269) (lf 69826572574799) (lf 13221568645)) (node (lf 10537312403) (lf 1468229558850871302) (lf 1139548160517701820) (lf 10537312403)) (node (lf 55528088969221) (lf 51682885648454) (lf 3244349) (lf 55528088969221)) (node (lf 3288719399) (lf 140202699612375) (lf 125355600674856) (lf 3288719399))) (node (node (lf 9597689991) (lf 16845889723) (lf 62129856716849) (lf 9597689991)) (node (lf 5838921751) (lf 7315529805) (lf 2089201) (lf 5838921751)) (node (lf 56628540153895) (lf 8255152219) (lf 3195211) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 15504023779) (lf 1867876) (lf 11215841098488869093392))) (node (node (lf 79174032212100) (lf 16980091061) (lf 1859795) (lf 79174032212100)) (node (lf 102814874558611) (lf 14027448519) (lf 3293443) (lf 102814874558611)) (node (lf 26940786647049) (lf 12839366271999406604316) (lf 3342691) (lf 26940786647049)) (node (lf 12148170899) (lf 128108608413863) (lf 139653010145376) (lf 12148170899)))) (node (node (node (lf 1204357) (lf 30239925518358) (lf 68726792429645) (lf 1204357)) (node (lf 10134659219) (lf 1564833) (lf 8523833435) (lf 10134659219)) (node (lf 794657) (lf 1761491) (lf 3244331) (lf 794657)) (node (lf 4094042157) (lf 69825498701903) (lf 92369446043676) (lf 4094042157))) (node (node (lf 13221666949) (lf 12416622761) (lf 69826438094895) (lf 13221666949)) (node (lf 12147990677) (lf 117661570228358) (lf 69827176546398) (lf 12147990677)) (node (lf 99517413531813) (lf 119311441649815) (lf 3244351) (lf 99517413531813)) (node (lf 7449468967) (lf 53332690051153) (lf 1474612) (lf 7449468967))) (node (node (lf 11208417415) (lf 33539064504349) (lf 62129789599792) (lf 11208417415)) (node (lf 118209782145159) (lf 6241755149) (lf 2072801) (lf 118209782145159)) (node (lf 10847144912193109417990) (lf 14967087323) (lf 3342667) (lf 10847144912193109417990)) (node (lf 132503030833321) (lf 59380406698052) (lf 2064508) (lf 132503030833321))) (node (node (lf 112710479126669) (lf 1564735) (lf 17114800375) (lf 112710479126669)) (node (lf 8117414157133615939732) (lf 16040714439) (lf 3211529) (lf 8117414157133615939732)) (node (lf 26391030824968) (lf 15101305051) (lf 3342701) (lf 26391030824968)) (node (lf 1482805) (lf 9076870068535266394278) (lf 139653412798566) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 7010591510958326464662) (lf 13429788191944442740780) (lf 1409359877)) (node (lf 7748434236364146507923) (lf 178125984538628) (lf 1144052860663316666) (lf 7748434236364146507923)) (node (lf 6509830161) (lf 14430134419) (lf 3178801) (lf 6509830161)) (node (lf 7315365933) (lf 6376087639) (lf 123155772080156) (lf 7315365933))) (node (node (lf 1006706695) (lf 1116994424628740264) (lf 132507192058031) (lf 1006706695)) (node (lf 188435) (lf 181425459019852) (lf 17114718431) (lf 188435)) (node (lf 125906229469349) (lf 9076770979996205891734) (lf 3195205) (lf 125906229469349)) (node (lf 12819226791) (lf 53332622934048) (lf 117659958689846) (lf 12819226791))) (node (node (lf 1140924423) (lf 68723570810909) (lf 1007667) (lf 1140924423)) (node (lf 2214780937) (lf 15906611405) (lf 1144052860462170336) (lf 2214780937)) (node (lf 127005875314855) (lf 1810525) (lf 3227987) (lf 127005875314855)) (node (lf 1466419) (lf 1062977070778040516) (lf 126458199326806) (lf 1466419))) (node (node (lf 9961593105863934074886) (lf 4228309039) (lf 17114783975) (lf 9961593105863934074886)) (node (lf 6375858209) (lf 1712209) (lf 3260687) (lf 6375858209)) (node (lf 8560118009301034123400) (lf 15101304989) (lf 3285391) (lf 8560118009301034123400)) (node (lf 29140413874196) (lf 136904835916005) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 2483200005) (lf 9076653869361651826838) (lf 1080994217999302828) (lf 2483200005)) (node (lf 1946329093) (lf 1630279) (lf 68727664902236) (lf 1946329093)) (node (lf 29140078370853) (lf 118761350267028) (lf 3309873) (lf 29140078370853)) (node (lf 15906218149) (lf 8523604047) (lf 139648446742556) (lf 15906218149))) (node (node (lf 4764852231) (lf 4228341811) (lf 1144046262788341934) (lf 4764852231)) (node (lf 450583) (lf 14631420108) (lf 9408965512754617893054) (lf 450583)) (node (lf 810742502202318980) (lf 16711885015) (lf 3211591) (lf 810742502202318980)) (node (lf 26941189333009) (lf 8302034753247350751392) (lf 138550679928886) (lf 26941189333009))) (node (node (lf 2751602697) (lf 12685107381) (lf 67076786634802) (lf 2751602697)) (node (lf 2147647496) (lf 5436465167) (lf 3227907) (lf 2147647496)) (node (lf 819750800968704134) (lf 68725987057741) (lf 3277149) (lf 819750800968704134)) (node (lf 3691405331) (lf 1892455) (lf 125359358771296) (lf 3691405331))) (node (node (lf 6493974569610265067656) (lf 12819325111) (lf 16577781943) (lf 6493974569610265067656)) (node (lf 423372451980984342) (lf 53331750395921) (lf 3277083) (lf 423372451980984342)) (node (lf 483375) (lf 9298167940976811278492) (lf 3187075) (lf 483375)) (node (lf 846777897163571348) (lf 132506789388457) (lf 846777897163571348) (lf 846777897163571348))))) (node (node (node (node (lf 155653) (lf 34638307581975) (lf 62129722662957) (lf 155653)) (node (lf 1812111379) (lf 140200551866551) (lf 8523849851) (lf 1812111379)) (node (lf 270365) (lf 6107619411) (lf 3309863) (lf 270365)) (node (lf 12483674284) (lf 53332690001999) (lf 123154966773776) (lf 12483674284))) (node (node (lf 11074117765) (lf 12416639145) (lf 69826572574767) (lf 11074117765)) (node (lf 12147925139) (lf 127008023109831) (lf 2089087) (lf 12147925139)) (node (lf 55528894341157) (lf 51682885648406) (lf 3277117) (lf 55528894341157)) (node (lf 4228259887) (lf 140202699579599) (lf 126455112319016) (lf 4228259887))) (node (node (lf 10134560903) (lf 12550824091) (lf 62129722499121) (lf 10134560903)) (node (lf 47832446984211) (lf 6241755205) (lf 2089185) (lf 47832446984211)) (node (lf 30239724199943) (lf 6241869851) (lf 3244363) (lf 30239724199943)) (node (lf 11216124826914795126800) (lf 1876069) (lf 1884262) (lf 11216124826914795126800))) (node (node (lf 9887797121271134789636) (lf 16980091037) (lf 1859763) (lf 9887797121271134789636)) (node (lf 119859250954395) (lf 14966989007) (lf 3326211) (lf 119859250954395)) (node (lf 26391030841380) (lf 12839492374438441861148) (lf 3178861) (lf 26391030841380)) (node (lf 12550856883) (lf 127008828350631) (lf 126459138850916) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 34088551759894) (lf 68726792429613) (lf 1204359)) (node (lf 12013707411) (lf 1515697) (lf 8523833403) (lf 12013707411)) (node (lf 6509830161) (lf 1794259) (lf 3260715) (lf 6509830161)) (node (lf 7315267629) (lf 6510338127) (lf 100066027552796) (lf 7315267629))) (node (node (lf 13221798021) (lf 16711622837) (lf 13503521126143398363182) (lf 13221798021)) (node (lf 12147925125) (lf 126457663250566) (lf 69827176546366) (lf 12147925125)) (node (lf 95119098552453) (lf 9076798002144061571270) (lf 3277119) (lf 95119098552453)) (node (lf 7449600047) (lf 53332690051105) (lf 126455917625396) (lf 7449600047))) (node (node (lf 13355901063) (lf 68723570860085) (lf 62129655382064) (lf 13355901063)) (node (lf 100065692762246) (lf 14832738501) (lf 2040049) (lf 100065692762246)) (node (lf 100617059377319) (lf 16846135515) (lf 3178833) (lf 100617059377319)) (node (lf 11879653521) (lf 59380406698020) (lf 2080894) (lf 11879653521))) (node (node (lf 918828891648401540) (lf 4228341815) (lf 16712130791) (lf 918828891648401540)) (node (lf 8117414157133615939724) (lf 13893165199) (lf 3260685) (lf 8117414157133615939724)) (node (lf 101716168319113) (lf 14832853149) (lf 3162479) (lf 101716168319113)) (node (lf 29140480991253) (lf 9076843046387410583718) (lf 138554572243056) (lf 29140480991253)))) (node (node (node (lf 2483101701) (lf 9076653869361651925158) (lf 132507057823949) (lf 2483101701)) (node (lf 1220629) (lf 15369609413) (lf 2072701) (lf 1220629)) (node (lf 10805813393) (lf 14161584277) (lf 3211569) (lf 10805813393)) (node (lf 12685025453) (lf 8523604059) (lf 125354795368476) (lf 12685025453))) (node (node (lf 2617319431) (lf 4228358203) (lf 140203773452495) (lf 2617319431)) (node (lf 3691175955) (lf 1695949) (lf 17114718399) (lf 3691175955)) (node (lf 125905424130181) (lf 9076798002144061472918) (lf 3227973) (lf 125905424130181)) (node (lf 16040452263) (lf 53332622835744) (lf 123157516910646) (lf 16040452263))) (node (node (lf 2751537159) (lf 68723570745373) (lf 811091) (lf 2751537159)) (node (lf 2147663892) (lf 5436465223) (lf 3162371) (lf 2147663892)) (node (lf 127004935774343) (lf 68725987057755) (lf 3277139) (lf 127004935774343)) (node (lf 3691421747) (lf 1062977070778040484) (lf 131955757547606) (lf 3691421747))) (node (node (lf 113261375774854) (lf 8523341879) (lf 17114783959) (lf 113261375774854)) (node (lf 6375858199) (lf 62128917192783) (lf 3178773) (lf 6375858199)) (node (lf 8560118009301034107016) (lf 16980353229) (lf 3309935) (lf 8560118009301034107016)) (node (lf 32988905898004) (lf 128108608659625) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 4630683653) (lf 9076653868811560468630) (lf 1135039063399170220) (lf 4630683653)) (node (lf 3557007381) (lf 56630687948871) (lf 68727664902204) (lf 3557007381)) (node (lf 55528357437477) (lf 120960373522580) (lf 3162419) (lf 55528357437477)) (node (lf 15906349229) (lf 123710025195735) (lf 100066832859176) (lf 15906349229))) (node (node (lf 2617434119) (lf 8254906427) (lf 1080995317645164718) (lf 2617434119)) (node (lf 712727) (lf 1679437) (lf 17114833137) (lf 712727)) (node (lf 1026915284316102788) (lf 136354476007638) (lf 3227975) (lf 1026915284316102788)) (node (lf 62125695688745) (lf 1859683) (lf 139650191573046) (lf 62125695688745))) (node (node (lf 9740061023700435124228) (lf 103916399665309) (lf 2023635) (lf 9740061023700435124228)) (node (lf 1269787) (lf 6375989319) (lf 3252619) (lf 1269787)) (node (lf 1384489) (lf 53332555702301) (lf 3342685) (lf 1384489)) (node (lf 11289668611578937106450) (lf 60480052543558) (lf 126458870415456) (lf 11289668611578937106450))) (node (node (lf 7674566190327676371080) (lf 17114325179) (lf 16577650871) (lf 7674566190327676371080)) (node (lf 423372451980984334) (lf 62128917192721) (lf 3227941) (lf 423372451980984334)) (node (lf 163831125229612) (lf 1826911) (lf 3219847) (lf 163831125229612)) (node (lf 828761849185206420) (lf 136904835899561) (lf 828761849185206420) (lf 828761849185206420))))) (node (node (node (node (lf 141838207991812) (lf 34088551858214) (lf 68727060930637) (lf 141838207991812)) (node (lf 5570207763) (lf 140200551833775) (lf 8389615707) (lf 5570207763)) (node (lf 6509830173) (lf 5839151123) (lf 3162411) (lf 6509830173)) (node (lf 1417261) (lf 69825498701911) (lf 131951059927056) (lf 1417261))) (node (node (lf 13221601413) (lf 16711622839) (lf 69826438291535) (lf 13221601413)) (node (lf 99516339626117) (lf 127007486173319) (lf 69827243663423) (lf 99516339626117)) (node (lf 55528894275589) (lf 47834259308566) (lf 3309885) (lf 55528894275589)) (node (lf 3288719375) (lf 1144037465621479630) (lf 131952670539816) (lf 3288719375))) (node (node (lf 11208302727) (lf 16845856923) (lf 62129789829200) (lf 11208302727)) (node (lf 5838921751) (lf 7315497029) (lf 2072825) (lf 5838921751)) (node (lf 56628540137479) (lf 6376087635) (lf 3260747) (lf 56628540137479)) (node (lf 11879702697) (lf 59930162520101) (lf 1966192) (lf 11879702697))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 1728691) (lf 86321394720901)) (node (lf 1286173) (lf 16040730831) (lf 3350935) (lf 1286173)) (node (lf 22542538801160) (lf 12839492372788972978204) (lf 3195245) (lf 22542538801160)) (node (lf 12282388627) (lf 131407143297191) (lf 138553766936676) (lf 12282388627)))) (node (node (node (lf 9798992004) (lf 101717107859607) (lf 13429734148748914294828) (lf 9798992004)) (node (lf 14161191059) (lf 855787295642878112) (lf 17114816731) (lf 14161191059)) (node (lf 2214830097) (lf 1728659) (lf 3309867) (lf 2214830097)) (node (lf 4094009381) (lf 8523620447) (lf 1277980) (lf 4094009381))) (node (node (lf 7231862348606289805445) (lf 136901614280873) (lf 13503584176538181550126) (lf 7231862348606289805445)) (node (lf 810733704834072708) (lf 745549) (lf 69827176415294) (lf 810733704834072708)) (node (lf 125905692598437) (lf 8191327264458147414166) (lf 3350935) (lf 125905692598437)) (node (lf 11879702671) (lf 53332555735073) (lf 139650057355316) (lf 11879702671))) (node (node (lf 13356032135) (lf 68723570860061) (lf 1007715) (lf 13356032135)) (node (lf 117657878806662) (lf 15906480325) (lf 2040033) (lf 117657878806662)) (node (lf 127005338443943) (lf 16846151899) (lf 3342673) (lf 127005338443943)) (node (lf 16174686377) (lf 55531914428452) (lf 123159664394326) (lf 16174686377))) (node (node (lf 1171471) (lf 69823216705591) (lf 16712130775) (lf 1171471)) (node (lf 8117414157133615890572) (lf 14966972559) (lf 3162383) (lf 8117414157133615890572)) (node (lf 6789194545579406164104) (lf 15101305037) (lf 3211631) (lf 6789194545579406164104)) (node (lf 32988906012708) (lf 9076870068535266164902) (lf 139654083887216) (lf 32988906012708)))) (node (node (node (lf 4630585349) (lf 9076653869361651925142) (lf 132507057823917) (lf 4630585349)) (node (lf 1946329107) (lf 15369543813) (lf 68727732019293) (lf 1946329107)) (node (lf 15100813469) (lf 120960776290500) (lf 3244337) (lf 15100813469)) (node (lf 12684992677) (lf 69825364418639) (lf 126454307012636) (lf 12684992677))) (node (node (lf 4764803079) (lf 4094124083) (lf 140203773452463) (lf 4764803079)) (node (lf 5838659603) (lf 1794253) (lf 17114587327) (lf 5838659603)) (node (lf 125906229502117) (lf 9076798001593970114710) (lf 3260741) (lf 125906229502117)) (node (lf 16040583343) (lf 53332488618016) (lf 125356540198966) (lf 16040583343))) (node (node (lf 1140924421) (lf 11658617006051033448476) (lf 811059) (lf 1140924421)) (node (lf 1476558856) (lf 6376005711) (lf 3187075) (lf 1476558856)) (node (lf 127005875364007) (lf 53332555816989) (lf 3342675) (lf 127005875364007)) (node (lf 3959857203) (lf 1044961022799544484) (lf 138552827412566) (lf 3959857203))) (node (node (lf 26940249612297) (lf 8523341871) (lf 17114783927) (lf 26940249612297)) (node (lf 279240770828025870) (lf 53331750412305) (lf 3227925) (lf 279240770828025870)) (node (lf 385069) (lf 14832738461) (lf 3342703) (lf 385069)) (node (lf 101716973625493) (lf 132506789404841) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 10000343173) (lf 12416639157) (lf 1957999) (lf 10000343173)) (node (lf 3556941829) (lf 56630687883271) (lf 68727664771132) (lf 3556941829)) (node (lf 29139809902597) (lf 120960776175764) (lf 3227955) (lf 29139809902597)) (node (lf 15906218125) (lf 123710025162959) (lf 1376296) (lf 15906218125))) (node (node (lf 4764917767) (lf 12819341499) (lf 1144046262788145326) (lf 4764917767)) (node (lf 3691175943) (lf 5436448837) (lf 2089213) (lf 3691175943)) (node (lf 1026919682631049348) (lf 6376104027) (lf 3342663) (lf 1026919682631049348)) (node (lf 62125695672361) (lf 6913040483) (lf 1753174) (lf 62125695672361))) (node (node (lf 92918464454791) (lf 12685058221) (lf 2023603) (lf 92918464454791)) (node (lf 6107144219) (lf 7449731143) (lf 3260675) (lf 6107144219)) (node (lf 26940786663461) (lf 68725987057693) (lf 3318163) (lf 26940786663461)) (node (lf 12282405043) (lf 60480052543526) (lf 131956428636256) (lf 12282405043))) (node (node (lf 7674638256168252850316) (lf 12819292335) (lf 2039929) (lf 7674638256168252850316)) (node (lf 423372451980951566) (lf 12396644407632502292496) (lf 3211559) (lf 423372451980951566)) (node (lf 1433773) (lf 53332690034775) (lf 85771570872336) (lf 1433773)) (node (lf 846776247694688404) (lf 1117024664621465828) (lf 846776247694688404) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 34088551858198) (lf 68727060930605) (lf 1106053)) (node (lf 5570224147) (lf 1564849) (lf 8389615675) (lf 5570224147)) (node (lf 270353) (lf 1522266157846519826) (lf 3195179) (lf 270353)) (node (lf 3288703013) (lf 6510338135) (lf 138548129792016) (lf 3288703013))) (node (node (lf 11074183301) (lf 136901614297257) (lf 69826438291503) (lf 11074183301)) (node (lf 10537312389) (lf 127008023044231) (lf 69826438225983) (lf 10537312389)) (node (lf 10773348923201055662084) (lf 51682885550102) (lf 3326269) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 1843297) (lf 139649252048936) (lf 7449485359))) (node (node (lf 13355786375) (lf 1548349) (lf 62129789829168) (lf 13355786375)) (node (lf 118209782145171) (lf 7315628109) (lf 2072817) (lf 118209782145171)) (node (lf 10847144907794660253702) (lf 4501428942933745877018) (lf 3293515) (lf 10847144907794660253702)) (node (lf 11879686313) (lf 59930162274341) (lf 2031736) (lf 11879686313))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 1126035161941164210) (lf 95118293082253)) (node (lf 51129237069845) (lf 14966972615) (lf 3178761) (lf 51129237069845)) (node (lf 26391030841352) (lf 12839492374438441746460) (lf 3309933) (lf 26391030841352)) (node (lf 837769598330101906) (lf 9076870068535266394310) (lf 138553901154406) (lf 837769598330101906)))) (node (node (node (lf 1089541) (lf 100617327796375) (lf 13429788193594314162220) (lf 1089541)) (node (lf 10403111059) (lf 1613893) (lf 17114816699) (lf 10403111059)) (node (lf 6509830173) (lf 14698602707) (lf 3326251) (lf 6509830173)) (node (lf 7315234853) (lf 69825364451415) (lf 117658213859356) (lf 7315234853))) (node (node (lf 1105927) (lf 16711622825) (lf 132507192058063) (lf 1105927)) (node (lf 1237015) (lf 745551) (lf 69826371108926) (lf 1237015)) (node (lf 99517145063557) (lf 9076798002144061571222) (lf 3178821) (lf 99517145063557)) (node (lf 16040468655) (lf 53332622934096) (lf 1490998) (lf 16040468655))) (node (node (lf 1122313) (lf 68723570810925) (lf 1007699) (lf 1122313)) (node (lf 2214780949) (lf 13758931085) (lf 1974497) (lf 2214780949)) (node (lf 100616656707719) (lf 16846119067) (lf 3162451) (lf 100616656707719)) (node (lf 16174686353) (lf 59380406452260) (lf 125358687682646) (lf 16174686353))) (node (node (lf 5301739535) (lf 8523341883) (lf 16712130743) (lf 5301739535)) (node (lf 4228128795) (lf 16040714383) (lf 3244303) (lf 4228128795)) (node (lf 8560118009301034123428) (lf 16980386013) (lf 3244399) (lf 8560118009301034123428)) (node (lf 32988906012692) (lf 9076870067985174806694) (lf 139654889193596) (lf 32988906012692)))) (node (node (node (lf 1409392645) (lf 9076626847213796245654) (lf 130307497500845) (lf 1409392645)) (node (lf 3556941843) (lf 125358017388676) (lf 68726792364093) (lf 3556941843)) (node (lf 1351717) (lf 120960776290452) (lf 3260721) (lf 1351717)) (node (lf 11611185293) (lf 8523604055) (lf 138548935098396) (lf 11611185293))) (node (node (lf 1543626759) (lf 8254890043) (lf 131407143362735) (lf 1543626759)) (node (lf 188423) (lf 1794255) (lf 140204578824383) (lf 188423)) (node (lf 125906229436549) (lf 15101272279) (lf 3342661) (lf 125906229436549)) (node (lf 1450033) (lf 15101272273) (lf 131953610063926) (lf 1450033))) (node (node (lf 2751537157) (lf 11658900734477227884572) (lf 679987) (lf 2751537157)) (node (lf 2147663880) (lf 7449747535) (lf 3195139) (lf 2147663880)) (node (lf 127005875298439) (lf 68725718605853) (lf 3178845) (lf 127005875298439)) (node (lf 3557187603) (lf 1062975421309026468) (lf 139652339056726) (lf 3557187603))) (node (node (lf 2951623176328392572936) (lf 11732696719070832541742) (lf 16577781975) (lf 2951623176328392572936)) (node (lf 423355958903881742) (lf 62128917192781) (lf 3277077) (lf 423355958903881742)) (node (lf 483373) (lf 16980353181) (lf 3252619) (lf 483373)) (node (lf 846777897163571364) (lf 136904835915945) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 11074084997) (lf 101717107974313) (lf 69826572574823) (lf 11074084997)) (node (lf 10182836931262867980292) (lf 1468220762757849094) (lf 68726725247036) (lf 10182836931262867980292)) (node (lf 55528894308389) (lf 1761367) (lf 3178813) (lf 55528894308389)) (node (lf 1433647) (lf 140202833862871) (lf 117659019165736) (lf 1433647))) (node (node (lf 4765048839) (lf 16845873339) (lf 1974385) (lf 4765048839)) (node (lf 5838659591) (lf 6241787981) (lf 2089209) (lf 5838659591)) (node (lf 1368103) (lf 6241869907) (lf 3162443) (lf 1368103)) (node (lf 62125695639569) (lf 194620404039779) (lf 1835104) (lf 62125695639569))) (node (node (lf 92918464454789) (lf 12685058205) (lf 2056371) (lf 92918464454789)) (node (lf 10404369013426366930962) (lf 7449862223) (lf 3285391) (lf 10404369013426366930962)) (node (lf 26940786663433) (lf 68725718491165) (lf 3195235) (lf 26940786663433)) (node (lf 12550840499) (lf 56631426072614) (lf 138553498501216) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 17114325175) (lf 16712016057) (lf 7674638256168252833928)) (node (lf 423372451578298382) (lf 12396716465226540220432) (lf 3227943) (lf 423372451578298382)) (node (lf 1532077) (lf 69825498701915) (lf 1179664) (lf 1532077)) (node (lf 846777897163456660) (lf 68727060930661) (lf 846777897163456660) (lf 846777897163456660))))))
set_option maxRecDepth 65536 in
private def p2742109 : Prog := (q (q (q (q (q (q (q (q (q (w 0x846108845d0431 0x7fa10cc1dd0429 0x12b22f8c0a5025e 0x17d613985f38906) (w 0x9ee13d82810305 0x1aa140c44f0959 0xe1c193406b859e 0xf7c22a82088bef)) (q (w 0x17ee1c685f48bf3 0x17f622e846307d1 0x81a2ffc41f0955 0xc8a300c4ad08a2) (w 0x284006460388ae 0x181618a83170052 0x314303c1d3040d 0xcbc23b82aa8c13))) (q (q (w 0x120c24e460b865a 0xcb422d83328c1b 0xcce05d85f6865b 0x177a280c5710a01) (w 0x183e26285f7899a 0x184625f84c50bdd 0x852309c57b0a81 0x113c254461588f6)) (q (w 0x137e26f84f08c2f 0x60a278c1290305 0x74c0f84619838e 0x14342ae85468c37) (w 0x7e230ec17b0562 0x3230fc0a303c2 0x139428746218146 0xc2418b450f82f6)))) (q (q (q (w 0x189623a82148c47 0xae2313c377062d 0xfb21b5c36b06ea 0x60a1f6c15108f2) (w 0x122425642838506 0x116c23282168c53 0x1436286817a88b7 0xae2315c41f095d)) (q (w 0xc8a316c3490596 0x11ec10b462f8502 0x18ce15185bc8c63 0x8ac0ac818103cd) (w 0x74410441e7845e 0xb2c15c834b08ce 0x2bc09f83170632 0x124231ac20d0b5e))) (q (q (w 0x56423381810696 0x8bc25f84c503ce 0x2240068029062a 0xc24305820d0c6a) (w 0xdac30241818902 0x8be0e981ee83cf 0x47c0f9460584a2 0x18142d782270b3a)) (q (w 0x2ac310460584a2 0x1814310c5a90c17 0xf4418c85c10126 0xdcc16882cb0b92) (w 0x163424083490572 0x17221b9c30903ce 0x17043028635898a 0x119c1a682b90526))))) (q (q (q (q (w 0x34051808b0b52 0xc5c18a80930052 0x6040f3858d06e6 0x11ac15483090902) (w 0x22e1f183e1009a 0xc5a0c0c3510939 0x7b21a6c3190c5a 0x114424e4373823e)) (q (w 0x18b611584808c0b 0x32190c3850641 0x184c2b646378112 0x79a309c42b0562) (w 0x79e02682a90612 0x136231cc1d30409 0x14284863b8aee 0xf540cc841a8c7b))) (q (q (w 0x18ec2a1463f87a2 0x7ea31dc2b1000a 0xa5431f464189e2 0x19160e981ec8c87) (w 0x60a323c1dd03f5 0xe341d9464983be 0x138e27284e28c97 0x119a048c1e10121)) (q (w 0x78c0c144e583c6 0x123e24781828c9b 0x193e1c280c1064d 0x12328c2fb0765) (w 0x171226cc4db09b2 0x35a26dc5c107fe 0xb1424c465380b2 0x55432682148cab)))) (q (q (q (w 0x195e0ee81f68c9b 0x17c432cc1e10019 0x18f40bd45f183f2 0x191e11086468c7b) (w 0x16ba284c50902f5 0xf2232dc59d02a2 0x150c158465d889a 0x197e12c81828a87)) (q (w 0x17c4132825b0305 0x4bc32c425b845a 0x1902132c1ff03f2 0x7e22f8c45f047e) (w 0x6540fc4641804e 0x198617d857e8cb3 0x862331c2210cad 0x2e410546658442))) (q (q (w 0x19a622884ac8ccf 0x134e26a84d30009 0xec226ac2730ccd 0x3041924667821e) (w 0x96e12d81588cd7 0x19b625f85fb0bad 0x362337c0bd01ad 0x840064671813a)) (q (w 0x5cc23281e10636 0x994094819303f6 0xc3400641938c16 0x182c0fd8467025e) (w 0x96c1bc81930c92 0xce415482b3056e 0x8b413284810be2 0xf842358151029a)))))) (q (q (q (q (q (w 0x536026860b07c6 0x8220c9c2990665 0x30412dc32508ae 0xc9614a83d484cb) (w 0xd2c23381e10195 0xc6419782cb0572 0xce4184834d062e 0x182c1f1846b0546)) (q (w 0x16c21a6c155009a 0xd342e481930cda 0x197a1a6c4c502aa 0x77432381f9032a) (w 0x5341a681590442 0x131402683a70c16 0xa8c19c808a829b 0x175432785b88117))) (q (q (w 0x65602682a882b3 0x131404585fb02b1 0x64c2d841598532 0x7ba045c08b02b2) (w 0xce40f341598c0a 0x12fc2dd4193832a 0x9942eb41958116 0x26c12881ee83cf)) (q (w 0x79a1a6c1d304cb 0xd342cc81930546 0x12fc308813f0532 0x18ca045c08b032a) (w 0xce415482990666 0x13423582250902 0xc72045c08b07c2 0xe342f94193852a)))) (q (q (q (w 0x167c1c285a6832b 0xc340f2846683cf 0x53404585a8869b 0x5361ff84988117) (w 0x90e122824308cd 0x916203824f0935 0x12a21f1c25d0cbd 0x13342f045f18846)) (q (w 0xc2418c46118116 0x184625f86108c67 0x191e0f884550795 0x12a2324c3390901) (w 0xf041f5464f883e 0x60a32fc46b07e2 0xe74195466d886a 0x77432086628ce7))) (q (q (w 0x198e18483308c83 0x15fa33ac0c70019 0xef41ee467780b2 0x14c62bd85308cf3) (w 0x19ee025804d042d 0x187233ec2e90879 0xfa2213c425084e 0xe5c2fa467f8782)) (q (w 0x1a0e22683da8d03 0x126a342c4830951 0x9a42f9468787fe 0x17541cb85ee8d13) (w 0xcc41f082168d17 0x4fc05782168d1b 0x11ac1f884808d1f 0x11d413f82128d23))))) (q (q (q (q (w 0x1a561cb85f28d27 0x1a1234bc04707d5 0x138c0024699883e 0x1a6e241849889c7) (w 0xa0a34ec157042d 0x4dc0fd4283850a 0x1a860d982128d3f 0x77410c81b1042d)) (q (w 0x196632c81fa8363 0x1a8e09f82690421 0x15fa352c02301d9 0x84a353c5c5037e) (w 0xdbc18b46a98092 0x1aae24184aa86df 0x8e01181970275 0x1992035c02500d5))) (q (q (w 0x11b4324466588de 0x190611086408c93 0x199a326c4790c99 0x138400246ad86ba) (w 0x135e26b800489c3 0x5ea002c4dd0009 0x141c0bd44dd8a0a 0x5ee285817a8a0b)) (q (w 0x76a283c51d03b5 0x14fc15841db8a36 0x146e2a082b08a17 0xac228ec5450561) (w 0x1524158453f8a8e 0x15062a883068563 0xc1a2a2c553060d 0x153c18345478aaa)))) (q (q (q (w 0x15262b083be860f 0x13b21dfc55f077d 0x15e42b544ed8af2 0x13762bc84dc8a9f) (w 0x142a0edc57903b5 0x15e4183450b8af2 0x15462bd8564860f 0x141226bc57b09ad)) (q (w 0x15ec28d45058af6 0xefe2bd83be8a37 0x13ea27ac57709e9 0x15dc27f44fb8aee) (w 0x14ce2bb853289ff 0x141a29dc5770a75 0x15dc2a045078aee 0x14d62b885348a83))) (q (q (w 0x145a275c57109d5 0x15c400245178ae2 0x5ee2b8817a800b 0x138228ec5710a39) (w 0x157429f44e18aba 0x149e29685268a7f 0x191a296c64d0421 0x47c1e74553823e)) (q (w 0x75c0ea863c8aab 0x7cc0f7811d0abb 0x157e23c83ea823b 0x9cc304456182a2) (w 0x62c162861c8acb 0x5a2162c3cb079a 0xdca2b5c1bf00b2 0x7da1b9c68708a2))))))) (q (q (q (q (q (q (w 0x14bc1484571804e 0xf2c1e4850b0242 0xf2c22684988aef 0x15ee17b83b48af3) (w 0x18a2304c0b309b1 0xbdc158462986fe 0x1224254463d85e6 0x106422f84a08c8f)) (q (w 0x8c033806903fa 0x1004222441981da 0x18f41bf86468c9b 0x122c28746478882) (w 0x18a4220863d0956 0x1abe04c80d88883 0x59a358c3810761 0x18ea359c0d70406))) (q (q (w 0x14c27146b58166 0x2cc0ec82068d6f 0x1aee1bf83b08d73 0x1a3e0b1868f01a5) (w 0x1aa35ec21d0cad 0x3b418d8419033a 0x1ae1bb80a90942 0x2a4076802303f9)) (q (w 0x117c035419d86ee 0x1427b406b833a 0x6404f80bd033b 0x36406b81690d72) (w 0x44c33b44198d66 0x1634184815b00d6 0x1ae21f81e90832 0x172a20cc3550d75)))) (q (q (q (w 0x39c1d844a184e6 0x2e41c680d301f2 0x1ae03584a10b96 0xf241e581210521) (w 0x45c049868e81cf 0x77410e865703f2 0x1ac2d744a188f6 0x16f425e81090942)) (q (w 0x1286055831680d7 0x812035c26100d5 0x9bc256420588a2 0x14c05b80d68cef) (w 0x182605e86088d1f 0x27c06a46b38412 0x484359820103b2 0x1102100c4f502ca))) (q (q (w 0x192c323850f04de 0x172a220c1bd0376 0x11062208647897a 0x175a359c0b9040d) (w 0x42422046bb897a 0xffc1e4406b80d6 0x1afe24186868883 0x147e26e851f04a9)) (q (w 0x143c31e46c1846e 0x12641da8485046e 0xb7c1d94237893e 0x1b0e31e82b10892) (w 0x15de22684850aed 0x1262362c3bd0291 0xa5a360c49f0d82 0x3b418d82cf004a))))) (q (q (q (q (w 0x192c21642cf8152 0x14bc2b680e7077a 0x111416f850b0a36 0xb7e1ff81bb0766) (w 0xc2416781130d4d 0x15dc34382470b1a 0xb7c17983ff087e 0xd441ae835306b2)) (q (w 0x6f42e483ff046e 0xed216fc1090376 0x170211bc2370886 0xa4216fc06b05be) (w 0x110e0b483cf00ae 0x10b428782330be5 0x1a9c0bc82548d4f 0x39c1de84430236))) (q (q (w 0x146c293852f0ada 0xeb41d486c30a16 0x1a1c24c835306ba 0x111c17982f70aee) (w 0x127208dc3ff0896 0x12e21d6c24d090e 0x46c2e0444388e6 0x1ac0f482df0b92)) (q (w 0x8dc08786c085bf 0x7f423282ce846f 0x97c08980ed0046 0xd441ae858f0152) (w 0x6ec0de8581046e 0xffc0ad81e9037e 0x173c2ea811b0b9e 0x8e03581e905be)))) (q (q (q (w 0x12aa035c0c90ce9 0x12ba08dc1a3034e 0x18ea0d3c1a3034e 0xec0b241bb816e) (w 0x144a0dfc05301ae 0x8de0e1840f0aa2 0x103a16fc18b0582 0x592243c50b0ac6)) (q (w 0x62c243449d80ae 0x684102811a8a4f 0x10ac25442058346 0x15de22683bd0aa3) (w 0x70c2c0c4dd0a21 0x1a9e00d83ce8ceb 0xbfe17f850b0a95 0x14da207c18b081d))) (q (q (w 0x152e00d829109c6 0x1b060ee821d03f1 0x1b0e06b815f0411 0x16da00dc01b01b1) (w 0x131c2e245b7898e 0x8e428385088d8f 0x1b2601186c68a0f 0x17ba365c42b0955)) (q (w 0x17ac1c686cd8982 0x8c08483b10d92 0x68c0d0820a8d93 0x10ac1de84588d9f) (w 0xb541c082fe8da3 0x197424c46d3876a 0x1b4c204c409057a 0x1162369c109076a)))))) (q (q (q (q (q (w 0x67404f46d5878a 0x59436283cc833b 0x14fc0dd85030242 0xe0405c80b70a96) (w 0x6e406c80d70102 0xb5420486d300b2 0x1b240118109076a 0x1b2608483b08d8b)) (q (w 0xf41ef46c58d8a 0x1b4e1de83ca807b 0x1b5e10e83e303fd 0x138a00dc0570035) (w 0x48406c80d70102 0x98436046d982c2 0xf601d803c8db7 0x58422a82df0795))) (q (q (w 0x1b3e06b86c30d9e 0x103a36ec2bd0521 0x37c07d440f8582 0x1a9e09086a681f7) (w 0x15a426986d90939 0x24c36b449d8ac6 0xb6403846d781b2 0x70c0bb827701fa)) (q (w 0x3f629484ef0a2a 0x14ac0e1817704ed 0x1c427684df0a22 0x20c07c80f705b2) (w 0x34c02b80fd09b2 0x16e2038c68f01ae 0xb1c24340f98b6e 0x3f616283cb02ee)))) (q (q (q (w 0x5de16182c7079d 0x13642ac809506c9 0xc1a13bc5430a3a 0x862162c33f010a) (w 0x62c11b4219843a 0xb1e10e8212846f 0x12a428382d70da1 0x2042a782c5095a)) (q (w 0x35c06c85110916 0x61c0b081c30cea 0x1b7216cc1a703d2 0xb5c215856d0a62) (w 0xf3c226801b0952 0xb7c16c86d30796 0x6c216cc3b3034e 0x2bc23d86d7043a))) (q (q (w 0x3f20d8c05901ae 0x9a431484ad089a 0x45c0b2813f0436 0xbd406b80af0362) (w 0x4241d982d900b2 0x11ec0ee838d034e 0x3e601186c501f2 0x3f605e80b309ad)) (q (w 0x4840e180d70a26 0x1b0a0d3c18702c2 0xf3c22a801b0d6a 0x6fc0bb85270796) (w 0x584100820a8363 0x61c0e1851502ba 0x4840e1851301fa 0x14c414840fd830e))))) (q (q (q (q (w 0xa42100c42b0ada 0xabc1b285590a6a 0x57c06a86a70402 0x80c0b242018412) (w 0x12b4254820101a2 0xf2c1e78455089a 0x3f40bb82370da6 0x346102810f0222)) (q (w 0x12a42b782d70855 0x2cc226801b09b2 0x1b4c1e583cf037e 0x81416f81a70d9e) (w 0x103c2bb80e681fb 0x1b6424e85370aea 0x18a2073c2bf02ba 0x39c0b281b10406))) (q (q (w 0xbd406b80bd0166 0x3441d980fd00b2 0x7a407c8205071a 0x17b2059c6c50046) (w 0x17aa068c4bd098e 0xf32068c0d10d9a 0x34c22a81d90a96 0x2e40bb81bf0d86)) (q (w 0x8c05980d081cf 0xf61de803c8167 0x35207cc3090635 0x116418382c5010e) (w 0x8e4119849b078a 0x70c2f985110cea 0x46c1a981110756 0x1542043c1870906)))) (q (q (q (w 0x70c03b83a905ea 0x153c275851700c6 0xdc01e84f309ee 0x364040819d013e) (w 0x584090808701ae 0x46c1ae8359030e 0x9bc2f940878906 0x13f428d85050712)) (q (w 0xf340c583bd0292 0x2040ce801b0d4e 0x46c0b280d701b2 0xf3a07ec1bf0906) (w 0x14bc0e182910816 0xb5c25441778a22 0x126a0d3c3890766 0x1b2a0d8c40b0312))) (q (q (w 0x35c07e81410406 0x15b40e1805902ca 0x69c285851b0a22 0xd640f480870212) (w 0x6c408d835d06a6 0xbd428540878906 0x125436a40fd80ee 0x6c432e849a8363)) (q (w 0x5e40ed82550522 0x148403180fd0386 0xc1c29a84eb0a2e 0x13dc27a80bd006e) (w 0x20404f819d09e6 0x7a408480d701b2 0x61c1ae835306b2 0x672031c12102c2)))))))) (q (q (q (q (q (q (q (w 0xac006409f8102 0x68c0d280fa817b 0xac40bb838b02f2 0x1427184d309f2) (w 0x13fc28a40058162 0xef40c581490386 0x5941e683cf0342 0x1600280570036)) (q (w 0x146c17a806f00ed 0xf341de814909fa 0x2040ce80170036 0x1640dc816501b2) (w 0xeca002c1e9000a 0x5dc285838b00e2 0x5e06b805900ae 0x5c0d181a501e9))) (q (q (w 0x34c02b819d0106 0x4240df800501ae 0x424073400583d2 0xd740438063000a) (w 0x1b14059835906a6 0x19ba002c5c10046 0x15c0b4401780a6 0xec04f401b8242)) (q (w 0x18e0b380d701b2 0x9a413f81950b95 0x1c623d821880df 0xc242bf8113059d) (w 0x18c02c858d04be 0xd741a881e90036 0x18c36385c880c7 0xc6a031c0050046)))) (q (q (q (w 0x18a041c3090152 0x16417f40638212 0x27e05881ba810f 0x10241c0808701ae) (w 0xed41d882d50036 0x21e24584aa8037 0x342059c0b90411 0x8c1d8801b071a)) (q (w 0x160848063000a 0x103200dc38d0761 0x1702031c53f0ace 0x5541f44005800a) (w 0x13042e940e78862 0x1b042fd85b081eb 0xd742c7825f0152 0x175c00d80f50bae))) (q (q (w 0x3ee002802301ea 0x174c07d84c70ba9 0x1608480050046 0x1b02011c0b901a5) (w 0xa5a07dc25f0152 0x3f618b83190596 0x32a004c0090146 0x32e197832b0096)) (q (w 0x4861c4837f0a7d 0x5861c4837f0a85 0x5961848339062d 0xf220b3c4bf0b95) (w 0x121424c4177857a 0x6560a084d4830f 0x111a0d0c57103f1 0x5761e5867902ba))))) (q (q (q (q (w 0x3b20d1c3110019 0x107c0ae41a580d2 0xb9421e415d877a 0xfe01f829e8363) (w 0xfa20dcc38b0765 0x11a425183e70c22 0x6fe1c383b08377 0x6020e1c4790d39)) (q (w 0x11434b4181848e 0x76e1c686ac808b 0xaaa100c2fb0769 0x80e198832f05ce) (w 0x8160fd86590275 0x86620a813507a5 0xf4211bc3ff0d35 0x1a8211cc3f10782))) (q (q (w 0x55c32f4255836a 0x11bc3548664855f 0xef422042c583ba 0xb7e19b862285b3) (w 0xec2172c0c90cc5 0xcba17ac35306fa 0xa418b43078672 0x78405e4029862a)) (q (w 0x34a05ec1ff03f2 0xc4608781e18136 0x2a412f80bd0635 0xe0623b8330817b) (w 0xb9e19782e70661 0x1aca183c46d060d 0xb2c18c438b83a6 0x9cc1c542cb862e)))) (q (q (q (w 0x1026184832a8753 0x103e195804b065d 0x10c623683090672 0x4e2024c0490661) (w 0x4443284417882e 0x121e186831688d3 0x120224ac19b0835 0x43c00d449d87ee)) (q (w 0xcae155832a8037 0x85a26ac2690435 0xad41d244df82a2 0x12d625a83a4856b) (w 0xcb419782a70345 0x6bc21e41a388ee 0x7160e28618835f 0x1392197c4790425))) (q (q (w 0xac09c44e588f2 0x13b61e0856089d7 0x13be18680a30121 0x7ba0f0c10303c1) (w 0xfcc27644f38aba 0x13d60aa867e89db 0x11e40aa827d0425 0x13fe30b832289ef)) (q (w 0x7ea283c05901b1 0x14742a2451188ca 0xfa417482a88a2b 0x6fe08481be8a2f) (w 0x1202290c1e30425 0xec2240c46f044e 0xafc1b24527870a 0x14ae08483b28a53)))))) (q (q (q (q (q (w 0x69c169844f0641 0x13d623c84f48643 0xdbe184833706dd 0xc1a110c2210589) (w 0x11ec17242c58612 0xc1e23c868c85cb 0xa42004c30d0011 0x7c2148c5430a66)) (q (w 0x30406a452f824a 0x14ce05a83228a63 0x175a0d4c1a90859 0xc8a216c38d070e) (w 0x9cc317453588a6 0x15f2062c0c5072e 0xfba082c1050216 0x1712085c4710cda))) (q (q (w 0xd142a242fb85f6 0x2ec1cb84fe88e3 0x2ec1c883228a6f 0x14f629e82a08a8b) (w 0xec22a5c4610635 0x12022a7c3b3057e 0x140c0a343fb87f6 0x14742ac455189c2)) (q (w 0xe92294c5290abb 0x17f410b43a58692 0x16c26984e68acf 0x5c400f816e89a7) (w 0x68c155832c89cf 0x12a416a84448347 0xdf42a1432d8842 0xa0c25c456f8706)))) (q (q (q (w 0x137e23c84de8ae3 0xc8a2bbc4830bfd 0x16de1cb857d8176 0xa82023c0470551) (w 0x1a12150c5430a76 0xcaa2ffc41f071a 0xcae23684310612 0x14f2308c4070c39)) (q (w 0x13ac1e8453d89c6 0xa5401644eb87a6 0xa541eb402d80ca 0x30e061832287af) (w 0x185e0c681910795 0xaaa024c04d0091 0x120c24d404d809a 0x140e27085028557))) (q (q (w 0x187230cc63d0895 0x12a2201c4030802 0x158a212c389084a 0xcf424c44dd89ba) (w 0x2fc271433d890a 0x62430e40b5816a 0xd4019825a817f 0x141427e41898182)) (q (w 0x158e05d80d284b7 0x101424c82bf0889 0x96e12d8146857f 0xf720c9c0a70325) (w 0x188e20f864f089a 0x1a121a0c34108b1 0x5ec291462f85ba 0x1a8c315452384ae))))) (q (q (q (q (w 0x55c1f546518c46 0x9e413e81828cbb 0x1996245867684f3 0x19b624582330959) (w 0x1782337c4750435 0x19de25e86758992 0x16cc2c8825f0d81 0x6de0db828c8cf3)) (q (w 0xfe4096841507a5 0x1a3602880d68cff 0xd1a34bc0bb03c1 0x5441974485890a) (w 0x1a8621184aa8d3b 0x7b21ddc3bb07dd 0x108c22346a3831e 0xfdc28b83ea8d4f))) (q (q (w 0x1aa633e83e88a2f 0x1ad60d581910a3d 0x60c0e4804702e1 0x15840da867d05d2) (w 0x118c10883f70bfa 0x11e237821703c6 0x1a0a0e4c0c101a5 0x44c1464683883e)) (q (w 0xf4c166841a8d87 0x1a9e08d86a68d8b 0x12aa24ec46b0939 0x77c27846c788a2) (w 0x1842278c1f903fe 0xb5c2234611880a 0xcc2a846cb8896 0x145e0a885168aa3)))) (q (q (q (w 0x137c10884b30bf9 0x1b3e1fb86cd82a2 0x1482100c1110401 0x145a0e2c1c5050e) (w 0xa6c31d428788de 0x634291446f853a 0x44432945178466 0x141e08885068a43)) (q (w 0x9da329c1b30421 0x1aa41f546d185e6 0x159e23c85668d53 0x1512073c47901cd) (w 0x11d42b845458606 0xcae19c832a8ae3 0x712367c2270d9d 0x10cc0dd41c58516))) (q (q (w 0x7c20ddc3c107e2 0xcc0a4428b83ae 0x1b4e08485628293 0xeca013c0270639) (w 0x5540c146d58642 0x19405380ec8daf 0x132436985be80cb 0x89c36780468da7)) (q (w 0x12c2b0404782a2 0xf32143c3f7050e 0x12f42d64015802a 0x16b608480d2879b) (w 0x84236cc2930571 0xb0422346dd8096 0x1b8626485be8dbf 0x15f2371c09b0b19))))))) (q (q (q (q (q (q (w 0xc7c19d86270602 0x1b8c2648093070a 0xbfa313c6d30dc2 0xc8c27f82dd0606) (w 0xb761c283270a42 0x13fe26286270b51 0xbcc15045218cee 0xecc2a780d7006a)) (q (w 0x10b405d85450666 0x17b41ec831f0212 0xa8625e852109fe 0xecc2a780350da1) (w 0xccc2a281bf01ae 0x17b605d8109070e 0x153c01a82d304ed 0x15140df80d70766))) (q (q (w 0x10b405d81090666 0x27424984bb063e 0xa8615085210da6 0xf3615084ff0799) (w 0x96012802100f5 0xe3e1c783030645 0x14b2061c3050185 0x43c0e444ff84f2)) (q (w 0xa3e14785548393 0xed2290c0890159 0x26405a435b86b6 0x5240b145558a0e) (w 0x1514294414982d2 0x2642f641638d2e 0x55c19745638ac6 0x14de20f85368bdb)))) (q (q (q (w 0xd92313c2f706b5 0x155417f43658aba 0xecc19082b105ba 0xe1408784190a9e) (w 0xc7c25e842c85bb 0xb7616e80d08643 0x34c06b805304ed 0x15c3574555816a)) (q (w 0x19c22aac5550abb 0x25435b467780ae 0x157405a80d301ae 0x34408786270562) (w 0xe141c1837d0926 0x16942498562816b 0x3ec1e6437d898e 0x193c06085a30b36))) (q (q (w 0x14a418184890646 0x124c36a83b10766 0xc7c25e81e70b4e 0xdf42c484c70b4a) (w 0xc7c25e81e70a9e 0x12a40d5842a83cf 0xa06227828106fb 0xd5417985550561)) (q (w 0x124c1d883b305ba 0xc0c2be40b5816a 0x34417982dd8a52 0x1b5416e40d18926) (w 0x124c1d883b301a2 0x2d619081e7016a 0x42405a83210a9d 0xec41aa863c816b))))) (q (q (q (q (w 0x9d425740d18766 0x27404b84e283cf 0xb4c1aa827685bb 0xecc1d8854f064e) (w 0x15bc17c835a84ef 0x135c274805b04ee 0x16e008809509b2 0x1514199829b0a51)) (q (w 0xecc1d8854f0d2e 0x58a13bc5a90926 0x153c25e85e90daa 0x9dc2d583b30762) (w 0x6720b1c3cd0926 0x4401a805b060a 0x35c0698323064e 0x19c4092801480b7))) (q (q (w 0x58e1c38162802b 0x58c0f480bb00b5 0xe1c24980b502b6 0x16e26485bf0212) (w 0xf5a05ac3050a65 0x9b42564163826e 0xba421d42778916 0xbe6055869e8537)) (q (w 0x34a026c04d0421 0xaa2078c0f101e6 0x85c21783290cf6 0x5c2079c3e907d6) (w 0xfba190c4e700c2 0x1a82191c3c10dae 0x1084257435b84ea 0x4406943838712)))) (q (q (q (w 0xdb418a401181ae 0xf7a1ebc2b90db2 0xf406b8033006a 0xf605482de8067) (w 0xb7e28785690821 0xf521efc2f70c99 0x6d42b3441187e2 0x10ae0be81550a5a)) (q (w 0x70221dc0050b3d 0xfc1ed444f8b02 0xd4c0c343db87ba 0xf61b8803c830f) (w 0xfac1f381b30879 0xc6619c83188367 0x154a1edc53b07b5 0x26c0ac43dd87fe))) (q (q (w 0x1a9c30e415984a2 0xd7c1ab824d04a6 0x135e1cd840e849b 0xa8c233834f0571) (w 0x87434f44e98782 0xc34121452983ba 0x94c24d453389de 0x1a1a2aac50f0c22)) (q (w 0x120c34d832d049a 0xd641da424d87fe 0x9e0158026876b 0xc62015c41307a1) (w 0xa8c33943198612 0xda415c441388ee 0x157a1b6c36d06d3 0x101c24f45638782)))))) (q (q (q (q (q (w 0xf04208425384a6 0xc340518316880f 0xacc15b83788823 0x584244864e86f3) (w 0x58629c853b0a36 0xca4215867d0acd 0x2b600380ac8857 0x155430883610931)) (q (w 0x14742ac827504de 0x1476241849f8562 0x1802172c2a705c9 0x14ee05c8273071a) (w 0x102623683390811 0xe34295455985c2 0x119410783348a57 0xad615982b4841f))) (q (q (w 0x1a121bec37d0959 0x183411984990d6a 0x1452256c4830be6 0xe02042c345010a) (w 0x31c10b4345854e 0x1a621c0c47b03ca 0x18dc162451586f6 0x6341e744318862)) (q (w 0xf3e08784ac831b 0xec2256c38d0d91 0x2b21e7c35d079e 0x98c26840ad8016) (w 0x15a614a80f889a3 0xce4014843102c9 0x6d421e457d8612 0x12e422f82128b03)))) (q (q (q (w 0x4c30d447588ea 0x136225cc671013a 0xd8a058c0b1016e 0x2421b1c367055a) (w 0x2460ee81f9041a 0x55427a81b50435 0x31c154420d88f2 0xfa410d82e906cf)) (q (w 0x119c120800b0abe 0x11e41e081dd061a 0x13d4051809089eb 0xc342338243047e) (w 0x2460ee83c108f2 0xf4c0cd80a303f9 0xf040aa8183026a 0x160211fc09103ba))) (q (q (w 0x7d425b83d3082a 0x86c10b84670306 0x774044808d041a 0xfa42af82e90122) (w 0x23623c83c1047e 0x4d41e9819b03f9 0x60c1b3820c8337 0xfa4174808d0336)) (q (w 0x2c048823f0abe 0x2e0ee83c108f2 0xc2c36c802b0571 0x12c10d824108ce) (w 0x60c0ee83e50552 0x11e41e080e70432 0x4dc006402b885e 0xc94006408d82ae))))) (q (q (q (q (w 0x2360ab808d0123 0xf04005802b07d6 0x4dc048402b88f2 0x2341f44091801a) (w 0x23623c800b0782 0x4d40cd831307a9 0x19f425b828308ce 0x157c025820d0436)) (q (w 0x7741e0809102ae 0xac04684790016 0x2c048402b811a 0xa9c32e400b8782) (w 0xac005808d88f2 0x33410b400b8782 0x77423c821d0cf6 0xcbc13e83e28057))) (q (q (w 0x77410e802b0c3e 0xae2005c00b07c2 0x15a40b1834b05a2 0xc6c1ba80e28057) (w 0x14cc274834f0526 0xac00680c709de 0xa8c184860b08ce 0xf0423c800b054e)) (q (w 0x954191400b83ba 0x1b0432c825907c6 0x2c0ee8479043a 0xadc21e402b8146) (w 0x4d435e40918922 0x6d4063c27907c6 0xf0423c815707de 0x55c0ee82c70016)))) (q (q (q (w 0x2ac294400b88f2 0x2e015800b001a 0xf42015c0c90385 0x105c20340cd8db2) (w 0xfc41e086d9019a 0x17cc0d58684819b 0x4d618784d681c7 0xb2063c27d018d)) (q (w 0xb8c2ac402d814e 0x58e04b828a826f 0x1ca079c47901e5 0x1ce03f807b035a) (w 0x1ee13c82230d39 0x18442aa83610d35 0x142c2ab82b10906 0x87413c82128337))) (q (q (w 0x8d41198206835b 0x11cc1cf840e8387 0x8360508486840f 0x174210bc22d0939) (w 0xb6c317421980b6 0xb5c16a86848437 0xa542a583d4845b 0x19fc0c142358266)) (q (w 0x6720f1c46303c6 0xaa40d940c38186 0x5060a085f88367 0x342079c15101e5) (w 0x67426c84e30ade 0x8fe0ee8630833b 0xaaa120c63d0769 0x112a121c40b0c2e))))))))) (q (q (q (q (q (q (q (q (w 0x2ec1934255857a 0x50e0a1820a84b3 0x82e367832909d9 0x9f605d83970a69) (w 0xa0e0c1848f09c9 0x1262145c01108dd 0xb061ac83af0582 0xccc05d80b50515)) (q (w 0x113a145c3870212 0x62e22284490316 0x16a2163c3e30b51 0xb0c32a426184c2) (w 0xb4602d85c88587 0x154216ac05b0b79 0xd1400642d784e2 0xb8e341864e85b7))) (q (q (w 0x170a0edc1db0b95 0xea42e54195832a 0xc3626585c485d3 0x16b2187c4b90c11) (w 0xa3c18e43138172 0x1812147c351092e 0x996132825106ba 0xb4c01a828b0a79)) (q (w 0xbd419983b30a9e 0x42400880d7070e 0xb4e02d85ea8517 0x83210ec21d0b51) (w 0x94415542f586e2 0xc9e26785c48647 0x1722197c0fb0b51 0x1be0378333898e)))) (q (q (q (w 0x7bc20681d509b9 0x4240d343458556 0x120c1a2824b0c3a 0xe242148684868b) (w 0xd3e17f852a8697 0x93c155818f03e5 0x13641a5854286c3 0x7cc0eb812509e6)) (q (w 0x15404f436783de 0x36406981a70afe 0x167202ac1010226 0x73c0e6857f0a0e) (w 0xd141a5834e839f 0x88c2ce85070aa6 0x1bc1238497051a 0x1634241805506c2))) (q (q (w 0x73c1ac835306ba 0x131c2e484c10b96 0x1562e283270b7e 0xd841a2834b00c5) (w 0x109c1d584a8839f 0x88c34e85c30066 0x73c1b3811f0b3a 0x7cc0e8845503aa)) (q (w 0xd8402a82ab03de 0x120c1a9835900de 0x131c2e484c10b96 0x15619385bf0b8a) (w 0x150401983850501 0x25c1e281eb08b2 0x1a7401985c2839f 0x73c0f681d108aa))))) (q (q (q (q (w 0xcec03586148067 0x8d40e8800d041a 0x17040c783f903da 0xd44155803300c6) (w 0x88c049835d0b1a 0xbc29f85730a86 0x4240d382b109c6 0x13042e5848300de)) (q (w 0x17242df835906a6 0xc342e28327098e 0xce02a8097013a 0x44c2bf80b70d19) (w 0x138c0198247051a 0x73408481a70562 0xd4c1ac806f0446 0x172c241835d0b1a))) (q (q (w 0x171426385c90982 0x25c04e83270b7e 0x1a3c271403380aa 0x4242ce81a70562) (w 0x15404e80970066 0xd4c26085cb0906 0x171426385c906b2 0x172a019c3270b7e)) (q (w 0x171425680558982 0xce01983270b7e 0x3ec2c684c103b5 0x131c2e480330b52) (w 0xce19385c50b7e 0x18e13782750c39 0x10f2037c54f06c9 0x101a07dc4cb097e)))) (q (q (q (w 0x4e41f883c10d8a 0x89c0f180f2831f 0x39e1e083f101ce 0x3ce0ab86dd055d) (w 0xae2023c287008d 0x24424681bb019a 0x5f41e0846b069a 0x246005818f02fe)) (q (w 0x10aa066c41b09d5 0xfec27680470416 0xfc41e0822702a2 0x39e07383fa831f) (w 0xabc32180910019 0xf0407d867d0566 0x24625f84c507e2 0x6d432f80f30551))) (q (q (w 0xce40488155086e 0x6ca048c2250d22 0x66409c82b3000e 0x11ac11c84070c7e) (w 0xd32079c3f10782 0x3415b817f0922 0xa540ab82a9019a 0x3cc1f483e70526)) (q (w 0xfc41e0846b0122 0x12fc26284cb0016 0x16bc11283f10c92 0x244073818e8123) (w 0xca402340918b5e 0x84c023c4630ac2 0x89c23586cd0966 0x3361fb848102a2)))))) (q (q (q (q (q (w 0x11ac10980470421 0xfdc2408151044e 0x54423581c4808f 0x65c144807c81cf) (w 0x4f411e84f081e7 0x3404480f30306 0x5bc0b8804300c2 0x6c40a880e709ce)) (q (w 0x118c26f858105de 0x11c0da867d0ac2 0x89c1fb8091019a 0xc84079807a8087) (w 0x54411380e702de 0xaa417582e1008e 0x12c1fb84810652 0x10c1f685670bfa))) (q (q (w 0x16bc1fb822702a2 0x154c049828e8087 0x532023c11f0af2 0x11c1b9406186a2) (w 0x1ee02d85b0808f 0xb6a023c3ff008d 0x336014808980d6 0x1ac04481e5060d)) (q (w 0x3ce029816881cf 0x167207dc2250b5d 0x55c22d41398086 0x12d2044c089001a) (w 0x22c01482110692 0xb1419882e701ce 0xce423583090c92 0x22e07d84cd0b5e)))) (q (q (q (w 0xf8a073c0050b51 0x4f60ee864109ee 0x4dc01282ed0811 0x44c1b583190546) (w 0xce41848029014e 0x47c2b5858d0afe 0x13142e4837304a2 0x4f42d485c50272)) (q (w 0x16bc07d808b00d6 0x1702012c0910b82 0x23c27f408b8122 0x3a40328067001a) (w 0xbc030811301da 0x24c04e809709b2 0x120c2f8850907ba 0x163425f85cb070a))) (q (q (w 0x93c12582510afe 0x17241b9856b048e 0x22c08f85bd0542 0x9407d85c50b5e) (w 0x186021859d03d2 0x341c286890441 0x172410280a30b96 0x16f402d81dd027a)) (q (w 0x9403084bf0b52 0x16bc021809101f6 0x16f2012c4cd0b7e 0x92021c5c9079a) (w 0xce418a40258996 0x8ac28840618612 0x3425080ab004e 0x12c415a40278822))))) (q (q (q (q (w 0x12403083ef052e 0x1c23583090812 0xe14356858c8093 0x12fc2e485cb0876) (w 0x1861f88217098a 0x22e07e84650409 0x2a4030c0610b7d 0x85c23f80490116)) (q (w 0x1261f88027000e 0x18420484bf0569 0xc5414b80fd0152 0x9c003804908c2) (w 0x11ac316400787e2 0xc740fa84068093 0x11ac003862c8117 0x1a4436c808a800f))) (q (q (w 0x16fc335843a8117 0xa9c152830b0116 0xc040038299004e 0x122045c025042e) (w 0x9c00382a700c2 0x133404583170152 0x1a0401240078b52 0x12fc2e584c50b92)) (q (w 0x177411b85d8804f 0x1a442e585c906a2 0x8ac26584c5097e 0x8dc2d24049899a) (w 0x9c02480050b42 0x12fc2e486910b96 0x85c11584cb098a 0x162d4800706a2)))) (q (q (q (w 0x164c087835d0a4d 0x12617d8584800f 0x16f2030c0a90b51 0x1600280270672) (w 0x9400283a902cd 0x93c351849a800b 0x9e12f85a8804b 0xa2a045c6d90629)) (q (w 0x16a2047c0b50176 0x2c40f040918342 0x23e1c3808e8147 0x112201ec03d0b51) (w 0x16a2054c4230236 0x7dc2d440fb8252 0x47e0fd85a881fb 0x16a2094c1f90b51))) (q (q (w 0x7f42d4413784ba 0x4f60ff85a88273 0x16a2052c0a50b51 0x8a42d440ab8156) (w 0x4be09785a8829b 0x16a20bfc21f0b51 0x77c2d4418f83ba 0x4c609885a88333)) (q (w 0x16a20d0c1e90461 0x195c2d441a784ce 0x1c603885a88363 0x16a20d9c6db0b51) (w 0x1af42d440838106 0x6ee16785a8836b 0x16a2004c0090b51 0x19e42d440bd817a))))))) (q (q (q (q (q (q (w 0x73e0f48520838b 0x16a20edc4110b51 0x2c2d441dd8c3e 0x31e06385a88017) (w 0x16a2056c1e90159 0x6b42d441df85f2 0x78611f85a8835b 0x18a021c1e90085)) (q (w 0x2fa031c3990726 0x111c19e82330236 0x1a1435582ab065a 0x147205fc483057e) (w 0x22a08dc3930732 0x150a045c3370612 0x27406784d90a9e 0x78e0e8811e819f))) (q (q (w 0x1732085c1990215 0x4142c141998a76 0x3d42eb4105820e 0x7a621f803281eb) (w 0x6fa038c06b00e1 0xe3433241bf86b2 0x6961ba81a483d7 0xddc131811300c9)) (q (w 0x7de051854283eb 0xee31c803b0c0d 0x18ea0c6c1910319 0x5cc2ce4145828a) (w 0x646013813c82e7 0x4a2063c0c700e1 0x4c42ce41f988c6 0x162c2fa85988263)))) (q (q (q (w 0x126330804883f7 0x4a20fec01b0b19 0x8cc04341ff88be 0x82e23d84d4840b) (w 0xcaa0a6c14d0b39 0x1174107420d800a 0x6b60c781ac841f 0x22210bc265079d)) (q (w 0x71c2ce408980d6 0x4ae095859c838f 0x167207dc0fb0b39 0x7342ce41cb8396) (w 0x87e1fc859c839b 0x1672110c3f30b39 0x88c2ce422787ea 0x17e02f859c8447))) (q (q (w 0x167202ec05d0b39 0x5fc2ce412f825e 0x52e0a5859c82ff 0x16720a9c1530b39) (w 0x4b42ce415182a2 0x4ce099859c825b 0x16720b5c16b0b39 0x5bc2ce414f829e)) (q (w 0x5b60b6859c82df 0x4ea0b8c1710b39 0x56c0d0413b82b6 0x6861a986b082b7) (w 0x5c2114c13107a9 0x5441f5422b839a 0x88c108423188f2 0x4c0f8423382a2))))) (q (q (q (q (w 0x3fa009c09d01aa 0x16b42ef84c30d16 0x3207fc5d50176 0x7e00f816b0702) (w 0x3fa0b5c2230455 0xedc03683fd05ca 0x5b403f8079025a 0x340a7805d02e2)) (q (w 0x3ac04980a101b6 0x9a41b8806501da 0x133c2fb827900ce 0x72c14681090bbe) (w 0x88c2cb8101048e 0x194083858680cb 0x544111869280cb 0x1e6111821280db))) (q (q (w 0x88c154804b0a59 0x1f2025c23104f2 0x642020c07f0082 0x384006407d80c2) (w 0x1fe0aa81570306 0x3b4074829500ce 0x24c18d83ef0afe 0x3dc06a83c1020e)) (q (w 0xd42e08479022a 0x170c2df858d0072 0x110412383510b5e 0xb0c155849909b2) (w 0x184414c8013037e 0x37c18084530c3a 0x151412c80b50c06 0x159405d86970b6e)))) (q (q (q (w 0x1a14210841d0d32 0x38c0bd84f90a12 0xe5c3328483048a 0x64093403585a2) (w 0xe6099816e8033 0x15dc34c82bf0235 0x132050c483083e 0x11ec184866305ce)) (q (w 0x29e0538430809b 0x8841e081330649 0x1c613f8070816b 0x18ca06dc029039d) (w 0x60409440df852a 0x1b1c35940e1862e 0xc2410140e384e6 0x544110856281d7))) (q (q (w 0x40636c80f881ff 0x4dc163814b0359 0xc5c16583688237 0x3ec0d8412d8c42) (w 0x52e097811e826f 0x5fc0a780c903c1 0x5fc0d381368193 0x55619f8340826f)) (q (w 0x34a0b8c2f30371 0x1a3426c417b861e 0x60e0e586c28303 0x51605981710289) (w 0x5c42a180b10301 0x43c31341818222 0x35c04b82d68323 0xe2c05c80b30022)))))) (q (q (q (q (q (w 0x2ce0e981090626 0x5f414286530ae1 0x110c14d820e834f 0x117c0d382110c4a) (w 0x6b636582fc834f 0x29605286a50271 0x136427182410a85 0x35c0698053012e)) (q (w 0x14e0d081710cee 0x14a0d8c3590af5 0x19dc0b881a1013e 0x111a029c1090362) (w 0x204104409f8c22 0x17c006408183b2 0x5fc0a5405d80ba 0x1c202fc06b031e))) (q (q (w 0x52e0c7811b0122 0x25c0d081b10289 0x2e418981090026 0x170c2d785c903a6) (w 0x130c25e85c50b7e 0x11cc0d382148373 0x1704099802c834f 0x60402782d90afe)) (q (w 0x5c406b81b10522 0x4242c680970342 0x170c2e482650b5a 0x2bc25e85c50b7e) (w 0x88c0d3806b001e 0x3e26181b904fe 0x52a016c27b0885 0x512099c14d08e6)))) (q (q (q (w 0x47c2c681d1012a 0xb642e0813100fa 0x6c400880930522 0x2e418981710342) (w 0x172408fc14d0212 0x17142df85c30b5e 0x3c26184bd0266 0xf6405985ae801f)) (q (w 0x51626185bf001e 0x19bc15381e50019 0x544239806b066a 0x606027816c8297) (w 0x3e41b5810501ad 0x13c02e801d0042 0xa0c0e3812b02da 0x118c2198435015e))) (q (q (w 0x52c1c084750422 0xc2413f822300da 0x130c0a2800f02a2 0x54c153810a803b) (w 0x2f407d812903f2 0x1f4013806106d6 0xb2010c14d0612 0x8407d81ff0866)) (q (w 0x3c03e802700c2 0x50a016c01d029a 0x25430e84d304e2 0x441008253075a) (w 0x189c06981a101ae 0x42405c817106ba 0xb425e85c90b1a 0xb62e285af0b7e))))) (q (q (q (q (w 0x78400680ab00bd 0x5440bf80c90702 0x81c209812c80bb 0x1740168309066e) (w 0x3e260800f003a 0x14c00ec4bd0b91 0x16fc2e2800f005b 0x6a404f405d8982)) (q (w 0x504138826b02be 0x138c14f86b90102 0x146c15885390ada 0x6840b880d70022) (w 0x5c0d880b90046 0x3c18f85c50946 0x130400e85af0212 0x8740ef8070803b))) (q (q (w 0x63c007831f01ce 0x130c2df805d003a 0x25c05b80ce801f 0x7608480d901ae) (w 0x1a4027804100e5 0x6842c6801d0226 0x72c25e85c904ca 0xae42e2804902e2)) (q (w 0xecc17883a30742 0x8e260800f06f6 0x1304011802d0b89 0x170c010858c8047) (w 0x172408f83b106ba 0x171409984bd0b5e 0x42401183a306f6 0x1712010c4c1001e)))) (q (q (q (w 0x17242a184bb05e6 0x1ab42ae83550162 0x20c049858d01a6 0xec41d983510202) (w 0x1b6415c82bb06f6 0x8c18f802101ce 0x3c1d183a10212 0x3e007839f0b7e)) (q (w 0x9a425381b70891 0x8e10285228043 0xb60e8820b0cd1 0x10621381e70c39) (w 0x1260f7851703e1 0x1760e780ad01d5 0x17202fc22107a5 0xc2419c81650052))) (q (q (w 0xc5a02ec46d000a 0xea42d7406981b6 0x171431585c280db 0x894035804d04d2) (w 0x15f41bd8029000a 0x1b4184833906a2 0x1362e381670996 0x1b61cd839d0115)) (q (w 0xa8c00681af0071 0x8c4046838107d2 0x88423d83c102a2 0x1c619c85c68073) (w 0x1741bc83a50419 0x1ce26285c680bb 0x170c2e285ff0b91 0x1cc25f85cb000a)))))))) (q (q (q (q (q (q (q (w 0x37c03540738b8e 0x17428a82c5014e 0x177400285db0bee 0x17841d485b30bc2) (w 0x1cc03884cd098a 0x8dc307405d8b8e 0x13342ee85e10bb2 0x171c039804d00ba)) (q (w 0x171c26585c7097e 0x5f421b804a809b 0x11e40a886a907d2 0x1a12025c3c10442) (w 0x17a02ec421072a 0x8841f4405f8782 0x1a32038c3c102a2 0x1d422740738222))) (q (q (w 0xf1c222844b0846 0x37424240758246 0x71c20d40818722 0x170a041c17307a6) (w 0x18d42e3408b800a 0x1be03783b0813f 0x142e885ff013d 0x175a002c04d0b8e)) (q (w 0x171c0268005097e 0x171a002c04d0b9a 0x1600285370116 0x171400281670b8d) (w 0x171c26585c7099a 0x10841c484a8800b 0x1c623c8070809b 0x22e2ca85930b16)))) (q (q (q (w 0x7c408b818101b1 0x12c1118038813f 0x12e10c85e68073 0x95a053c4c90ba9) (w 0x29a056c53f0a4a 0xdc406640b986de 0x2f61c083370612 0x16ea066c4c90bcd)) (q (w 0xaa067c5b1001e 0x5bc00f808d08c6 0x89c0e6822302d6 0x3c2e8401f82a2) (w 0x3c2ea408d8bd2 0x3342ed40d98bde 0x8b40d58612819b 0xb0434285f306a6))) (q (q (w 0x120c1c684ad0a56 0x1ee03d85b881b7 0x8ba06ec47108b1 0x60a00cc6450032) (w 0x22c2d7822309a2 0x128c23e81090832 0x148a045c269074e 0x74c00c81550cce)) (q (w 0x1074314857f0116 0x70422584470c7a 0x10fc16f812108d2 0x143c2a4850d000a) (w 0x142427d85050a26 0x22c17b852a8117 0x6b4225408b83d6 0x1b7c0c540eb85be))))) (q (q (q (q (w 0xab42a38459094a 0x70412d863901d6 0x49c08680030002 0x148c04d861b02f6) (w 0x15242a681d30032 0x13ec28285130a1e 0x13242f240018a12 0xe406640038bb2)) (q (w 0x128c21f85af0006 0x332000c08b0002 0x662d7800300e2 0x13f428083bf01b9) (w 0x1ae431c803b028e 0x122c0ea827704da 0x1c605c85be8077 0x6420e826f010d))) (q (q (w 0x604580010076 0xee211838d03cd 0x3fc00140878002 0x6421c867d0b5e) (w 0x40cf80870752 0x1862000c4a3087e 0x9240f740038806 0x484068401983aa)) (q (w 0x64400c850f0a1a 0x34a043c09b021e 0x13cc084808b816e 0x21c29181f3024a) (w 0x34600081eb0173 0x1cc164803700ed 0x704088820100a2 0x143c30e863d0006)))) (q (q (q (w 0x3da001c5050a26 0x2dc06b83430062 0xc1bf8109095a 0x7ac001c50d09c2) (w 0x1084068809d012e 0x75405c40318002 0xf14223403783de 0x146422c82010382)) (q (w 0xdfc090808506ca 0x75424581ed0952 0x25c04e83df0006 0xe0438023006e) (w 0x134234823b0315 0xc1c482f30706 0x14ba001c0010062 0x40c051801508aa))) (q (q (w 0x5604d80190a12 0x4940ea852303e5 0x1d406a40198a5e 0xf2405882bd01a6) (w 0xe4c284861d0806 0x7bc0f984550cd2 0xc600c84210a46 0x54427f81c7013d)) (q (w 0x34c05785af0446 0x16bc3708064806f 0xc40ea81ef006e 0x9541e44031802a) (w 0xd1a01bc61d0806 0x41c0e0803706c6 0x156c289808b01de 0x143c282850909b2)))))) (q (q (q (q (q (w 0x115422b81d503ae 0xc425384a50092 0x6621080150032 0x1732018c0710b91) (w 0x24c0184037814e 0xea406680190063 0x12a200cc0030002 0x7bc22884ab01e2)) (q (w 0x6401880150046 0x1112001c0010006 0x2b200ac40102ee 0x7bc297839903ee) (w 0x12bc00a80310002 0x9d4228844d0912 0x5e4211803b06b6 0x33a000c0010006))) (q (q (w 0x191c06c40038166 0xdc0078674802b 0x400a401981b2 0x5600f85ae8003) (w 0xea400a80330b61 0x400ac5c30b8a 0x7c00180188047 0x1714011808d01ea)) (q (w 0x10c02540018002 0x6000831f0007 0x163200cc00f05d1 0x14ac188866103ea) (w 0x16fc11980af00d6 0x16bc26482790066 0x640c2800f0b96 0x1e2000c0010b86)))) (q (q (q (w 0x42e4401984f2 0x14ec2df40018006 0x172c011c4c9003f 0xec0434031801e) (w 0x12241ad85088077 0x19dc069806f0162 0x4240f5838d02e2 0x13242df80330076)) (q (w 0x15240aa403b8b5e 0xa5c287802d0786 0x1ac1ad806700fe 0x122407680e9034a) (w 0x1984037811303ea 0x12b4295838d02e2 0xddc07c810903d6 0x24c04d858d04c6))) (q (q (w 0x16fc2e180010076 0xc42d780330992 0xee00785ca805b 0x15c281402d805a) (w 0x6f40b4814901e6 0x16bc019811902ea 0xc4000811902c6 0x600185c9005a)) (q (w 0x188c2a78161007d 0x4241c6817105c6 0x172c1d485af0066 0x16c00085bd001e) (w 0x1872000c5c90dc2 0xd6c12281b10342 0x36c08481eb02e2 0x16f2001c0010906))))) (q (q (q (q (w 0xe001802d8076 0xe001808f0001 0xbfc1b0805105b9 0x1a64020801d0562) (w 0x14ac0f581a106b2 0x109408484ad071a 0xb400080030906 0x4e30180128007)) (q (w 0xe000808f0005 0x16fa018c4c30b95 0x2f42c6403b864e 0xe411184db0646) (w 0x16f42e1865b0b5e 0xea42df843f0946 0x5600a80030002 0xafc12280630c9d))) (q (q (w 0xe6241841f0aee 0xc00080150076 0xd41be4015805a 0x86c2ba84e1053a) (w 0x4c012850f0a1a 0xc14137827504b2 0x16dc34a839708ae 0x16fa009c0bb0906)) (q (w 0x5400980258062 0x68a001c0030002 0x104c014806d00d2 0x17042e1835105ca) (w 0x11c01c85af02b2 0xcdc07283270752 0x400185bd0612 0x15dc01086988027)))) (q (q (q (w 0x4742e1815b048e 0x103c054847708f6 0x3404982f1005e 0xbd418b83b9048a) (w 0x11c2e0819300da 0x133c08a83710b8a 0xcdc18480130b1a 0x14001847d0b7a)) (q (w 0x72002c0010906 0xd4c11682ff00b2 0xe34295805306b2 0x14009c5bf095a) (w 0xea002c0030002 0x4c00283a7006a 0xb4001c0030002 0xe0018030800b))) (q (q (w 0x14001808f0b7d 0x107c07140018002 0x774022800c8007 0x8a416684950106) (w 0xf04110805f016a 0x40a6813108ee 0x16c011802c800b 0x2ac06340138b92)) (q (w 0x172400985af0366 0x10b432840138002 0x163c08780d3015e 0x6cc197821d0126) (w 0xccc2e9800b0096 0x128c2e4805b0026 0x14ec03d40158002 0x16c35d8013002a))))))) (q (q (q (q (q (q (w 0x4c01b80130b92 0x37a009c5c900b6 0xd5c04040158156 0x17ec2df401d8606) (w 0x1f2010c013005a 0x4a011c001029a 0xbe0108029811e 0x14c4104809303c5)) (q (w 0x5cc0b7804f027e 0x304098821f039a 0xbc2ee8001029a 0x8c2c6402f8042) (w 0x672011c0010262 0x26406b80950312 0x30408781910392 0x8401180358002))) (q (q (w 0x52010c5bf005e 0xc9c01040158002 0x1405085c28047 0x4c24985bd005a) (w 0xc4062843f074e 0xb2002c0210046 0x4d40064021832a 0x541b683d703b6)) (q (w 0x14ec2df83370826 0x4010830908ee 0x8601680050b7a 0x8e202835f0d35) (w 0x1712017c0c50041 0x30a01bc02f00aa 0xe1c2d680170022 0x1400080c10212)))) (q (q (q (w 0x9401b8021006a 0x41974005805e 0x1600285ae8023 0x5406340178022) (w 0x2842e840158002 0x17140058013002a 0x7f4016400b8002 0x562c6801306ba)) (q (w 0xb42df83370015 0x5c0f480150b7a 0x7424f400b800a 0x17401184830d2a) (w 0x1714014858d002b 0x2c009801703d2 0x2c0148025000a 0x2e00080fc800b))) (q (q (w 0x872009c0010251 0x409c40178002 0x86000813c803b 0x2aa011c00100c1) (w 0x40c740258002 0xbe00082608053 0x6ea01ac0010369 0x400440378002)) (q (w 0xe600080e68013 0x71201dc0010121 0x428f403f8002 0xf6000803c8083) (w 0x9a021c00103b9 0x40a640278002 0x11e000812e808b 0x4da024c00101f5))))) (q (q (q (q (w 0x4070404b8002 0x13e00080c8809b 0x292028c0010235 0x9c00940018002) (w 0x15637085c880a7 0xee021803b0019 0xea010c0470041 0xa423d804f00a2)) (q (w 0x14ec2d74047808a 0x940104047808e 0x8c029400d801a 0x36021800c8043) (w 0x1401c80470b7d 0x11e0cc80438b7e 0x13e251842d042d 0xbdc1aa83db0a85))) (q (q (w 0x107c325801b05e6 0x131c2e885d3077a 0x12c00682790bda 0x43c02785d5005e) (w 0x1142e780110b1e 0x16c400280290072 0x3602185cd008e 0xb4a00dc02b0075)) (q (w 0x16ba015c00d0666 0xe14356858d0022 0xae006802b003e 0x142da8011000d) (w 0x187413e8242800f 0x1afc0c3866d0582 0xcb42f986850356 0xbe1ff8483070a)))) (q (q (q (w 0x1a01cc2d10019 0xac006853b005e 0xcc2d940078072 0xfa006c007003e) (w 0x9342c88023003e 0x1c2ec8039001a 0x362678007800a 0x171200fc3a700a9)) (q (w 0xf4003400d801a 0xbe23280368057 0x400e81970275 0x6002802301da) (w 0x9c1b8802f0041 0xc006401d800a 0x7e00f80068007 0xe00280030b69))) (q (q (w 0x107c00183ff017d 0x1702001c01f001a 0xf42ca4021800a 0x9e0068007049a) (w 0x24065837b03f5 0x9340158309066e 0x9c23b80070946 0x7c0018021001a)) (q (w 0x940444003800a 0xcdc004804d0bc6 0x120c1d380a10612 0xc00680170052) (w 0x26002801f000e 0x5c014801b004d 0xaac12380bf083e 0x7c006800907fe)))))) (q (q (q (q (w 0x11400e40038006 0xbc0004009822a 0x163c08a80090003 0xaac1a88247049a) (w 0x173c1ff80070d36 0x1400f800d0006 0x142da80c50007 0x104161818c8037)) (q (w 0x1c1d3824d0336 0xffc24186a7065a 0xe3c0e1800d003e 0x341ff82ab0182) (w 0x162a00ec003003e 0x6c126801d0012 0x2600f800d000e 0x200ec01d0035))) (q (q (w 0x74126858b022a 0x1afc11b824706a2 0x3400380090036 0x164a000c005003e) (w 0x341d38011002a 0x400f8003000e 0x11e400c4003800a 0x53c02480230b2a)) (q (w 0xa401d800b0026 0x93405f841f0446 0xc1ff82ab048e 0x16000801f001a) (w 0x55c33d83bb0795 0xd423c803b022e 0xa40088595002e 0x412680bf083a)))) (q (w 0x1afc12383ff02ba 0x3400f80050006 0x1722001c5cb0003 0x3c16a802d011e) (w 0xc400085bf0006 0x2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2742109 : (runProg 5 (evenMask 217) (s2742109,get4 s2742109 0) p2742109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h52 h58 h59 h64 h79 h96 h100 h106 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742109 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1353,Z2765,(R u1 Z3 1)⟩,⟨(R u1 Z408 1),(R u96 Z1588 96),(R Z3102 u122 122),(R u1 Z408 1)⟩,⟨Z777,Z2064,Z3503,Z777⟩,⟨(R u85 Z1066 85),(R u15 Z2386 15),Z3908,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1424,Z2814,(R u65 Z65 65)⟩,⟨(R u106 Z492 106),(R (R Z1788 u33 33) u36 36),(R Z3209 u122 122),(R u106 Z492 106)⟩,⟨Z899,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3601,Z899⟩,⟨(R u21 Z1130 21),Z2420,Z4026,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1488 85),Z2869,(R u65 Z115 65)⟩,⟨(R u12 Z522 12),(R u37 Z1908 37),(R u128 (R u96 Z3299 96) 128),(R u12 Z522 12)⟩,⟨Z945,(R u37 Z2284 37),Z3663,Z945⟩,⟨(R Z1203 u32 32),(R u121 Z2516 121),(R (R Z4106 u36 36) u100 100),(R Z1203 u32 32)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u96 Z1539 96),(R u121 Z2942 121),(R (R Z189 u76 76) u100 100)⟩,⟨Z650,(R u101 Z1985 101),Z3325,Z650⟩,⟨Z1001,(R Z2351 u42 42),Z3774,Z1001⟩,⟨(R u121 Z1271 121),Z2630,Z4140,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2770,(R u65 Z21 65)⟩,⟨(R u65 Z434 65),(R u128 (R u96 Z1642 96) 128),(R u57 Z3117 57),(R u65 Z434 65)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u121 (R u106 Z2093 106) 121),Z3521,(R u15 (R u12 Z784 12) 15)⟩,⟨(R u21 Z1078 21),Z2390,Z3943,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1431 96),Z2826,(R u65 Z70 65)⟩,⟨(R u106 Z504 106),(R (R Z1813 u97 97) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u106 Z504 106)⟩,⟨Z920,Z2205,Z3609,Z920⟩,⟨(R u21 Z1142 21),Z2437,(R (R Z4038 u36 36) u100 100),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1506,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z128 65)⟩,⟨Z558,(R u37 Z1914 37),(R u128 (R u96 Z3306 96) 128),Z558⟩,⟨(R Z962 u17 17),(R u101 Z2304 101),Z3670,(R Z962 u17 17)⟩,⟨Z1221,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4112 u36 36) u100 100),Z1221⟩⟩,⟨⟨Z288,Z1553,(R u121 Z3026 121),Z288⟩,⟨Z720,(R u101 Z1996 101),Z3352,Z720⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u106 Z2356 106),Z3817,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1288,Z2642,Z4153,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1388,(R Z2778 u53 53),(R u1 Z37 1)⟩,⟨Z455,(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z3155 u117 117),Z455⟩,⟨(R u12 Z795 12),(R u121 Z2106 121),Z3545,(R u12 Z795 12)⟩,⟨(R u21 Z1085 21),(R u15 Z2395 15),Z3952,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1444 u76 76),Z2839,(R u1 Z89 1)⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u128 Z3245 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z924,Z2220,Z3633,Z924⟩,⟨(R u85 Z1166 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4055,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1519,(R u57 Z2925 57),(R u12 Z146 12)⟩,⟨(R u12 Z570 12),(R u101 Z1939 101),(R u128 Z3311 128),(R u12 Z570 12)⟩,⟨Z971,Z2329,Z3701,Z971⟩,⟨Z1235,(R Z2588 u122 122),Z4126,Z1235⟩⟩,⟨⟨(R Z323 u5 5),(R u15 Z1570 15),(R u121 Z3036 121),(R Z323 u5 5)⟩,⟨(R u15 Z734 15),Z2011,Z3386,(R u15 Z734 15)⟩,⟨Z1040,(R u106 Z2368 106),Z3823,Z1040⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2675,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1392,(R Z2802 u117 117),(R u1 Z43 1)⟩,⟨(R u12 Z470 12),Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z470 12)⟩,⟨Z894,(R (R u106 Z2167 106) u122 122),Z3550,Z894⟩,⟨(R u85 Z1109 85),(R u15 Z2402 15),Z3960,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1458 21),(R Z2854 u117 117),(R u1 Z101 1)⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3263,(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z930 u81 81),(R u106 Z2252 106),Z3644,(R Z930 u81 81)⟩,⟨Z1188,Z2483,Z4063,Z1188⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1527 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z158 12)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1962 37),Z3321,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R Z983 u81 81),Z2343,Z3746,(R Z983 u81 81)⟩,⟨(R u57 Z1251 57),Z2594,Z4133,(R u57 Z1251 57)⟩⟩,⟨⟨Z400,(R u96 Z1580 96),(R u121 Z3040 121),Z400⟩,⟨(R (R u15 Z747 15) u143 143),Z2026,Z3446,(R (R u15 Z747 15) u143 143)⟩,⟨(R u21 Z1050 21),Z2379,Z3866,(R u21 Z1050 21)⟩,⟨(R Z1337 u122 122),Z2686,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1358,Z2766,(R u1 Z5 1)⟩,⟨(R u1 Z411 1),Z1592,(R u57 Z3106 57),(R u1 Z411 1)⟩,⟨(R u15 (R u12 Z778 12) 15),(R u57 Z2076 57),Z3505,(R u15 (R u12 Z778 12) 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2387,Z3909,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1425 96),Z2815,(R u65 Z67 65)⟩,⟨(R u106 Z495 106),Z1808,Z3211,(R u106 Z495 106)⟩,⟨Z901,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3602,Z901⟩,⟨(R u21 Z1131 21),Z2425,Z4027,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1490 85),Z2875,(R u65 Z116 65)⟩,⟨Z528,(R u37 Z1910 37),(R u128 (R u96 Z3300 96) 128),Z528⟩,⟨Z953,(R u37 Z2285 37),Z3665,Z953⟩,⟨(R Z1206 u32 32),Z2541,(R (R Z4107 u36 36) u100 100),(R Z1206 u32 32)⟩⟩,⟨⟨(R Z272 u5 5),(R u96 Z1542 96),(R u121 Z2943 121),(R Z272 u5 5)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1986 101),Z3327,(R (R Z668 u69 69) u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2352 u42 42),Z3810,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),Z2636,Z4141,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2771,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u128 (R u96 Z1650 96) 128),(R u57 Z3118 57),(R u65 Z440 65)⟩,⟨(R u15 Z786 15),(R u121 (R u106 Z2096 106) 121),Z3522,(R u15 Z786 15)⟩,⟨(R u21 Z1080 21),(R u15 Z2391 15),Z3945,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1433 96),(R Z2829 u53 53),(R u65 Z71 65)⟩,⟨(R u106 Z505 106),(R (R Z1814 u97 97) u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u106 Z505 106)⟩,⟨Z921,Z2217,Z3610,Z921⟩,⟨(R u21 Z1144 21),Z2439,Z4043,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1507,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z129 65)⟩,⟨(R (R Z559 u76 76) u79 79),(R u101 Z1936 101),(R u128 (R u96 Z3308 96) 128),(R (R Z559 u76 76) u79 79)⟩,⟨Z967,(R u101 Z2310 101),Z3689,Z967⟩,⟨(R u96 Z1225 96),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z4113 u36 36) u100 100),(R u96 Z1225 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u15 Z1565 15),(R u121 Z3027 121),(R Z296 u69 69)⟩,⟨Z721,(R u101 Z1997 101),Z3376,Z721⟩,⟨Z1029,(R u106 Z2362 106),Z3818,Z1029⟩,⟨Z1296,Z2644,Z4163,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1389,Z2791,(R u1 Z38 1)⟩,⟨Z459,(R u106 Z1755 106),Z3158,Z459⟩,⟨(R u96 Z817 96),(R u106 Z2152 106),Z3546,(R u96 Z817 96)⟩,⟨(R u85 Z1104 85),(R u15 Z2398 15),Z3953,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),Z2849,(R u1 Z91 1)⟩,⟨(R u12 Z515 12),(R u101 Z1889 101),(R u128 Z3246 128),(R u12 Z515 12)⟩,⟨Z925,Z2221,Z3635,Z925⟩,⟨(R u85 Z1168 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4056,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1520,(R u57 Z2926 57),(R u12 Z149 12)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 Z1959 37),Z3317,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z972,Z2332,Z3703,Z972⟩,⟨(R u57 Z1239 57),(R Z2589 u122 122),Z4129,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u15 Z1572 15),(R u121 Z3037 121),(R (R Z352 u69 69) u79 79)⟩,⟨(R u15 Z743 15),Z2019,Z3412,(R u15 Z743 15)⟩,⟨Z1041,(R u106 Z2372 106),Z3824,Z1041⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2677,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1393,(R Z2803 u117 117),(R u1 Z44 1)⟩,⟨(R u12 Z471 12),Z1782,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u12 Z471 12)⟩,⟨Z896,(R (R u106 Z2168 106) u122 122),Z3553,Z896⟩,⟨(R u85 Z1111 85),Z2409,Z4018,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1462 21),(R Z2855 u117 117),(R u1 Z102 1)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1905,(R u128 Z3292 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z932 u81 81),(R (R Z2274 u76 76) u100 100),Z3645,(R Z932 u81 81)⟩,⟨Z1189,Z2488,Z4064,Z1189⟩⟩,⟨⟨(R Z164 u36 36),Z1532,(R u121 Z2937 121),(R Z164 u36 36)⟩,⟨Z618,(R u37 Z1969 37),Z3322,Z618⟩,⟨Z989,Z2344,Z3749,Z989⟩,⟨(R Z1256 u17 17),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4134,(R Z1256 u17 17)⟩⟩,⟨⟨Z401,(R u96 Z1583 96),(R u121 Z3041 121),Z401⟩,⟨(R (R u15 Z748 15) u143 143),Z2031,Z3491,(R (R u15 Z748 15) u143 143)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2382,Z3868,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1338 u122 122),Z2688,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2767,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z415 1),Z1597,(R u57 Z3111 57),(R u1 Z415 1)⟩,⟨(R u15 Z781 15),(R u57 Z2080 57),Z3517,(R u15 Z781 15)⟩,⟨Z1076,Z2388,Z3914,Z1076⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1427 96),Z2823,(R u65 Z68 65)⟩,⟨Z502,Z1810,Z3226,Z502⟩,⟨Z903,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3603,Z903⟩,⟨(R u21 Z1132 21),(R Z2432 u79 79),Z4030,(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1493 85),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z117 65)⟩,⟨(R u15 Z531 15),(R u37 Z1911 37),(R u128 (R u96 Z3303 96) 128),(R u15 Z531 15)⟩,⟨Z956,(R u37 Z2287 37),Z3666,Z956⟩,⟨(R u96 Z1213 96),Z2548,(R (R Z4110 u36 36) u100 100),(R u96 Z1213 96)⟩⟩,⟨⟨Z284,Z1543,(R u121 Z2944 121),Z284⟩,⟨Z671,(R u101 Z1987 101),Z3328,Z671⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2354 u42 42),Z3811,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),Z2639,Z4146,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1375,(R Z2776 u53 53),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z441 65),(R u96 Z1653 96),(R u121 Z3143 121),(R u65 Z441 65)⟩,⟨(R u12 Z788 12),(R u121 (R u106 Z2100 106) 121),Z3524,(R u12 Z788 12)⟩,⟨(R u21 Z1081 21),(R u15 Z2392 15),(R (R Z3949 u36 36) u100 100),(R u21 Z1081 21)⟩⟩,⟨⟨Z87,Z1435,(R Z2832 u53 53),Z87⟩,⟨(R Z506 u76 76),(R u37 Z1875 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z506 u76 76)⟩,⟨Z922,Z2218,Z3613,Z922⟩,⟨(R u85 Z1158 85),Z2450,Z4049,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1510,(R u57 Z2923 57),(R u65 Z130 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R u101 Z1937 101),(R u128 (R u96 Z3309 96) 128),(R (R Z560 u76 76) u79 79)⟩,⟨Z969,(R u101 Z2316 101),Z3696,Z969⟩,⟨(R u96 Z1226 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4124,(R u96 Z1226 96)⟩⟩,⟨⟨Z300,Z1566,(R u121 Z3028 121),Z300⟩,⟨Z723,(R u101 Z1999 101),Z3382,Z723⟩,⟨Z1036,(R u106 Z2366 106),Z3820,Z1036⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2645,Z4164,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1390,Z2792,(R u1 Z39 1)⟩,⟨(R u12 Z460 12),(R u106 Z1758 106),Z3166,(R u12 Z460 12)⟩,⟨(R u96 Z819 96),(R (R u106 Z2164 106) u122 122),Z3547,(R u96 Z819 96)⟩,⟨(R u85 Z1107 85),Z2399,Z3954,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1452 21),Z2850,(R u1 Z92 1)⟩,⟨(R u12 Z516 12),(R u101 Z1891 101),(R u128 Z3247 128),(R u12 Z516 12)⟩,⟨Z927,Z2222,Z3637,Z927⟩,⟨(R u85 Z1170 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4057,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1521 u32 32),(R u57 Z2927 57),(R u12 Z152 12)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1960 37),Z3318,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z980,Z2333,Z3706,Z980⟩,⟨(R u57 Z1242 57),(R Z2591 u122 122),Z4131,(R u57 Z1242 57)⟩⟩,⟨⟨Z370,(R u15 Z1573 15),(R u121 Z3038 121),Z370⟩,⟨(R (R u15 Z745 15) u143 143),Z2020,Z3415,(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1044 21),(R u106 Z2373 106),Z3825,(R u21 Z1044 21)⟩,⟨Z1328,Z2680,Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1421 96),Z2806,(R u65 Z63 65)⟩,⟨(R u12 Z473 12),Z1785,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u12 Z473 12)⟩,⟨Z897,(R (R u106 Z2169 106) u122 122),Z3557,Z897⟩,⟨(R u85 Z1112 85),Z2413,(R (R Z4022 u36 36) u100 100),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),(R Z2856 u117 117),(R u1 Z103 1)⟩,⟨(R u12 Z520 12),(R u37 Z1906 37),(R u128 (R u96 Z3294 96) 128),(R u12 Z520 12)⟩,⟨(R Z934 u81 81),(R u37 Z2278 37),Z3651,(R Z934 u81 81)⟩,⟨Z1195,(R u57 Z2490 57),(R (R Z4104 u36 36) u100 100),Z1195⟩⟩,⟨⟨Z173,(R u96 Z1537 96),(R u121 Z2938 121),Z173⟩,⟨(R u15 Z622 15),(R u37 Z1970 37),Z3323,(R u15 Z622 15)⟩,⟨Z990,Z2345,Z3756,Z990⟩,⟨(R u121 Z1265 121),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4137,(R u121 Z1265 121)⟩⟩,⟨⟨Z403,(R u96 Z1584 96),Z3052,Z403⟩,⟨(R (R u15 Z749 15) u143 143),(R Z2033 u36 36),Z3500,(R (R u15 Z749 15) u143 143)⟩,⟨(R u85 Z1060 85),Z2383,Z3896,(R u85 Z1060 85)⟩,⟨(R Z1339 u122 122),(R Z2694 u100 100),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2768,(R u65 Z19 65)⟩,⟨(R u1 Z421 1),(R u128 (R u96 Z1641 96) 128),(R u57 Z3112 57),(R u1 Z421 1)⟩,⟨(R u15 (R u12 Z782 12) 15),(R (R Z2086 u33 33) u42 42),Z3519,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u21 Z1077 21),(R u15 Z2389 15),Z3916,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1429,Z2824,(R u65 Z69 65)⟩,⟨(R u106 Z503 106),Z1811,Z3231,(R u106 Z503 106)⟩,⟨(R Z906 u17 17),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3604,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2435,Z4033,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1500,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z118 65)⟩,⟨Z554,(R u37 Z1913 37),(R u128 (R u96 Z3305 96) 128),Z554⟩,⟨(R Z959 u17 17),(R Z2299 u173 173),Z3668,(R Z959 u17 17)⟩,⟨(R u96 Z1219 96),Z2560,(R (R Z4111 u36 36) u100 100),(R u96 Z1219 96)⟩⟩,⟨⟨Z287,Z1544,(R (R u121 Z2945 121) u122 122),Z287⟩,⟨Z678,(R u101 Z1995 101),Z3351,Z678⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2355 u42 42),Z3816,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R Z1282 u81 81),Z2641,Z4152,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z35,Z1381,(R Z2777 u53 53),Z35⟩,⟨(R u65 Z443 65),Z1712,(R u121 Z3144 121),(R u65 Z443 65)⟩,⟨(R u12 Z790 12),(R u121 Z2102 121),Z3525,(R u12 Z790 12)⟩,⟨(R u21 Z1083 21),Z2394,Z3951,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,(R u96 Z1438 96),Z2838,Z88⟩,⟨Z512,(R u37 Z1879 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z512⟩,⟨Z923,Z2219,Z3632,Z923⟩,⟨(R u85 Z1159 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4053 u36 36) u100 100),(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1518,(R u57 Z2924 57),Z141⟩,⟨(R u12 Z566 12),(R u101 Z1938 101),(R u128 (R u96 Z3310 96) 128),(R u12 Z566 12)⟩,⟨Z970,(R u101 Z2322 101),Z3697,Z970⟩,⟨(R u96 Z1228 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4125,(R u96 Z1228 96)⟩⟩,⟨⟨(R u15 Z309 15),(R u15 Z1569 15),(R u121 Z3029 121),(R u15 Z309 15)⟩,⟨(R u15 Z727 15),(R u101 Z2000 101),Z3385,(R u15 Z727 15)⟩,⟨Z1037,(R u106 Z2367 106),Z3821,Z1037⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2646,Z4167,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1391,Z2798,(R u1 Z40 1)⟩,⟨(R u12 Z462 12),(R (R Z1761 u97 97) u100 100),Z3178,(R u12 Z462 12)⟩,⟨Z883,(R (R u106 Z2166 106) u122 122),Z3548,Z883⟩,⟨(R u85 Z1108 85),(R u15 Z2401 15),Z3959,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1456 21),Z2851,(R u1 Z99 1)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u101 Z1895 101),Z3252,(R u15 (R u12 Z517 12) 15)⟩,⟨Z929,(R u106 Z2250 106),Z3641,Z929⟩,⟨Z1182,(R u128 Z2478 128),Z4061,Z1182⟩⟩,⟨⟨(R u12 Z155 12),(R Z1524 u32 32),(R u57 Z2928 57),(R u12 Z155 12)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1961 37),Z3319,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z982,Z2339,Z3742,Z982⟩,⟨(R u57 Z1245 57),(R Z2592 u122 122),Z4132,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z375 u136 136),(R Z1575 u32 32),(R u121 Z3039 121),(R Z375 u136 136)⟩,⟨(R (R u15 Z746 15) u143 143),Z2025,Z3417,(R (R u15 Z746 15) u143 143)⟩,⟨(R u21 Z1046 21),(R u106 Z2374 106),Z3854,(R u21 Z1046 21)⟩,⟨(R Z1336 u122 122),Z2682,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1422,Z2811,(R u65 Z64 65)⟩,⟨(R Z484 u42 42),(R (R Z1787 u33 33) u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z484 u42 42)⟩,⟨Z898,Z2170,Z3598,Z898⟩,⟨Z1129,Z2414,Z4024,Z1129⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),Z2859,(R u1 Z104 1)⟩,⟨(R u12 Z521 12),(R u37 Z1907 37),(R u128 (R u96 Z3297 96) 128),(R u12 Z521 12)⟩,⟨Z936,(R u37 Z2281 37),Z3661,Z936⟩,⟨Z1201,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4105 u36 36) u100 100),Z1201⟩⟩,⟨⟨Z179,(R u96 Z1538 96),(R u121 Z2941 121),Z179⟩,⟨(R Z643 u5 5),(R u37 Z1972 37),Z3324,(R Z643 u5 5)⟩,⟨Z995,Z2349,Z3767,Z995⟩,⟨(R u121 Z1268 121),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4139,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,(R u96 Z1586 96),(R u128 Z3096 128),Z405⟩,⟨(R (R u15 Z750 15) u143 143),(R Z2034 u36 36),Z3501,(R (R u15 Z750 15) u143 143)⟩,⟨(R u85 Z1062 85),Z2385,(R (R Z3906 u36 36) u100 100),(R u85 Z1062 85)⟩,⟨(R Z1340 u122 122),Z2764,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2742109 ok2742109)
