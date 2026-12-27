import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (lf 8412490009117514285188) (lf 128106595131529) (lf 132507057627309)) (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 62128917192721) (lf 1859795)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 1482905) (lf 1794205) (lf 3227907)) (node (node (lf 10537312397) (lf 126458870415456) (lf 10537312397) (lf 10537312397)) (lf 2105505) (lf 1062977070777794724) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 1794243) (lf 110620845065368920025317422)) (node (node (lf 24740957921293) (lf 10469269532) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 132505178546321) (lf 17114816731)) (node (node (lf 5838675991) (lf 125356405981236) (lf 5838675991) (lf 5838675991)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3522833)) (node (node (lf 53328528777233) (lf 131956831289446) (lf 53328528777233) (lf 53328528777233)) (lf 11953940561512599404548) (lf 132506789404901) (lf 3309887))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 927837190414786694) (lf 139648446742556) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 1728661) (lf 69826438225983)) (node (node (lf 1261025489527685140) (lf 15435874371) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12685107381) (lf 140202699579599) (lf 3391773)) (node (node (lf 15100813469) (lf 17047683198) (lf 15100813469) (lf 15100813469)) (lf 56630687948871) (lf 136905372803273) (lf 3539273))) (node (node (node (lf 13745036271623) (lf 10939924496) (lf 13745036271623) (lf 13745036271623)) (lf 90673421238059478307602444) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125476) (lf 999917328870719638) (lf 17249067257)) (node (node (lf 12550627475) (lf 13422649416) (lf 12550627475) (lf 12550627475)) (lf 1432213954964701230) (lf 6913040483) (lf 3506473)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 2056427) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 8560226109437932765320) (lf 9298240007368016167116)) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 114912858284177) (lf 17249018089)) (node (node (lf 10537345173) (lf 126455112319016) (lf 10537345173) (lf 10537345173)) (lf 1384601) (lf 16980385997) (lf 3326211)) (node (node (lf 12819112087) (lf 16644833376) (lf 12819112087) (lf 12819112087)) (lf 581699) (lf 1612349146651181126) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508196) (lf 5436448837) (lf 132507192058063)) (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 8855378520966094717072) (lf 68727732019261)) (node (node (lf 118207768879251) (lf 131953475846196) (lf 118207768879251) (lf 118207768879251)) (lf 16845856923) (lf 123710025195735) (lf 3178773)) (node (node (lf 10805813401) (lf 16107044971) (lf 10805813401) (lf 10805813401)) (lf 13490495621) (lf 136905372803303) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 7449731143) (lf 62129722499121)) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 52232641470535) (lf 1720444884026638398)) (node (node (lf 10268893333) (lf 16107044931) (lf 10268893333) (lf 10268893333)) (lf 12685058221) (lf 9371954918371161194702) (lf 3277089)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 8855486620552901755048) (lf 3260747))) (node (node (node (lf 40134925950983) (lf 13087408144) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 14161240211) (lf 1925283) (lf 14161240211) (lf 14161240211)) (lf 1387141674136010772) (lf 8255135771) (lf 141304224751857)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 1876069) (lf 3244331)) (node (lf 55528357404677) (lf 40136939708425) (lf 62129722662957) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 6912598055) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 123709085556937) (lf 8389615707)) (node (node (lf 12147990677) (lf 16644374568) (lf 12147990677) (lf 12147990677)) (lf 136351522816152) (lf 2072733) (lf 3482023)) (node (node (lf 999887088542466190) (lf 15301697636) (lf 999887088542466190) (lf 999887088542466190)) (lf 1630403) (lf 131407277777095) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (lf 11879653543) (lf 14027432133) (lf 132507191861423)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702673) (lf 5839151123) (lf 1711436586065690684)) (node (node (lf 14429642899) (lf 13422362691) (lf 14429642899) (lf 14429642899)) (lf 68723570860085) (lf 140202833862871) (lf 3424537)) (node (node (lf 1319065) (lf 16912449643) (lf 1319065) (lf 1319065)) (lf 8412634141899923931268) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 100949364644900102929432590) (lf 13577312605488510795824)) (node (node (lf 7674638256168252850316) (lf 13422362659) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 483379) (lf 1540282755446358086) (lf 1153061709118423230)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 16980091053) (lf 1585320401457250336) (lf 3309861)) (node (lf 811043) (lf 127008023060679) (lf 1925227) (lf 3490125))) (node (node (node (lf 40134925950981) (lf 126453501706256) (lf 40134925950981) (lf 40134925950981)) (lf 12684992653) (lf 53331750395977) (lf 1007667)) (node (node (lf 29138736029715) (lf 2031779) (lf 29138736029715) (lf 29138736029715)) (lf 12148056213) (lf 2056411) (lf 141303956250849)) (node (node (lf 33537319477269) (lf 126458199326806) (lf 33537319477269) (lf 33537319477269)) (lf 1564861) (lf 1603336999258325028) (lf 3391789)) (node (lf 125905692598437) (lf 12101424440460528091144) (lf 68726792429645) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 1925325) (lf 69826572574799)) (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 12819226767) (lf 123709085556881) (lf 8255135803)) (node (node (lf 1677910035) (lf 13087703092) (lf 1677910035) (lf 1677910035)) (lf 8254890043) (lf 69825498701915) (lf 3178761)) (node (node (lf 999903581216882830) (lf 138553766936676) (lf 999903581216882830) (lf 999903581216882830)) (lf 55530505183301) (lf 1071984270166999206) (lf 3178813))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 483375) (lf 1679557) (lf 140203773255855)) (node (node (lf 13892722831) (lf 15771861020) (lf 13892722831) (lf 13892722831)) (lf 97318390276241) (lf 1728659) (lf 16980484285)) (node (node (lf 18143619768341) (lf 15033172035) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810909) (lf 17114603743) (lf 3244315)) (node (node (lf 1843361) (lf 16644964464) (lf 1843361) (lf 1843361)) (lf 43435608825863) (lf 132506789388457) (lf 3408201))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 14027448463) (lf 132507192107185)) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 122060220809414) (lf 141304359002353)) (node (node (lf 1270064576834265106) (lf 117661166649416) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 9298010295745849426076) (lf 193520556703776) (lf 3375401)) (node (lf 1859747) (lf 118211393151111) (lf 1007723) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 138548129792016) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 53331750395921) (lf 1666398938913718322)) (node (node (lf 29138736029701) (lf 17046986878) (lf 29138736029701) (lf 29138736029701)) (lf 170428463464470) (lf 1843419) (lf 9482770506747171700960)) (node (node (lf 88521223397525) (lf 16644751446) (lf 88521223397525) (lf 88521223397525)) (lf 17248542881) (lf 1062977070778040516) (lf 3309873)) (node (lf 125905692565637) (lf 128106595147973) (lf 139104396091621) (lf 3228003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 128107132035209) (lf 139104127590605)) (node (node (lf 110510650499207) (lf 92369177608216) (lf 110510650499207) (lf 110510650499207)) (lf 3154436111) (lf 101553901283135817486237712) (lf 1859763)) (node (node (lf 10537312403) (lf 117659019165736) (lf 10537312403) (lf 10537312403)) (lf 2039989) (lf 1843405) (lf 3252619)) (node (node (lf 12684861581) (lf 15033262176) (lf 12684861581) (lf 12684861581)) (lf 1153025970829394080) (lf 1892455) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 1925339) (lf 110621361578709332567638062)) (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 132506252353681) (lf 17114816699)) (node (node (lf 5838659603) (lf 126455917625396) (lf 5838659603) (lf 5838659603)) (lf 12819341499) (lf 69825364418639) (lf 3358995)) (node (node (lf 53328528744465) (lf 16644882534) (lf 53328528744465) (lf 53328528744465)) (lf 13758963909) (lf 136904835916005) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 1695823) (lf 1974385)) (node (node (lf 1187857) (lf 11274616867) (lf 1187857) (lf 1187857)) (lf 16174686377) (lf 1613973) (lf 1720444884832075870)) (node (node (lf 1261021641035644936) (lf 15436636262) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107357) (lf 14967038159) (lf 3490077)) (node (node (lf 10805780625) (lf 139654889193596) (lf 10805780625) (lf 10805780625)) (lf 56630687883271) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 40133315338247) (lf 92368640737296) (lf 40133315338247) (lf 40133315338247)) (lf 11879686309) (lf 14966972559) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 1794139) (lf 141304358904033)) (node (node (lf 14698111123) (lf 15772221512) (lf 14698111123) (lf 14698111123)) (lf 1564859) (lf 106993846205060452603936802) (lf 3522857)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 1941613) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 2751782919) (lf 1044945627757707400) (lf 8855504637150434525356)) (node (node (lf 92918464454789) (lf 109961363914776) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122137102) (lf 132506252353743) (lf 17181909224)) (node (node (lf 10268876933) (lf 11275165736) (lf 10268876933) (lf 10268876933)) (lf 2039977) (lf 15101173917) (lf 3350935)) (node (node (lf 12819062935) (lf 138553498501216) (lf 12819062935) (lf 12819062935)) (lf 680003) (lf 1612349146651181094) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (lf 1333088032240467976) (lf 7315529805) (lf 132507192058031)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 11215841098488869093392) (lf 8855446076609906966672) (lf 208915598884972)) (node (node (lf 10268893319) (lf 16644472884) (lf 10268893319) (lf 10268893319)) (lf 9224227824150620029082) (lf 140202833862875) (lf 3277077)) (node (node (lf 10805813393) (lf 16108052592) (lf 10805813393) (lf 10805813393)) (lf 125907571875973) (lf 132506789404873) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 5302181903) (lf 1657386792662171728)) (node (node (lf 6493974569610265067656) (lf 1597475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 434227) (lf 52232641470487) (lf 14093884496544365527102)) (node (node (lf 10268893321) (lf 16107724912) (lf 10268893321) (lf 10268893321)) (lf 12685058205) (lf 1843297) (lf 3293473)) (node (lf 303139) (lf 118211393167559) (lf 9150634525732254580904) (lf 3293515))) (node (node (node (lf 22541129293829) (lf 109960827043856) (lf 22541129293829) (lf 22541129293829)) (lf 12684992677) (lf 53331750412361) (lf 9445818463007429755056)) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170917) (lf 12765696389844703002650) (lf 17249050873)) (node (node (lf 18143888236565) (lf 139651399532616) (lf 18143888236565) (lf 18143888236565)) (lf 2089151) (lf 59930162274341) (lf 3260715)) (node (lf 55528894275589) (lf 44535120437257) (lf 68727060930637) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 6912532487) (lf 1695949) (lf 69826572574823)) (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 132505178579145) (lf 8389615675)) (node (node (lf 12147925125) (lf 138549740404776) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 1135030266031079580) (lf 3514795)) (node (node (lf 999903581619568790) (lf 15772450916) (lf 999903581619568790) (lf 999903581619568790)) (lf 1728707) (lf 128108608413863) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3473779) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 1712333) (lf 140203773452495)) (node (node (lf 1171471) (lf 125354795368476) (lf 1171471) (lf 1171471)) (lf 16174686383) (lf 6107586579) (lf 208915598770236)) (node (node (lf 14429642887) (lf 13423370312) (lf 14429642887) (lf 14429642887)) (lf 68723570860061) (lf 15101321431) (lf 3473689)) (node (node (lf 15100813465) (lf 16913358972) (lf 15100813465) (lf 15100813465)) (lf 1630279) (lf 128108608430249) (lf 3293511))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 14027448519) (lf 1657386792661942320)) (node (node (lf 7674638256168252850312) (lf 13423108168) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 417811) (lf 1540282755446358038) (lf 1153061708313116862)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 193520556818464) (lf 3211559)) (node (lf 1351843) (lf 118210990497927) (lf 893035) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 15771762704) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 62127843418185) (lf 811091)) (node (node (lf 29139004465171) (lf 16912449571) (lf 29139004465171) (lf 29139004465171)) (lf 846776247694688404) (lf 1794203) (lf 17249018097)) (node (node (lf 33537050976269) (lf 14362173526) (lf 33537050976269) (lf 33537050976269)) (lf 1564849) (lf 13134568224772871192612) (lf 3457327)) (node (lf 125906229469349) (lf 1477220814650114056) (lf 68726792429613) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (lf 783718705347707014) (lf 1695939) (lf 69826572574767)) (node (node (lf 6198790635083801870468) (lf 16644243480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 132505178579089) (lf 17114833147)) (node (node (lf 47830433718291) (lf 109963242962996) (lf 47830433718291) (lf 47830433718291)) (lf 4228341787) (lf 53332690001999) (lf 3227913)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 42336097181701) (lf 1044962122311188646) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 15906480325) (lf 9372026984762366017710)) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (lf 11879686289) (lf 14698602707) (lf 1153060609606910140)) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (lf 68723570745373) (lf 140202699612375) (lf 3277083)) (node (node (lf 88521223381137) (lf 138554572243056) (lf 88521223381137) (lf 88521223381137)) (lf 56630687899719) (lf 136904835899593) (lf 3424585))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 14966972615) (lf 141303419363537)) (node (node (lf 82814444134824463330082835) (lf 15033720928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837768498751226002) (lf 122060220809366) (lf 17249067261)) (node (node (lf 10537361555) (lf 123158724870216) (lf 10537361555) (lf 10537361555)) (lf 1564735) (lf 17248821471) (lf 3408169)) (node (lf 1351717) (lf 127007486173319) (lf 1941739) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 139647641436176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 62128917192777) (lf 2056419)) (node (node (lf 29139004465157) (lf 98967321215016) (lf 29139004465157) (lf 29139004465157)) (lf 170427658059798) (lf 16980386011) (lf 3162371)) (node (node (lf 10537361557) (lf 138552827412566) (lf 10537361557) (lf 10537361557)) (lf 1548465) (lf 1062977070778040484) (lf 3326257)) (node (lf 125906229436549) (lf 128107132035271) (lf 132507057823949) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1044949476249747652) (lf 139104127590573)) (node (node (lf 110511187370119) (lf 98966247473176) (lf 110511187370119) (lf 110511187370119)) (lf 7449468967) (lf 123709085573321) (lf 1728691)) (node (node (lf 12147925139) (lf 123156577386536) (lf 12147925139) (lf 12147925139)) (lf 16711590057) (lf 2072801) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 15772418144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1597507) (lf 61029808365607) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 1053962173398220994) (lf 110621361574202983892762670)) (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 8855446076609906966728) (lf 9372081034554964132026)) (node (node (lf 5838659591) (lf 12080472116) (lf 5838659591) (lf 5838659591)) (lf 12819325083) (lf 12913288357932669026382) (lf 3391763)) (node (node (lf 1297054836503805968) (lf 138553901154406) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 125907840344261) (lf 128108608659657) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 6376005711) (lf 62129856946225)) (node (node (lf 82209907429036952849072136) (lf 11275624488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030800529) (lf 14094467220) (lf 1720444884832075838)) (node (node (lf 1261025489527685128) (lf 1925187) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16980091067) (lf 17114587351) (lf 3522845)) (node (lf 15100813465) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 98965710602256) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 16040714383) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 1925155) (lf 12013723795) (lf 12013723795)) (lf 1387137825643986964) (lf 6376087635) (lf 17249067249)) (node (node (lf 14698373275) (lf 131954818023496) (lf 14698373275) (lf 14698373275)) (lf 17114325179) (lf 15504023779) (lf 3162411)) (node (lf 55528088969221) (lf 1646665) (lf 68727060930661) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 6912548903) (lf 1044949476249747592) (lf 9298240007368015970476)) (node (node (lf 110510650499205) (lf 117657945423896) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 123709085573265) (lf 2056315)) (node (node (lf 12147957909) (lf 15771959336) (lf 12147957909) (lf 12147957909)) (lf 2039961) (lf 2072781) (lf 3416479)) (node (node (lf 14966513807) (lf 139653010145376) (lf 14966513807) (lf 14966513807)) (lf 811075) (lf 1612345298024710182) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508168) (lf 7315497029) (lf 140203907735759)) (node (node (lf 112711552868493) (lf 109961632350236) (lf 112711552868493) (lf 112711552868493)) (lf 11216124826914795126800) (lf 1728595) (lf 1711436586065690684)) (node (node (lf 14429659287) (lf 138550545711156) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 15101321435) (lf 3375385)) (node (node (lf 1319069) (lf 2031723) (lf 1319069) (lf 1319069)) (lf 15369609413) (lf 132506789404841) (lf 3342661))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 7449862223) (lf 1657386792662171696)) (node (node (lf 7674566190327676371080) (lf 1335363) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 47834326425623) (lf 1153061709118554334)) (node (node (lf 10805780629) (lf 2031683) (lf 10805780629) (lf 10805780629)) (lf 16980091061) (lf 53332689952801) (lf 3178789)) (node (lf 319523) (lf 127007486189767) (lf 9150666052579047833768) (lf 3342667))) (node (node (node (lf 22541666164741) (lf 117657408552976) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 62127843434569) (lf 1007715)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 1827035) (lf 17249050865)) (node (node (lf 33537319477275) (lf 123159664394326) (lf 33537319477275) (lf 33537319477275)) (lf 17114325179) (lf 1603340847750594628) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 1477224663142154308) (lf 68727060930605) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1679555) (lf 62129856897103)) (node (node (lf 110511187435657) (lf 10201423896) (lf 110511187435657) (lf 110511187435657)) (lf 11745419407) (lf 114912724066449) (lf 8523833435)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228358203) (lf 1826911) (lf 3547567)) (node (node (lf 999903581619568782) (lf 131956697071716) (lf 999903581619568782) (lf 999903581619568782)) (lf 1859779) (lf 127008828350631) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (lf 11342749833) (lf 15906513101) (lf 140203773452463)) (node (node (lf 9731956871) (lf 126454307012636) (lf 9731956871) (lf 9731956871)) (lf 132503030849681) (lf 1761491) (lf 16980598973)) (node (node (lf 963853893275631750) (lf 14362001475) (lf 963853893275631750) (lf 963853893275631750)) (lf 33538661785629) (lf 140202833862863) (lf 3490073)) (node (node (lf 1319057) (lf 17046683755) (lf 1319057) (lf 1319057)) (lf 47834058006599) (lf 136905372803301) (lf 3342663))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 14966989007) (lf 1657386792527724592)) (node (node (lf 7674638256168252833928) (lf 14362001443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 1540278906820018198) (lf 1148555359906676926)) (node (node (lf 1270064574820999186) (lf 17046683715) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 103915996946589) (lf 1585320401457250336) (lf 3227943)) (node (lf 1368227) (lf 127007083520135) (lf 909419) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 44535388905489) (lf 811059)) (node (node (lf 15944596496389) (lf 16912769148) (lf 15944596496389) (lf 15944596496389)) (lf 4228177943) (lf 16846151899) (lf 17249018081)) (node (node (lf 10478020867438799962132) (lf 15772336214) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1564833) (lf 1603340847750348836) (lf 3178801)) (node (lf 125905424130181) (lf 1477224663142154248) (lf 110016382146554406048989228) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487970) (lf 1794255) (lf 69826438291535)) (node (node (lf 7379454313395251101828) (lf 138548666662936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452239) (lf 132506252353737) (lf 16980599003)) (node (node (lf 1677910023) (lf 117659824472116) (lf 1677910023) (lf 1677910023)) (lf 8254906427) (lf 69825498701911) (lf 3326221)) (node (node (lf 18143888220177) (lf 15435915366) (lf 18143888220177) (lf 18143888220177)) (lf 55530236715013) (lf 1071984270166769830) (lf 3211583))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 1941709) (lf 8855513644349823500462)) (node (node (lf 13892706439) (lf 16644276252) (lf 13892706439) (lf 13892706439)) (lf 16174686381) (lf 14430134419) (lf 2089087)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 11658617006051033448476) (lf 14967070935) (lf 3293467)) (node (node (lf 10805813401) (lf 139654083887216) (lf 10805813401) (lf 10805813401)) (lf 47833655336967) (lf 136904835899561) (lf 3457353))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 16040714439) (lf 132507057856689)) (node (node (lf 10134659219) (lf 15301640227) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 118211594469526) (lf 141304358969585)) (node (node (lf 12550643867) (lf 125357748158536) (lf 12550643867) (lf 12550643867)) (lf 8523341883) (lf 1153045214564843680) (lf 3424553)) (node (lf 29140078370853) (lf 127008023044231) (lf 1958123) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 85772107743256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 53331750363153) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 11274838056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 170428463366166) (lf 15101288605) (lf 3187075)) (node (node (lf 10537361549) (lf 139652339056726) (lf 10537361549) (lf 10537361549)) (lf 2105533) (lf 1044961022799544484) (lf 3375413)) (node (lf 6641602578041397330052) (lf 114912455614601) (lf 132507057823917) (lf 3375461))))) (node (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 3154452519) (lf 936859236700815496) (lf 130307497500845)) (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (lf 4228243471) (lf 132505178595529) (lf 137454121795762)) (node (node (lf 86321931657349) (lf 125355600674856) (lf 86321931657349) (lf 86321931657349)) (lf 16711590041) (lf 1843357) (lf 3293443)) (node (node (lf 10805764239) (lf 131956428636256) (lf 10805764239) (lf 10805764239)) (lf 565315) (lf 61029808136231) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 1679437) (lf 140203907735783)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672361) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 10268893331) (lf 15772057652) (lf 10268893331) (lf 10268893331)) (lf 12550824091) (lf 12913288357382577635406) (lf 3490067)) (node (node (lf 1297089471455658000) (lf 139653412798566) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 15369576645) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 6375989319) (lf 62129856716849)) (node (node (lf 82209907429036952849055752) (lf 12080021539) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16174686353) (lf 1761367) (lf 1720444884831944766)) (node (node (lf 1261025489527668744) (lf 1597547) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399665309) (lf 17114587343) (lf 3211553)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 40133852209159) (lf 9664225296) (lf 40133852209159) (lf 40133852209159)) (lf 11879686285) (lf 8781650092566125265038) (lf 9445818464107209818288)) (node (node (lf 12013756563) (lf 1335403) (lf 12013756563) (lf 12013756563)) (lf 11363464594523139899412) (lf 6376087579) (lf 17249067233)) (node (node (lf 981886983818403986) (lf 16644636744) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564847) (lf 8634112179769926238370) (lf 3195179)) (node (lf 55528894341157) (lf 44535120453701) (lf 62129722662989) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 56627600613383) (lf 1044949476249731208) (lf 9298226494919463764140)) (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 12819243183) (lf 132505178595473) (lf 8523849851)) (node (node (lf 10537312389) (lf 131952670539816) (lf 10537312389) (lf 10537312389)) (lf 16711491737) (lf 1679517) (lf 3449251)) (node (node (lf 855771900466610318) (lf 126459138850916) (lf 855771900466610318) (lf 855771900466610318)) (lf 1614019) (lf 1612349146650951718) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 1333091880732491784) (lf 12249124497688531337228) (lf 140203907735727)) (node (node (lf 112711552835717) (lf 117658213859356) (lf 112711552835717) (lf 112711552835717)) (lf 11879702697) (lf 6107619411) (lf 208915598884924)) (node (node (lf 118207768879239) (lf 139650057355316) (lf 118207768879239) (lf 118207768879239)) (lf 33539064504349) (lf 123710025162959) (lf 3408153)) (node (node (lf 10805780625) (lf 2031851) (lf 10805780625) (lf 10805780625)) (lf 15369543813) (lf 136904835915977) (lf 3211591))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 7449731087) (lf 13577312605488510795824)) (node (node (lf 7674638247921714299016) (lf 1597603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 52232641372183) (lf 1153061709118554302)) (node (node (lf 10268876937) (lf 2031811) (lf 10268876937) (lf 10268876937)) (lf 12684992669) (lf 193520556818512) (lf 3227941)) (node (lf 417827) (lf 113812943986823) (lf 9150666052578913616040) (lf 3391821))) (node (node (node (lf 40133852209157) (lf 125353990062096) (lf 40133852209157) (lf 40133852209157)) (lf 15906218149) (lf 62128917192783) (lf 1007699)) (node (node (lf 15944596496403) (lf 2031651) (lf 15944596496403) (lf 15944596496403)) (lf 12685058213) (lf 1794259) (lf 17249050849)) (node (node (lf 18143888187405) (lf 125358687682646) (lf 18143888187405) (lf 18143888187405)) (lf 17114325167) (lf 1603340847750594596) (lf 3326251)) (node (lf 88255274414894044026257412) (lf 12101424440460528091144) (lf 62129722466349) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1794253) (lf 62129856897071)) (node (node (lf 110512261177481) (lf 15771828248) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 132506252353741) (lf 8523833403)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 53332690034775) (lf 3383707)) (node (node (lf 999903581619536014) (lf 16644866148) (lf 999903581619536014) (lf 999903581619536014)) (lf 1613893) (lf 1071984270166999238) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 14027432077) (lf 131407143362735)) (node (node (lf 11745239183) (lf 10469859356) (lf 11745239183) (lf 11745239183)) (lf 11879686313) (lf 1794259) (lf 17249050861)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 15101321423) (lf 3522841)) (node (node (lf 15100813457) (lf 17047576702) (lf 15100813457) (lf 15100813457)) (lf 56630151028807) (lf 132506789388489) (lf 3375433))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 16040730831) (lf 132507192107217)) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 1540282755446259734) (lf 141304359002361)) (node (node (lf 1270064576834273307) (lf 17047249022) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 139100905971885) (lf 1585320401457250336) (lf 3309863)) (node (lf 1466531) (lf 127008023109831) (lf 876643) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 16644177936) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488437388) (lf 62128917192781) (lf 679987)) (node (node (lf 29139004497941) (lf 17046683683) (lf 29139004497941) (lf 29139004497941)) (lf 170428463464486) (lf 14967070875) (lf 17248952545)) (node (node (lf 10478020867438799912972) (lf 131955757547606) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 2105535) (lf 128108474179749) (lf 3211569)) (node (lf 125906229502117) (lf 1477224663142137864) (lf 110016824868412175078228012) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 1925327) (lf 69826438291503)) (node (node (lf 7379454317793297612932) (lf 139648178307096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8781505959783715618958) (lf 123709085524113) (lf 16980598971)) (node (node (lf 47830433718279) (lf 123157382692916) (lf 47830433718279) (lf 47830433718279)) (lf 8254873627) (lf 69825498701903) (lf 3490065)) (node (node (lf 53328528777241) (lf 15772467302) (lf 53328528777241) (lf 53328528777241)) (lf 11953832472922519257092) (lf 1071983720075411622) (lf 3277119))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 1679501) (lf 9372026984762365821102)) (node (node (lf 13892968591) (lf 138548935098396) (lf 13892968591) (lf 13892968591)) (lf 132503030833297) (lf 1728709) (lf 69827243663455)) (node (node (lf 10330320810210796666888) (lf 15302418532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11658900734477227884572) (lf 17114587355) (lf 3326235)) (node (node (lf 10805813393) (lf 16913465468) (lf 10805813393) (lf 10805813393)) (lf 56629748359175) (lf 128108474212521) (lf 3490121))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 13893165199) (lf 141303419347153)) (node (node (lf 10403094675) (lf 15302156388) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 122060220711062) (lf 141304358969569)) (node (node (lf 14698127515) (lf 126457259802696) (lf 14698127515) (lf 14698127515)) (lf 8523341871) (lf 1859683) (lf 3457321)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 1925347) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 62127843385361) (lf 2056371)) (node (node (lf 10268876947) (lf 13087604776) (lf 10268876947) (lf 10268876947)) (lf 1482921) (lf 2072795) (lf 3195139)) (node (node (lf 12684861595) (lf 125359358771296) (lf 12684861595) (lf 12684861595)) (lf 2105521) (lf 1062975421309026468) (lf 3391797)) (node (lf 8412526040113757855906) (lf 128106595147913) (lf 139104396091565) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13424e2c3bb09a1 0x1fba4e3c3c10a36 0x1cc639889c99076 0x1a3c36349cb8aa6) (w 0xd941b4824e939b 0x273e33786c686d3 0x135a3ffc8450ffd 0x274639687170fae)) (q (w 0x150426c49d3828a 0x275e42887d693ab 0xbea4ecc4d70f6e 0x203c3c8858d0cea) (w 0x1f743ef87110e26 0x1c461dd820d09ae 0x1cb44edc8510f11 0xb2c0a082f913bb))) (q (q (w 0x2786422884293bf 0x279635589e38fda 0x27a62f889e78aa6 0x27ae032806d0005) (w 0x8ec1af820705ed 0x1c0c3a6876903da 0xc37d87010dfa 0x27be30986c493db)) (q (w 0x1cb24f8c67d0d99 0x5144f9c4d313ae 0x19c417c49f580ea 0x21543c889f78d8e) (w 0x1f6c3ef870f0e26 0x14dc29684248e1f 0x27ee33b84d293f3 0x136a4fec2cb05f1)))) (q (q (q (w 0x214442749ff825a 0x5a501c8411403 0x137a502c1270256 0x1312503c52f0796) (w 0x282e0898a098752 0x1aac506c9e11045 0x3dc1714a0f8c96 0x1bac37a898a9423)) (q (w 0x28560dc898a9427 0x285e1b18367049d 0x1d0250cc5610b11 0x6e44c44741908a) (w 0x1b8437589c29437 0x287e317829e943b 0x2442510c83f0f89 0x1faa511c30d0612))) (q (q (w 0x289e4278a2590a2 0x20bc33c4a298aae 0x1b5c345482f8e2e 0x1e0641d87809457) (w 0x28b625a854509b5 0x1b42517c91d125e 0x2702518c54506d6 0x28ce50e89bf0db6)) (q (w 0x28d640788290fb9 0x102a51bc9db0ef9 0x16fc2bc4a39874e 0x28f651287d69477) (w 0x270251fc7f50fe5 0x1552520c979145a 0xc7c0ac4a43947e 0x1dfc172415989d2))))) (q (q (q (q (w 0xf4426e431f8e1a 0x220c185889a89d3 0x14cc26d4a459446 0x292633786c2948f) (w 0x1a6c35d4a4b89a2 0x293e1e984de949b 0x21444204a518a8a 0xa1c14182f694a7)) (q (w 0xa1e3c482f68507 0x1aea52ac8511041 0x1c4c3a14a578cfe 0x1db43f487ca8e87) (w 0x5a52cc23b0822 0x113c5254a5b820a 0x1c2c3b7444b8896 0xdac0cb444f8476))) (q (q (w 0x292e33a85708edf 0x5424ffc54513fd 0x143c2124a5d8352 0x10c42064a5f8a02) (w 0x21143bf4a618816 0x23c44a7801694c7 0x29963fa8784929f 0x2022533c3d309b9)) (q (w 0x29ae3fe8a6990a2 0x1632536c6950d8d 0x1db411d4a6f94d6 0x295652a884e8edb) (w 0x29ce3648a718ca6 0x29d627684390849 0x1dbe0dc85390edd 0x213c53bc9cf09a5)))) (q (q (q (w 0x2812427c7170fae 0x281609688d7126e 0xc0c10d824705b5 0x39453cc1d50616) (w 0x10e421284f10d0e 0xbea53dc963098a 0x1df453ec7170f12 0x91c27886a494ff)) (q (w 0x1bac53c821b0d0e 0x29ec06e830b0dc2 0x12d44b181d509b6 0x1e044234a7b8d16) (w 0xce435782e31503 0x15144b54a8381ee 0xb2c541868f150b 0x2a2641d8846950f))) (q (q (w 0xba4545ca810d5d 0x296e0898a5a951b 0x25a42628a871236 0x13b4212850d0872) (w 0x258c25a8a5f115a 0xe441ef8a7b03aa 0x29ee2ca859300b6 0x542543c4f10d0d)) (q (w 0x12d426d4a8f812a 0x136c53a84c49523 0x17942bd889094eb 0x21143ad4a938bc6) (w 0x13dc2a44a958efe 0x65c0c7845b0a93 0x2a661d3857c952f 0x2a6e0ed81e31122)))))) (q (q (q (q (q (w 0x2a7619c8a8b05c1 0x2a74370868f113d 0x291444282cb1536 0x2a6c375889c9537) (w 0x297c43e83030d16 0x16542c98391079a 0x1bac2894a9b912e 0x2a7e34581690a96)) (q (w 0x2a7a550c6eb0d15 0xe4426383df083a 0x38453a4a9f80b6 0x1a1c53aca7901ca) (w 0xf5c25a842509e2 0x16c1c88a9f111a 0x164c54d88970b2a 0x29d625a8a74953f))) (q (q (w 0x2a8e37082470d49 0x29d4343821b0dd6 0xf7c52284b5043e 0xe4454f8413082e) (w 0x225c2ca805b03aa 0x2a7e2c9868b1536 0x2a8e0ea8aa30435 0x2062552c21f1489)) (q (w 0x2a9e31084111442 0x2a4c32281db0451 0x1d8442c86ab0d86 0x1fcc42287131086) (w 0x223428e854f0fda 0x297a3f9c68f07ae 0x11ec3f94a938722 0x1bcc44f889d1132)))) (q (q (q (w 0x165410286e10dd6 0x2a4c2c9868b1116 0x225c54d8a9f10fa 0x20ec3ed47f3948a) (w 0x2a6e26888550fb7 0x1fbc54fc83b0f75 0x155c555c3f51553 0x2abe34d86cc955b)) (q (w 0x1e3642a883b0f19 0x2172558c6c705ee 0x20e43804ab380ee 0x183255ac0030ed2) (w 0x2ade2bc857d04de 0x2ae6412883b0eb9 0x17ac55dc9e50a9d 0x1c3442186ae957b))) (q (q (w 0x2b064f186ae957f 0xebc55b4ac38ab2 0x2b1e16582e0958b 0x1342564c66d0add) (w 0x180c2bc4acb8a3a 0x2b3e16582f6959b 0x1c22568c1e30ae1 0x28fc2a747098e16)) (q (w 0x15e2569c8590e17 0x1fd43ef4ad5872e 0x4d256bc7910fbf 0x78c1144ad981c6) (w 0x2b7634e868695b7 0x156256fc1db05c9 0xcb41c14ae193c6 0x2b9623d855895c7))))) (q (q (q (q (w 0x154a573cac10aa5 0x164c3454ae9947a 0xa34118821a95d7 0xa36351824e8463) (w 0x135c576cad705f5 0x1474577c1210596 0x2bce4f0872e95e3 0x1d8457ac7f50f7d)) (q (w 0x1cde38a873695ef 0x12042ab4af9828e 0x1c0c380800295f7 0xa1e38b828695fb) (w 0x183a57fc9cb028d 0x2c063318669086a 0xfca581c0730289 0x27243ae4b0580f2))) (q (q (w 0x1d8e38a87628ebb 0x24a23c9c7150f25 0x272649085e50de6 0xfd2583c35b0d89) (w 0x2c2e03c8b0988f6 0x8ea38ac7150f0d 0x2aa42ac4ab5956a 0x2c3e23d83ec961b)) (q (w 0xbda3b4c7690475 0x19b42b64b118cea 0x1f1e3e384109627 0x93a1a0c341049d) (w 0x209a58ac355068e 0x2c5e3f888279052 0x2c6e2ac8b198caa 0x2c7623d8b0d1611)))) (q (q (q (w 0x1cba53cca790d0d 0x7fa58fc77f108a 0x1d6a135c2ef04d6 0x20a43de42ef8ffe) (w 0xb6a590c7330f7b 0x2c840a340e781ce 0x11ec240886a9647 0x1e403a8862964b)) (q (w 0x51c3988558964f 0x1c0c38089ea9653 0x2cb60f089ec9657 0xa597c9dd0289) (w 0x64a37dc6fd0df6 0x78c59646fd82b6 0x1d7e414875e965b 0x67c2a94b318e66))) (q (q (w 0x2cd657684d49667 0xa3259bc1210596 0x14fc36a428d8bc2 0x2cee08e81449673) (w 0x1c0c38089eb0006 0x1c0e34d86ce8e03 0xb92118c1d50461 0x2cf60a389eb963e)) (q (w 0x2cb259fc06f028d 0x46408e835d054e 0xbec17b822d0456 0x1c5c38987890ec2) (w 0x1e458487b70f7e 0x25644be87138596 0x23544b98903123a 0xb2c17d4b2d926a))))))) (q (q (q (q (q (q (w 0x2d0e3758aea9683 0xbea5a2c7eb0aa5 0x15f25a3c4d50cee 0x59c0ca4b49875e) (w 0x2d3633b84d49697 0x1f5e3c487d7168d 0x51a5a3c0790289 0x78c1154b4f81f2)) (q (w 0x22dc38988ba96a3 0x297c45288a11152 0xc2c379821b0492 0x8140ea83b30722) (w 0x1c4c4dd4a5f80b6 0x254418586f31226 0x297c54189b111e6 0x1c4e10283b30596))) (q (q (w 0x29d434384f11545 0x26cc53a4a5f8616 0x1c4c346868f0d0e 0xf441eb84b514f6) (w 0x1fcc2ca805b0722 0x2bc44bd47139686 0x29ee4ba8a9294eb 0x29ec1e6830b1659)) (q (w 0x2a0c45786f312ee 0x1af418182cb15e2 0x2d0c3898a750d1e 0x1c4e1d982050fe6) (w 0x34253ac05f01a5 0x19c43574a7b8152 0x210c578c2e31547 0x1fb4421c70d0efe)))) (q (q (q (w 0x1cd453282e2965b 0x156423d896a94cb 0x1c344be87ed07a2 0xb8c337877f166e) (w 0xecc07b83391506 0x28942ac470d8596 0x25ac090847b0fae 0x2a4c1eb83cd12fa)) (q (w 0x8141d9870d1182 0xb92386c9b70fe6 0xe5c0ed83ef027a 0x17944cd8ab70af6) (w 0x1edc42086ab0bc6 0x19bc3eb87170efa 0x25ac59b812108f6 0x104c1eb83cd12fa))) (q (q (w 0x1c340cf88c11526 0x1bcc50e89b7137a 0xecc38982cb0dc2 0x1fcc2ca8593040a) (w 0x28f42ab43ef9686 0x1c4e28e870d89ae 0x34238bcb210289 0x45c0cb477f857e)) (q (w 0x2d4259bc145144b 0x147448a4b5380f2 0x2b640cb4b559206 0x1c3c0cd835b032a) (w 0x147423d84d70e26 0x1b84379892f1252 0xfbc48d891d0242 0xc0c3f9805b0766))))) (q (q (q (q (w 0xf341eb845f08b6 0x2be43fb471395d6 0x2be62a980ed15b3 0x12d41f7892714bd) (w 0x2d0c2ca839107be 0x164c389868b0606 0x1b84497459580b6 0x67c3f585530a3a)) (q (w 0x2a4c3eb88a710a2 0xfbc48e89270242 0xc0c3f983b3040a 0x16541e887130d16) (w 0x1e1457843ef8b26 0xc341f745939096 0x165642887b687df 0x1292389c0890199))) (q (q (w 0x1f5e06980cb086e 0x1e243f9c8510eb1 0x297e06f81908f13 0x1aaa549c05f07e9) (w 0xc9c3434af18bca 0xcdc35643298652 0x11c42a74b438bda 0x2d6651e854e96af)) (q (w 0x149c2088a210fcd 0x288605387128a4f 0x19321a0c3490681 0xb8a5adc6c314aa) (w 0x10ec2bd4a37946e 0x26325afc57d16bb 0x2d8657583ef0dea 0x8a25b1cab90459)))) (q (q (q (w 0xb42074b658ec6 0x2bac3708b6096cf 0x2d8625a84c495d7 0xb945b4c6750add) (w 0x20ec3c3880116d7 0x1e1e42688470f4a 0x2db633484350cc5 0x8b25b7cb31028d)) (q (w 0x19cc2c44b7180f2 0xfd25bac4d516e7 0x2fc0ca4b7788fe 0x2dee05b80d296f3) (w 0x1b0a5bec6130d85 0x20ec42a4a7194e2 0x168c2b2859a96ff 0x2a2654488009703))) (q (q (w 0x13625c1c52f09b1 0x13725c2c4bb0a52 0x12d426e4b87897a 0x2e2e25b81669713) (w 0x2e3603c807310d5 0x93a5c7c7f51021 0x1b425c8c343069e 0x294c4044b938a72)) (q (w 0x17942c586ad14a7 0x2e3c3df4b958ac2 0x2e3e22e863e8f7f 0x2e5e30e861f14b1) (w 0x296a5ccc6730b19 0x20ec4124a5b8722 0x2e76406864d1737 0xd741af852114b1)))))) (q (q (q (q (q (w 0x1b0c222842b0bda 0x2154329864d0d8a 0x2034428883b1042 0x1a3c106858f1012) (w 0x208432944458c26 0x2e765ce858a973f 0x20025d0c66d0b11 0x2a242b748019076)) (q (w 0x2e8e2f981df0d62 0x2e964b185c11355 0x20325d3c5e30d75 0x1a3c5384b7f96fe) (w 0x246449389f894e3 0x203e414880e93f3 0x15725d4c48b0ab9 0xcec5d14bab8a66))) (q (q (w 0x122c297855c9747 0x1fce3f98808975b 0x167a5d7c5e50d59 0xfac2ba4bb18766) (w 0x200e41488029767 0x1eea5dac02f0989 0x57419547bb9736 0xa4c02b821a9737)) (q (w 0x2ee62fc86ba976f 0x2eee4bb83bb12c9 0x13125dec04f0b35 0x283432a410d821a) (w 0x19ec3674bbf8d56 0x2f0e23f83f69783 0x2efa384c7090005 0x9a42bf4bc58d1e)))) (q (q (q (w 0x2f2603b83f6978f 0x2f2e4de82a910f5 0x34a5e6c2a910ed 0x18443674bcf816a) (w 0x2f4e2b0858a97a3 0x19325eac3d50819 0x15842c64bd78c26 0xaa444c4bd98776)) (q (w 0x2e42334bdb90ba 0x2f7e14686ce97bb 0x2f8643c82a91375 0x2f8e4b282a910d5) (w 0x1656404859507e5 0x93a404c83b1019 0x165a406c351068a 0x1a3c362483b8aca))) (q (q (w 0x1b44317828c97cb 0x19ec2bf4be78da6 0x93c1b686d097d3 0x9b41004beb851a) (w 0x7545db4bed8066 0x2fb60e98bec976f 0xb6a10ec1d50439 0x178435242db83ae)) (q (w 0x19062ee86408d4b 0x18f21f1c39107c5 0x177431d463d8bba 0xf861c883e08c77) (w 0xf7a2b3c3950acd 0xe3c1d843df8722 0x86e0ea821a8763 0x182231fc5dd0c7d))))) (q (q (q (q (w 0x176c30546098bb6 0x18362ed860c8c17 0x802307c5db0c1d 0x74c0fe420183a6) (w 0x80e0e9820283fb 0x9aa0ffc1d303fd 0xc9c073426b83a6 0xc9e2ee8b8e81cf)) (q (w 0x17d22fbc5d30bed 0x73410a45f58ba6 0xe861c383a0842b 0xf221e2c3890789) (w 0xe241e343c98712 0x188e2ea8622878f 0x18921cfc387073d 0x175431046258baa))) (q (q (w 0x158e2eb85628c43 0x7ba0f6c1cb03d9 0x4cc52841ef8396 0x6ee0dd8a2094a3) (w 0x2e5a225c5230895 0x72c4f64a218baa 0x1c1e383800293db 0xa37fc6ff0005)) (q (w 0x1c8c06d40038e0a 0x1c8e39280da8e0b 0x8ea06dc72701b5 0x1d9c11d47258eca) (w 0x8ee3b5823a8e4f 0xa2a130c77104c1 0x1e54190428b8ee6 0xc863cb83208ecb)))) (q (q (q (w 0x10423b3c7c30821 0x1f24208476b8f8a 0x1dce3e584108ee3 0x10ba208c7cd0821) (w 0x1f4421747958f9e 0x11463e98450885f 0x13aa3cbc7e309d5 0x1fe42b144eb8fca)) (q (w 0x158e3fd85628f87 0x19e23e2c8310cf1 0x20d433c47c9906e 0x19e641986788f97) (w 0x1142382c8510e09 0x21443cb445190a2 0x1c8e42287228f2f 0x1d92130c84504c1))) (q (q (w 0x21143ca4765908a 0x1f1642287c48f2b 0x1c7a145c8290515 0x1fd439a471f8fea) (w 0x36e3fa80da8e6b 0x1d12217c7f5085d 0x1e9439047458f4a 0x1c9641e87248e43)) (q (w 0x1bfa3b3c83d0ecd 0x20fc39346ff907e 0x1dae41f876a8e4f 0x1d3a38dc8390e35) (w 0x20e43aa474f9072 0x1e9641c87a88eab 0x1f0a3d4c8390f61 0x207400147b19072)))))))) (q (q (q (q (q (q (q (w 0x8ee40e823a8007 0x1cf23b8c81d0ee1 0x1fa43a5473d8fd2 0x1eae3f487aa8e97) (w 0x1c1a3d9c7e90f65 0x1fa43b947078fd2 0x1cfe3d1873e8ee7 0x1dea38ec7a30e39)) (q (w 0x106c00b477b8f46 0xe4e1c980168837 0x5a1c7c38f002d 0x251c00b47a39196) (w 0xe161c280168f87 0x5a1c8c391002d 0x105400b4395872a 0x10862108016882b))) (q (q (w 0x5a3e6c8ff002d 0x24cc00b47cf927e 0x1f4e4a980168fa3 0x5a3f1c957002d) (w 0x24dc00b47e59296 0x1fd64a180168fd3 0x5a3fcc889002d 0x246400b47fb9276)) (q (w 0x20a64348016903b 0x109200bc8ab002d 0x233c2124015802a 0x2e00584249063) (w 0x20c2008c0110849 0x7642b3442591d2 0x39e0eb80e68acf 0x1f0a0e4c1c90f45)))) (q (q (q (w 0x23341c247a391ce 0xe560ec8394870b 0x1ec22b1c1d10ac5 0x23143e647b183a2) (w 0x1f3646f87ce8f87 0x1f4a3e7c8d30fa1 0x23e43f147d191ea 0x1f8e47687e48fa7)) (q (w 0x1fd23f2c8d70fd1 0x22043fc47e991c6 0x1fe646d87fa8feb 0x20a23fdc8c91039) (w 0x228c00b481d90c2 0x20a60f18b6a802f 0x2ad2418c1e30ae9 0xb8c0f082cf059a))) (q (q (w 0xe9c207483385d2 0x253a41ac49d0b6e 0x26bc0058011002a 0x20e63ff856e906f) (w 0x200441ecb6905c1 0x1ab442688470e2a 0xbe241fc1e30bca 0x1312422c85b0f26)) (q (w 0xef457e4851872e 0x218626984d70962 0xe6405184750f29 0x184c49140a38be2) (w 0x2ae432a44759252 0xaa40398481045e 0x1e0c401856e8f2b 0x20fc170866d10d3))))) (q (q (q (q (w 0x352444c5e503c6 0x19c444448ab892a 0x1844362483f907e 0x19ec346859f1113) (w 0x233e08b84dc9197 0xecc1e88b0b12cd 0x15bc33686aa91ff 0xfda48cc7ff13c2)) (q (w 0x2c341fb493388f6 0x24ee34d86d0926f 0x24fe15d82b1049d 0x2fb4117805f01a9) (w 0x2bf24a1c21f03b6 0x8342c549478232 0x173a4a5c5610c26 0x1db24a9c59f07a2))) (q (q (w 0xbd41ae822903be 0x1464536495786be 0x11bc23b841094db 0x147c2f38410961b) (w 0x29b458685570caa 0x464384870712ae 0x51c0a0806d00ca 0x2dae34a86c292af)) (q (w 0x2daa5c7c5e70c95 0x2dae3238b0d0a32 0x2c343628697089d 0x51a323ca6d0c8e) (w 0x8345e94b9781ea 0x2fc616a8b9a97df 0x2fce0a282f50459 0x2fd630885150d99)))) (q (q (q (w 0x15bc2af89530b31 0x191410f82050442 0x155a4a9c6430c22 0x8a25fbc6530d82) (w 0x20b25fcc1cd0396 0x4c40754bfb8e6e 0x56c16b8bfd897a 0x20c4a74bff8202)) (q (w 0x21da601c08d1803 0x301647889af127e 0x2fce3b1873717e5 0x17de3b988170bed) (w 0x1c22603c11d0e11 0x154a604c06d00ca 0x46417c4c0b944e 0x81c227870905a2))) (q (q (w 0x8b40f281df0416 0xb4c17c4c0d845e 0x3032608c119181f 0x154a606cc111812) (w 0x10f43054c138a32 0x14ec41b4c158d76 0x305e381893b08c2 0x306607681db05e5)) (q (w 0x2c32395c0030e55 0x255c07787091826 0xe3a60dc06500da 0x307616b84db0266) (w 0x50260fc54509b1 0x1da2610c11901de 0x1632595cbf31656 0xdac3694c23841a)))))) (q (q (q (q (q (w 0x309e1e78406984b 0x67c614c5111179 0x193436085529857 0xd7c1ae844f0bd2) (w 0x3032616c9ad11de 0x2bf2617c7930ec6 0x3d40a28c31823a 0x1cd461089571836)) (q (w 0x11bc3e38c0d0f22 0x2c34617885b08ee 0x45c4fb49579826 0x306e26c84dd0a2a) (w 0x276c4a589a307a2 0x204c42d89570eb2 0x11ec4b388ef185e 0x25344d68c13161a))) (q (q (w 0x26b46098b0d185a 0x20da4abc4b5129a 0x150c29e84070872 0x136460d8bf300be) (w 0x28044a589a307a2 0x1fdc3f5879314d2 0x30846044c1b896a 0x20b4617873717e6)) (q (w 0x306c6098957161a 0x23bc234847b12ce 0x13624abc94d135a 0x30bc3e08c0991fe) (w 0x155c5fb84110a2a 0x25344d688ef1826 0x265c32a85e7096a 0x194c30989a30c32)))) (q (q (q (w 0x2cae1ae8b2a97ef 0x2cac5368c2f0821 0x1fac39b8a011842 0x186c30c8bf70fee) (w 0x195432985e90bce 0x265c4a689ad11de 0x268c28a8c0897ef 0x2a7c51f894b0aae)) (q (w 0x2084412882b14d2 0x30ac4cb895717ee 0x255e4e08c29096a 0x2fde526843d182d) (w 0x20da604c3cb13a9 0x293421e8c1789fe 0x28cc1b58bf69837 0x255e4ab86bd0d4e))) (q (q (w 0x30b62a1853d106d 0x255c4bc4c3389b6 0x30d6077870692af 0x305e26c83cb182d) (w 0x30de25a850d185a 0x30e62b086130b11 0x30ee1d983d11346 0x255a61ecbfb0c9d)) (q (w 0x19c417b4957869a 0x310610582fa987f 0x26dc00580110fa5 0x29c04680d49887) (w 0x311e36d893a988b 0xe0a5e7c083179d 0x122406a4c4986d6 0x312e053808d0016))))) (q (q (q (q (w 0x1562626c0a90195 0x15bc46e4c4f88ee 0x251a628c1cb03a2 0xd742274947823a) (w 0x268a323cb6b0c8e 0x4cc527495392a6 0x51407a8c06949f 0x8945b5c1471842)) (q (w 0x1cdc168835d05ee 0x2c3442d844f0f26 0x156415382a30c8e 0x25344d688ef1826) (w 0x191e2868c2c844b 0x1e40a2811709c2 0x301e25a8c3712ce 0x2a7c4a589a311fe))) (q (q (w 0x1fac3f7873714d2 0x23fe4bc82250fee 0x1fac3c98a0113ed 0x23fc4cb49f78fee) (w 0x255c28888bd1856 0x11941ba80d091ff 0x150413a8aaf08ae 0x2fdc60d850d0c16)) (q (w 0x23fc4e08a33149a 0xaa44bc8877069a 0x190c35389570542 0x255e2f2856c91ff) (w 0xe1c1c6893d12a2 0x314e3478bae97ef 0xc6439287990679 0xc642278b0c867b)))) (q (q (q (w 0x1acc35585590d22 0xd8411d879e8f33 0x176419e479f862a 0xe0a19ec6b30d56) (w 0x17643554c5586b6 0x15623ccc79918af 0x299a3ccc7990c92 0x150c26f4a678266)) (q (w 0x4cc1e9801118b3 0x317634986ae98b7 0x67c19e4c5f8666 0x15844a947998f32) (w 0xbcc0ed856f0456 0x254e4cb80ed027a 0x31866228bcf129d 0x122424a8501106d))) (q (q (w 0x50a631cbff18c2 0xf2460880fd023a 0x252c36087290f5e 0x1e4c29387670ed6) (w 0x2104534884d0e6e 0x254c0a14729889a 0x138436a81170cfe 0x1ca428c89c106d6)) (q (w 0xfdc1d9839d0732 0x318c4b380791616 0x153c32585150c22 0x21dc150894d135a) (w 0x25e40cd84b50552 0x1d8c39b88bd0696 0x211c4008a9f109a 0x212c51f8849104e))))))) (q (q (q (q (q (q (w 0xa9c15188ef067a 0x26fc4cb819f0bca 0x259a394c2dd11fe 0x1ca4234847b18c2) (w 0x66c0cf88bd17fe 0xaa443b82a112f2 0x2b9463189668e53 0xcf40df884b147e)) (q (w 0x179447782dd117a 0xa9c15182a1132e 0x13124a9c2a910ee 0x5041d18c6581da) (w 0x30242718117106e 0x8944e085271482 0x25e425a894d135a 0x11bc23b873712ce))) (q (q (w 0x154c2ac884d08f6 0x253447782dd0f32 0x89615382a30bca 0x51c0a280ef1861) (w 0x317c11381e50ed2 0x1fb439b89e11232 0x23bc4a982250fee 0x17944bc894d135a)) (q (w 0xa8c47f89bf132e 0x1362112c729054e 0x4c44a744e39876 0x2704293ca4114a2) (w 0x25e425a8a0b09c6 0x414428856c89c7 0xf4c4d1894f0ac2 0x1ca625a8a0b07a2)))) (q (q (q (w 0x144a3ccc51509c5 0x81c19e485189da 0x1d8c48c822d03be 0x259c416882300f2) (w 0xdfc3088c630c9a 0xdac2a286d10daa 0x1aac346868f1382 0x265c2f288ef05ba)) (q (w 0x143c616433d917a 0x138e4bc84e312a7 0x1954271847b12cd 0x21044248a69104e) (w 0x68c45e8877067a 0x17944bc819b033e 0x23fc4cb8225137e 0x138e2878836867b))) (q (q (w 0x12d46048a418a02 0x30c623d8b1a94a3 0x149e4e0852712f1 0x19b430b82091739) (w 0x28fc3cc85549877 0x1954410882b14d2 0x101c0828c008f33 0x14ec41b83a3098a)) (q (w 0x30ec4d183d109b2 0x12045868877089e 0x25344d688ef08d2 0x1e6425a8c091416) (w 0x270452888bd0676 0x1aac348868f0632 0xc662f289790d66 0x1e660988133129d))))) (q (q (q (q (w 0x211c400872909ba 0x30c44b38a0b0632 0x17944bc84b5067a 0x89447f89bf132e) (w 0x9f413f86c4844b 0xcf636d8a4c8633 0x199a444c68d1111 0x6b462448ff8c22)) (q (w 0x9ec61f831894a3 0x1b946244c0184fa 0xab439287749863 0x30fe01285749877) (w 0x222635d88890ccd 0x120e24187670fa9 0x1eb23eac3d109b1 0x94631c39f0e12))) (q (q (w 0x1b645574c67870e 0x31ae08b8a9098d3 0xbf2636c5d70add 0x8aa637c27d04f6) (w 0x9f417b4c7183ca 0x315e2e98c5698e7 0x31d60e681cb0455 0x3f263bc1b51861)) (q (w 0x6b461840fd8e56 0x116022858c8e57 0x31e613f827b17a5 0xe7a022c0430089) (w 0x15144e14c7b8852 0x31fe313866898fb 0x8aa640c5610ad9 0x79461f4c8380f2)))) (q (q (q (w 0x32161a68a4c987f 0x1b0a643c5ff142d 0x1b4a644c5d90baa 0x18445f74c8b8c4e) (w 0x157c2b74c8d8da6 0x324603c83f4991f 0x1ab2636c5d318d9 0x1ab2649c5f304aa)) (q (w 0x11ac1fa4c959626 0x3f606c80fc992f 0xfda64cc039071d 0x2b246494c9b88fa) (w 0x2cee0328b3a993b 0x1f3264fc0230455 0x328600580150022 0x328e0f2806d045d))) (q (q (w 0x8b2652c22305f5 0x8ba653c7330ebe 0x32ae0a38ca99662 0x3262656c6270b39) (w 0x145426f4c9983a6 0x1aaa657c1170766 0x206c3104cb18ad6 0x32d628f86c69967)) (q (w 0x144a65bc6970d89 0x293265cc4c50872 0x3421abc3570bfe 0x123c0c88cbb82fa) (w 0x4cc05a80110a86 0x2e424780d0997b 0x1f3c053800b197f 0xe3a660c963197a)))))) (q (q (q (q (q (w 0x250c17981d714ce 0x33042508a0b098a 0x140408884b5058e 0x2072660cbff0a1e) (w 0x21cc4358a0b18b6 0x14042878bff1982 0x214460e4873896a 0x12d426282f30872)) (q (w 0xf4c041840690a3 0x214408284c3002e 0xdfc2508a0b1286 0x21cc45188ad10be) (w 0x119a428c4b50df2 0x2e4247862907ae 0x144443c48738a86 0x541c8494390be))) (q (q (w 0x2f9c15e8382983b 0x316e372836b035a 0x205e3b988170be9 0x512660c81f0c41) (w 0x145408b85530e62 0x330e25a84d909ba 0x321e1c18c870cd5 0x1f921abc6d906ad)) (q (w 0x25d400a800b0022 0x331e55483f6998b 0x6ac6304cc98aae 0x165a665cbff18c3) (w 0xf4431384e10d02 0x31c457e4ccd8b56 0x1042638c2f50ed2 0x19ec36a4ccf8be2)))) (q (q (q (w 0x33342cb8bb719a3 0x2ede1e88627195a 0xecc656c4b509c1 0x2aae5558558999b) (w 0x1cdc3e38c110e01 0x1fdc1ce83990f26 0x1c0603c8559126e 0x334e3cc8c2d09bd)) (q (w 0x20442348a3f0ab1 0x172c3008bef0cd6 0x189c35088371346 0x1b445f386110c5a) (w 0x23c410f836b0da6 0x265c28a89b90dca 0x2f9a66ac9c10542 0x8b266bc6e506d2))) (q (q (w 0x8345f78cd98fe6 0x336e30886271346 0x1e44cb8cd5184a 0x270428a86e512ce) (w 0xfda66ac2251372 0x1ac266ec7330f7a 0x327266fc56f0cda 0x1ffc64ec25904a6)) (q (w 0x290c4084ce193c2 0x6d443b8bef08fa 0x184431383831346 0xdac66b86d30692) (w 0x26bc47882a10a8a 0x26e43728967132e 0xacc1b48bde9487 0x30925efc6e5057a))))) (q (q (q (q (w 0x265c5218cdb0a8a 0x26e4372896700f2 0x8944bc89c119aa 0x1044670844e9487) (w 0xe643f6835d06be 0x1e449b85590e02 0x280460082ac99ab 0x1ee43db879319c2)) (q (w 0xe741f94cdb8f82 0x276c63782ac99c7 0x514397872d19c2 0x15c4177822a99cb) (w 0xf24673c561041a 0x2bf40f2839d07e6 0x336c6728119023a 0x1f1c20887a90ef6))) (q (q (w 0x1e466a847d08e2 0x1c045f987f68ef7 0x113a5f9c0790ab2 0x30342f9835d06be) (w 0x27844ed875f0d56 0x1a3c397872d0e66 0x253c2808cbc981b 0x3f45ff850f0032)) (q (w 0x51c0a28b6b117a 0xb1c0da8c0d1676 0x11f423888770822 0x147c28c877b17e6) (w 0x26bc4d688ef05ba 0x8944dc8979129a 0x290c4b38079132e 0xa241ae8c708ef7)))) (q (q (q (w 0x1b0c4e681190be6 0x280459d81450d56 0x1fac39b876313c2 0x1dec2a987f70fda) (w 0x25344d688ef0d1e 0x290c4b38079132e 0x1ea459d83c88ef7 0x1f1c39b8a6917de)) (q (w 0xe643fb87eb0d82 0x2aac49b85590e02 0x23bc28c851f00f2 0x259c521894d135a) (w 0x143441b4701932e 0x1a742e5862916d7 0x17fc35d866b0cce 0x31c60da8383142e))) (q (q (w 0x1c04234847d10ee 0x26bc478821f0542 0x26fc376834d12ce 0x1c0611289b90ef6) (w 0x25344d688ef17e5 0x146428f8967132e 0x17fc42d888897e7 0xe0c1ad8a17185e)) (q (w 0x21dc20882c7036a 0x2fcc234847d08e2 0x23c428f85190e02 0x25344d789ad11de) (w 0xd34521899712ce 0x26e43bd89bf0dda 0x8341154701844a 0xfd41d98c069113))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc3f78737153e 0x31c22a8c0790aa2 0x11a423e8877058e 0xd3437687010aa2) (w 0x87c4b3877b137e 0x26e44bc89af11e2 0x16ac5db4551844a 0x2fbc2f188fe8e03)) (q (w 0x1cc63b88768ef7 0x145466b82bd0692 0x23fe4dc88f1135e 0x76c13b80af0a4d) (w 0x204c30087630456 0x18b43508bef106e 0xdac36986d10c22 0x335c15e83490dca))) (q (q (w 0x268c10688f1135e 0x87c28a89c10e02 0x2cbc17e40af92f2 0x270447f80ae84ef) (w 0x1c2466740af9372 0x1cdc4f08c210d56 0x3292293c7f70fda 0x20042b685750cea)) (q (w 0x1aac42688470f26 0x1564241842b0852 0x23bc3478c6b0a4e 0x1b41f2894d135a) (w 0x20da47fc07300ca 0x17fc05686bb0d3a 0x26fc3768383142e 0x6d416389af11e2)))) (q (q (q (w 0x1aac544856c815b 0x23fc0564a438852 0x22f405b80b90682 0x6d466580d501a6) (w 0x1cc43b82c70942 0x265c4d788f100be 0x3d429340ad9372 0x1fdc39b81471676)) (q (w 0x20043948cc28a4f 0x120c21586ab108e 0x332c45e85270ab2 0x26b447780c30942) (w 0x120e1f289b9129a 0x1fdc39b8c6b0289 0xd7416882f88a4f 0x276c6708c6f0eda))) (q (q (w 0x514397872d181a 0x23bc208877318d6 0x120a394c94d135a 0x1ca423c8877058e) (w 0x1a3c4dc85270ab2 0x120e2f88a4288f3 0xe0a23cc47912f1 0x26fa293c2c7036a)) (q (w 0x147c28a8479186e 0x11e605789790a32 0xb1c25081b5190d 0x2b423c47298dda) (w 0x1454057851f0a32 0x15441128979132e 0x2fbc224858c815b 0x8aa057c20d0ac2))))) (q (q (q (q (w 0x1cdc3b181471832 0x19fc0398bef1026 0x1b4c36888770c22 0xaf4106836b18ee) (w 0x1c0466b89a30692 0x1b944d788f1043e 0x189c5b644799372 0x1b943138bdf0b56)) (q (w 0x27042a284788e03 0x15441128979132e 0x21446108b2a88f3 0xd741af81b51876) (w 0x280435586c70be6 0x1fac39b876313c2 0x154c19687f70fda 0x1bb44df868f15ce))) (q (q (w 0x25344d688ef0a96 0x1af41f289b9132e 0x12d43ea485190ee 0x29a43bd86aa8fab) (w 0x154c3f687eb13c2 0xf2c26c477b8d1e 0x26fc2868c1691ff 0x21443ea89a30ef6)) (q (w 0x12841638997096a 0x21464dc807310ee 0x280433486110d85 0x154c4d187eb0b56) (w 0x21423bdc68f0ef6 0x89423c8979015a 0x61c06748518aa2 0x45c666418781aa)))) (q (q (q (w 0x29a40a2858d1487 0x154c3fb87eb0e6e 0x1f544d18561041a 0x15444cb885112f2) (w 0xf442064851815a 0x1ecc3b64b2b8b56 0x17cc30f83c506ba 0x2fbc057858d0d8e)) (q (w 0x27845348a010d56 0x26fc3f687eb0d1e 0x26b447786ed0aa6 0x2cbe106856107ca) (w 0x2cbc3bd8647137d 0xb1c4bc8b2b1346 0x2b442889970942 0x21dc032805f08f2))) (q (q (w 0x154411289b900e6 0x121c249883688f3 0xe8c57c84c48ef7 0x214423c8c2d096a) (w 0x2b64bc8551015a 0x123c20d80a701a1 0x143c2808cbd0172 0x2ffc4d788f11482)) (q (w 0x68c45e8877058e 0x26e4056819b033e 0xec2056c22512f2 0x414112c4c50872) (w 0x6ac0664479800e 0x107405c848f0a26 0x214634f86ba8aa3 0x2b9a57ccc0b1399)))))) (q (q (q (q (q (w 0x4464c4b2f8d1e 0x2fce00583b0976f 0x1662603c4c50872 0x1b7431386cd0cf6) (w 0x19ec2cb4c0b8b52 0x302c31383ef0d9a 0x204a605c6dd0b52 0xdbc5f34c0d8f26)) (q (w 0x147c28c8772982f 0x147c28c87c69833 0xa1e14387589843 0x74463a82ef0ae1) (w 0x5462142ef8396 0xecc4674c2f936e 0x310e2d4868a986f 0x2552637c6dd0d15))) (q (q (w 0x1d7c1154c718a8a 0x83466c858c98eb 0x1cd409f4c878ac2 0x329636b8a4c9933) (w 0x8b4598cb310289 0x332e2f286549987 0x93a666c4530949 0xf2215ec2bd0566)) (q (w 0x1cc42ab4ccf8f5e 0x137266bc14719ab 0x336e0998cd987ba 0x153a056c3030159) (w 0x44c00b4cc7998e 0x1a3c55d4ce58222 0xf2c1e98c1c99d3 0xbcc5f68184983b)))) (q (q (q (w 0x5400887e297db 0x12d45054ceb9356 0x33be34886aa99db 0x33c61e5854309b1) (w 0x1092672c10519c9 0xe541c881d715ba 0x165c14b821a95bb 0xaa46434cf38b36)) (q (w 0x159e2ef8566990f 0x33d6206802f0809 0x18f267bc1050989 0x24ec5578cf98536) (w 0x33f621e8ca499f7 0x1a925d3c32d174d 0x8843264cff89e2 0x3406413856f17a6))) (q (q (w 0x1b0a681c4bd0725 0x1b0a682c553144e 0x2dc0684d078d1e 0x130c1794d09856a) (w 0x3436374868a9a17 0x18fa687c7890455 0x1d464d4d1188ae 0xe642f8856c9937)) (q (w 0xf1602383c49a27 0x251c68ac21305f5 0x345e3b687690e0e 0xe241c383ed1261) (w 0x34c01480d09a33 0x347625a86869a37 0x166268fc53b09b1 0x1af42cb8aeb95d6))))) (q (q (q (q (w 0x348e22e83e09a43 0x2c1c84d258b22 0x131428184f901ba 0x11f42ab4d2780b2) (w 0x2c2695c1a31a53 0xa606880d30052 0x14dc696c4850ab9 0x184c3478a0e9a5f)) (q (w 0x64414c80c09a63 0x1a3c5ad40c18326 0x60405842998c26 0x34c1338031087e) (w 0x116c1f14031819a 0x2f7e3138bde96b7 0xf82699cd250d99 0x4b45234d35809e))) (q (q (w 0x2ef60268bbc948f 0x134a69bc5fb0cd5 0x28f42694d398cde 0x1b6c3814a3d8aa6) (w 0x34f602787c29a77 0x34fe22e85910c79 0xf826a0c0850725 0x350e26e84db08b6)) (q (w 0xedc2c44d45897a 0x184c3644d478c2a 0x194c58b85589a93 0x35363378a3c9a97) (w 0x2fd42c44d4f95ce 0x1aca5fac3bb138a 0x2e644e24ae195c2 0x17f40fb857a9733)))) (q (q (q (w 0x165c1f785989aa3 0x35562b2857a9aa7 0x355e2d185650af1 0xeec26b4d598bc6) (w 0x357623d86549ab7 0x357e2d185651aa5 0x1c226b0c6190d85 0x1044430811b023e)) (q (w 0x112c2284d638f8e 0x28044eb8619076a 0x114651a85888897 0x15844ab4d6589ae) (w 0x28d651a858c92af 0x192a6b3c3d10809 0x184c5be8a5594aa 0x35ae37086d09ad3))) (q (q (w 0x2dd26b6c0751785 0xfd25bac9d714d2 0x2dfc3624d6f8f6e 0x35ce2b0856e9ae3) (w 0x35d628b84af1479 0x17ac57289e30d65 0x35e609084d49aef 0x5026bdc5650d0d)) (q (w 0x18446af4d7d81ee 0x360631786d29aff 0x360e369829d032d 0x2c3e1c38389161d) (w 0x1b326c2c3cd0b2d 0x12d44ff4d878c4e 0x362629a86d293ff 0x2c1c24d8b8c5a))))))) (q (q (q (q (q (q (w 0x363e2458d8d802a 0x36461c6838715a1 0x308a6c9c26f03f9 0x363a6cac38d0712) (w 0xe9c2624497892e 0x365e29c86d29b1f 0x366631685470da5 0x181434d83510d75)) (q (w 0x367608783849b37 0x15725b2cb65100d 0x1c544034d9f891a 0x368e2dd868a9b43) (w 0x369626d845b09b9 0x31ba547c1af151d 0x1df41714da78b82 0x36ae36b893a9b53))) (q (q (w 0x13126d6c5af0d15 0xc344a64daf8872 0x1e0c40185709b63 0x25046ca88fc9b67) (w 0x36de2a084da9b6b 0x291a24bc945092d 0x2bd45824a47896a 0x168c3454b059022)) (q (w 0xe2c16587ca9b73 0x1a2a3e5c68f071a 0x12d426c4dbb8dbe 0x136402c84da9b7b) (w 0x4cc1ec84de9b7f 0x370625a8dbe87b3 0x165c10c84610c7d 0x12ec0084dc38b36)))) (q (q (q (w 0x298426e84df08aa 0x29860268057081a 0x1a2a6e2c13309c1 0x181c0fe4dc78de2) (w 0x372e370868a9b93 0x25244438b0b11f9 0xe24379830d0616 0x25443e589169b9b)) (q (w 0x34823e5c6eb0606 0x170c3454dcf8cf6 0x374e03a81449ba3 0x33e63668cf90da1) (w 0x35e26eac5c10d15 0x5126ebc38b0712 0x1bac4a84dd98242 0x14745be868f1bb7))) (q (q (w 0x377e16582e29bbb 0xe0a6f0c1a315f5 0xf542054de38cb2 0x379e33e8dbe9bcb) (w 0x125a6f4c533149d 0x446c644978022 0x21462fc88509b1b 0x125e2458945092d)) (q (w 0x15726c6c9451b19 0x9d43064deb8a6e 0x37be25c8d8e9bdb 0x37c622a84570da5) (w 0x37ce29b852d1b19 0x12422c80c90181 0x2e0a060c19102a2 0x7142ae40c9896a))))) (q (q (q (q (w 0x16a46ca89409beb 0x37e6185894c9bef 0x37cc6fdc1b90ab9 0x9cc3064df38a06) (w 0x253437a8df29bfb 0x37fe25d8dbe9be7 0x2fda700c6f50d15 0x365410289411702)) (q (w 0x1d8c3ff8a69045a 0xfc43e087b90f6e 0x24c443382a900ee 0x121424684531292) (w 0xe1c1c48d8d092e 0x37cc27c86a708d2 0x14144a843f1929a 0x1bc46e843f187e2))) (q (q (w 0xfc46fc88fc892f 0x219e57a8d1887e3 0x10cc1f84d8d9022 0x2c3c49c43f19be6) (w 0x36d2587c7bd07e2 0x2c3c49885c70b5e 0x375c0564b0f901e 0xfc449c8307110e)) (q (w 0x1ffc6c889171b6b 0x250449e8d951016 0x171c2d785bb11fa 0x36d26c8cb0f0fba) (w 0x36526dacb0f0fba 0x168c4a08d8d9b1a 0x3644498847b1b6a 0x36326cac3f11272)))) (q (q (q (w 0x24e46c8893108f6 0x219c4024d8d87e2 0x25042d1893d15a2 0xe1c6ca89171b1a) (w 0x3644498847b071a 0x2aba402c3f11272 0x16244aa861118e2 0x1ffc5348bf71872)) (q (w 0xe2468c87b90f6e 0x3644498847b071a 0x16f449e83f11272 0x201447e85b11282) (w 0x2fdc34d8bf490cf 0x1ee43db87ff14d2 0x24d45658d1912aa 0x16c42de894110ce))) (q (q (w 0x24c423d880511fa 0xe2458787dd1b22 0xfc449c838d0716 0x357c5fb48058d16) (w 0x377436189410c22 0x1f643ef87ff10b2 0x14741c5838909a2 0x255434783f11272)) (q (w 0x201437589510dc2 0x1f2c57a8dcc90cf 0x1b844aa83f11272 0x36721f8c8051262) (w 0x299c5fb8d8f0206 0x2a0c3fe88a9096a 0x245c34782cb105e 0xc341818955110e)))))) (q (q (q (q (q (w 0x20141c6838b0dc2 0xfc443389350d4e 0x12f625e84e887e3 0xf446798a610b35) (w 0xfc46ed47cb8b5e 0x28a436443f1900a 0x219e2b287ca900b 0x1704454c6f30d15)) (q (w 0x29861f8894912a3 0x1a2c1f886f31291 0x126c05580d4961f 0x2c3c2ca8df697eb) (w 0x25241c3838900f2 0x24c4186888707e2 0x170c454459594c2 0x25242ca88fd14c3))) (q (q (w 0x10121f8c94d07e2 0x121c2db8595874e 0xf342064b0f8796 0x31c622a840697ef) (w 0x346609784df010a 0x136a6c6c3e109b1 0x1a042bc4d918976 0x15f46c985789b2b)) (q (w 0x2b7a6cec6811b27 0x3fc6f74adf81da 0x9b613681fc9b6b 0x101a0b0c1610655) (w 0x27ec17d4dcd811a 0x2fc61b68bf09baf 0x137c26d83dd1a05 0x117402783e29a07)))) (q (q (q (w 0x29626edc405081e 0x7f26eec35d06be 0x12245ee4df38072 0x37de3478d0497bb) (w 0x2c00880150fe9 0x37452f4df9912e 0xc96192816694bf 0x380e24284910021)) (q (w 0x276c09089fb05f1 0x144445d4e0593ae 0x2c6754e0781ee 0xbb416d4ceb9356) (w 0x140467542ed81c2 0x12ec68f4e098a1e 0x29760958a5c9a3f 0x1aba705c3250321))) (q (q (w 0x1aba706c68f0672 0x181c2bf4e0f866e 0x49462081ec8c0f 0x1db43b487070e9e) (w 0x384612e86b28e9f 0x384e14e84650c79 0x298c19b8e1105c1 0x17942b74e1193c2)) (q (w 0x385e2a286d29c2b 0x1aaa70ccaf707ed 0x23742f28c511512 0x3876309858a9c37) (w 0x320e0e581cd1905 0x134a70fc68f11ed 0x15c446e4a499492 0x388e03981469c43))))) (q (q (q (q (w 0x2c00880150391 0x389609082fa8393 0x1c0a713c4b51b1d 0xc0c4774e298c4e) (w 0x2bee0d08afa9c57 0x1b4a716cab90ca5 0x1b12717c6110a2a 0x19f426d4e318f1a)) (q (w 0x38d6534858a9c67 0x2df271bc8390eb5 0x389271cc68f0a3a 0x3872712c1cf039a) (w 0x1b0a70ec1d1039a 0xbea71dc68f0a3a 0x17946284e3d8f26 0x6740a34e3f91ba))) (q (q (w 0x390e22e83de9c83 0xc344774e458b32 0x3926308864a9c8f 0x237462885e511d5) (w 0x722725c5bd0b86 0x726472850f0a02 0x13146c783971c41 0x230a472c1d10396)) (q (w 0x23446418e218616 0x1e3c3af88ef11ca 0x73c0e6812105f6 0x391c43f82e501da) (w 0x72c0e787c5095a 0x298c71588c703a2 0x1d7c64148e58ffe 0xbec2dd878f11a2)))) (q (q (q (w 0x21fc354812118a2 0x392c461830d05c2 0x231c0e581cf039a 0x1a3c47b8dcb1c56) (w 0x23944778a630ffe 0x1aa43c58e248d53 0x1aa4723887e8d53 0x239670e88e08d53)) (q (w 0x182a628c6271a41 0x228270ec44104ea 0xcb41704e478a22 0x393638a88129c97) (w 0x391a18fc31f0eb5 0x542723c2e501ee 0x298c7234e4f8362 0xc3443f8e250f16))) (q (q (w 0x38ac46381cb039e 0x21fa354c6a911e6 0x18bc4064e25861a 0x1aa635488ee9c8f) (w 0x1632628c5a918a1 0x200c115857107d2 0x1df43c18a690ebe 0x7460e881cb039a)) (q (w 0xb94632c39718c9 0x238403c81d105de 0x16a443f88dd11a2 0x1a2c18685b50b82) (w 0x1bcc53088c3096a 0x38ac46381cb039e 0x320a0e8c6a911aa 0xbbe23d80791c32)))))))) (q (q (q (q (q (q (q (w 0x16ec6048e1f1c35 0x23cc46c82ef11a2 0xe5c28881c90a0e 0x3b407b84c51142) (w 0x7444758e2b118e 0xb9435488d5096a 0x231c0e581cf0d16 0xbbc468487f9c56)) (q (w 0x13141cb81c919e2 0xb9454180ed1142 0x23cc46c88f70d1e 0x21fc37586f50dc2) (w 0x74447581cb039e 0x231c35488d5096a 0x19145f741c99c56 0x16bc46e88e11ae6))) (q (q (w 0x72c375868b0b76 0x23920e7c1d111d6 0x372c20588f707a2 0x23cc71f85bb074e) (w 0x320c02f88d1039e 0x72c0e68bf90456 0x1aa446a81d111d6 0x200c3af877d14d2)) (q (w 0x72671081c90f06 0x38920e5cc650ae1 0x4a425e41c98392 0x19ac22b8640839b) (w 0x17c11541cf8cc6 0xbbe38a8e4a83a3 0x1df225ec4a30ab9 0x1a9434346a99c6a)))) (q (q (q (w 0x39e19480e702be 0x23ba43fcb7f16f9 0x36c444341c98392 0x158e1c68562910f) (w 0x37b21c6c38d0f61 0x1b6c6cd47b18882 0x230e36c8e289143 0x36da463c2c718ed)) (q (w 0x346a248d1896a 0x17de2e985f691ab 0x112a2a8c4130aa1 0x6ac65e444b8a46) (w 0x11e625c847891b3 0x112a380c4190e01 0x25c43b444b88da 0x21c4a748dd9222))) (q (q (w 0x3745c348e19222 0x23ae2b08ad091cb 0x23be0e480f51869 0x222a479c015176d) (w 0x2ad247bcb8d1566 0x9f418a80d9008a 0xbec11482e505c2 0x1e4c3b18715159e)) (q (w 0x2ace0e4820d0596 0x2acc114825505c1 0x83416587630e2a 0xa2414382289567) (w 0xa1e5f7820d18f2 0x9402280d90e0d 0x276c172857105f6 0x1d6c3ac8a630ffe))))) (q (q (q (q (w 0x78c2b083f10596 0xb9206cc1c9041a 0xb2c38a8ab3003a 0x10b41cf4ab387e2) (w 0x15c42b7802107d2 0x3641158ab3100e 0x8342c6876d0f56 0x78c16582870ac2)) (q (w 0x2ad60e48bef0baa 0x12ce34c84b30f91 0x1a663e387a5073d 0x12cc63147c9885a) (w 0x10b412c8ab50f92 0x201c2b8856f07d2 0x175405783f11566 0x8ac020822917de))) (q (q (w 0x7242b0820d0b1a 0x12ce0f582e487d3 0x1f2610780650455 0x375a559c6291aa5) (w 0x1352568c9db13ae 0x2e1e1dd84b10236 0xbda5c6cdb305c9 0x162a18bc315062e)) (q (w 0x9fc13e8b119622 0xe42bb83b0976f 0x11ec2f28ae097f3 0x318e1dd8588986b) (w 0x3282632c1210285 0x46c2694c779326 0x2b9448c87ec98f3 0x4a43e94c838bca)))) (q (q (q (w 0x1f9c2924129825e 0x179c2b645258ed6 0xbea3f3c6730732 0x59a650cbd9181a) (w 0x32f60cb81990352 0x351609182d305f5 0x20da0f7c25303dd 0x1b526cdc5470a7e)) (q (w 0x2b245d74db18c6a 0x36ce2f28d309593 0x36de240847d12c9 0x153a6f6c6d7155d) (w 0xa1432944e589ca 0x19bc6b04e1984f6 0x2e4e1b58b929ac3 0x2de270dc7ff1051))) (q (q (w 0x13c26f4b7986de 0x17a452c4e1f8096 0x7242b8856f085a 0x2e161e88b849c43) (w 0x1b0a6e6c3a91b99 0xf1a712c6950a42 0x148c52c47b58f6a 0x2a714c1c90a42)) (q (w 0x1112715c499091a 0x72451044458392 0x20ce0e488329443 0xa37dc1c90df5) (w 0x72437f40038392 0x1c260e487088dff 0x1c1a57ec1c915f9 0x7243b647078392)))))) (q (q (q (q (q (w 0x113e0e4844e8edb 0x1c923b4c1c90ed1 0x72439347258392 0x8ee0e4823a8e4f) (w 0x2962430c1c910c1 0x72461d4a598392 0x319e0e48c669877 0x1e7a07ec1c901f9)) (q (w 0x7244a3479f8392 0x345e0e48d16928f 0x37726b1c1c91ac5 0x7243a74ddd8392) (w 0x1c1c3ab82148393 0x25bc0f189028e9f 0x9bc13186649c6b 0x1c6637d87189c7f))) (q (q (w 0x1c1c3a84e4b80fa 0x11ec53941ed83da 0x394623d865294e7 0x5400580110ff1) (w 0x1c242084e53930a 0x11ac1da83ec9cab 0x39660df83829caf 0x29a417d86750b15)) (q (w 0x38c45674e5b8f26 0x38c6108861f06be 0xb2c72ec1e305c9 0x391e7238d3a9cbf) (w 0x7b2074c0e91715 0x8e17082e30046 0x7b613982690705 0x9ce28d85170f8d)))) (q (q (q (w 0xcae33d86830655 0x26da5c5c2051761 0x48417c4bb186d6 0x86c2cf4e618596) (w 0x176c2f086ba9cc7 0x32445c58b709ccb 0x1662733c5df0bba 0x78c1174e698b42)) (q (w 0x166402d85969cd7 0x39be2ef85dd1cdb 0x2b3a6e2c3dd1b89 0x28843624e71841a) (w 0x27be34789ee9443 0x258c739c5bb0af5 0x176c1148b7103b6 0xc0c6f94e758bbe))) (q (q (w 0x90c2da85790af6 0x39de4d785df0bb6 0x363273cc2db0d0d 0x29626c6cdc1096a) (w 0x32bc3614e7b8bda 0x29a450082fb0b1e 0xb2c73a875913b6 0xc0c6fc8927041a)) (q (w 0x108c20f8419061a 0x1e2473a4caf8c26 0x48410682cb05f6 0xc341818df9124e) (w 0x25d4211841f0832 0x2434150868f195e 0x264c73b89ab135e 0x1c2e385882a995f))))) (q (q (q (q (w 0x32bc4d9837b1cc9 0x1b3c4db4caf86fe 0x17742f0837f195e 0x1b843674caf86e6) (w 0x97c198876c9ceb 0xb842b780d9050e 0x1d6453187ff14d2 0x26cc0f182290eb6)) (q (w 0x3994493820d0596 0xa841bf837b0606 0x243465785610ba2 0xd7412f8ab481b3) (w 0x298c1658e7105c2 0x15bc3ac8a6913b6 0x15840f1875b0ffe 0x32be3758e64850f))) (q (q (w 0x8a25b2cb650add 0x3644d74e77850e 0x36418589ae81b3 0x3646d6899e81b3) (w 0x8bc48c875a9cfb 0x249c4d981e30bca 0xa841bd8303195e 0x1d8c54f8e66995f)) (q (w 0x209632a882d104a 0x31dc2d48caf1355 0x107c20c84230b46 0x267c2d8890d00f2) (w 0xb82657c96301b2 0x78c165822f152a 0x166473782309ccf 0x267c2ef85dd195e)))) (q (q (q (w 0x1bd473e4caf81b2 0x32bc2d78d53130a 0x3644cf85df0bba 0x32be02b819681b3) (w 0x135a73ec12115a1 0x1cc1164e7f8242 0x1ed638487b49d03 0x15ea741c5e50c99)) (q (w 0x19dc6bc4e8583b6 0x3644d74e8785f6 0x108c20f84191bf2 0x36418689ae81b3) (w 0x15ec6f9857881b3 0x177c2ed82430833 0x108e25887c48487 0x64a1c6c38d0f89))) (q (q (w 0xecc58445db82a6 0x3a261d7857e9be7 0x15ba745c12309a5 0x2962746c25b04be) (w 0x78c73b4e8f8512 0xeec5cc4e77841a 0x1ee38c807a9733 0x2e6238cc079045d)) (q (w 0x13625ccc9d714d2 0x113c40f4e918a66 0x3a5630b8a589d27 0x3a5e56d87f317a5) (w 0x39be2cc8e6f0435 0x78c6b98a6b1569 0x9242ee8e6e94d7 0xcc453542498bbe))))))) (q (q (q (q (q (q (w 0x29ae2f2883f066e 0x264a737ca6917dd 0x9244cf824314d6 0xc0c1858927121a) (w 0x1bac4d986f31356 0x147455d42438d16 0x926347847b0bca 0x39d274cc3b31615)) (q (w 0x17742f089b71762 0x35cc110858a8bbb 0x34024dbc7ff1012 0x211c4248a691002) (w 0x318a5d8c5611082 0x1f6c40489c50ce6 0x340628e8e3b10aa 0x11ec74dc51d0a9d))) (q (q (w 0x131408485129d3b 0x17242f288249d3f 0x258c321821f0ad2 0x3a860c180d0904b) (w 0x17a62f485e714b1 0x2112751cb750e59 0x1aaa422c70f13f6 0x2a6c5be49fb9762)) (q (w 0x19cc4048c629537 0x184c5be8a9b10aa 0x179448c4a9b8776 0xb82752c1e318c7) (w 0xa1c5a84ea783c6 0x1e41818927041a 0x16d4486899f1326 0x26ac5d285c30b52)))) (q (q (q (w 0x26ae44b85dd0486 0x1e145d2ca3f15c9 0xcb445c82e1033e 0x90c3448e6506a6) (w 0x78c16589ab112e 0xc0c493830b121a 0x82c22483c89d53 0x208c5a883f50c96)) (q (w 0x3a943d9875b0f72 0xcc419b82a30eda 0x20fc2f288250492 0x1e423d8ea91366) (w 0x17444cf85af12c6 0x26ac44b85dd0486 0xc0c493830b121a 0x204c1778e648793))) (q (q (w 0x1a24535894b1366 0x78c16585dd0486 0xc0c493830b121a 0x2434752878a85df) (w 0x209618189270616 0x14cc38380191a05 0x81c08b89750eda 0xbe46088e610416)) (q (w 0xe0c1ad8825159e 0xcdc19c88b90382 0x26cc41f832d0662 0x267c1e489850a0a) (w 0x25142e888e905de 0x225c121868901b2 0xb2c185890d1356 0x2b9206cc303124e))))) (q (q (q (q (w 0x67c07b81c195b2 0x1a2473283531172 0x1e418189271356 0x258c44b830b121a) (w 0x90c06c89930b76 0xb6c07288d485df 0x26cc68089751a3a 0x177c12685e105de)) (q (w 0x184c2dd89630606 0x168c4cf85dd1356 0x93612180d91326 0xbec177cc0d0b1d) (w 0x36321e4c1210776 0x26141e489750a66 0x258c309820d049a 0x264c2d185bb133e))) (q (q (w 0x249c48682cb01b2 0x90c20f83030616 0x3664d588970bba 0x362121c05507c1) (w 0x78c70a40d9861a 0xd6c730424d8ac2 0x17464a38768883f 0xb822eec51d1cfd)) (q (w 0x187436145df859a 0x1c9440a45e18a3e 0x209623885588c3b 0x2bf244bc07907ed) (w 0x375a45cc7690416 0x1c22474c121041a 0x1ab2486c11b023e 0x2964493c6930662)))) (q (q (q (w 0x258e30d8768928b 0x192a4bac68f16f9 0x2bf24c2c65304b2 0x1c9c3a94993877a) (w 0x3644d7499f842a 0x26ae251866681b3 0x162a4d7c36b1b2d 0x184c5be89b38cda)) (q (w 0x2e661068b9895b3 0x162a608c12515f9 0x195268ec2810512 0x11ec2a74d9784be) (w 0x399602a81909c2b 0xf1c02080470459 0x1c241e184d49cff 0x1cc1174ea9921a))) (q (q (w 0x3ab6023822a9d57 0x311a757c79d06c1 0x192c4d44eb186d6 0x3ad615083829d67) (w 0x7be11581ef0459 0x1e6a75bc15d031d 0x2f9a11dc33f0476 0x104219fcc5b069e)) (q (w 0xb443b6479b876a 0x316e00e8c9e97cf 0x175e2ec85d7105d 0x112464fc6950821) (w 0x27b275cc6c90d8e 0x15fa4f6c2cb03ba 0x78c4f64ebb8c0a 0x3af605a805c93db)))))) (q (q (q (q (q (w 0x3afe2d086271075 0x20ba760c7730ac5 0xa8c3b44ec38ac6 0x16dc2c04ec5854e) (w 0xcc42ef4ec78bf2 0xbdc18e882e8bbf 0x3b2633886aa863b 0x8aa020c0411d59)) (q (w 0x10426a8043007e 0x106019826c807f 0x10e0ee833505d1 0x1b3a136c12301b5) (w 0x189c7344ead8c4e 0x1a41f94e698aca 0x8342c74ecb877a 0x1afc3098ec29d9b))) (q (q (w 0x3b0e12e822e8d7f 0x303a767c5a10af1 0x18140fe4c0f8246 0x3b3e2b28ece8c0b) (w 0x93a1b4c0d906d1 0x36450b424f81b2 0x2b1606c8ac4942f 0x2c52580c0d91601)) (q (w 0x36455b4b1581b2 0xd0606c8340956f 0x20325c8c0d91721 0x3645f5480d81b2) (w 0x2e06c800a97d7 0x4249fc0d9127d 0x36400a401181b2 0x1ca606c8728802b)))) (q (q (q (w 0x301a46cc0d911b1 0x3646254c0781b2 0x2fce06c8bf29897 0x349a15ec0d90579) (w 0x3645ef4d2781b2 0x307606c8c1c97bf 0x219a3e5c0d90f95 0x364701486781b2)) (q (w 0x38ae06c8e2a9c07 0x391a479c0d911e5 0xb4441740d981b2 0xc76168831c905f) (w 0x1952723ceb1125d 0x3b4632586250546 0x20ba769c25f1bb9 0x6e4447482f8d26))) (q (q (w 0x2c3fd4ed58362 0x14966ee85249daf 0x2c76cc0150fa1 0x3b6e24884851c06) (w 0x2c00a80110fd1 0x3b7e0d688ba9dbb 0x217e0da81ad10bd 0x3b860d681b91161)) (q (w 0x3b5e00a80111dad 0x1f0a031c06307e9 0x3602771c00b002a 0x382c0cb4d8186de) (w 0xb82705c12b017a 0x4476c4ee58ce2 0x3b943574ed98016 0x3ba61de84d49dcf))))) (q (q (q (q (w 0x2a4a6c1c36f1b05 0xdbc6d84a9388d2 0x360e6c18bea9b63 0x15d2774c1251dd1) (w 0x1840a24eeb8bca 0x3bb60ae824e80c3 0x2c00a8011002d 0x12742e28668802f)) (q (w 0x3b8e0088ee29ddf 0x852778c6170ca5 0x351460782158502 0x17146ed8eee9de7) (w 0x186c3624ddb8586 0x97612e82e09ddf 0x190277ac61b0c99 0xaf41c14ef7890e))) (q (q (w 0x3916722859a9df3 0xc9c2cc4efb8b62 0x3bfe3d8803a9dfb 0x24ca58bcb170ca5) (w 0x384c0ca4f01804a 0x203c42c8ad89e07 0x248a782c7dd0fbe 0x35fe5be86c31afe)) (q (w 0x253a783c04b0269 0x20da784c1270256 0x2fc2785c48d0932 0x35e25f8c24f051a) (w 0x4840a04a35946a 0x3c3e29b88369e1b 0x21da788c6310ccd 0xed46b74f1381a6)))) (q (q (q (w 0x184c5d04f158896 0x2c4e5898af09743 0x183278bc1270f99 0x9ca21dc57b0876) (w 0x182c6524f1995fa 0xc6477a4f1b99fa 0x28866ee8a209deb 0x146c23783c10e19)) (q (w 0x3c7e37089a69e3b 0x3c8630b82110b15 0x5273dc5eb1cf5 0x35aa791c4fd0a16) (w 0x1647324f2586d6 0x3c9e14286c49ccb 0x512794c59d1345 0x305c5f54cdd99ba))) (q (q (w 0x20e641c872e982f 0x3cae2fd83a50b01 0x2e441a7862f1601 0x3cbe28a8f249e5b) (w 0x13ee27d85091dad 0xf8a284c0670285 0x3cc6205840f08a6 0x1602799c6110b39)) (q (w 0x3cd62df81f50756 0x3cd279bc3bd1ca9 0x3bfe0fa83ab1dfe 0x50279cc681156d) (w 0x35c45e94f3b963e 0x35c6140879e97a7 0x3cfe7308f3d85f6 0x271230ec61d0be9)))))))))) (q (q (q (q (q (q (w 0x35627a0c47b16b2 0x11426acc64b072e 0x2a6c1dd89c50cda 0x68c240855888a3) (w 0x3d0e249866a938b 0x37c441b86a11725 0x14e40dc855d0866 0xcdc6b84f4586d6)) (q (w 0x3d263aa82729e8f 0x3d2e1e183c11ca9 0x34a799c3b31e65 0x14744c44f4d8172) (w 0x1bbe3538a330dde 0x167a7a7c457106d 0x18cc5574f5187be 0x2b8e1ad8ae29ea7))) (q (q (w 0x96e18a825b0475 0x357a7aac47d07e9 0x184c2284f57864e 0x3d66396814088a3) (w 0x27b27adca6907d1 0x2bb426949ed83c2 0x3d763ae822e95db 0x3d7e10583bd1669)) (q (w 0x2e72019c0330309 0xf7a5cec3830542 0x1dc5e14f6180aa 0x3d8e23e8bc89787) (w 0x3d962d485b5131d 0x201c3fe87631eb5 0xb2c2b081e30ade 0x3d9e45083689eb7)))) (q (q (q (w 0xc727b4c0771611 0x118449d431d93b6 0x33ca49dc69b0d9e 0x2bf47624e439c86) (w 0x2c0e0d18b029ed7 0x50a711c1a31c45 0x34bc27d4ca99952 0x20ca27dc1b90dd6)) (q (w 0x18a42ce4f6d8086 0x3dc64f682e49edf 0x50a7b9c5ff06d1 0x3dcc5264f75963e) (w 0x18a43344f739186 0x3de605d824e9eef 0x2bb258ccb191d39 0x2b527bdc1250416))) (q (q (w 0x18142be4ad58bc6 0x2144a746058af2 0xeac0fd857c9efb 0x3dfe02b859a8757) (w 0xe9447984870cd5 0x15ec2bc869d057a 0x17e45dc88510cf6 0x23ce31a8d3a8d3b)) (q (w 0x34ee5348a0115b1 0x23ca77ecefd0b35 0x23ce406835106d2 0x1a727c0c0370405) (w 0x443e7469d8b6e 0xaf27c1c0150016 0xf347b74f8590a2 0x2b361d28acc9edf))))) (q (q (q (q (w 0x2aca7bbc4871eed 0xdb41274ab38cf6 0x16a42d589669f0f 0x2dee15a8b7a9f13) (w 0x36127bec08f1ef9 0x98c2bd4d858c52 0x8147994f8b8832 0x35562d08d549e67)) (q (w 0x1c0a7c6c8230c99 0x1f6401f4f8f8c7a 0x357c449403f8eb6 0x35227c8c6110c26) (w 0x5127c9ce710f1a 0x357c490406580ca 0x14fc76e4f958c22 0x3e3e49d8f8e9dbb))) (q (q (w 0x2e7a273c4e702ad 0x2e7e236844b0c32 0x24ca7cbc3970c09 0x185474a4af795ee) (w 0x3e660ee82e09d2b 0x3d427afc1251ebd 0x2ee05f80bb053a 0x3dba795c5b71e55)) (q (w 0x151c5bc4f518b56 0x2e4e3738b9296f3 0x1ea6c2c5ab1b09 0xe243da407b910e) (w 0x9b6169826c8f6b 0x3bfa5f8cb1517e1 0x347054eff8122 0x39ee2e98e7a9c17)))) (q (q (q (w 0x3d2a2f4c5d30bd1 0x1b9c7a24f4b8712 0x3a562ea8e949e8b 0x2eda05dc2950175) (w 0xdac19f42958422 0x2ede0008ef2867f 0xfa2779c46d1e29 0xe2475c43e983c6)) (q (w 0x3c563728f2c9d73 0x9b2710cc6d1c41 0x1074705426d8962 0xcfe372833e9c17) (w 0x3c5275ccc891d71 0x1e46324f1586a6 0x3cb6229859698cb 0x3dbe4b585bb1335))) (q (q (w 0x3e6e534875f07d1 0x1ed2787c52d1e1d 0x16323dac6190c26 0x10f45264f9d981a) (w 0x151c3198bdc949b 0x32f61b78cbc9f3f 0x18927d0ca7d0e59 0x57c0c94fa39d26)) (q (w 0x3e960f082e482bf 0x48451a86751669 0xbec3c48228946b 0x3ea610689a09f4f) (w 0x15942d186331a41 0x3eb6413878e9f57 0x16627d7c6e91885 0x7540ec88f90c4e)))))) (q (q (q (w 0x5400583949f63 0x343444d4fb38022 0x1e40f18b3c9f6b 0x27ce4f98140967b) (w 0xb3c08d8f3b05c9 0x12c408d89f29f6f 0x27464e8814093e7 0x386a7dcce2514b1)) (q (w 0x3e367c68e1b94c6 0x3eee27f850d1dc5 0x2a8258bcb170aad 0x1fdc5724fbd8b5e) (w 0x1e40e04fbf8e6e 0x145428e8e469f83 0x3f0e39881409c8f 0x3f1603c847b19ad))) (q (w 0x20327e3c5051311 0x1b527e4c197016e 0x11247474fcb8c66 0x3f362578a589d1f) (w 0x3f3e27f850d1bf1 0x14dc7e8c0b9032d 0x1fa7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(17,51177306242105847302383458256748167174),(20,515044718053547161499015979150),(24,7674566192526900969608),(25,56825601668094157741260933),(31,15348082927576656674823),(32,98967322140813),(33,11363433064927097757716),(34,1612345298024325127),(48,10330320810210796642311),(49,12101424440460527673351),(50,10330361346455935041543),(61,21761550277852453192908804),(81,126035128835749417312296977),(86,8412530502476195242009),(87,1612345298226110505),(93,8523413693230765957263),(96,67103094448295342832271508),(100,123709488226502),(108,9408979020801499439266),(109,129660319644891343849947155),(115,76776087722471078795387035),(116,116010960257179),(126,19949194611138482535448580),(134,115461875736729),(148,9371914347487110922366),(172,155039394127890),(175,8191340761509778399382),(176,9224227824150620029075),(195,7674638251220450508936),(221,7674552683927042113669),(224,34155733401243940500439048),(228,3456759802112935745219127364654724322785640452),(229,13135027591934862721045),(230,1040449724912705683),(231,633902075796053850299794063534),(232,1333140808999944228),(246,1153051809486839968),(247,732948758531360015135107252228),(254,810742502202318980),(255,1026919682631073957),(256,1026915284316102788),(257,1026919682362613892),(266,10847144917140509089798),(269,95668787273862),(270,126455515512999),(274,1026936177184374916),(280,11879637126),(285,37480611392548597035008028),(289,1035941177416278159),(292,38388006967745193425166409),(294,107599010140683813456879657),(295,102266259734690),(301,37480611401557445557133340),(302,11363685274753373192237),(304,126034501461787381667758092),(309,125357010518181),(310,1932092070642745363),(313,119687567288493311217205314),(315,2287567419519688425480),(321,170427658133519),(323,10957937993567776972841),(325,128452426897000134244352014),(326,1148555905367113890),(330,1612459097813557295),(332,38388006967749042118574128),(350,132503634845858),(365,102266662445202),(374,12483715221),(375,1400679964164538406),(395,170428396429350),(396,1720444884831576111),(398,1860040527677186086),(399,1337598229742911508),(400,126941712344346214680379418),(402,981889732597473426),(403,1144046262788087982),(404,124258908332187),(405,1022421581635739802),(414,140204713017532),(415,1148550411030118557),(416,103915996954786),(427,1148557009375109293),(436,140200551743650),(450,80273342496835),(454,126045163959114853190877234),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(463,1459208065542299652),(464,1459221259950268420),(469,8560320698774204096645),(472,1026932878649892996),(482,12027664488512367419431),(483,12027736546106405347334),(484,33249260460534789583454233),(492,122060220784775),(495,963883583378350214),(496,1035941177416278150),(497,1035945575865442438),(500,886454532439467931273647169540),(503,1121523314164293729),(504,67),(520,15053020595190753755202),(522,923326993851793540),(524,71335183677961894102401192),(525,932334193106534532),(527,1396220893684211737),(528,986377388634980484),(529,15385134050510213890067),(530,119860593524899),(535,15827792847988184350732),(541,623994323909329235073576566948),(546,21104030014092485154287791127778426921),(549,15237582624165011775561),(551,1842030525603495980),(552,38387564200847579160395849),(570,8855473082259450224692),(572,125357748822163),(577,4612235513113841639501),(587,136905372737705),(601,11363649242107861958661),(606,9445818456959444320401),(625,136354073264285),(626,1585320401255948368),(627,1270067325613342747),(628,1040449725517078678),(629,15495814512753716641818),(637,9335174021312796852276),(644,10330505457795518857223),(658,2150173131189928839054456693186604),(659,1153054008510218385),(676,9371954918370892693659),(680,76171218975285291726766216),(689,222108194734179),(691,15436906723),(713,1927609364018274324),(714,1044961021591625926),(744,262463237744553761984097738756),(747,227056332455986),(749,999903581619535899),(750,12618144956902162350105),(751,1387177408666705956),(752,14093884496543895789647),(756,279807395833728110513388732462),(762,13429734148748914294828),(763,307042076661112988414421516332),(770,626467786025566774630070681732),(771,8449626711987856973988),(772,1135039063399366860),(773,1080994217999302828),(774,1135039063399170220),(775,1135037413527748780),(782,277331515939669825596911108140),(784,13503521126143398363182),(785,13503584177088541343790),(786,13503584176538181550126),(797,1144046262788341934),(798,1080995317645164718),(799,1144046262788145326),(800,1144045712428351662),(803,139104865738967),(828,1909593318791725106),(844,262470492037476336092465086468),(846,77380587593330981982404770),(850,1144052860663316666),(852,1391672764910026790),(863,8377635460247446709232008524611634),(887,1157564209098907735),(893,1751936540138848260),(894,8191210140627708854419),(895,1769950938648330244),(896,9408924972109419585698),(897,1153061709319880894),(898,124824616366432827151122451),(899,1823994134176776196),(900,1842008532686258180),(901,202866405654608),(902,29319919505397767626555414),(903,1544804497485185046),(904,3800452665382795550742),(905,62870046267194771252543621),(906,3547445),(907,1481701871268839432),(908,10920801280799883427865),(909,3252489),(910,3350797),(911,3514641),(912,3547409),(913,126033542186047456325828627),(914,1751958533056086060),(915,1769972931565568044),(916,76473450466214450390384785),(917,1148550408748531869),(920,2892057),(922,3514649),(923,3547417),(926,3318043),(927,3350811),(928,3416349),(929,3514653),(930,3547421),(933,3318049),(935,252559716987521837668862312452),(938,3252519),(942,2892073),(943,3481897),(945,3547433),(946,126035017979635242799349786),(947,14352044320389790793794),(948,1783483730447679532),(949,14499618272979467206722),(950,1819512527466643500),(951,140202833264782),(952,14794766178158820032578),(953,14942340130748496445506),(957,1117025213370474697),(959,72845455256526777146785932),(960,3449141),(963,14056905428455328612372),(964,2548009),(966,3137847),(969,3547447),(970,34156139337704901708029969),(971,15237560095721782919194),(972,136353871487108),(973,1010191111911895880212456988738),(975,4649056922774018572332),(977,80273342496875),(978,3252549),(980,3252551),(981,3318085),(984,138554573168781),(985,3318087),(986,314470926228392185669124931588),(989,3023177),(990,3481929),(991,2941257),(993,756685010740740136),(994,1878068121400131634),(995,14610298737421724516418),(996,10920936384940078211079),(997,9187519004480523280552),(998,1026900988382969956),(999,900800198816596040),(1000,1134987379439861884),(1001,1143994578694602878),(1002,127008492937417),(1003,4868332964281059952614886513688712),(1005,3449175),(1007,3514711),(1009,1080944183911415920),(1010,963850593599782998),(1011,13134590742770001485897),(1012,1035908187637710950),(1017,2941225),(1018,684627416702812184),(1020,1008886589873487968),(1021,810728206269186100),(1023,3416421),(1024,3449189),(1025,3481957),(1026,38387453493361538668937248),(1028,3449191),(1030,139100905914530),(1031,3481959),(1035,2271899778577775274351287710793772),(1038,657604719426961424),(1042,1585320400316342304),(1043,3481969),(1044,107605761626495690282967060),(1047,1860055372158091323),(1048,13134568224770857803817),(1049,51177427936563469212387987541813526534),(1050,1085493419378811016),(1051,136354073264332),(1052,1265570875697807396),(1053,1071984270167023814),(1054,107605761626495690752827428),(1055,4612194980714644938793),(1057,1878069768117198868),(1058,14130777969297078075414),(1063,15237582613719651172374),(1064,9445872508951535780027),(1071,10804756496),(1072,983027757818548728225922727940),(1075,9187519006129790722216),(1076,1391671665264181284),(1081,1085494518219399313),(1087,13245334269153927553118),(1091,548888),(1092,1333122117302255624),(1099,12101424440460393652249),(1104,140204712960173),(1108,16712081640),(1109,61964864639088881522802824),(1116,2150098843603384418182525842767876),(1121,1148557009375518910),(1123,140203907317905),(1125,115461677079162465094197310),(1127,118211594469399),(1128,140202162643094),(1130,1035946125218201747),(1132,596752993325741072578050662535),(1134,1117003217700716560),(1136,9150490364358582894632),(1138,118210788761747),(1140,103374595022298938863853593),(1141,13134545706772720951337),(1143,14942159953224739758086),(1145,1148557008704086178),(1147,900803498021822473),(1151,999917328870793417),(1158,15089828501747556081668),(1164,1878069771338817572),(1171,1711436585125765173),(1177,12101573072442572177416),(1179,3579028678406580731912),(1181,1153061709319626942),(1183,102266460979345),(1185,79173158928400),(1186,517249969098023311461261407400700556984364),(1187,1787965337627713540),(1189,13208440776058035019817),(1191,136349240836228),(1192,16712081609),(1193,136354408882333),(1195,13134644792563942072388),(1201,119688342123810798424244268),(1210,14093884498193834369118),(1218,1657386792661942317),(1225,119989097659022580941733892),(1231,262474118076930293647676858374),(1237,77380144857966263972266129),(1239,140754603065569),(1241,1612356293946564646),(1243,8539926918379562255679575762018345),(1250,1585329197751148561),(1251,12618036870511105556559),(1252,77682671415708311308050484),(1253,154487894032416),(1254,1720444885033271358),(1255,1720444882952806462),(1256,28412966809682178847457300),(1257,28412966809682178847457288),(1258,1148536116574019782),(1259,3383639),(1260,1481735960290443286),(1261,3383607),(1262,2547993),(1263,2287634973514098982932),(1264,3416445),(1265,3121505),(1266,194072191909996),(1267,4612235516962065334304),(1268,37783433323428041827393568),(1269,1265540635704983572),(1270,51510160965148391581751650419803832326),(1271,14093884498193834369086),(1272,1153061708313116883),(1273,3468379716618840866835),(1274,232759024547822918320613670929),(1275,1589840493758890006),(1276,1013432525396541492),(1277,309521886228302930912519954473),(1278,170428463489046),(1279,17114521753),(1280,3383679),(1281,3137917),(1282,84122774044758),(1283,1013428127551529110),(1284,115462211010693),(1285,115462211281029),(1286,3121521),(1287,4612235519711716933712),(1288,11363464594523139842073),(1289,141303955292256),(1290,138549270642784),(1291,12819202210),(1292,1612349146651205702),(1293,16644317280),(1294,141303955308668),(1295,77077913186856835860447374),(1296,519972560624343503778511660765192823193644),(1297,1253416),(1298,999903581619470359),(1299,3137889),(1300,1724931989905735712),(1301,140204713124072),(1302,17114521750),(1303,810730404755193908),(1304,140754603163863),(1305,17248010364),(1306,3800421137436423536665),(1307,1400652473018236948),(1308,1044961021121839240),(1309,8707894651363880632489),(1310,3579091736498884837398),(1311,3514721),(1312,16644685981),(1313,122060219670551),(1314,327704),(1315,15101255833),(1316,115465033918161135642271766),(1317,1603336997244919844),(1318,1153061709319610556),(1319,122060220735623),(1320,1153061704957296797),(1321,3121511),(1322,1724940787072729168),(1323,1153060608666992819),(1324,262470492037476332793191841836),(1325,896315842521899142),(1326,707149264069918855),(1327,999887088206897294),(1328,16712081577),(1329,3416373),(1330,1265544484197122068),(1331,118211594494087),(1332,3383655),(1333,4612194981816908029993),(1334,1720444883154198590),(1335,1607841698397339686),(1336,38388006967750141026107440),(1337,314470926191611300160465256496),(1338,7674638256168252850185),(1339,115465033918152339079282710),(1340,75567051222392006490865798),(1341,62870636653085369849487502),(1342,227052506890262),(1343,169877902245910),(1344,3121461),(1345,4612235486722340921369),(1346,1004420927826411592),(1347,124259512500402),(1348,3121509),(1349,169882936098876),(1350,4612235490570833002516),(1351,905307647808536721),(1352,14899929238),(1353,1477295585937137734),(1354,2531625),(1355,628941247698974383220416757902),(1356,1044961022799585444),(1357,38387896287281850478157897),(1358,4612235486722340978717),(1359,3449161),(1360,16980582632),(1361,208915598377011),(1362,1384472),(1363,2271904730338006202848682145497134),(1364,2892105),(1365,3579028678406714949640),(1366,29319919473868721944264712),(1367,1153061709319880926),(1368,4686022485557972975654),(1369,75869282744861757118472289),(1370,108202661339683947062591529),(1371,76171182117838041390874820),(1372,3023145),(1373,4612235516962065334352),(1374,37783433377471237355864141),(1375,229256563998780),(1376,194072191909948),(1377,4612235510913610252320),(1378,76171182117838041390874757),(1379,169328817643556),(1380,940942028867029695485570416676),(1381,12618144956902162448454),(1382,9335097462319832735945),(1383,170428463489062),(1384,1860038328989302806),(1385,210562987049040),(1386,1044961022798831685),(1387,2810167),(1388,115465624213973144219402278),(1389,10920927384338698674214),(1390,626461136084909589234153734276),(1391,1387199404939059250),(1392,4612172460518827065376),(1393,1153018272368025661),(1394,1585329197751541792),(1395,4612235510914549776416),(1396,188572754493472),(1397,75264413966151874183225470),(1398,3468379744108309430294),(1399,3468379737511440990233),(1400,1711436586065731685),(1401,3121433),(1402,3514697),(1403,10957874939872579977224),(1404,4686035998008270110752),(1405,12987016787982039621649),(1406,1787965337157812228),(1407,3579091706258489769992),(1408,633901471333153050184327233708),(1409,10330613552982870114321),(1410,13245091046183726817305),(1411,1720480069539807342),(1412,12101573072442572193800),(1413,99136086609449551411879961),(1414,123314603042287727034376258),(1415,1085493418707771593),(1416,13209264933140576059430),(1417,114861087508182335874703428),(1418,851279847053607069),(1419,34156213124710336557350944),(1420,314470926117824320017806204976),(1421,4169450602749797728288),(1422,4169401049959085899784),(1423,2531609),(1424,2695449),(1425,1481701871268823048),(1426,900799097895395409),(1427,756683907134595081),(1428,3579028655863706583048),(1429,8892371093253386739848),(1430,1589839391965487124),(1431,4686035998008270094368),(1432,1337586683192983560),(1433,1585320401456832537),(1434,3210102802481169088534),(1435,693313524393284967880187912200),(1436,1148555359906652350),(1437,1261030437799796743),(1438,250085952787434856848778534932),(1439,10330505461644010881029),(1440,170427859386390),(1441,14020088513050473570349),(1442,226505905651744),(1443,10330505466592283009046),(1444,1044961022799282309),(1445,549711270910478344856953569422),(1446,1540278906014556182),(1447,10330415389651463372805),(1448,10920927384338228887560),(1449,89464237222577360865640473),(1450,9371909852130196578344),(1451,1585320401457225801),(1452,188572754493520),(1453,1035950524204638342),(1454,8560320698774472663204),(1455,1044961022799618212),(1456,14430011540),(1457,1661854653530554376),(1458,32644723813277031559643172),(1459,8560226109437798293637),(1460,1603340847750209572),(1461,139104865697998),(1462,9445818464106941358256),(1463,1337586683192967176),(1464,10920801280799883444249),(1465,1612349146651058246),(1466,15237506057473788264470),(1467,12101573059248230899720),(1468,1148531716178313370),(1469,8892267488468502978696),(1470,14093884496544566927454),(1471,3137895),(1472,1121523316177813670),(1473,1013428127752904902),(1474,1040455223679312073),(1475,12618036865012607426579),(1476,14430027926),(1477,1071983720074371111),(1478,30528992813381748808515604),(1479,13577312605488041033805),(1480,103915527094429),(1481,17114808545),(1482,309521886228302928163606331430),(1483,10330320812410021150725),(1484,15237474527328594370601),(1485,9224227824150620029085),(1486,42539149988455817723849560433684660262),(1487,4685981949314176983088),(1488,13208440781556264263750),(1489,37783433323428588294578205),(1490,1932106369059069984),(1491,1153060609605869629),(1492,9445818456959444705440),(1493,1153045214095081632),(1494,9445818456958974943392),(1495,14020088513050473963580),(1496,115154353777909426801123369),(1497,107598382897330015296585737),(1498,115458654150789),(1499,11438305440071300743187),(1500,9445872513900143747260),(1501,8855401035659521876039),(1502,1044962122310688903),(1503,4612235519711582486576),(1504,1153061708313157822),(1505,12101573059248096878609),(1506,4686036006805302804528),(1507,8449626707038779580580),(1508,12101424440460393652241),(1509,9372026932528314458153),(1510,1116971880008785961),(1511,7674750854956036792455),(1512,1153061709118161007),(1513,38387896273771052065603622),(1514,8560329696077853819015),(1515,13577375657532561612848),(1516,13208332683068834390054),(1517,8855121781692070961176),(1518,8781650092015966797969),(1519,1148550411634221218),(1520,9298239956233342033961),(1521,8855337954475728314409),(1522,1720444885033402430),(1523,1819512526996881452),(1524,1130533264211607716),(1525,9445881505701738938530),(1526,4624854909797813294788254985568404),(1527,1612349146651205673),(1528,9408654724793481052317),(1529,8412697195593711812805),(1530,72845344589573134576918664),(1531,8560329696078257004680),(1532,1049450876786745509),(1533,3023129),(1534,968371786755506323),(1535,118209647976595),(1536,1720545490481061935),(1537,1117003218305556617),(1538,136351925542928),(1539,8412697197792869286036),(1540,1148536116574019785),(1541,9408961006405741690977),(1542,2941239),(1543,170430141284371),(1544,14647106643978392584196),(1545,1585336894333083680),(1546,77380587633869427754631340),(1547,9445881516150320627874),(1548,122408425186410819356295234),(1549,9445881522749135503548),(1550,65894390187793823386845316),(1551,140202162667718),(1552,119688342092277903713206338),(1553,1612345298024710185),(1554,140754603065566),(1555,7674777890300112208007),(1556,16980574236),(1557,1139547051676409881),(1558,136354408882380),(1559,1144034165945630846),(1560,1148550408748531872),(1561,1117010919182401686),(1562,37783101282034713646039072),(1563,118211593429015),(1564,13208440776058035019846),(1565,33853833920188962826453008),(1566,10367579136663048814640),(1567,13134568224769045602309),(1568,1396143375027191815),(1569,140754200436967),(1570,62871559003799854209179781),(1571,140204712902846),(1572,1153061704957296800),(1573,539803519761609985081052635269),(1574,53199119357155448965939336),(1575,1585329197751574560),(1576,1148554810352263394),(1577,14020097521898996146236),(1578,1153024870512328767),(1579,25502392427),(1580,118211393142934),(1581,1333088032240345093),(1582,208915598377019),(1583,208915598368797),(1584,74961075566961964667256977),(1585,1878069771674361892),(1586,10330568534579856220180),(1587,2804229396311583113222),(1588,1148557009375576286),(1589,14899929111),(1590,195720251220004),(1591,140204444623080),(1592,8228180212511533465736),(1593,1396143375564267558),(1594,1914052384171261960),(1595,1026940575633997924),(1596,12617996332616565071891),(1597,1459210814321369092),(1598,1135029716073300092),(1599,77380661380308928101482672),(1600,1603340847884836932),(1601,37783101282034713645842464),(1602,1153061709319864501),(1603,34155954888294506376077320),(1604,210015244607582),(1605,9445881516150925017278),(1606,886442448789626994264619393065),(1607,1603406269162233892),(1608,12101424440460527869977),(1609,14020088513049668231213),(1610,114861087508179586625601596),(1611,12101501004952929615880),(1612,15827450544176243048456),(1613,12101501001654058819601),(1614,14021128846212858257453),(1615,123315119627687931564097602),(1616,31133566489232893689511958),(1617,10920927381589449711621),(1618,1148557009912430780),(1619,1265537886321950728),(1620,14508622630532926236950536),(1621,14508622630536774728974344),(1622,122060220711062),(1623,8191210144476200812679),(1624,14020088513049668395045),(1625,14610325770565971460142),(1626,14093884496543492988990),(1627,1720444884026376251),(1628,9298167939327006572692),(1629,62870636594536925292011662),(1630,5172564160201938812955371760664718),(1631,8892262985418631422092),(1632,15053047628335000698926),(1633,14508622639543973983731720),(1634,981902380337037398),(1635,3579091732649990455304),(1636,29319919473868721810046984),(1637,13577366650332836921392),(1638,8855446076609772716231),(1639,14462706768234515324934),(1640,1148548762098712766),(1641,1117010918779699332),(1642,1265564827913945120),(1643,29319919473846178935898120),(1644,1040449725516660871),(1645,127008023134343),(1646,24181209923189713613799432),(1647,114861087508179586625536036),(1648,1878069770868629549),(1649,12101519016052702380037),(1650,99515802632220),(1651,3800484180132679155720),(1652,4686036004055785652304),(1653,1080983771162443888),(1654,118210990350469),(1655,208915598770267),(1656,118211594543305),(1657,8560329705973257404550),(1658,1044949476249747589),(1659,115461875736723),(1660,77380661420845722727334094),(1661,77380661434356521609445582),(1662,1148557009912176828),(1663,139654890217658),(1664,38388006954235494054682697),(1665,8523395679379461947524),(1666,4686022494356415168544),(1667,1720444885033402462),(1668,8892267488468502978700),(1669,887312492833161380),(1670,139104932995304),(1671,1400642026651025416),(1672,1144046262788169902),(1673,13134644785966536564809),(1674,1396172512689307655),(1675,421967749342159459622477478531062644752388),(1676,64987400661665223802036359),(1677,7674638256168252850309),(1678,1612345298024652847),(1679,140202431144134),(1680,9408961004756541432034),(1681,1076486768202145926),(1682,1076488417469587590),(1683,68009825913684786888851607),(1684,12986944728737324990481),(1685,12986944728737324933137),(1686,9445746397715132653728),(1687,1153045213558153376),(1688,4686036006805302992976),(1689,633902378359536630985406341254),(1690,1035941177416278153),(1691,77380144830940816776732848),(1692,1540298698834763798),(1693,15237582624166085640230),(1694,7342560826347343609896),(1695,1080995317846433966),(1696,63778253305456582278062212),(1697,8486470663288422318214),(1698,170430141087763),(1699,13208377720165357969481),(1700,14093884491596093440062),(1701,4169459609949052469280),(1702,4538335942979289874454),(1703,37782510954693659118010390),(1704,8892375604550803300525),(1705,9187550532977523703905),(1706,1085497268072390820),(1707,1121526065091354820),(1708,911199133069738041490151178309),(1709,12618036868861838041110),(1710,13577312604388260913200),(1711,1121527164602982497),(1712,14093884491595489370191),(1713,465523892125557326400555437718122614956036),(1714,33249260510085932839911446),(1715,8560329699926614810820),(1716,38387896287284599861264464),(1717,1148555360644874430),(1718,12101573059248096747537),(1719,1855527031841275912),(1720,4649056922774018555943),(1721,1603340847884836900),(1722,436899197472735254),(1723,37783101264009320020279328),(1724,1540278906820018201),(1725,1126026915805282482),(1726,10330415389651731947542),(1727,63475687685751986537701670216299954228),(1728,1153061708514443439),(1729,77380661294707545201705110),(1730,1085494518957596873),(1731,9445881521099398504670),(1732,9445881514501254799550),(1733,9445881516150522241214),(1734,1035949974515990728),(1735,125908175888532),(1736,122060489285782),(1737,70126147164355531113824388),(1738,1062977070777917636),(1739,13577312588992682000429),(1740,1153061708514320574),(1741,140204377366732),(1742,70126147096801536703266948),(1743,9445746397715132317841),(1744,2924853),(1745,140754200338633),(1746,118211594543254),(1747,140204444623049),(1748,1855516035382657044),(1749,1148557009912316094),(1750,140754200355017),(1751,14094540948),(1752,1148555359436914863),(1753,4686036006804967432272),(1754,125907571515539),(1755,1080973868241920017),(1756,140754200355045),(1757,140204444549345),(1758,14899929286),(1759,122060220809351),(1760,14899929223),(1761,628946084066479763374172848263),(1762,1040453574143393927),(1763,136905372795105),(1764,71637304344289428509073540),(1765,17114800360),(1766,936859236700397701),(1767,9408970018003512787175),(1768,140754200436905),(1769,10330505461644010897425),(1770,140754200436937),(1771,12618969113984703447062),(1772,1261055726567235592),(1773,5192893615155299808382027507990697),(1774,314468809833471633322033012780),(1775,169328817643540),(1776,12987016787982039588881),(1777,77380144862470411006738592),(1778,8560329692229227577479),(1779,138003609215111),(1780,123709488177287),(1781,1153045213625311392),(1782,1148557009912447198),(1783,125907571474579),(1784,1153061706366836926),(1785,12101960390808229715976),(1786,1153045214564843673),(1787,4686036005155297280032),(1788,981897982155882520),(1789,140752589668560),(1790,1135039063399170237),(1791,122060489285767),(1792,16712007905),(1793,1013429776953188487),(1794,1860038328989499417),(1795,9335133426783810166805),(1796,131955221045360),(1797,8191286701821307068551),(1798,1711437685778194461),(1799,1711436586065240109),(1800,1878069767647412269),(1801,131957436235919),(1802,1585329197751713865),(1803,1153061708313059518),(1804,1657386790648406055),(1805,15385071001762416369684),(1806,131957302001805),(1807,122060220211335),(1808,59152937974807478921969944492704645156),(1809,10330613552982870097937),(1810,1720444884026613847),(1811,125908511432852),(1812,2576128491667288936085707345477676),(1813,1013429776952729733),(1814,1337631219118637104),(1815,1153061705090981983),(1816,572024229797994543),(1817,138003609215126),(1818,8412679160296561352741),(1819,1337628469735735332),(1820,115457101809203891151839319),(1821,14093884498193632993367),(1822,238047623168022),(1823,8892402627796626940069),(1824,10330307299411780313096),(1825,591805464999363113124680237190),(1826,70126220951341722898841734),(1827,9334863202562649808948),(1828,1657456062096048208),(1829,178283314408939000453610389508),(1830,2941237),(1831,84122707067016),(1832,13577312605487772540976),(1833,1008926177124515936),(1834,262470492037476332790507159556),(1835,12101501009351378804804),(1836,9445588753034396278929),(1837,15976740414958627766294),(1838,11363649242107862130708),(1839,1387164214124421140),(1840,1396163717401845785),(1841,71939609680754868823064710),(1842,999908529421893767),(1843,3726512548007251353608),(1844,1148550411634647206),(1845,10920927384338698674184),(1846,1071984270166999175),(1847,1860047126156582953),(1848,1396172513494868009),(1849,9187541524128665772196),(1850,1148555360645005502),(1851,4685936921012739637289),(1852,9224389965831766179986),(1853,309519165997544756919495245870),(1854,1860038328989302809),(1855,807226369888206533188024401961),(1856,10920688686960707051537),(1857,13577366650333441073200),(1858,1062977070778040357),(1859,103374594950228147397926934),(1860,1062975421308764293),(1861,1540282755446358035),(1862,1603336999258267693),(1863,2251609936497299083896645445173292),(1864,123709488251078),(1865,1652879341253935148),(1866,279808000370424893023302664236),(1867,33249260523574189116170278),(1868,99139259521501017833545753),(1869,1585336894333050960),(1870,12987079847173117632585),(1871,76170591758966841065111705),(1872,62871116281942085179941006),(1873,10367565622014466637846),(1874,15385147569556372758569),(1875,11363649245956354228265),(1876,8296352310013454361379438493581316),(1877,10920688686960572833809),(1878,9445881521099398504638),(1879,1765480327390117934),(1880,17114833118),(1881,13577884562641187070032),(1882,1153025970829262897),(1883,7010605009111415439502),(1884,123324527485173324740878398),(1885,9335083949869669654692),(1886,7305658333200229924999),(1887,1148550411634647238),(1888,262474119626695511910847709250),(1889,10920963410386737242120),(1890,14610330271413866733609),(1891,9335137994714801275044),(1892,208915598770227),(1893,12101455965657785245703),(1894,1612349146650951721),(1895,1085497268072390852),(1896,7464832944337904382840132212473897),(1897,2576135922632181341784726577864765),(1898,10805313560),(1899,981897982156111924),(1900,1135026966690889852),(1901,9298172442926567202940),(1902,9408875428115539132518),(1903,131952200777756),(1904,10805313564),(1905,981897982156013608),(1906,1387176309222187044),(1907,14020912673427993042980),(1908,1540278906820042759),(1909,13134644792563807584292),(1910,783720904035377307),(1911,14093884496544566591535),(1912,13577312601638340788271),(1913,4685981949314176983048),(1914,115465993148859566883962927),(1915,76775681952659249403863214),(1916,77380144641767090962055328),(1917,616563963369094323334083297414),(1918,76775645027646455489609894),(1919,76171182104311845520310405),(1920,99136086609449548123275269),(1921,72544367756494956485935258),(1922,12655038453846748413990),(1923,963853893275631753),(1924,136349710737540),(1925,1117016417277452433),(1926,1261055726567235604),(1927,136354543165644),(1928,77380144848943670346776751),(1929,74961075454363176883257360),(1930,631422266376491896438263136413),(1931,8412404431376664789092),(1932,2150175607069896720337864199553028),(1933,77078356174462170833584300),(1934,34155954870289456265691158),(1935,1157562008867946598),(1936,1612350795918622767),(1937,123708883837075),(1938,140204511797470),(1939,14093884496541143916583),(1940,9150657044827889516646),(1941,1085493418036633764),(1942,8781695141208057848015),(1943,140204511797343),(1944,70126184003803232857030790),(1945,1044962114592628775),(1946,1062975419631083653),(1947,17614096576439607659686152916426702852),(1948,76171182117838040384241860),(1949,1391629878721429524),(1950,767560909431247135197869998102),(1951,51510140682745134901314672666249207830),(1952,34155954870293305093668937),(1953,77380144848956864352297136),(1954,17114792161),(1955,38085775481295445602770983),(1956,89162190343223924555874370),(1957,262474421489161483201370275844),(1958,7674777876553801015432),(1959,1117024113858846924),(1960,1085494517682479270),(1961,9445881522747994783951),(1962,12101501001654192971784),(1963,628948804444721803116825395297),(1964,1855500640340590612),(1965,3984960646211776618500),(1966,1589797059492610056),(1967,3210102804130436554759),(1968,963883583378350223),(1969,12101501001654058950673),(1970,1121528814003601508),(1971,1148557008569884834),(1972,99136086609449551411879953),(1973,2292174748450383325177172637827076),(1974,51177427936563469212387985891740778502),(1975,9372067513853228646472),(1976,3457034754751937715054166334824410208079593478),(1977,77380661434357071432089762),(1978,1391626030229389320),(1979,77380144830941916221218992),(1980,837764099563708551),(1981,3468379744108309454855),(1982,1117003218775326857),(1983,8560329705973257265287),(1984,1026919682362613909),(1985,981897982156275784),(1986,77380587593330981109899426),(1987,1148522920018280610),(1988,132506789404744),(1989,71335183677961894102442152),(1990,279807698323486957053413761044),(1991,77380661434356521609183406),(1992,616563356175674532110252384280),(1993,38387564200847577482436649),(1994,75264155477481682472017972),(1995,626467786025566765833172058181),(1996,11363464594523139973161),(1997,1052373858783932616013489971204),(1998,1400676115538296870),(1999,9408879922918737887377),(2000,154484739457046),(2001,311994441502579288907440308268),(2002,11363433067675876753413),(2003,1844890602695607746582),(2004,1080990361922641959),(2005,1148554809681158351),(2006,3023159),(2007,139104932995303),(2008,1085495069048594558),(2009,124809201172684),(2010,1139543212446384152),(2011,26296092093637178211598355),(2012,519972560380954583698545606348842729848876),(2013,139102046715944),(2014,139104932913353),(2015,1265573624208236576),(2016,34155733401248888772567060),(2017,1589788262325731348),(2018,279803768797938268057018507284),(2019,16980574304),(2020,626464762272005048428536184977),(2021,9408965504507206820030),(2022,2150150844642001512495154605703212),(2023,139102046584856),(2024,8191286718314249896081),(2025,8301967182756507205777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f562b285a51531 0x2e40cb845501a5 0x180c1d6857e9faf 0x3f6627f8b6a8c07) (w 0x192a147c28f049d 0xf7c2ce4fdb88e6 0x13fc28680169fbb 0x10ba7f0c5111fbf)) (q (w 0x3f8e2f3839908e6 0x1484257869509d5 0x10442f38fda89d7 0xcd43b64fdb9c4a) (w 0xe745254fe5865e 0x1f1a525c1eb0966 0x134c43084af0fce 0x275c28e844b1fcf))) (q (q (w 0x3fae16682e29fd3 0x29227f6c4b10e9d 0x17745688f339e66 0x3fc61b5893a9fdf) (w 0x2b44269835f1fd9 0x4841f889d71c0a 0x16402a8a969fdb 0x275c5008fee9fe7)) (q (w 0x1b1a7f7c51d0242 0x6527fac79310b6 0x115c22a829f1dda 0x48461581409ddb) (w 0x3fb27fbc5051312 0x169c02389970966 0x275c7f78ad10bba 0x3fdc397872d14c6)))) (q (q (q (w 0x4842c189890a3a 0x3fde28282cb043e 0xd6c0a089dd1cc1 0x3f644c4893b033e) (w 0x270428888bd0a0a 0x1a9c1858ff71466 0xc2c4954ff78242 0x12c47b84ff79fee)) (q (w 0xfc428e835d09a6 0x3dc616582fb0416 0xc427fcc93b1fb1 0x14444524ffb9fee) (w 0x3ff60908141033e 0x11c4838a4b1fd9 0x3fbc56885dd0b46 0x1cb453187ff13ae))) (q (q (w 0x160c28e8ffd0e5e 0x3efc0a04ffd8242 0x22947b9819f121e 0x3ff448a851111e6) (w 0x1bac09088c5120a 0xfcc0028f969f7f 0x16641d9845d07be 0x25fc2b285a31702)) (q (w 0x32247b84f9787ca 0x37cc4de4ffd8a3a 0x37ce4cd8faf1702 0x7844c888610ed1) (w 0xb945c0831503ba 0x145426b83b305c6 0x3e5c7fe8df31b56 0xbec1ad82050502))))) (q (q (q (q (w 0x28043de8e5d1cc2 0x1ccc53189db13ae 0x319403c872f0e5a 0x4841f884c71f7e) (w 0x14147fd82cb1fee 0x3e5e6d689009be7 0x22b27dfcdad12b5 0x1bac6d68fff8a22)) (q (w 0x400e0a0819f2003 0x3ff470250058242 0x298c4ed89d71402 0x1474802872f0e5a) (w 0x14347c14ffd8242 0x36b44b5893b09fe 0x276c730835b0dd6 0x3efc7fe90030e5a))) (q (q (w 0x3fdc0908df31f2e 0x37ce2828ffb0dd6 0x24a4499839d1fd1 0x4841f88fef0b52) (w 0x67c7e24f97924a 0x144446188a71252 0x2e044908f97125e 0x135c1ad82050766)) (q (w 0x247c7238e0515a2 0x1ffc4eb87bd0a0a 0x1e4397872d0e66 0x1bac6d6891b18ca) (w 0x3fdc6f9892b11f6 0x24ec7e74df38242 0x11c26b4e4786d6 0x3efe6f9889a9f2f)))) (q (q (q (w 0x3fde72e8db91121 0x222c7d78e9d1131 0x3fdc3c28a3f1b5a 0x223c375830b1106) (w 0x22141658fbf0a0a 0x18cc7e74ff79be6 0x1fb27e7c5151bda 0x3eac2a788911c36)) (q (w 0x22646fc85e308f6 0x220c27f850d0d76 0x3f3c18588f31ee6 0x1a6c36b8dad1116) (w 0x14144478ff7113e 0x37cc44288811f7e 0x20f60f1883c9be7 0x10940088015071d))) (q (q (w 0x3cda7dfc3af075a 0x3cde1fb83f50732 0xe261c4838b09a1 0x292443084491965) (w 0x3dc614438b89ae 0x4f41fb4cb39be6 0x3fde3d383a09f9f 0x1927fdc7210fed)) (q (w 0xa244e74065823e 0xe2e1c58a4909a6 0x7227feccb31255 0x17720e4c1e303ba) (w 0x275c5688fed008e 0x3fb2801c51d0242 0x275c0908ad11f2e 0x3fb628e8b449f2f)))))) (q (q (q (q (q (w 0x22c2802c7eb1d39 0x37cc803c0f70a22 0x168c45950098a0a 0x1fac3ff8fef1fd2) (w 0x48445b8e9d0fda 0x3e407b851107e2 0x275c500838aa017 0x40048058e068717)) (q (w 0x37cc07b8ffd2012 0x2922800cffd1f5e 0x245c4928fe91f2a 0x3e5650089d70a3a) (w 0x229a804cfbd1235 0x1ffc7ca500b8a22 0x11ec2ab87ed0fd6 0x3d40cf90090a3a))) (q (q (w 0x141448f81212016 0xe2c39681449f2b 0x3e547d78928a013 0x3e568008df31ffa) (w 0x7261f882cb0391 0x400607b85111181 0x512805cf951be6 0x151c6f6500d99aa)) (q (w 0x3f7a808c633201f 0x402c808851101ee 0x3b5a659ccb31be6 0x404e27f900b8a1a) (w 0x32cc7fe892f2022 0xbc0664f959f2a 0x11fc0314ffd806a 0x404625784d280c7)))) (q (q (q (w 0x17bc4b150158a42 0x3b1423986550ca6 0x3f5444845ef8f8e 0x3a2a4b1c1db03c6) (w 0x3e5444d4e8b8962 0x1b241ae85eea02f 0x3e464488f911c4a 0x1fc438a88271d4e)) (q (w 0x221c0b88e9d0fee 0x4066165851d112a 0x3f6c753861b1fc9 0x1fc438a88271f22) (w 0x2bf480c85570fee 0x225444387090e0e 0x3ec165847b0a3a 0x4941058ad09f23))) (q (q (w 0x3a2c288887d1f22 0x14744eb8a010896 0x4014282888f1132 0x223c44f830b1106) (w 0x22146f988990a0a 0x222a6f9d0171f2a 0x405c6f98f919f7a 0x81c5674df39f2a)) (q (w 0x3ebc6f94fbd86be 0x1b6c7234df3a02e 0x426f9cf951be6 0x3102723c43108ae) (w 0x13ac2f74c41824a 0x1b1c26586be9f2b 0xd7434b8cb705f2 0x310450089ed0e0e))))) (q (q (q (q (w 0x113c66044cb8596 0x3cc07d87068d7f 0x35562fc8d549983 0x3a9a660ccc11fc9) (w 0xc3444f4fdb8596 0x40665348ab4a02f 0xe9c2db8d951b1d 0x3fc460d4d958bf2)) (q (w 0x3f627f8c8f111e6 0xcd43cf501b8a8e 0x29a41718e611e42 0x1cbc3968a6313b6) (w 0x3dc09082cb0282 0x3e840a0501d8ac2 0x484165820d203f 0x397407d83e8a043))) (q (q (w 0x1e3c531875f101e 0x3dca811c2cb0f16 0x2c7c6ef48f391e6 0x2dc50f4f738282) (w 0x16ac22d83de943f 0x7540ec8fb10b3e 0x29940a04fb1801e 0x4840cf80f714cb)) (q (w 0x11540cb50258596 0x1ae431880bf0cce 0xb7418850279fb2 0x40ae812889aa053) (w 0x199c09384551695 0x3f6435c9027017e 0x285c81581b109fe 0x203445e82bd0c56)))) (q (q (q (w 0xcb41a98351068a 0x382c731412791e2 0x199c33d845508a6 0x285c1b385ff0d76) (w 0x2d2e31481b10706 0x398e07b819f2041 0x23cc3138fb11b0d 0x65a479c69b0d7a)) (q (w 0x2dc7eb818f0a92 0x3ec60908b028a93 0x15fa810c7371605 0x1d44b34d0b9a16) (w 0x23dc806502790ee 0x4842348487091e 0x1cdc3fb8d2891ef 0x1e4293814510ee))) (q (q (w 0x19a42ff8f89142e 0x40ae0cf88f10cce 0x3661a8836901b1 0x32921a8c4b70d0d) (w 0x40b606c83690bfe 0x220a817c5bb1b95 0xb6a818c8a5204a 0x408c738436d86da)) (q (w 0x1c5462d8e5ca067 0x3d6c6b988070ec6 0x3d6e10682cb03c6 0x12cc1408d172005) (w 0x298c4ed8ad11c0a 0x27cc0a0872f0e5a 0x67c19a832f0242 0x241c441903101ee))))))) (q (q (q (q (q (q (w 0x24545aa890b114a 0x400e1f882cb098e 0x1da461d806b15f9 0x31047de825906ba) (w 0x3d6c567822b1a8a 0x8341438e772046 0x1ae0f183f10596 0x354c40185e3191d)) (q (w 0xb8431587830cc6 0x16a4196880d06f6 0x224c2d48fb4991f 0x227c43e889100d6) (w 0xfa2035c643112a 0x78c407822b00da 0x2304459878f050e 0xb2c1068e6305f6))) (q (q (w 0x3cec72e4fb58242 0x22d479dc0f7033e 0x157c41c5031931e 0x18a44a18d531606) (w 0x17fc50b8fdf0a4e 0x228c2d486a70bc6 0x1aec5598fde9073 0x3cec4518c8f1072)) (q (w 0x381241cc5a903c6 0x298c4ed89d71ee2 0x504559c72f0e5a 0x22cc28e80f7033e) (w 0x40c441c899b1322 0x400c03581211f6a 0x1a2a035c5110596 0xc3403548398b6a)))) (q (q (q (w 0x2e9c753406b9072 0x2d425d3c2cb1eb6 0x3d623f9cbd90fe6 0x1c5c1fa4c8f95a2) (w 0xbec3398f9c8e2f 0x2acc6324b35966a 0x4072559c1210a3a 0x19dc59a4f59833e)) (q (w 0x30345f74a35946a 0x37b41ad861105fa 0x20c27b8c20d1b56 0x31046604f9d872e) (w 0x203415e8f109f6b 0x14ac6c34f11868a 0x2f661068bd89fbf 0x3602801c04d0819))) (q (q (w 0xe742b84d818a8e 0xdac6cc501d83ca 0x40de0908f72a06b 0x28d281cc19d1ba5) (w 0x40ee1068a358242 0x40f610683bb1469 0x18dc10c83db0b3d 0x40fe06e81148c6f)) (q (w 0x3982820d03d12cd 0x27ac6324a37946e 0x410e6ee82f893d7 0x2e9a822c4250725) (w 0x37aa823c8130e2a 0x2c7c6324deb8916 0x412e02a8196a093 0x36066cc8d811f0d))))) (q (q (q (q (w 0x3b72717c35b1c5d 0x11ac2084edd8a8e 0x67c4494f8788e2 0x67c451504d916a) (w 0x16ac7bb504f9102 0x34413880289eef 0xad615a824e84e3 0x182a786c19f1e19)) (q (w 0x19bc228460b83da 0x83469d44519536 0x41461e7840a9537 0x179c32282cd1f71) (w 0xa9c151883d1d4e 0x1c41ce8932859b 0x20f6036890c8c8b 0x18825cbc06d172d))) (q (q (w 0x273c310c6c30512 0x15942e64fb98cde 0x178c0ed857f0b02 0x2f2432a822f072e) (w 0x2f261f282a900ee 0x414e24a8489185d 0x292a82ac6810afd 0x184c7124a4b81f6)) (q (w 0x3f9e1da8fe6a0af 0xe9c04c85bf081d 0x30460918c10a0b3 0x3ace2e985d51d65) (w 0xe8282dc6db1849 0x41761fa83ed0042 0x1c226bec1211af9 0x3d3282fc0f901e2)))) (q (q (q (w 0xe9c20450618912 0x16fc54c50638b7e 0x7c0108574a0cb 0x41a66f98892a0cf) (w 0x129421a84310af1 0x273e4e78acaa0d7 0x3972565c00b0725 0x13c202506d81da)) (q (w 0x124c005506f881e 0x1bc6715071890e 0x47c1e184d699c7 0x31e62588c78a0e7) (w 0x3aaa83ac235081d 0x11840ca4eab8552 0x8141ad859f08ca 0xb5417d82f902ce))) (q (q (w 0x41de164868305ae 0x165c2cc805b07bd 0x3f9e7f384d6a0f3 0x2cfe4778b3f0e0d) (w 0x24aa744c1fb1d11 0x41ee4cb89a31eb6 0x244283ec30d12cd 0x330283dc30d20f6)) (q (w 0x2b6c72e8ea704fa 0x1d8c38a80691ce2 0x204c3f988bd0f26 0x2f6410682cb0a22) (w 0x265c48889a31256 0x411e8238bd880d3 0x221c83e868b00d1 0x1bbc2284069826e)))))) (q (q (q (q (q (w 0x28cc4b389a31372 0x1bbe37586ed0d4e 0x1bbc83d85d300d1 0x39746608ea680d3) (w 0x243c2288914a0f7 0x131c482890916aa 0x1a418685caa0fb 0x40b428a8d6a80d3)) (q (w 0x67c07b890f13a2 0x1a6c28888a51eb2 0x231448589110d7a 0x1ac83e45cb8242) (w 0x240444183bb0b96 0x24144888909120e 0x22422e5c6ef00d2 0x40c27acd03d208e))) (q (q (w 0x260444985110242 0xb2c34d8f592063 0x114403588989eb3 0x226c447889f0a3a) (w 0xb2c7ac9031207a 0x222c7318ffe80d7 0x172c035895f12b6 0x23ea035c6ef00d2)) (q (w 0x22142e5c91b207a 0x1a6034806b1246 0x1dd2035c51d08a1 0x1edc1f946ef8e4a) (w 0x1dd603588988e4b 0x226a034c50500d1 0x1a418180690602 0xeec81d89109eb3)))) (q (q (q (w 0x3d6603483031eb2 0x268c034c30300d1 0x1a44b34f599eb2 0x3d742ab40699eb2) (w 0x21dc23e81a100ee 0x3f645a582a1058e 0x49c28e8511117a 0x37cc4788ff11382)) (q (w 0x259c488892b03c6 0x32aa093c99700d2 0x40ac0f280f50542 0x67c09088f72012) (w 0x1474180889b00f2 0x23cc7ec89c10c52 0x25342c184c7069a 0x22f43218911132e))) (q (q (w 0x259c03481270a22 0x275c50089ce824f 0x16741d98e9d0fd6 0x18443b18adb040a) (w 0x3882479c51d14e6 0x1b1c536866d0d2e 0x186c479880710b6 0x78c5cf851d14e6)) (q (w 0x23de3fb8e9c91e7 0x1fac3ff82f51fd1 0x8bc74e80710fda 0x23cc47b876315b6) (w 0x26b44a6892b03c6 0x155c7f787ea91e7 0x11ec180889b033e 0x147428888bd1372))))) (q (q (q (q (w 0xcbc6088ec491ef 0x112c5258fe9059a 0x1fac38a87ff1402 0x26b44a687f70fda) (w 0x23dc49588f31d3a 0x144445e89b9132e 0x3fc44e042cd9222 0x1a409385cf059a)) (q (w 0x28ca093c9671312 0x4847f442cd8d4e 0xe743f687eb0ffe 0x1e40cf8cc90aae) (w 0x144445e83011136 0x26b44a682cd0a3a 0x26e423d8911132e 0x28fc74e42cd9312))) (q (q (w 0x3ef47da48f38f0a 0x3a9c72e87f70f26 0x22f416588f31d3a 0x26b44a689890a22) (w 0x28cc4cb892b1372 0x259c48886a7059a 0x49e09386ed024e 0x1a409383031be5)) (q (w 0x37ca034c127061a 0x14140344127861a 0x1a5c1ae86c680d3 0x23de2988a90859b) (w 0x273e4d4847b1d65 0x20ea525c5a918dd 0x1ffc636483b8c52 0x2d2e2d7859694e7)))) (q (q (q (w 0x38fa5cfc33915cd 0x8f420984930c82 0x22e610388b88c83 0xb841068e950d51) (w 0x16046ab81db134e 0x278435946a98596 0x17d621685f49957 0x3e445c894705f5)) (q (w 0x3baa664c2cb01e2 0x1e0c4a38803073a 0x1da46648e5d0286 0x3ef441f83370662) (w 0x388616581e300f2 0x2f4e1af821117a5 0x16642cb805b0435 0x3d6608b81429d67))) (q (q (w 0x75e0eb81d90d0d 0x1e45a8827b045d 0x11743334f5d83c6 0x21a64348e5c9f6b) (w 0x34b247fc52f11fd 0x441f04d2d8a5e 0x14bc6cf4fe988a6 0x147c30c86c89b3f)) (q (w 0xe9c2df85809fff 0x40ae19c9024a013 0x40c631983d70b2d 0x8e2f685e50045) (w 0x411e0a2801d0281 0x41f610983c31469 0x34a0f4c1e90add 0x168c2cb507f838e)))))))) (q (q (q (q (q (q (q (w 0x26dc42a50818aca 0x25d4309829910a6 0x58214cc5e50ac2 0x39a20b0c69f068a) (w 0x3e621a2cebf00b6 0x141c19249b7866e 0xe4c26c432589e6 0x1bc46214f998722)) (q (w 0x2f2623f8bc8a107 0x15f25c7c477171d 0x1a4473d50858b46 0xb2c51b50878d26) (w 0x7540ec859a946f 0x3b5a844c8d707a2 0x364a845c5410a76 0x16f446f4d938b6a))) (q (q (w 0x423e25a81d6a11b 0x9140ea8f571701 0x39c46068bd89eaf 0x3e3e36b8f8ea123) (w 0x424e1dd847b0e19 0x3912847c69b211d 0x39160ec81d5001e 0x109284ac56b0d65)) (q (w 0x1b645dc44bb8976 0xefc2c750978d36 0x16dc54c50998426 0x34a284dc1d903a6) (w 0xc344a74d298342 0x2484fc881213b 0x3832850c00f0026 0x145426c50a39502)))) (q (q (q (w 0x192a852c3b30a9e 0xf8427050a79cf6 0x1b44369867d0c5a 0x42ae22983e0a153) (w 0x237c856c5bb1531 0x286484688c4a15f 0x74c5af508d9d9a 0x2d7e2bd860d03b2)) (q (w 0x3c0098009129d 0xf5c25d8adca163 0x3c00480130b3e 0x135a25dc1d903aa) (w 0x39242cf4add876a 0x392623d81d903aa 0x208c3e388e30bce 0x12bc1d983bb076a))) (q (q (w 0x134c26b88610ffe 0x42ce47388cd1fce 0x114c584845f14e9 0x392440e83b307be) (w 0x179432a82a10552 0x3bec3e1806911ea 0x75400780090026 0x131c23d83e503b2)) (q (w 0x1f7441387bd0ad2 0xc2c4624a7591e2 0x29d43f48bd9216b 0x2400985570336) (w 0x1f74407847b001e 0x29d64eb88f10fd6 0x3c0348efb11e1 0x2f6626381d903aa))))) (q (q (q (q (w 0x15b43ff88231c91 0x238c5ec88f50bca 0x19cc1d983bb073a 0x29d426984d72166) (w 0xf7a53ac3e50ad2 0x3c7ab8b811f56 0x40ec85a4bd983aa 0x2f643f490a10776)) (q (w 0x3c00480130c86 0x29d446f84c707ca 0x74c11f8b5e94eb 0x29d44a74b5f83b2) (w 0x29d600780090026 0x23c41858bd900d1 0xce441f4bd9898e 0x220618688809c93))) (q (q (w 0x4c4a78a750242 0xaaa53ac00f0012 0xc0c46446ef8dde 0xd62859c8f11df7) (w 0x1ad6125823f0d6a 0x1ad41a986af11e9 0xcb425a81d70d1a 0x6d440e46b585ba)) (q (w 0x1b8415082a90706 0x83447c835b16e2 0x1fa43e189751ce2 0x23d45af85a30b7a) (w 0x3c00480130c86 0x23e41ad8f8ea16f 0x2e043f48a9b1ce2 0x4c3218b0b0766)))) (q (q (q (w 0x9140ea800f0012 0x2a7c35a90b7216a 0x1fbc3c987631402 0x11ec2a787f70fd6) (w 0x4c0048a750fca 0x278c47890b3001e 0x23c4440847b0a9e 0xec408a84c483ab)) (q (w 0x2bc447a850d0a22 0x1a342a787ed13c2 0xf9409b84b503ae 0xb7453a87e508f6) (w 0x4c0ea87cd2166 0x23c4440800f0012 0x12d467f81d683ab 0x4c47c851d0fca))) (q (q (w 0x1ad6125800f0012 0xa8460380ed1f19 0xe0c30886330cfa 0xdac28086d31ad6) (w 0xce440e88a3037e 0x78c41f8795065a 0xc0c3e185c90ff6 0x1ad4370868b0616)) (q (w 0x179428a83e50c86 0x23d43e6830d0fea 0x3c009800903aa 0x3c0048013129e) (w 0x13646928c248d6b 0x207625a800f0dc2 0x2400987e5129e 0x75428a83e5001e)))))) (q (q (q (q (q (w 0x29d632186b516be 0x1fa43e1903d2141 0x29d447885a30b7a 0x2d7c00780090026) (w 0x1a9253ac6430d6a 0x92c6c681d7083a 0x3e361f28c25896a 0x3e347abcf57129d)) (q (w 0x29d447c851d0fca 0x2400986430d6a 0x1ad60ea8515001e 0x4c00486431ead) (w 0x1efc5854a75801e 0x16f41d987c3211a 0x23c4375868b09b2 0x29d43f490a10c26))) (q (q (w 0x23e428e87e5096a 0x145400780090026 0x3e3a2dec6b503aa 0x235c5ec88f106d6) (w 0x172253ac245211e 0x2f66375868b0616 0x253a65bc35d196d 0x1ad453a85bd17b2)) (q (w 0x24009864307ca 0x143425d45bd801e 0x12d42de84d9064e 0x29d447c851d0fca) (w 0x2400986430d6a 0x14541f28245001e 0xf142c441d583aa 0x1eb41cf43c58b16)))) (q (q (q (w 0x16f618590b08977 0x2d7a35ac0f91df5 0x1f2c3f24a758b76 0x50c55a812111c6) (w 0x1cbc40583370662 0x1f340ec8e1b107e 0x234c85886a714ea 0x243e1864303aa)) (q (w 0x1ad477d8013001e 0x4c2de87c300da 0x1ad6858800f0012 0x2d7e0ec81d3215d) (w 0x201c38a82cb0965 0x12ca5ecc0f920ce 0x7ac53187ff16d2 0x1f0c4a587e896d3))) (q (q (w 0x4843f285bd0f96 0x413c1a98f1b11f2 0x202c5ec8b4f0286 0x190c2b48b690e5e) (w 0x3c0048013047e 0x42c40ea88d303b2 0x3e435a88f5026e 0x234c0ec81d3215e)) (q (w 0x42b211fd0b103aa 0x3bea2dec1d903a6 0x39ca11fd0b1047e 0x42c235ac1d903a6) (w 0x17943e64bd98606 0x4c32188f514ea 0x754469800f0012 0x42244714e73a162))))) (q (q (q (q (w 0x8ac0a1820d0242 0x1e0c3c2875f0e6a 0x7ac07c82cb0966 0x2a541154efb80da) (w 0xb2c10684b31e37 0x1b477d85af0fd2 0x1f340f5830b0f86 0x2f643fd80f90d6a)) (q (w 0x24009823f0bc6 0x42c40ea88d3001e 0x1df47cd8782847f 0x144445146b58596) (w 0x2f6616582e501ee 0x3bee2d78df32111 0x2d7c0f186b517b1 0x3bec3f4830b0f86))) (q (q (w 0x2400983030ff6 0x238a5afc137001e 0x3bee85a8f5b1b5a 0x16bc6a9832719e5) (w 0x4c3e18f5b11c6 0x9140ec800f0012 0x1fec77d86e10616 0x29d473987cd0606)) (q (w 0x24009864316be 0x42c40ea88d3001e 0x7568588881047e 0x8fe0ea8e0111b5) (w 0x2d7c5ec806d1e35 0x1fa4535820d11ea 0x1fec0f1823f0b5e 0x243e188810606)))) (q (q (q (w 0x8fe1858013001e 0xce4122c5071145 0x912440c1e3158e 0x23dc3f2424581ee) (w 0x23e40a18c65022e 0x236c47388cd1c42 0x4c004807903aa 0x276c39a8245001e)) (q (w 0x23d4440877d0f0a 0x1f0c0ea88db0a0a 0x1fec18687f50616 0x1f3411f87cf0606) (w 0x8fe00780130012 0x92c61285290d49 0x20720ebc4b503ae 0x91637a868b0a62))) (q (q (w 0x1f94122850503ad 0x428418587c3207a 0x236c37a8db90fd2 0x8fc2de87cf03aa) (w 0x756009800f0012 0x42ac0ebc1b91755 0x2834741423f89b2 0x240ea894e848b)) (q (w 0x8fa0eac00f0026 0x137211fc6e70a62 0x92e0ea83930722 0x16f61c98391183d) (w 0x3e6240ec3e70ad9 0x131c50248818a2a 0x168c4a7424b8496 0x165c14b863e9147))))))) (q (q (q (q (q (q (w 0x298c83648cd8b36 0x1e45a8875b098a 0x1f0c1ca87cb0f9e 0x1fec4a788e38596) (w 0x1f0c7488e53015a 0x10541c78421042e 0x92c3fa84c70726 0x1af446688a30f9a)) (q (w 0xe540ea83910836 0x253a473c2050c86 0x1af4466821b0b62 0xe540ea83910836) (w 0x1a92473c8e70c86 0x3cec00b86870a22 0x1f0c74882f51ca6 0xb2c4a785b111c6))) (q (q (w 0xe3c21082dd05b6 0x92c3fa8393082a 0x91c46688a30f9a 0xe44473859f0c7e) (w 0x75420d86bd072a 0xc0c4a7424b8c86 0x92c471c7fb1147 0x239e3d483c48497)) (q (w 0x108420d830b106d 0x2b6247bc1d5082a 0x1e3c3c9880f10b6 0xb2c46782fa940b) (w 0x3e6428a8a04919f 0x23dc3e1820d119e 0x92c3f483930722 0x92e0ea88a30ff6)))) (q (q (q (w 0x18443468a790b3d 0x352436486c70fd2 0x7541c98391072a 0xbe416587fa8d93) (w 0x1b2442d87930606 0xe4c1c884dd022e 0x75444081d50496 0x16f43e9424b929e)) (q (w 0x1362125c1d50496 0x16bc67946c98a62 0x228e05481849103 0x1fec7ad88810fd1) (w 0x233e3e183950606 0x195247bc5bb156d 0x21a253ac4810552 0x1e1c5788ec90cda))) (q (q (w 0x23dc3e685e503c6 0x10541ca86430d4e 0xe3c1c984c501da 0xc3408a486983aa) (w 0x21a43e8851114f3 0xb741c9838f098a 0x10847c1894f03aa 0x21a60ea84150836)) (q (w 0x2d0c19b81e71dc9 0x102c04b84aa95b3 0x171c4a74b5f880a 0xe3c3218b5f17b3) (w 0x106c2108f830722 0x21a43e181d5082a 0x2645ec840a96bf 0x13145af8507022a))))) (q (q (q (q (w 0x3e0c1c98391071e 0x106c43487c305ba 0x21a60ea8421082a 0x253c43483050ff5) (w 0x1fa42d7859a860b 0x2d7e1ca8205041a 0xe4c1c782ed0989 0x1a3434382d503aa)) (q (w 0x75443487fb0726 0x133417d42ed872a 0x1c1c3b682d1105e 0xf0c0ef81e51a8a) (w 0x200430b858d0ade 0x211c5d8879314d2 0x1584578884d1082 0x2d7c44087e905da))) (q (q (w 0x1f0c1c883850f46 0x23dc3e685e5060a 0xe3c7c186a7106e 0x92c6628643072a) (w 0x75421084150836 0x1b5c2d78cf885db 0x11a43e984050d36 0x154c2ac85150a3a)) (q (w 0x67c78687370fee 0x3b467287f51ca6 0x20dc262810d0a0a 0xe3c32182ed0fa2) (w 0x92c66283930722 0x105420d84211f06 0xbb643487fb03aa 0x178c2f28d5718ed)))) (q (q (q (w 0xe161318bc6860b 0x13123d1c6e11199 0xe4c283830314f2 0x2aea434c1d5071e) (w 0x1a43e8868f060a 0x14743f488cd0b46 0xe5432187d300d6 0xc2c1f28391071e)) (q (w 0x394c23d824b198a 0x108420a841b10d2 0x3192182c2ed03aa 0x386c3fa8a798e5e) (w 0x92c66280ed0212 0x75421084150836 0x1f0c18187fb05da 0xce400b84c50616))) (q (q (w 0x106c1c9838f107e 0x1fec0ea8421082a 0x179418587c30606 0x3a7c81d87f4802f) (w 0x2adc2d187e90776 0x190c353801718ee 0x21a41c9838f072a 0x1f0c176824b198a)) (q (w 0x108420d84150616 0x91c16d401783aa 0x1a1c2d1836d1f1e 0x1f44034869b0c0a) (w 0xc0c1858305002e 0xe4c1c783950c86 0x105420d824b198a 0xbb41f281d50842)))))) (q (q (q (q (q (w 0x92e77a8a58802f 0x382a00bc017129d 0x13520d9c5370366 0x1a841a842ed8cde) (w 0x7f40168408860b 0x2adc2bc826f086a 0xdb630c8d0686a3 0xcec1528ec30d59)) (q (w 0x2bc4506865089ab 0x42c26246058bca 0x21a607886fe8ca3 0x2d7e6d78bf90989) (w 0x298c4f08aa31d4d 0x298c4f08ee69547 0x2f6633686ae978f 0x2fe65db8f491d15))) (q (q (w 0x307e07881e31f6d 0x4032612cb31045d 0xf5c41d4ce580f2 0x269c81e896a9c43) (w 0x2704181892e9ce7 0x8342b08b649d23 0xce482482e696cb 0x270c28388c101ee)) (q (w 0x2d7c25a897d0a0a 0xb2c1f281db0d16 0xc7c11542e7922a 0x80c2d189a7041a) (w 0x1a2c17380ed006e 0xb740ed82cb0dea 0x34ba173c91500f2 0x13e461786f50372)))) (q (q (q (w 0x227c173896b0a06 0x3dbc53589bc85cf 0x36b44d3868b1baa 0x1aa218fc3e5122a) (w 0x1a444cd8f6f074e 0x17ac2f285ed0cda 0x1acc35789bd0bc6 0x213418f86f318be)) (q (w 0x3dc19c82e90e2a 0x1aa61f2891512aa 0x98c43d81bf1895 0x17940ff82030f2a) (w 0x24540ed8f6f0b76 0x317e37989bd07ca 0x80c3ca8c4b10f5 0x24540ed85690bca))) (q (q (w 0x1d7c0e8840a8407 0xb943e98783079e 0x3b401b8103041a 0x1a042b28d8f134e) (w 0x80c4cd83a7156e 0x76c1c0837f0596 0x26f461786a7122a 0xb9c4c68c5f0de6)) (q (w 0x143c18f82dd113e 0x76c35488c10a02 0x12d467841d1913e 0x30bc4d38e6312fa) (w 0x13fc2868dad1182 0x7444e18a1d0a22 0xb9c4c6889f122a 0x80e1068b4083a3))))) (q (q (q (q (w 0x4294584431f8242 0x2d0667f86868d53 0x66c3c5841f0705 0x17941318c831232) (w 0x266c13581ff137a 0xb740ed8db91886 0x24544b5903d134e 0x2e0479b899a83ff)) (q (w 0x3e41d983b50a2e 0x2c242a7820501e2 0x1ee43f682fb18ca 0x25544da878b0e5e) (w 0x269c09082cb00f2 0xbea131c47b207a 0x3c407c88b91a1e 0x2f1c70882e50662))) (q (q (w 0x1bcc4de826314c6 0x269c6f989c303fe 0x25544da8121207a 0x25ac03c82dd03b6) (w 0x7fe1658915113e 0x22e41cb8af70455 0x3b407880f9098a 0x2f1c70882e50662)) (q (w 0x98e165807914c6 0x98c3dc87ed0d51 0x98e25a807908f6 0x1a2c5af85b51f01) (w 0x67c594426b8de6 0x270c28888c101ee 0x1e44aa89b504c6 0x12d413589bd08f6)))) (q (q (q (w 0x7444b581ff12fa 0x227c48a82dd03b6 0x7464e082e7131a 0x36720ffc2cb13d5) (w 0x16d44544263874e 0x35422c80ca84d7 0x1fb220fc1bf05cf 0x17ec2bc46a9978e)) (q (w 0x98c6c749558b6a 0x27ae29e8d9084c7 0x2cd257bc68d1539 0x742625c20d0776) (w 0x1aaa0e8c9c1061a 0x15845c64c5f85da 0x146c235870c9a1f 0x84c7d081448e1b))) (q (q (w 0xc2c0e8421380ce 0x19c45d741d19382 0x200c38a884905c2 0x398e2f28d73100e) (w 0x131274fc0f10e9d 0xe625a8039006e 0x137a0e8c1d11d21 0x140c7f44c7198e2)) (q (w 0x3efa748c55d09f2 0x340c26e84ed08b6 0x118426c4ec3896a 0x118426f4ee58b2e) (w 0x1e44444ee788ba 0x3bee7bf8cf29113 0x2cc603c8b3116a1 0x143c280841f0015))))))))) (q (q (q (q (q (q (q (q (w 0x143c280800a9e37 0x2e0e1eb8b829e93 0x3d5e06e80e30309 0x3dfe07b833905d1) (w 0x22e267bc4b919ed 0x17b43594f818662 0x3cf417c4f838676 0x83481182fa9e7b)) (q (w 0x10a41d04f8d8596 0x343e0f18d0e9f1f 0x42126c8c5291b21 0x14f47df4f9b8aca) (w 0x19461d486509f43 0x1584475820d14dd 0x29bc1ce86b494df 0x3432537c2cb1d4e))) (q (q (w 0x94c1744d0d8b6a 0x2bac8404fb784aa 0x3841c84aeb8aca 0x1074289500d806e) (w 0x16ec2ca50498826 0x2cba827c9210b2b 0x35346824b2f8a3a 0x30741e5800aa0cf)) (q (w 0x41b62198ed6983b 0x420624c848d1dad 0x248a083c10702a1 0x3b5a842c22d041a) (w 0x3cbc26950898a06 0xc2c6ea8068a11b 0x14ec805508f8dd2 0x1b5c805cdab1276)))) (q (q (q (w 0x24b44648f67125a 0x27541eb85c8a143 0x33f427f8ed71812 0x2324185902d06e2) (w 0x12d449686d70d16 0x24b436b900b2142 0x3dc40908884a017 0xc2c47d892d061a)) (q (w 0x247423086331246 0x24b480989212016 0x3dc64969013201e 0x404c805cf671275) (w 0x3dc449686d71192 0xdd422b855c9ee3 0x23ec737872ca01f 0x2df2737c30b0282))) (q (q (w 0x1ea43b58c210d2a 0x239c3b4476b8f5e 0x12d467890128f5f 0x375a473c91b125a) (w 0x3c161068f05140a 0x3c144948d0d211d 0x24bc27d891f0a3a 0x1bac6d689231ee2)) (q (w 0x48449688fb1236 0xc3444288e7123a 0x343449444fb8616 0x1a47b8892f00d6) (w 0x239e27d83e5125a 0x24b447381271245 0x4c47cc48e78616 0x1c5a681cd030266))))) (q (q (q (q (w 0x2a4426c81170766 0x30dc5564f71896a 0x30de7b8851519ca 0x13ec03c892908f6) (w 0x247418588fb096a 0x1408a4f7191ce 0x23541f08c071f33 0xf8625a84dd1b4a)) (q (w 0x24842b083b31845 0x2d1c3968a691246 0x343427f83e1022e 0xf9409b8f711f5e) (w 0x23ec27d88a7033e 0x24b4473891d0616 0x136428a8552a027 0x2d1c39b87f72026))) (q (q (w 0x343427f83e1022e 0x67c25a8f711f5e 0x13ec1f2892d026e 0xc2c47d88e7123a) (w 0xc3444243e1914e 0x202458843e187c2 0x144449644fb8f26 0x2c142c643e187c2)) (q (w 0x141448f48e78ac2 0x28ba1f0c92d07c2 0x2eb48444a2f822e 0x4212582c1b909f2) (w 0x20b449087631b72 0xf8434786530c0a 0x157427c90808c0b 0xaa44328b11838e)))) (q (q (q (w 0x1e437a86051a1b 0x2192302c30d110a 0x11a423f855d038e 0x17946868bc49ee3) (w 0x11d46dc8d0d9242 0xc2c47d83e10c0a 0x181649486f51ee2 0x26ba809c52b2111)) (q (w 0x41b2842c92f0dea 0x13641ba855d08a6 0x1b4c36689f10d42 0x229a836c6f50a62) (w 0x20b439b90390a0e 0x48423f82a90c9e 0x1b7c6dc89210bca 0xc34442903d1246))) (q (q (w 0x404c588464f87c2 0x24a432788650dbe 0x40f449186270c66 0x3b5a327c30d110a) (w 0x2e1425a850311fe 0x17944fd4b119236 0x2e161f0868f13f7 0x246c302c5330c09)) (q (w 0x11d45c289211b46 0x23ec49186430dea 0x379c69286c8970b 0x1b42692c5310cfa) (w 0x36ec6928cf9201e 0x403e29886f51b46 0x347c84084330951 0xdd431985910aba)))))) (q (q (q (q (q (w 0x2c1418586d10b92 0x14c437a8dbb1a4a 0x1cc64344a9a0da 0xfec148907f10ca) (w 0x1b2431e83b307fe 0xdac6b5867d11fe 0x36b44948e131246 0xc2c47d8dbb1b4e)) (q (w 0x221437a89210952 0x12a68368531061a 0x36e480785b51b75 0x12a637a906d0952) (w 0xc2c5c28b051251 0x40f448d45918dea 0x170c2e085ca8d93 0x24822e5c30d110a))) (q (q (w 0x24a423a868f13f6 0x248c2c8891d0b96 0x1b222e5c8fb07c2 0x221447d85cb0b76) (w 0x248c2c8891d061a 0x164637a868b0616 0x29a4400881d1431 0x172e2b08841108e)) (q (w 0x1b265788d7f1241 0x1fb43f589e11402 0xf843478e9d103b 0x2c2c3df858e91ff) (w 0x1fac5008b7c8f7f 0xf84347881c93f7 0x11a4578904e903b 0xf84347881d0a9e)))) (q (q (q (w 0xf4461c89229433 0x2b042a74b058766 0x2c0c2408cd4970b 0x40747f34c878346) (w 0x2e046d689211236 0x8341d986731246 0x39f426b84d3040a 0x1fb43f587ff13ae)) (q (w 0x153c0908925122e 0x233a66ac92b0dc2 0x1e9c04186fb01ae 0x7941cb8c7b080e) (w 0x37343fe856f0ada 0xecc56885e50ac2 0x40ec83e820d1242 0x36b46e589230b76))) (q (q (w 0x3354234847b1236 0x1b8448b8c8710ca 0x2214090830b11f6 0x233e49583e1061a) (w 0x17942b0832d1739 0x16ec1068921172a 0xf846d68dcb1246 0x40844164b958dc2)) (q (w 0xa8415d8e5110ca 0x18d45c88beb0706 0x2e5448d903d1246 0xdac0d686d30c22) (w 0x233c28a8f2f0d1a 0xc2c47d86e11192 0x247418688850242 0x2f046a94b959256))))) (q (q (q (q (w 0x213472d8840973b 0x2e54283891e9783 0x335616888b8972b 0x7960f28e371945) (w 0x16a42b28f150e55 0x328e4648c5117be 0x349681e8da71235 0x2e544948ca31246)) (q (w 0x23ec1868885123a 0xcfa5cac92b0616 0x2f445f74ca38a8a 0x246a5e8ca6906d6) (w 0x2db48454e379baa 0x189c6058bdf0b52 0x12a448f86e11192 0x2e544648ca29cb7))) (q (q (w 0x2e543708e16a01f 0x34fc26c4e179256 0x1514368867d0d16 0x403c3708e170522) (w 0xa461b9892b172a 0x2e4414e817f0329 0x15140d686d30706 0x2e5437088c906d6)) (q (w 0x2bc2148c2911256 0x45c346814115e6 0x36b45488cf91242 0x246c28a8c090b76) (w 0xf843218ae50aa6 0x2bce7e1868b096a 0x1a846ff83f91a65 0x2d8465c908b1a3e)))) (q (q (q (w 0x12d41f086a71b5e 0x3b457943f98d16 0x1b8435e8a2f07f2 0xc34442819f098e) (w 0x12a448f8291114e 0x2e8c7494af39256 0x2bc34682d10c46 0x276c5348bd105f6)) (q (w 0x1cb42b08e6f0512 0x1e45a3892104ee 0x28bc48d85b501da 0x24946ea868b07f2) (w 0x67c1f084c70d7a 0xc344428291114e 0x83437084a9123e 0x396c491830b11f6))) (q (q (w 0x2be4958af31252 0xc3447d8d251109 0x1b8462189230616 0xfe6057891d1256) (w 0x1af484286110c9d 0xc2c47d80af123a 0x14d476b44a99256 0x127c2ae84ed0a06)) (q (w 0x3a02311c6e1038e 0x1d6431188650552 0x24841fc892917a2 0x36b4491820d1b46) (w 0x221437084a91236 0x24ac18588fb061a 0xdd45348c8c8c9f 0x1214116855d0eb2))))))) (q (q (q (q (q (q (w 0x3b5c15480730a6a 0x24a4311850310ca 0x8346d1892107f2 0x12a448d8dad1246) (w 0x23ec18688850dc2 0x193c350892b0616 0x16ec48d4375923e 0x1fdc5788ae51242)) (q (w 0x3c34397873713c2 0x1a343508cb901da 0x233c3458f2f0cfa 0x152c1868885033e) (w 0x24741fc892906ea 0x1b8414888a7015e 0x2be49583e10d4e 0x21543c987db1bad))) (q (q (w 0x19a43088e3b10b6 0x2c0c43282c70942 0x39f4494872d0b82 0x36b4491820d1e0a) (w 0x147418588fb07c2 0x221409080af125e 0x2862148c92b061a 0x14742ee83758766)) (q (w 0x1f7c42c86c887f3 0xfe428e83e10d1e 0x3c144918fef1082 0xa4437986891252) (w 0x24bc28e830b11f6 0xc344428121015e 0x23fc49442919256 0x24bc28e86f307f3)))) (q (q (q (w 0xfe2254c92b015e 0x40f449184a91886 0xc2c47d82911236 0x2214057892f0a3a) (w 0x331a148c92b061a 0x246c494807908f6 0x2d841cb8e2704d6 0x15b42af87ca87f3)) (q (w 0x248c23d88011236 0x2bc414c8abb108e 0xf8447d868f0bca 0x6d40c68ffc8953) (w 0xecc4328d4309b2 0x331c473846908fa 0x248c03c8005041a 0x3754621891b044a))) (q (q (w 0x248425489290de6 0x12d45b0839707f2 0x221418588fb01da 0x2474057892f061a) (w 0x1fea1fcc92b0522 0x4cc0c681311a36 0x6d425a84dd09b2 0x247410688e70766)) (q (w 0x221418588fb0522 0x310a0c6c92b061a 0x193e49586238de6 0x1d8c4f08cb11111) (w 0xf9c2c688131016 0x248c1068561031a 0x11f443282c70c9e 0x221447d868f08d2))))) (q (q (q (q (w 0xf84057892f061a 0x1b1a0c6c92b0616 0x28040a1822b05ea 0x1fac2b587370ec6) (w 0x153c6638abb0fee 0x23ec3478079031a 0x24bc18688850616 0x24ac1f083f9015e)) (q (w 0x63649586f31c6e 0x246c58285af0809 0x248c234847b14d2 0xa6455d8841072e) (w 0x24a42f28af10952 0x23ec1f0868f031a 0x2bc497892b0616 0x3b320c6c291123a))) (q (q (w 0x219c491847506ea 0x11ec4f088091236 0x35fc2a7885310aa 0x24841358929103a) (w 0x23ec1f0868f031a 0x2474057892f0616 0x310a0c6c92b0522 0x2bc435589291392)) (q (w 0xfd214cc3e10ad2 0x1cdc54f8b470a9a 0x1e414c884d108e 0x24841d78f9a8533) (w 0x45c48d83b30532 0x2a443ea803909b2 0x23246818515096a 0x63428a83e10d1e)))) (q (q (q (w 0xc344428291123a 0x24bc495830b11f6 0xc5c5104039815e 0x1aac35785f30be2) (w 0x203c3c989e110ae 0xa6634788131016 0xa642c683b31b79 0xf8449289170ac2)) (q (w 0x147c01c8923041a 0x24740c685150a32 0x24bc18588fb0522 0x2152148c92b015e) (w 0xa66362885b09f6 0x377441382a70c99 0x34c435584771092 0xa641ae835f1cf6))) (q (q (w 0x2484135892908ea 0xe4491820d0522 0x23ec0c685190a3e 0x1a3c49289170616) (w 0x24ac1f080af125e 0x3b41cb8b608073 0x28043b583c4831b 0x18ac580429194d2)) (q (w 0x27321bacb91069e 0x18ac6af43f9908a 0x12a6196852688eb 0xfe227dc2a70ca9) (w 0x8c22b5c51d0242 0x8c62cb859900b6 0x140c5e289f91ee1 0x248462189290bca)))))) (q (q (q (q (q (w 0x36b448d83e11b72 0x2bc49785910dea 0x163601c891f1256 0x20046328c3f10c1) (w 0x2104423873713ae 0xe0c19686ad109a 0x6e42c682a11d8a 0x17941fc835b06ba)) (q (w 0x23ec49089290242 0xc2c6dc8c431236 0x1a3c49289171b5a 0xc3444286f507c2) (w 0x24ac01c891f0b22 0x16422c6c0af125e 0x24bc01c891f2106 0x2c422f8c92b015e))) (q (q (w 0x247c2c885f10c0a 0x24ac057892f0072 0x21941548bc48be3 0x3dc468646058bca) (w 0x163428a83e11b72 0xc2c47d85f1123a 0x247c2c886f51252 0x24ac057892f0072)) (q (w 0x11a424f86048c9f 0x246c6d1855d1242 0x24a418588fb0c9e 0x145449586f507c2) (w 0x17c448e858d0372 0xe448f80af125e 0x247c37a85911886 0x24ac057892f0072)))) (q (q (q (w 0xacc4068f848073 0xace0ae8184815f 0x38426d84f50d0d 0x39434340e181ba) (w 0x38426284f11d86 0x3b3a070c565096a 0x13d67df849f8bf6 0x3822c6cfc30ab1)) (q (w 0x3fa426f4591800e 0x1bc0338afc8be3 0x3afc1a283de8c0b 0x1b2645c82fa8c9f) (w 0x6423b5c6e51b0d 0x27c44ea47cb816a 0xe9c34088f68ff7 0x33346de48099b1e))) (q (q (w 0x114c6de481d8866 0x10742948d8c908b 0x1160228d148a53 0x9c2057c6ed015d) (w 0x9c615881b5016e 0x3502432c6db2015 0xb1c72c4885811e 0x18b42a08c68914f)) (q (w 0x233e2d08e209193 0x418a310c6210d8d 0x26aa363c087079e 0x2ed2473c2c70dee) (w 0x3741c848fb8216 0x23fe6de8dc11522 0x51a48bc4b519b5 0x347cc491b8e6a))))) (q (q (q (q (w 0x24860d18dd2923f 0x2ff2491cc210aa5 0x2d4068492582c6 0x24ae3508cf89253) (w 0x2e7a497c6e51915 0x278464a49ab8d1e 0xa6c31f49c98ffe 0x21a607c886893e3)) (q (w 0x9961918265051d 0x6ac49f83631d6d 0x223407b88ae851f 0xe7a48ec91d0647) (w 0x414179439f8042 0x7546aa88ec93f3 0x2d241c74a1983a6 0x5c3f14a218afa))) (q (q (w 0x288651081fb0fc7 0x181a517c1d511d9 0xc14008460783ee 0x7dc75d43058c66) (w 0x2c167df857895e7 0x12dc2628501123d 0x2c146e48f9a9623 0x2e562d185651f7e)) (q (w 0x2e7e07f810b0835 0x2e8e27c85031dc5 0x39025dac1c71b3d 0x168c5754bd181ee) (w 0x19de33b8ee895d7 0x74c2fc85b70af5 0x7560ea88ed03b2 0x85617c821505f5)))) (q (q (q (w 0x23b64e682891a0d 0x2ff627c8503106d 0x28ba61fc15d0329 0x1b9481a4c69a136) (w 0x74e0e9900c9917 0x5820dbc1b71fa5 0x168441d416186c6 0x1a76376869c9077)) (q (w 0x1fea646c3d71dc9 0x115442247fb8a82 0x1afe2ea86be908b 0x360a1f4c2cb07d1) (w 0x1bb47884c95945e 0x1c361da870c9963 0x323a430c38910c1 0x11647764c8f8242))) (q (q (w 0x84e08e8212999b 0x41da1c4c3891fcd 0x87c5e44d0d883a 0x127e1d2849e9793) (w 0x345637186a11fbd 0x1f12692c00b0fc5 0x1882699c5d71d82 0x327c40f84110a42)) (q (w 0x28f60908a3c993f 0x15ca69fc2530add 0x1a3c57845738bca 0x31ce63982289a83) (w 0x2d40ba81a110d5 0x35560c9819702a6 0x2ee2508c3391421 0x35fe37685f917d2)))))))) (q (q (q (q (q (q (w 0x1ad4010801d1719 0x8341438ac70456 0x760f185610596 0x371a6c1c5311b7d) (w 0x111c2924d878b6a 0x275c6bc8e6109a6 0x2eaa6bcc12113b6 0x3e3c1f94bab8866)) (q (w 0x6a40af4d9f87ea 0x17046e3415f8a7e 0x326664c87848353 0x2f844d2820d16e1) (w 0x78c4cc8d871b72 0x2c8659081429b8f 0xa326e4c30b1225 0x23c083428d8c6a))) (q (q (w 0x18d628a8c6a820f 0xa62635c0e30329 0x1e2417e4dd38c26 0x2eac2f84dd796e2) (w 0x364450a853303ae 0x3b622f8c54b022e 0x371c5da85290a06 0xbec3c7875f1112)) (q (w 0xc0c49682cb0be2 0x22741f2903d12f6 0x160c2a58a13061a 0xfa22f8cdc9041a) (w 0x1e2c5318e5d01f2 0xfa63c7880f0ebe 0xbea1f0c30307c1 0xf84165892d87d2)))) (q (q (q (w 0xc3444e8da31332 0x3724106854b1426 0x75a50ac5f112d2 0x4844bd8d911db6) (w 0x17c44b48a15022e 0x152c509830d113a 0x152c5098dac8be3 0x22fa50ac5f1134a)) (q (w 0x38aa5dac0f70a0e 0x14cc68181d709f2 0x8bc5f081ff12f6 0x2ed472e87830ebe) (w 0x266416581e32106 0x284c47a8db907c2 0x1e42f889a50a96 0x22746e48a1512d2))) (q (q (w 0x161c52441d7861a 0x28561068e968be3 0xa6c1ef8059152d 0x2ed6193845d0176) (w 0x8ac11482a900f5 0x48428e8f0480f7 0x2d960ef8b6497c3 0x2e7636e86271739)) (q (w 0x14fe350853f0da1 0x36464d2806b12d1 0xd4263fc6e518fd 0xd462b28fd5074e) (w 0x371e57e82730aa5 0x51a57fc07915fd 0x156241ec141107a 0x37fe2a98517161a))))) (q (q (q (q (w 0x110613a84410c1d 0x24ba307c51d11d9 0x16bc6b34e1786d6 0x2e4e3468b929acf) (w 0x1eae3b687ab18f5 0x388630b82090b15 0x325a715c6732039 0x2d3417c4c97876a)) (q (w 0xad25a6c9db13ae 0x23fc11242b5857e 0x170c63742bf896a 0x1d763ae8eaa98df) (w 0x2a6271bc02b16c1 0x39063408d9d005a 0x39663f6866f157d 0x396e23583b51559))) (q (q (w 0x155a3bfc0a90efd 0x10ac3554e6f88d6 0x1bb477c442b8a9e 0xb1c2508bce9d03) (w 0x3a4e2f684fa979f 0xd42327cc8b0c9d 0x47428443518b4a 0x24ae20e892a8a13)) (q (w 0x1bba74bc2a11a35 0x1bbe325865304b2 0x3072121c45f0485 0x109622f8243084a) (w 0x10dc25284551c15 0x2d403f80d30196 0x2a763478a9c886f 0x81c3c9876318e5)))) (q (q (q (w 0x32c665886ba98e7 0x376a1a0c3410071 0x2841304ddb893a 0x17cc74681df054a) (w 0xd3401c40a18ffe 0x16e02d840a84c3 0xa962b285a11aa1 0xd361a482bb0705)) (q (w 0x1d926a8c6a10da1 0x1a5e34b82d106ba 0x2d1a33bc6771881 0x275c1c44765928e) (w 0x4ac78b4e0b8ffe 0x14042a38c768257 0x14b429b8c769d6f 0x150c29e8c768a5b))) (q (q (w 0x2f842cf898e9d77 0xb044ca89070436 0x2f844ca4ebf858e 0x167c188898f0de6) (w 0x2244483821b17da 0xc4404b82248623 0xb6475f838301a6 0x25bc4bf87cd0972)) (q (w 0x25e448832b048e 0x263c4ca8be1120d 0x34c2cf82c70582 0x224404b804b00ae) (w 0x574195818f0256 0x25e4b7897f0356 0x383c23b8fcd15d9 0x1bcc01c89950596)))))) (q (q (q (q (q (w 0xd742a789970606 0x39f41fc88410fd6 0x4ac4cc88910d1e 0x56c0c78511022e) (w 0xa7c102804d0f9a 0x24fc13c838301a6 0x25fc4b78097049e 0x118422a845b1336)) (q (w 0x145475b852d1d76 0x110c053893d1322 0x60c2808c770172 0x2a450b80ab0356) (w 0x3334069409791be 0x56c3e6804b00ae 0x30fc0ca8197127e 0x31dc05c8a17012e))) (q (q (w 0x2a40d588df0a02 0x25e0c080a70156 0x2dc0818b910309 0x56c04b81ab11be) (w 0x10cc22a8c768257 0x9940c0c4ed01a2 0x64408188df030a 0x56c04b81ab0256)) (q (w 0x3d5c1b38b908257 0x25c0d588df0256 0xac40c081948257 0x6ac46f8b91016e) (w 0x4ae095815b012e 0x56c09581030309 0x30fa04bc0970356 0x4ae49f82bb142e)))) (q (q (q (w 0x1f8a0c0cba116f9 0x4bc66c418381fe 0xb4e1698cd484cb 0x1772188c3070071) (w 0xc0c01c432b8b0e 0xfa46d189948a5b 0xb2c2c3c20d05f6 0x36b44d048df8242)) (q (w 0x14b444c88df127b 0xc2c48786f5061a 0x140c67548df92ca 0x2e8637a8d2d09f2) (w 0x25da5f6c6f51b59 0x237e4b288df1742 0x3c925d0c53b1255 0xbec08b85451c66))) (q (q (w 0x30fe165820d07d2 0x1cc61d4c77921e 0x97c1158fbd199b 0xa1c73b83e9062e) (w 0xb2c1068f5b003a 0x78c4d48c77137a 0x2654185893d121e 0x161c4874c779b46)) (q (w 0x25dc49e81210596 0x161e185889918ee 0x8343558ad11081 0x3f542c089a10bc6) (w 0xb944ca81db074e 0x24f6165890f1cba 0x14747f78fa91cf9 0x110c1e18fb898ef))))) (q (q (q (q (w 0x33ac7bd8aef10b6 0x143c57e88b90f26 0x3e4664881f0a02 0x24f43b4844f01e2) (w 0xd7463b877d136e 0x147409083f906be 0x22ec48789491352 0xf0e34782cb1506)) (q (w 0x22ec25a8cf11c11 0x25dc34782cb1506 0x1b844de86890786 0x1f8a1e1c6eb1376) (w 0x2822344c10f0206 0xf0c44c493d821e 0x259446f8587130e 0xf0e185852d061a))) (q (q (w 0x3643818de31949 0x8344964587a05a 0x161e37985868e07 0x333246fc9510785) (w 0x174c12c8fbd062e 0xa1c1f4801d0456 0xb2c0f18f5b1cee 0x1e1c3554317841a)) (q (w 0x19ac14d8ef68f0f 0x39c2504c3730cc6 0x3c9263bc2cb07d2 0x17f40e74ca58a8a) (w 0x73e1b98a1706ce 0xc5c2fec83912b9 0x14b41e186f312be 0xdd2666c8df1202)))) (q (q (w 0x3e24454437586f6 0x196632c8f8a99ab 0x33361e18cd51999 0x33565088b1f17a1) (w 0x31da2fec6f30bf9 0x18bc4af8b9118aa 0x257a317c8d30c4e 0xcb46288ea70d6a)) (w 0xdac73a83830cf6 0xb1c31782cb00da 0xc778de6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(14,4685936921013209440297),(17,419248647526212502388084480795719975976966),(20,515044718053547161499015979150),(24,7674566192526900969608),(25,56825601668094157741260933),(28,1474612),(31,15348082927576656674823),(32,98967322140813),(33,11363433064927097757716),(34,13209264929291949719559),(45,8560194581489681236103),(48,10330320810210796642311),(49,12101573059248230899719),(50,10330568516987066195975),(52,1139536063473451095),(53,4685981958111478079561),(61,49183727934602858485059269188141498372),(75,1026907036569444452),(80,1032479775422553786822154231825),(81,126035128835749417312296977),(86,8412530502476195242009),(87,1139543212245262498),(93,8523413693230765957263),(96,67103094448295342832271508),(100,123709488226502),(108,1148557009375174818),(109,129660319644891343849947155),(112,69823915677937120580886660),(115,76776087722471078795387035),(116,116010960257179),(126,19949194611138482535448580),(131,7416311779893550694533),(134,115461875736729),(147,1139547610426015831),(148,9371914347487110922366),(149,67101913865685123478986894),(172,155039394127890),(175,9408825870374407446678),(176,139100771729555),(192,115465624213973144219402310),(193,1080948033208762500),(195,7674638251220450508936),(198,14428971029),(212,136905372737737),(217,1013423726082072711),(219,1013423728363749521),(221,7674552683927042113669),(224,34155733401243940500439048),(228,51509734987502575367690101888523583492),(229,13135027591934862721045),(230,1040449724912705683),(231,633902075796035834801705967778),(232,17047003262),(233,896314743211597958),(234,139103590490275),(235,138555177050236),(242,32644723813277031559536645),(244,13134568224772871004165),(246,1153051809486839968),(247,732948758531360015135107252228),(254,810742502202318980),(255,26296830039966268799524884),(256,1026915284316102788),(257,1396172512890789910),(265,3800358069446904061959),(266,93702598165043754723098630),(269,95668787273862),(270,126455515512999),(274,1026936177184374916),(280,1071984270166999217),(285,37480611392548597035008028),(287,77077507516134644034109574),(289,126457260597391),(290,14056981996249889415216),(292,38388006967745193425166409),(293,34897455101275552221723189660698893114725278105644),(294,107599010140683813456879657),(295,102266259734690),(301,37480611401557445557133340),(302,11363685274753373192237),(304,16980090932),(305,70126147051756743531069572),(306,1040449725516685447),(309,16712081637),(310,1932092070642745363),(312,7674764372902751207569),(313,119687567288493311217205314),(315,2287567419519688425480),(321,170427658133519),(323,10957937993567776972841),(325,128452426897000134244352014),(326,9408970012505484394658),(327,6530877071554545590414),(328,37726427264749947154098793598728608058268772270146),(330,1612459097813557295),(332,4686022494356817559590),(338,1085494519158710445),(345,6936818032816577216652),(346,1085469776657268881),(350,132503634845858),(351,8412715214939754872964),(358,210015244501051),(361,32038969419713175794016260),(365,102266662445202),(371,7637744768020833730696),(374,1540298698364862486),(375,1400679964164538406),(386,77077839584555615481380999),(392,16711360564),(395,38387527307363277749952537),(396,1720444884831576111),(398,1860040527677186086),(399,11437445244293854076953),(400,126941712344346214680379418),(401,7895909108658213396501),(402,123707877187730),(403,1144046262788087982),(404,124258908332187),(405,846789374361613980964590247961),(414,140204713017532),(415,1148550411030118557),(416,103915527094324),(418,1148550411634647175),(422,9445588749185904279697),(424,623994323872435733182329290920),(427,1148557009375109293),(436,140200551743650),(438,14093884498193834295375),(442,5192920853160968421677525428879517),(450,1031448572636569773),(452,59157582676319694354885823030704128004),(453,68623971425745345577507974570825662468),(454,126045163959114853190877234),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(463,1459208065542299657),(464,1459221259950268420),(469,8560320698774204096645),(472,1026932878649892996),(481,1121528259348922440),(482,886463599641378489965073776712),(483,12027736546106405347334),(484,33249260460534789583454233),(492,122060220784775),(495,963883583378350214),(496,16711122996),(497,1035945575865442438),(500,93997782959209305279373337),(503,1121523314164293729),(504,67),(508,4686035996358532907030),(520,15053020595190753755202),(522,923326993851793540),(524,71335183677961894102401192),(525,932334193106534532),(527,7637744766371566289032),(528,986377388634980484),(529,15385134050510213890067),(530,8486484176836352336015),(533,114860939934234693262360653),(535,15827792847988184350732),(539,4868332962466785707417612168863879),(541,623994323909329235073576566948),(544,138554371768461),(546,21104030014092485154287791127778426921),(549,15237582624165011775561),(551,1842030525603495980),(552,4685981958111276752969),(570,9187564043226515365985),(572,125357748822163),(577,4612235513113841639501),(587,136905372737705),(591,1085494519158907081),(596,1153054008509866045),(601,11363649242107861958661),(605,1837510434241421316),(606,9445818456959444320401),(613,37728467801991923714179786448426309333592291033092),(618,7708048547674324777418367776727048),(625,136354073264285),(626,1585320401255948368),(627,1270067325613342747),(628,1040449725517078678),(629,1891581668591591450),(634,8892371100950639263949),(637,13577312604387119833129),(644,1261048029516038151),(658,2150173131189928839054456693186604),(659,1153054008510218385),(660,1035951624051941576),(662,2039860),(671,140754602909886),(676,42207532655818064223487422742362464392),(680,76171218975285291726766216),(689,222108194734179),(691,15436906723),(693,4686035998007800348697),(697,107599010140682713744048164),(707,9408979025202968281248),(710,3579028655863706599444),(712,8523427206779433664659),(713,1927609364018274324),(714,1121522215256924358),(734,9408807840581996822660),(741,115154243088435036375621705),(744,262463237744553761984097738756),(747,227056332455986),(749,999903581619535899),(750,12618144956902162350105),(751,1387177408666705956),(752,14093884496543895789647),(756,279807395833728110513388732462),(759,539068416266718458408634578121970246172713),(760,7748727257969004527485739950465046),(762,13429734148748914237484),(763,307042076661112988414421516332),(766,1121528811788992584),(769,1139536614974398628),(770,14647043593583743614985),(771,8449626711987857039533),(772,1135039063399366860),(773,77380107959970117470109856),(774,1135039063399170220),(775,14093884498192760496175),(782,277331515939669825596911108140),(784,945896811412547764048678862926),(785,16712081639),(786,13503584176538181550126),(791,23386869870379175800785980254924469554412240838681),(794,14429184023),(795,1040455772629491847),(797,1144046262788341934),(798,1080995317645164718),(799,1144046262788145326),(800,628946386297930151885490462885),(802,99136086627477144262221829),(803,139104865738967),(807,9408924972111030304968),(808,115462211051653),(812,596759340813595965367361347752),(827,12618969110135473250311),(828,1909593318791725106),(836,131951932645510),(843,1878070867628875802),(844,262470492037476336092465086468),(846,9335137994714801209506),(850,1144052860663316666),(852,1589839391965487140),(858,11400551763843016368132),(863,33854018585804027250196524),(867,8449545648294411444359),(868,51509734935509093607014658700241682436),(887,7464206541842064321420503518871568),(893,1751936540138848260),(894,8191210140627708854419),(895,1769950938648330244),(896,9408924972109419585698),(897,31133566336097861371109398),(898,124824616366432827151122451),(899,1823994134176776196),(900,1842008532686258180),(901,202866405654608),(902,3579060206902842753046),(903,1544804497485185046),(904,3800452665382795550742),(905,62870046267194771252543621),(906,3547445),(907,24181209932196912868540424),(908,10920801280799883427865),(909,3252489),(910,3350797),(911,3514641),(912,3547409),(913,126033542186047456325828627),(914,1855523183349235720),(915,1769972931565568044),(916,76473450466214450390384785),(917,1148550408748531869),(920,2892057),(922,3514649),(923,3547417),(926,3318043),(927,3350811),(928,3416349),(929,3514653),(930,3547421),(933,3318049),(935,252559716987521837668862312452),(938,3252519),(942,13023910245339240800273),(943,3481897),(945,3547433),(946,983009018693486857191271112708),(947,14352044320389790793794),(948,1783483730447679532),(949,1148555360108077278),(950,1819512527466643500),(951,140202833264782),(952,14794766178158820032578),(953,14942340130748496445506),(954,594257162724064806676216750104),(957,1117025213370474697),(959,72845455256526777952116878),(960,3449141),(963,37783433354955435490443284),(964,2548009),(966,3137847),(969,3547447),(970,34156139337704901708029969),(971,15237560095721782919194),(972,136353871487108),(973,1010191111911895880212456988738),(975,4649056922774018572332),(977,636376444680438589467171340486),(978,3252549),(980,3252551),(981,262467771732989741396790706180),(983,487302628465916385529830490323858858819628),(984,138554573168781),(985,3318087),(986,314470926228392185669124931588),(989,3023177),(990,3481929),(991,2292184663154700393794776561139737),(993,756685010740740136),(994,1878068121400131634),(995,14610298737421724516418),(996,10920936384940078211079),(997,8191075029339883053191),(998,1026900988382969956),(999,900800198816596040),(1000,1134987379439861884),(1001,1143994578694602878),(1002,127008492937417),(1003,4868332964281059952614886513688712),(1005,3449175),(1007,3514711),(1009,131951194325124),(1010,963850593599782998),(1011,13134590742770001485897),(1012,1035908187637710950),(1017,255046176679795866753950859272),(1018,684627416702812184),(1020,1008886589873487968),(1021,9445881514500583710918),(1023,3416421),(1024,3449189),(1025,3481957),(1026,38387453493361538668937248),(1028,76171514195260163705348244),(1030,139100905914530),(1031,3481959),(1035,2271899778577775274351287710793772),(1038,8855446083757336568008),(1042,1585320400316342304),(1043,3481969),(1044,107605761626495690282967060),(1047,1860055372158091323),(1048,13134568224770857803817),(1049,51177427936563469212387987541813526534),(1050,1085493419378811016),(1051,136354073264332),(1052,140754200436965),(1053,1085494519158923462),(1054,1012719580152844817852717539348),(1055,4612194980714644938793),(1057,1878069768117198868),(1058,14430118095),(1063,15237582613719651172374),(1064,9445872508951535780027),(1071,10804756496),(1072,119998505593084561550655492),(1074,1148557008570015906),(1075,9187519006129790722216),(1076,14499438108649850052614),(1081,1085494518219399313),(1087,13245334269153927553118),(1088,75264155684696749931561094),(1090,7785431311701242953865),(1091,548888),(1092,10920936402532599889945),(1099,12101424440460393652249),(1104,140204712960173),(1105,56825896815999337094086801),(1107,9445818437715709108369),(1108,16712081640),(1109,61964864639088881522802824),(1116,262463237744544753136515039236),(1121,1148557009375518910),(1123,140203907317905),(1124,1148557009375387855),(1125,115461677079162465094197310),(1126,76775645027646455489872070),(1127,1085494519158989007),(1128,140202162643094),(1130,1035946125218201747),(1132,596752993325741072578050662535),(1134,1117003217700716560),(1135,1121506818872180808),(1136,9150490364358582894632),(1137,80273342496820),(1138,118210788761747),(1139,1085498367919530129),(1140,103374595022298938863853593),(1141,13134545706772720951337),(1142,1720444885033271343),(1143,14942159953224739758086),(1145,11400659856834096193609),(1147,623997044287571273169042481348),(1149,115458989695109),(1151,999917325649092740),(1158,15089828501747556081668),(1163,15503908999),(1164,1878069771338817572),(1165,1932061834005872648),(1166,7896017197252722999317),(1167,810733705035423879),(1168,10330613570575056158737),(1169,980554901272097694701622673440),(1170,986406527840714899),(1171,1711436585125765173),(1172,7674638256168252833927),(1173,9445881515601102094555),(1174,255046175425313680353000628246),(1175,1148550411634589886),(1177,12101573072442572177416),(1179,3579028678406580731912),(1181,1153061709319626942),(1182,115462211084421),(1183,102266460979345),(1185,79173158928400),(1186,517249969098023311461261407400700556984364),(1187,1787965337627713540),(1189,13208440776058035019817),(1191,136349240836228),(1192,16712081609),(1193,136354408882333),(1194,9187564042126802657476),(1195,13134644792563942072388),(1201,69822882358438749249249304),(1210,14093884498193834369118),(1218,1657386792661942317),(1225,119989097659022580941733892),(1231,262474118076930293647676858374),(1237,38388006895683748143300637),(1239,140754603065569),(1241,1612356293946564646),(1243,11363757328498919055401),(1250,1585329197751148561),(1251,12618036870511105556559),(1252,15385147566807593812028),(1253,154487894032416),(1254,1720444885033271358),(1255,1657456611449118793),(1256,28412966809682178847457300),(1257,28412966809682178847457288),(1258,1148536116574019782),(1259,3383639),(1260,1481735960290443286),(1261,3383607),(1262,2547993),(1263,2287634973514098982932),(1264,3416445),(1265,3121505),(1266,194072191909996),(1267,4612235516962065334304),(1268,37783433323428041827393568),(1269,14698602646),(1270,51510160965148391581751650419803832326),(1271,14093884498193834369086),(1272,1144046262788145343),(1273,3468379716618840866835),(1274,232759024547822918320613670929),(1275,1589840493758890006),(1276,846776247694688403),(1277,13023973340269412933726),(1278,170428463489046),(1279,17114521753),(1280,3383679),(1281,3137917),(1282,11474446833129337110566),(1283,1013428127551529110),(1284,633902075796053850299794268351),(1285,115462211281029),(1286,3121521),(1287,4612235519711716933712),(1288,11363757328498918924313),(1289,141303955292256),(1290,4058747622506614882345),(1291,12819202210),(1292,139103724937379),(1293,16644317280),(1294,141303955308668),(1295,77077913186856835860447377),(1296,594281345004146879235148103814),(1297,1253416),(1298,999903581619470359),(1299,3137889),(1300,1724931989905735712),(1301,140204713124072),(1302,17114521750),(1303,1966243),(1304,140754603163863),(1305,17248010364),(1306,463918595072901145),(1307,3210012724991264759828),(1308,1044961021121839240),(1309,8707894651363880632489),(1310,3579091736498884837401),(1311,3514721),(1312,16644685981),(1313,122060219670551),(1314,327704),(1315,15101255833),(1316,115465033918161135642271766),(1317,140204444623079),(1318,1153061709319610556),(1319,122060220735623),(1320,1153061704957296797),(1321,3121511),(1322,1724940787072729168),(1323,1153060608666992819),(1324,262470492037476332793191841836),(1325,896315842521899142),(1326,707149264069918855),(1327,999887088206897294),(1328,16712081577),(1329,3416373),(1330,18135842874288826065534996),(1331,118211594494087),(1332,3383655),(1333,4612194981816908029993),(1334,1720444883154198590),(1335,31133566426180850310094889),(1336,38388006967750141026107440),(1337,229255355867172),(1338,13577312604388260651025),(1339,115465033918152339079282710),(1340,15348082922628854259732),(1341,62870636653085369849487502),(1342,227052506890262),(1343,169877902245910),(1344,3121461),(1345,4612235486722340921369),(1346,1004420927826411592),(1347,124259512500402),(1348,3121509),(1349,169882936098876),(1350,4612235490570833002516),(1351,905307647808536721),(1352,14899929238),(1353,1477295585937137734),(1354,2531625),(1355,628941247698974383220416757902),(1356,1044961022799585444),(1357,15237582624166085640233),(1358,4686035973816061296669),(1359,3449161),(1360,16980582632),(1361,15385147562956551528489),(1362,1384472),(1363,2271904730338006202848682145497134),(1364,2892105),(1365,3579028678406714949640),(1366,29319919473868721944264712),(1367,1153061709319880926),(1368,4686022485557972975654),(1369,2576128492271751832375075084115988),(1370,108202661339683947062591529),(1371,76171182117838041390874820),(1372,3023145),(1373,4612235516962065334352),(1374,37783433377471237355864141),(1375,229256563998780),(1376,194072191909948),(1377,4612235510913610252320),(1378,76171182117838041390874757),(1379,169328817643556),(1380,940942028867029695485570416676),(1381,65894242622850079749456006),(1382,9335097462319832735945),(1383,170428463489062),(1384,1860038328989302806),(1385,210562987049040),(1386,1044961022798831685),(1387,2810167),(1388,114859316620751259287593005),(1389,10920927384338698674214),(1390,12617996332616364138518),(1391,1387199404939059250),(1392,4612172460518827065376),(1393,1153018272368025661),(1394,1585329197751541792),(1395,4612235510914549776416),(1396,188572754493472),(1397,1121527164602982526),(1398,3468379744108309430294),(1399,3468379737511440990233),(1400,1711436586065731685),(1401,9335083949869669720237),(1402,3514697),(1403,9260828504096030097437),(1404,4686035998008270110752),(1405,12987016787982039621649),(1406,1787965337157812228),(1407,29319919442325929816432660),(1408,633901471333153050184327233708),(1409,10330613552982870114321),(1410,8707908163813708087502),(1411,1720480069539807342),(1412,12101573072442572193800),(1413,99136086609449551411879961),(1414,123314603042287727034376258),(1415,1085493418707771593),(1416,986396082614501511),(1417,114861087508182335874703428),(1418,851279847053607069),(1419,34156213124710336557350944),(1420,314470926117824320017806204976),(1421,4169450602749797728288),(1422,4169401049959085899784),(1423,2531609),(1424,1481698022776799240),(1425,1481701871268823048),(1426,900799097895395409),(1427,756683907134595081),(1428,3579028655863706583048),(1429,8892371093253386739848),(1430,1589839391965487124),(1431,4686035998007800332320),(1432,250085952787394322802864758806),(1433,1585320401456832537),(1434,3800421130838011592726),(1435,693313524393284967880187912200),(1436,1148555359906652350),(1437,1261030437799796743),(1438,250085952787434856848778534932),(1439,8215069157966257656968425051930630),(1440,9372081020809457909938),(1441,14020088513050473570349),(1442,226505905651744),(1443,10330505466592283009046),(1444,1044961022799282309),(1445,9187550532427432140998),(1446,1860034479557951510),(1447,10330415389651463372805),(1448,10920927384338228887560),(1449,89464237222577360865640473),(1450,9371909852130196578344),(1451,1585320401457225801),(1452,188572754493520),(1453,1035950524204638342),(1454,8560320698774472663204),(1455,1049454175321366676),(1456,14430011540),(1457,1661854653530554376),(1458,3984960646211441106985),(1459,8560226109437798293637),(1460,15385071001762416197637),(1461,139104865697998),(1462,9445818464106941358256),(1463,1337586683192967176),(1464,10920801280799883444249),(1465,1612349146651058246),(1466,15237506057473788264470),(1467,12101573059248230899720),(1468,1148531716178313370),(1469,8892267488468502978696),(1470,14093884496544566927454),(1471,3137895),(1472,1121523316177813670),(1473,1040455223410835663),(1474,4612235510914549940284),(1475,12618036865012607426579),(1476,14430027926),(1477,1071983720074371111),(1478,30528992813381748808515604),(1479,13577312605488041173069),(1480,103915527094429),(1481,17114603643),(1482,5050891988826462662457761843183748),(1483,10330361346456203501573),(1484,15237474527328594370601),(1485,9224227824150620029085),(1486,77078208564476386293039201),(1487,932334193576419462),(1488,9445881515601102069975),(1489,123708883927080),(1490,1932106369059069984),(1491,762648444787428043440544718889),(1492,9445818456959444705440),(1493,1153045214095057056),(1494,9445818456958974943392),(1495,14020088513050473963580),(1496,115154353777909426801123369),(1497,107598382897330015296585737),(1498,42207857236281117949029383035246141600),(1499,11438305440071300743187),(1500,9445872513900143747260),(1501,8855401035659521876039),(1502,1044962122310688903),(1503,4612235519711582486576),(1504,1715931938080210966),(1505,12101573059248096878609),(1506,4686036006805302804528),(1507,1878069768117198884),(1508,61151141169391593414703951042989858833),(1509,9372026932528314458153),(1510,1116971880008785961),(1511,1085478021853487239),(1512,10330415388002196004872),(1513,4686022494356817879087),(1514,8560329696077853819015),(1515,13577375657532561612848),(1516,208915598696508),(1517,8855121781692070961176),(1518,8781650092015966797969),(1519,1148550411634221218),(1520,38387564200849228427501593),(1521,8855337954475728314409),(1522,1720444885033402430),(1523,1819512526996881452),(1524,1130533264211607716),(1525,9445881505701738938530),(1526,136904701649097),(1527,1612349146651205673),(1528,9408654724793481052317),(1529,8412697195593711812805),(1530,72845344589573134576918664),(1531,8560329696078257004680),(1532,56830784629256405100430172050558353427),(1533,3023129),(1534,16644841678),(1535,118209647976595),(1536,1720545490481061935),(1537,1117003218305556617),(1538,136351925542928),(1539,8412697197792869286036),(1540,1148536116574019785),(1541,9408961006405741690977),(1542,2941239),(1543,170430141284371),(1544,1787976885251268612),(1545,1585336894333083680),(1546,77380587633869427754631340),(1547,9445881516150320627874),(1548,122408425186410819356295234),(1549,9445881522749135503548),(1550,8043748802220925706402),(1551,30528586917451534510006291),(1552,119688342092277903713206338),(1553,1612345298024710185),(1554,14508622630536774728990728),(1555,7674777890300112208007),(1556,16980574236),(1557,1139547051676409881),(1558,136354408882380),(1559,1144034165945630846),(1560,1148550408748531872),(1561,1117010919182401686),(1562,37783101282034713646039072),(1563,4361238028921011934355982607654920),(1564,13208440776058035019846),(1565,33853833920188962826453008),(1566,10367579136663048814640),(1567,631424683600378828850299478041),(1568,1396163716596441095),(1569,140754200436967),(1570,62871559003799854209179781),(1571,140204712902846),(1572,1153061704957296800),(1573,3800421132487279058966),(1574,53199119357155448965939336),(1575,1585329197751574560),(1576,1148554810352263394),(1577,14020097521898996146236),(1578,1153024870512328767),(1579,25502392427),(1580,118211393142934),(1581,1333088032240345093),(1582,208915598377019),(1583,114860570999345521818648598),(1584,74961075566961964667256977),(1585,1878069771674361892),(1586,10330568534579856220180),(1587,2804229396311583113222),(1588,15369576611),(1589,8191210140627306176654),(1590,195720251220004),(1591,140204444623017),(1592,64987400661665223802011784),(1593,1950086129596571684),(1594,1914052384171261960),(1595,23295459115803917978705943477746826946893907697673),(1596,1540282755445891091),(1597,1459210814321369092),(1598,1135029716073300092),(1599,9408924972660920287408),(1600,1603340847884836932),(1601,37783101282034713645842464),(1602,1153061709319864501),(1603,34155733495824480477560849),(1604,210015244607582),(1605,17114734799),(1606,8560329705974398599375),(1607,3468379719917845553172),(1608,12101424440460527869977),(1609,14020088513049668231213),(1610,77380661375799826956157078),(1611,12101501009351378804744),(1612,11400231966485950660616),(1613,12101501001654058819601),(1614,14021128846212858257453),(1615,67798375979969928268801065987965812802),(1616,31133566489232893689511958),(1617,1148550410560356509),(1618,140204511797463),(1619,1265537886321950728),(1620,14508622630532926236950536),(1621,229256563884092),(1622,122060220711062),(1623,8191210144476200812679),(1624,633901773896662860164956283042),(1625,76473081297118850762317849),(1626,14093884496543492988990),(1627,210015244632123),(1628,9298167939327006572692),(1629,62870636594536925292011662),(1630,5172564160201938812955371760664718),(1631,8892262985418631422092),(1632,262463237855265752723526688774),(1633,14508622639543973983731720),(1634,981902380337037398),(1635,3579091732649990455304),(1636,65969227100266819955268136196873854997),(1637,13577366650332836921392),(1638,75261831097665199419228185),(1639,14462706768234515324934),(1640,1148548762098712766),(1641,1117010918779699332),(1642,37780887443024900887027720),(1643,29319919473846178935898120),(1644,1040449725516660871),(1645,127008023134343),(1646,24181209923189713613799432),(1647,114861087508179586625536036),(1648,1878069770868629549),(1649,12101519016052702519301),(1650,240188780329932554224498057238),(1651,3800484180132679155720),(1652,4686036004055785652304),(1654,118210990350469),(1655,208915598770267),(1656,118211594543305),(1657,8560329705973257404550),(1658,1044949476249747589),(1659,13154820243),(1660,77380661420845722727334094),(1661,77380661434356521609445582),(1662,1148557009912176828),(1663,139654890217658),(1664,38388006954235494054682697),(1665,1040453574143000708),(1666,4686022494356415168544),(1667,1720444885033402462),(1668,8892267488468502978700),(1669,71335072983965762309210276),(1670,6288118967999384568070849650982934),(1671,31133566403653505653219348),(1672,1144046262788169902),(1673,13134644785966536564809),(1674,1148550411634614491),(1675,421967749342159459622477478531062644752388),(1676,64987400661665223802036359),(1677,7674638256168252850309),(1678,1612345298024652847),(1679,140202431144134),(1680,9408961004756541432034),(1681,1076486768202145926),(1682,8855419053362740609158),(1683,68009825913684786888851607),(1684,12986944728737324965905),(1685,12986944728737324933137),(1687,1153045213558153376),(1688,4686036006805302992976),(1689,567659611894114294978831787170373013356594),(1690,1035941177416278153),(1691,77380144830940816776732848),(1692,1540298698834763798),(1693,15237582624166085640230),(1694,7342560826347343609896),(1695,13134568224772871036973),(1696,1711437685778686053),(1697,8486470663288422318214),(1698,170430141087763),(1699,13208377720165357969481),(1700,14093884491596093440062),(1701,4169459609949052469280),(1702,4538335942979289874454),(1703,37782510954693659118010390),(1704,1153061707239350462),(1705,9187550532977523703905),(1706,3167008022167728228087370381958218442424426516),(1707,1121526065091354820),(1708,911199133069738041490151178309),(1709,12618036868861838041110),(1710,13577312604388260913200),(1711,1121527164602982497),(1712,14093884491595489370191),(1713,465523892125557326400555437718122614956036),(1714,33249260510085932839911446),(1715,9187518998432739565764),(1716,38387896287284599861264464),(1717,1148555360644874430),(1718,12101573059248096747537),(1719,1855527031841275912),(1720,4649056922774018555943),(1721,1603340847884836900),(1722,436899197472735254),(1723,37783101264009320020279328),(1724,562164084371668669231604741025379803037721),(1725,1126026915805282482),(1726,10330568523584135995417),(1727,9335137994714465665188),(1728,9445881516149313994914),(1729,1148541614467727495),(1730,1085494518957596873),(1731,136905372770529),(1732,9445881514501254799550),(1733,9445881516150522241214),(1734,1035949974515990728),(1735,125908175888532),(1736,623991300413729154540505931863),(1737,616566985794377865346520776836),(1738,1139543212245459092),(1739,13577312588992682000429),(1740,1153061708514320574),(1741,140204377366732),(1742,70126147096801536703266948),(1743,99143871148959455724503044),(1744,2924853),(1745,140754200338633),(1746,118211594543254),(1747,140204444623049),(1748,1855516035382657044),(1749,1148557009912316094),(1750,140754200355017),(1751,14094540948),(1752,1148555359436914863),(1753,4686036006804967432272),(1754,125907571515539),(1755,1080973868241920017),(1756,140754200355045),(1757,140204444549345),(1758,14899929286),(1759,122060220809351),(1760,14899929223),(1761,628946084066479763374172848263),(1762,1040453574143393927),(1763,58488181990140950046975194948603789316),(1764,138555176222760),(1765,17114800360),(1766,936859236700397701),(1767,9408970018003512787175),(1768,140754200436905),(1769,4686022496006085001254),(1770,140754200436937),(1771,22065183820427447075282966),(1772,1261055726567235592),(1773,633898146381262183639914414249),(1774,314468809833471633322033012780),(1775,169328817643540),(1776,12987016787982039588881),(1778,8560329692229227577479),(1779,138003609215111),(1780,123709488177287),(1781,1153054010859184288),(1782,1148557009912447198),(1783,125907571474579),(1784,1153061706366836926),(1785,1139537711398584407),(1786,1153045214564843673),(1787,4686036005155297280032),(1788,981897982155882520),(1789,140752589668560),(1790,1135039063399170237),(1791,1010265461698437987236072407072),(1792,16712007905),(1793,1013429776953188487),(1794,1860038328989499417),(1795,9335133426783810166805),(1796,131955221045360),(1797,69294386195261537154377452120183062532),(1798,1711437685778194461),(1799,1711436586065240109),(1800,1878069767647412269),(1801,131957436235919),(1802,1585329197751713865),(1803,140203907670238),(1804,1657386790648406055),(1805,15385071001762416369684),(1806,131957302001805),(1807,122060220211335),(1808,13208377720165357707305),(1809,10330613552982870097937),(1810,1720444884026613847),(1811,125908511432852),(1812,2576128491667288936085707345477676),(1813,13134536689678197006341),(1814,1337631219118637104),(1815,1153061699789250623),(1816,572024229797994543),(1817,138003609215126),(1818,8412679160296561352741),(1819,118210654445701),(1820,115457101809203891151839319),(1821,14093884498193632993367),(1822,238047623168022),(1823,8892402627796626940069),(1824,574473397017020715468198314121),(1825,591805464999363113124680237190),(1826,1044962121505898659),(1827,1076480171736342663),(1828,4612194980714175078429),(1829,178283314408939000453610389508),(1830,2941237),(1831,84122707067016),(1832,13577312605487772540976),(1833,1008926177124515936),(1834,262470492037476332790507159556),(1835,12101501009351378804804),(1836,194072191590460),(1837,29319919505397218072068104),(1838,11363649242107862130708),(1839,1387164214124421140),(1840,1396163717401845785),(1841,37783101291044111051563044),(1842,999908529421893767),(1843,3726512548007251353608),(1844,1148550411634647206),(1845,10920927384338698674184),(1846,1071984270166999175),(1847,12986944728737727979552),(1848,1396172513494868009),(1849,76775275948592059533041689),(1850,1148555360645005502),(1851,4685936921012739637289),(1852,9224389965831766179986),(1853,309519165997544756919495245870),(1854,1860038328989302809),(1855,807226369888206533188024401961),(1856,76473450277056119081025696),(1857,13577366650333441073200),(1858,1062977070778040357),(1859,103374594950228147397926934),(1860,1062975421308903557),(1861,188022797295635),(1862,1603336999258267693),(1863,2251609936497299083896645445173292),(1864,77379738971042148947386528),(1865,13577366650331427348521),(1866,279808000370424893023302664236),(1867,7674566190327676313649),(1868,99139259521501017833545753),(1869,1585336894333050960),(1870,12987079847173117632585),(1871,16948995716527066676862577939511820292),(1872,62871116281942085179941006),(1873,10367565622014466637846),(1874,15385147569556372758569),(1875,11363649245956354228265),(1876,8296352310013454361379438493581316),(1877,10920981420936351916049),(1878,9445881521099398504638),(1879,1765480327390117934),(1880,17114833118),(1881,8781695141208057561256),(1882,1153025970829262897),(1884,123324527485173324740878398),(1886,7305658333200229924999),(1890,14610330271413866733609),(1891,9335137994714801275044),(1892,208915598770227),(1893,12101455965657785245703),(1894,1612349146650951721),(1896,7464832944337904382840132212473897),(1897,2576135922632181341784726577864765),(1898,10805313560),(1900,1135026966690889852),(1902,1148544363783618662),(1903,131952200777756),(1904,10805313564),(1905,981897982156013608),(1907,131406069620886),(1908,1540278906820042759),(1909,13134644792563807584292),(1911,14093884496544566591535),(1912,13577312601638340788271),(1913,4685981949314176983048),(1914,115465993148859566883962927),(1917,8560329705973257404567),(1918,76775645027646455489609894),(1919,76171182104311845520310405),(1920,99136086609449548123275269),(1921,72544367756494956485935258),(1923,963853893275631753),(1924,136349710737540),(1925,1117016417277452433),(1926,10330613578271906013204),(1927,136354543165644),(1929,74961075454363176883257360),(1930,631422266376491896438263136413),(1932,2150175607069896720337864199553028),(1933,6493961058811248705669),(1934,34155954870289456265691158),(1935,1157562008867946598),(1936,1612350795918622767),(1937,123708883837075),(1938,140204511797470),(1939,14093884496541143916583),(1940,9150657044827889516646),(1941,1085493418036633764),(1942,8781695141208057848015),(1944,70126184003803232857030790),(1945,63477573957288180182837350397078986774),(1946,1062975419631083653),(1947,3657466509065925752195006043365936717879115780),(1948,76171182117838040384241860),(1949,250093206342352544623625445398),(1950,93696400077055434808459286),(1951,51510140682745134901314672666249207830),(1952,34155954870293305093668937),(1953,77380144848956864352297136),(1954,17114792161),(1955,38085775481295445602770983),(1956,13825712261),(1957,262474421489161483201370275844),(1958,7674777876553801015432),(1959,1117024113858846924),(1960,1085494517682479270),(1961,9445881522747994783951),(1962,12101501001654192971784),(1964,1261090910469521416),(1965,486445391383273513),(1966,89464237222577361268318233),(1967,3210102804130436554759),(1968,963883583378350223),(1969,12101501001654058950673),(1970,1121528814003601508),(1971,1148557008569884834),(1972,99136086609449551411879953),(1973,2292174748450383325177172637827076),(1974,51177427936563469212387985891740778502),(1975,9372067513853228646472),(1977,2213847997219260776468),(1978,1391626030229389320),(1979,9445818460256972906672),(1980,837764099563708551),(1982,1117003218775326857),(1983,11363757328497979400217),(1984,20771337532983820851159295846537904132),(1985,1711436585461194781),(1987,123314344747334449559576642),(1988,132506789404744),(1989,71335183677961894102442152),(1990,3800484171886341890070),(1992,9335174024608042516504),(1993,38387564200847577482436649),(1994,38368834028402258560458009486572039735252995088410),(1995,1022576859608056048776135254020),(1997,1121523316177797284),(1998,13134969048988199067689),(1999,9408879922918737887377),(2000,1031446924644434117),(2001,311994441502579288907440308268),(2002,11363433067675876753413),(2003,1844890602695607746582),(2005,1148554809681158351),(2006,3023159),(2007,139104932995303),(2008,10330613578272711319569),(2009,124809201172684),(2010,77380144848943670346965168),(2011,1387137825576951828),(2013,139102046715944),(2014,1396185707030372393),(2015,125908712800453),(2016,34155733401248888772567060),(2018,279803768797938268057018507284),(2019,16980574304),(2020,626464762272005048428536184977),(2021,9408965504507206820030),(2023,99134869016251544262352917),(2024,8191286718314249896081),(2026,127008962584740),(2027,62568921720526574835605640),(2028,16980574414),(2029,1387164214594281513),(2030,589329584920738304981307015302),(2032,16980230172),(2033,15827815377531193335820),(2034,14905446626656480772125),(2037,1387141674538803220),(2038,1855552871975280672),(2039,124830151204862002941583385),(2040,1153061709319962855),(2041,76775054650753708889211015),(2042,1400689311288639550),(2043,1747451636101980164),(2044,1153061709319962814),(2045,2892049),(2047,14093884491595690663998),(2048,9372085469422966480917),(2049,8560226109437932527751),(2050,15200689136018263826505),(2051,9335061360393679216661),(2052,1062975419631083684),(2056,1540282755714834454),(2058,1540300897656692758),(2059,139654687866904),(2060,124825391359385098214801449),(2061,140204713115871),(2063,1844845561750659186708),(2065,11474338740137854574621),(2066,3579060196456140087321),(2067,1117002668414541833),(2068,136350717378613),(2069,4612122915423555657753),(2071,140204444524745),(2072,9408884439714182652111),(2073,3800484176834949619741),(2075,3210003713942310035476),(2076,10330505459994743455761),(2077,463918595072925721),(2078,463918595274252313),(2079,6641530511650326749316),(2080,9150485837116099338265),(2081,51510160965155645874642697679431630870),(2082,65894242622850078675615876),(2083,1261025489527685125),(2084,138553499181212),(2085,8191250689517230932103),(2086,8486204919017993150497),(2088,8560221605838170685575),(2089,9371927889075674161278),(2090,1062975420302393508),(2091,14093884491596093415511),(2092,1031438677367398553),(2093,140204713033950),(2094,99143871148963304418385990),(2095,15089733919008555704326),(2096,7637857366808617689224),(2097,8449545644995675234440),(2098,1031448572972048548),(2099,38387453493361539138453526),(2100,9334863232799689334808),(2101,594281345004146902877802709192),(2103,1044949476249731207),(2104,1085487370991116421),(2105,12618036868861837647879),(2106,8560226109437798326437),(2108,71939646596776410226475208),(2109,51177428023221085351112044226535464966),(2110,56630687506439),(2113,136905372786913),(2115,37783470270965980770877486),(2118,103372566542565188188127254),(2120,31133566489232894494941225),(2121,279805582297442755326731616278),(2122,14020088501502648746021),(2123,1148557009375502524),(2124,1612349146650976263),(2126,84122438516868),(2127,734167012603887640),(2129,1391682112234889245),(2131,61147023387114284271687726732105170990),(2132,42540468476322859470383818767812706438),(2133,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c3c1820d18e9 0x19ec1968c511d4e 0xb2c3798e750706 0x18bc63b836b03c6) (w 0xcfa317c6f3058e 0x234c7d88959150a 0x18bc4354c5192d6 0x30c2317c96b18a2)) (q (w 0xcb455a895f17be 0x29a475389b70bbe 0x18bc397872d14c6 0x78c4b582cb11a6) (w 0x355460590a88c5f 0x1d0c4ac8a8506d6 0x3cec3c281170242 0x22b407b83391422))) (q (q (w 0x33344b585fd0c5e 0xf0c16586f31202 0x1bcc6e8852d11be 0xc5c4ae45fd8786) (w 0x18be2d485b512be 0x25ac18589010d16 0x234c2fe89690b0e 0xf0c379852d11be)) (q (w 0x45c4688d8c8b0f 0x18bc17d896b150a 0x2574165820d07d2 0x170c2da895f1202) (w 0x14b44ac868b1886 0xe0a2fec3c30de6 0x178c150832d1412 0x405c7ad8e77003a)))) (q (q (q (w 0x1bcc6d68dcb1126 0x23462e0830b1106 0x234e4db8a811c1d 0xc342c3826b1121) (w 0x23444454c0b8786 0x14b418685871816 0x254444545878786 0x2404090870291a3)) (q (w 0x31bc2fe895f12ba 0x256c4b5908304d6 0xf0c2c382cb11a2 0x1bcc6ea830d0a5a) (w 0x18bc45445fd8786 0x17f44ad84971202 0xc342c388d111be 0x38ca1e1c52d0786))) (q (q (w 0x4844ac8ca5150a 0x8341f482fb022e 0x18bc4af895d12d6 0x298448085a90b6a) (w 0x23444a888a90596 0x3dfa1f4c52d061a 0x32cc4d04497a146 0x284417d89bb041a)) (q (w 0x1cbc3968a6313b6 0x48401c82cb1afa 0x243c0cd8edf1132 0xf0c18683030616) (w 0xe046d1458787d2 0x18be16587028bfb 0x26f2381c3811b59 0x1c0c4d08c3f062e))))) (q (q (q (q (w 0x161c4bb85fd132a 0xc0c01c830b121e 0xf0c1f489651132 0x4ec11543c3861a) (w 0x17f60988a908b0f 0x293c2fe893d0fc5 0x30041454703896a 0xd7c141861f0422)) (q (w 0xa2e1e189b88507 0x41c0a880850fc5 0x23460988a06820f 0x3c6246fc3cf0809) (w 0x118c0c7495181de 0xb3c2114a078326 0x3261e580c88847 0x16842fc80af0cd5))) (q (q (w 0xac20d4a858dda 0x1bcc370863e9803 0x159421d8f9a9817 0x29ea21dc1fd0b46) (w 0x8f4688863f08ca 0xf7477d8cd8987f 0x314602c819687bb 0x184423d8d591265)) (q (w 0x31be2d185651aa6 0x2b141d7843d1aad 0x1062562c5a30aca 0x1aa42a94c758c1a) (w 0x31be4138c6e8d53 0x215e42a8857153e 0x7f2637c7bd18dd 0x31de6ab826f158a)))) (q (q (q (w 0x35420ebc1d71315 0x2ba426b498b8a56 0x2da43dc893295d3 0xe76037839d01f2) (w 0x3a0a666c1e31231 0xf5c3fd4ceb9046 0x145c4f347fb8c66 0x3a646de4d2d8d22)) (q (w 0x2aec4238515153e 0x1a3c2f2847b1a82 0xccc1518a589aa3 0x2c6c1cc83b50676) (w 0x24dc58e8ae11a5a 0x179403c847b033e 0x355e64b8f369aab 0x4ec302870d0f8d))) (q (q (w 0x20f46ff4d5981e2 0x378e2a184e09ba3 0x1e461b4e0f87ae 0x38ce0568038986f) (w 0x24764bd85111239 0x1562389c1c30e25 0x6844d54e998336 0x1ffc4f08ac89d6f)) (q (w 0x30ec38c4ac98bca 0x3afe32183c29d77 0x3b0631483d70b39 0x134206865b1a21) (w 0x15945c08881052e 0x414c5fb8c2e852f 0x21ec46085010a1e 0x26340f187950672)))))) (q (q (q (q (q (w 0x28cc01c85e5107e 0xc0c1e186f5202e 0x266c2d78dad07ca 0xc2c48a81d11faa) (w 0x22061be8dac8cb7 0x2e324fcc2d713f1 0x3e41cb87870cda 0x8ac08188b9098a)) (q (w 0xcc419c875b1182 0x179441f8919066e 0x78c1e190171466 0x22044fc80390596) (w 0x35c25c865b00be 0x36b41f289b507e2 0x24540e88fd51336 0x20c3e940d78616))) (q (q (w 0x1e5443d865b011a 0xe42f2898d03c6 0xf0c37a90171466 0x266c6d683e50606) (w 0xc2c48a81d11faa 0x145c80840d781ae 0x1c642ef8f6a8cb7 0x1e4c3b187151882)) (q (w 0x7fc40380f101f2 0x179416581e31062 0xc0c80b89c30072 0x1bd46dc899b00d2) (w 0x25ac10f89b507e2 0x33343dc479581ae 0x266c80b85e5112e 0x220606b896b1b72)))) (q (q (q (w 0x3446227881f1da1 0x1ee44118c731cae 0x333419b8331100e 0x78c2f2883f1dd6) (w 0x225a72bc2cb08f6 0x405c2f1864b0f76 0x168c575857b0c22 0x270c72b899b0aca)) (q (w 0x11ec0e889b50b06 0xb7409380d712d6 0x2452093c795131a 0x357c58047958616) (w 0x1eee2d4823d0c56 0x15d472bc649112d 0x1d7c3de88031cd6 0x78c1658e5d0f06))) (q (q (w 0x24544cd803900f2 0xc2c6dc8303202e 0x188c4de80d712d6 0x39746d08eea9d87) (w 0x368601c82cb03c6 0xc046d040ad815a 0x24544c680ad113e 0xe5c18586f51466)) (q (w 0x2e0c60340ad9336 0x150c6de4da189f2 0x131c0564ecf87ae 0x278458940ad937a) (w 0xe2589c5e50ffe 0xe5c09383018602 0x2c4c3978c65113e 0xc2c48a80691386))))) (q (q (q (q (w 0x25ac4cd80ad12fa 0x2b64de839701ae 0x33cc006830305b5 0xc9c67f8d7b0616) (w 0x1adc306823d0482 0x15942d18aeb0af6 0x12fc0e880ad0d6f 0xe5c76140ad8872)) (q (w 0x2b92056c623015a 0x412425280d50336 0x19541508bcb1e36 0x179423d87ed1046) (w 0x28cc48a898d1626 0xd418586eb0dea 0x25ac4cd8225005e 0x130c25f839701ae))) (q (q (w 0x1adc31189bd0872 0x188c21c84bf03a2 0x270c23d8880894b 0x23046d08511131a) (w 0xe409380f712fa 0x16c448a8303202e 0x26f4252868b1b72 0x12fc26180ad0c46)) (q (w 0x2b606b896b072e 0x1d6c4118f5d1a21 0x20fc48c83370662 0xc0c80b803903c6) (w 0x11ec22185e5136a 0x143c4c689c3185e 0x160c28385110a02 0x35c4b5830b122a)))) (q (q (q (w 0x7440568f9b1336 0x179419c8cde824f 0x369408b8f3a894b 0x14142868c2f131a) (w 0x12d425289c309fe 0x1c544be8803109a 0x3dc72e81ff0f06 0x405c01c82cb03c6)) (q (w 0x245409388c10606 0x266c06b896b0616 0x49e0e880ad1f36 0x49e0938c431379) (w 0x42c0948cd90fa5 0x2842094c4b501fe 0x154c4e187f70e2a 0xb2c617819f0a1a))) (q (q (w 0x40c01c8da51182 0x245c3e9847901ba 0x1454276855b131a 0x3e6c06b88f9057e) (w 0x227c25a812703a2 0xafe0568b610252 0x270c2a983391659 0x30bc4c6850d033e)) (q (w 0x2a4428a84ed0ab6 0x1e5225fc4b51b4a 0x3e6c4cd82cb1e76 0x230425f811703a2) (w 0xafc0898039021e 0x2d840768129113e 0x30ba094c127015a 0x26345c184f90a06))))))) (q (q (q (q (q (q (w 0x49a094c4b50252 0x3c436442bf8dea 0xcdc19881ff0f16 0x20fc0f1839d199a) (w 0x179418180390596 0x1bcc18589bd122a 0x26d41f881211466 0x7440568f9b1336)) (q (w 0x25f415f898d024e 0x405c06b896b0252 0x1ef45fc8f36815b 0x1ccc1cc89db13ae) (w 0x35d40a28cdd0e5a 0x35e09083f10e1a 0x14543088dcf0da9 0x39842a7864b06b6))) (q (q (w 0x49e3c587ed1046 0x1c8c3028b211aad 0x9cc208873f02ae 0x134a094c19f0a36) (w 0xe64337812916b2 0x33bc57886b305be 0x278448c8b13124e 0x11ec2f2839d024e)) (q (w 0x49e165812107e2 0x4a64118e0b1041 0x85215fcadd1ac5 0x35643ab814113ba) (w 0x1c3416583f10ee6 0xb8a25fc0670242 0x1e1473082fb1e8e 0x1ade16581210f22)))) (q (q (q (w 0x2e12364cf490449 0x391c206473f8d22 0x340a206c40b0b3a 0x2d0c4a247578a8a) (w 0x1f4e37f8cce8f2b 0x8c2440ca891a81 0x223a118c5650cb2 0x23e67008659861a)) (q (w 0x21f248bc30d1131 0x220c41f83390a0e 0x22441818039154a 0x245c32c85a3061a) (w 0x223a32cc8f90b52 0x19640eb830d0a0a 0x3acc19382968cb3 0xa5e6dc85a30aca))) (q (q (w 0xfc417c82d305f9 0x23e63198d8885a7 0x1c546398c4120f5 0x78c16583f10f26) (w 0xfc419b8f80928b 0x316256ec2e113bb 0x2c861eb8aeb825a 0x3ad2596c51d19d1)) (q (w 0x3a6432a86e106d6 0x9243f68823015a 0x179441f832d199a 0xc0c01c8df3113a) (w 0x226423d8aa51106 0x2d6618686590c46 0x3bf42308465195d 0xddc1c0823d0c7e))))) (q (q (q (q (w 0x36e421d8e430dc2 0x15942d18d5f158a 0xc0c6f98b591122 0xf941868aa50c46) (w 0x2e525acc659098e 0x2d82182c305082e 0x211c07688011f3a 0x17943478d410f0e)) (q (w 0x1b84624441783c6 0x105c0564787837e 0x19541508bdb0f0e 0xce4666887d1046) (w 0xc0c01c883f065a 0x11ec5ac888d0bca 0xc3444188990cb2 0x3b3c6fc4787954a))) (q (q (w 0x2d6444684ff0a1a 0x45c6d24b85861a 0xc345c2889c9797 0x168c55047878f0e) (w 0x2e1618687871122 0x18fa5fcc23d0875 0x106411e84b5191a 0x2b43478a0f0bc6)) (q (w 0x2d64446868b0dc2 0x168c2b28aa508f6 0x1e1c4488d5f0c22 0x2e1444e86591132) (w 0x1e1e3118303061a 0x222a5acc30d1f22 0x2e1618687871b5a 0x220c43384171121)))) (q (q (q (w 0xf0c5ac889d154a 0xe45c286e1015a 0xc343c3888b0606 0x157c440856e882f) (w 0x214c71d86111aa6 0x219e2d785e5199a 0x22441d38c771fa9 0x258c20b888d10ce)) (q (w 0x1b8405683030072 0x190c5ac889d170a 0x220c3c3888b0786 0x105e32c8aa5061a) (w 0x2b2232cc3cd1f3d 0x27842f289c9212a 0x25e04b87e28f0f 0x3e6a440c2691f15))) (q (q (w 0x2ef45ea496396ba 0x2b267218d20954b 0x6523abcac50ead 0x228a1b7c0b706de) (w 0x56c1b78bf1162a 0x380c56541018202 0x41121b7c491090a 0x3fbc7f648a38016)) (q (w 0x12c02b840c9597 0x33413380b0881b 0x44692426781a6 0x2d6628a8dbc962b) (w 0x142c79184fd1629 0x142e00a8b1489fb 0x19e62b688030cf1 0x2c561eb8efb1dcd)))))) (q (q (q (q (q (w 0x258e2d1856512c5 0x166e2cd8bb50b31 0xa9c0efc1df0e31 0x21d66db887496bb) (w 0x13ee5ae8ab909f5 0x2ae628b86911575 0x146c1da89d9192d 0x77e64981de93b3)) (q (w 0x228a088c1110071 0x186473d48a38022 0x33f4276850a96bb 0x2d3c58f84b2970b) (w 0x1cd40a14b1f80de 0x3e458f4bd58f22 0x4741058b30963f 0x397409c82fa985f))) (q (q (w 0x1d6c3ac8a6313b6 0x310e03c82cb16a2 0x225c57e83990f8d 0x1ef45368fff0c8a) (w 0x39743be87831402 0xfc408c813905ea 0x1916621847b0596 0x3f82624cf751cb9)) (q (w 0x32cc0cf88af1d9e 0x105c09b852d05ba 0x13fc286850a98b3 0x3ebc63bcecf18e7) (w 0x247459e89029927 0x1bac6d68c9312b2 0x32cc35382cb0616 0x105c09b852d05ba)))) (q (q (q (w 0x25b248ec51118b2 0xb74659850518ee 0x3ebc20b81370a5a 0x14144bf491d923a) (w 0x30da62cc6eb1b72 0x12d423d88b3033e 0x25744ca8511120e 0x1bac6dc8dad12de)) (q (w 0x14b416e8cb30616 0x31647d78417026e 0x11ec61b890698b3 0x316263bc99512ba) (w 0x1b846dc491d923a 0x10d45b381fc98b3 0x31d420c83a512c6 0x31641858297047a))) (q (q (w 0x16bc48e852d05ba 0x1e8a14bc6230aca 0x10663118dad0b5e 0x20fc19c85011161) (w 0x14b40eb890512fe 0x13b40ca47a3923a 0x354c193829d09e6 0xddc1c0828b0f46)) (q (w 0x188c20c830b0dc2 0x36b42d7829707ca 0x12dc49e4327802a 0x25fc41f83391162) (w 0x247429681d7120a 0x12dc5434419852e 0x354c605824705b6 0x23341ea83910832))))) (q (q (q (q (w 0x1b841458a2f0a16 0x14b416e86230616 0xc9c6d685af07ca 0x115c5528cf2864f) (w 0xc9c1e68b4b0616 0x14f47d943278b5e 0x1a041e884d919e2 0x1e8e37080ac8833)) (q (w 0x15ce4b7857312ed 0x22bc45981e310cd 0x14b41658a83114a 0x22c2433c68f082e) (w 0x25fc48289639c92 0xc2c3d1852d10ce 0xc9c6d684190786 0x3ecc28083e5052e))) (q (q (w 0x2a2441847a3864e 0x25fc48285e51a82 0x200471a8572950f 0x15ce42088471fde) (w 0x1fac6f0809710dd 0x35044b78fef0a3a 0x372c0568a870ae6 0x16bc20b852d0616)) (q (w 0x190c14b84190abe 0x106c08184c5072e 0x1a043d181d9127a 0x400c2ce41d9864e) (w 0x2f40cb846108aa 0x76420683770702 0xf3420e85af1b5a 0xf941e141d98f46)))) (q (q (q (w 0x10340ec9048881b 0x39720ecc91d0f46 0x78c3be87fd0396 0xc2c50e89131fde) (w 0x36b42d784170596 0x2664296891d03ae 0x157c20c81d912f6 0xa5c48e83270d02)) (q (w 0xe8c2198d668397 0x3cec28788be83b3 0x244c0ec897b0242 0x75c20b852d0596) (w 0x24744cc830b123a 0x258a193c1cb052e 0xc9c0e5852d0a1e 0xc2c482829712fe))) (q (q (w 0x2b220cc3e50786 0x16bc6e5850f10ce 0xf0c18581cb052e 0x764193841907ca) (w 0x124428541cb8396 0x72e5f681ca83b3 0xa5e07c806d1891 0xc9e41884290ca9)) (q (w 0x1e4c38a8add05f5 0x56454144198596 0x47400d80030e76 0x5040bb81750232) (w 0x1e1439a8743028e 0xb2c1f88a110672 0x105c0cf852d01ee 0x140c7df8bf28007)))))))) (q (q (q (q (q (q (q (w 0x36f45488d2709f2 0x2e0c8418a2f0396 0x37720acc533096a 0x1bd46dc44298c32) (w 0x25dc629896f0923 0x284438a884d02b2 0x14b419c84170596 0x12944b74573a106)) (q (w 0x36ec2d885a31c6a 0x5644bb8573015a 0x21343c188032106 0x14b41658a110e2a) (w 0x179435944a5882e 0x284438a884d0672 0x14b4165891d03ae 0x1d5c4bf4573882e))) (q (q (w 0x247452589870ae6 0x14f458245af91b6 0x168c56285e31a06 0x15cc4bf86ad0aca) (w 0x1c5442683390c86 0x2b4767868f11b6 0x24740eb8a110b5e 0x15ce20b852d0596)) (q (w 0x25b42b98623130d 0x129648e81d7094a 0x129448e800312f5 0x45c63e8a908ae7) (w 0xc2c61b89128b5f 0x12d420b819f08f6 0x247400181cb12d2 0x1cec31189ba8e77)))) (q (q (q (w 0x247425285730006 0x15ce7678f48894b 0x8940818cdb0fa1 0x15cc25a891d0396) (w 0x18fc1858bf88e77 0x357c3118c8d18b2 0x15cc39d85650b46 0x247429682dd096a)) (q (w 0x5239dc91d117e 0x3362070c0e10a1e 0x40c62487e3022e 0x15cc03c822501da) (w 0x22ec1458995121e 0x72c20b852d0596 0x1d5e1858623096a 0x2c2a3d1c0791891))) (q (q (w 0x22941d98e1b0f72 0x1f8c08188e5115a 0x105c11280ed19b6 0x179425a852d0396) (w 0x111c7d147d18e76 0x3d74585854f0c96 0x1d6c3dc87ed1046 0x20fc27d89190662)) (q (w 0x22946a8847b03c6 0x1f442b988ad116e 0x105c29685830bca 0x25a39dc73b0396) (w 0x68c2b9886f19b6 0x1d5c39d8c771166 0x188c25a81cb082e 0x2fe460540978616))))) (q (q (q (q (w 0x357c6dc8ac5162a 0x14b416e85650b46 0x25c1858623123a 0x1cee07887a2812f) (w 0x191610589dd0c8a 0x388c3abc7311389 0x13962728a588fa3 0x77c35f83310d5d)) (q (w 0x1d7c4268cb50d8a 0x1c5410382f51402 0x3974621877d0f06 0x1a3c16587a3167a) (w 0x2804536815483bf 0xd743be87810642 0x1a3c16583310bbe 0x1b1464e86be82ab))) (q (q (w 0x21341ad8fbd196a 0xe0c4ed8a011006 0xa843be87830e2a 0xc863478e671fb6) (w 0x1da45a887891f79 0x554190833713ba 0x30ba0aac1e30e72 0x55457e820b1886)) (q (w 0x1e40ef80f101f2 0x25e252809682ab 0xf7464680e10ff1 0x22c425a85730616) (w 0x15942d1849111b6 0x40c66d87f881c3 0x22c425a8573044a 0x25c0ac80e10396)))) (q (q (q (w 0x141c4574097894a 0x3312070c4a5012e 0x390c29f8005172a 0x3eac370830b06d6) (w 0x15940e5852d05ba 0x3844b68d5f0b46 0x3fcc5c04159812e 0x27f417d835b040a)) (q (w 0x390c5a3872d13b6 0x105c29682cb1206 0x168c2b281cb12b2 0x6b4070896d1abe) (w 0x56404b84a5115e 0x65c42b8b0683bf 0x184441d846112ee 0x1a3c25288af035a))) (q (q (w 0x24744bd8159015a 0x105c4ac890300f2 0x14c1f781df022e 0x357c2d1830b1c86) (w 0x25c0e580e112da 0x9ac31f41df8aca 0x390c0ac821903be 0x25b46af85a30616)) (q (w 0x159404b81cb01c2 0x77c135859a83bf 0x22bc0e581ad02b2 0x3842d18565094a) (w 0x4ac61f41df812e 0x9ac5da8dc30876 0xc2c7218005016a 0x66c0d1886d02b2)))))) (q (q (q (q (q (w 0x247429682dd082e 0x129445788d70396 0x25b46af85a30aca 0x5660ef809701c2) (w 0x25b40efc36b1739 0x8662d4809701c2 0xdd418581551205 0x86405686f3035a)) (q (w 0xfc42c186430b52 0x235c48e897b0a5a 0x25b425288af12e6 0x72c4ac841701c2) (w 0x55604b815912de 0x310c10cc30b1205 0x25640ac896f0a5a 0xc8604b84170396))) (q (q (w 0xc2c4818645107d 0xe744b982cb0642 0x25bc48e897b0bca 0x14b40aa897702b2) (w 0x256420b80e112da 0xc8605681cb012e 0xf764b78e351905 0xfbe61a82df1905)) (q (w 0x1ab4252ca811bbd 0x186c52a8eee8ae7 0x251c80f459b86be 0xcdc1988769133e) (w 0xb2c1f883ef0ae6 0x1794347859b073a 0x11c53e43ef88f6 0x19c0a287170e5a)))) (q (q (q (w 0x87c1f7859b823a 0x160c056832107ba 0x24744bd852d0596 0x25b423d841712e6) (w 0x25bc0aa897701c2 0x72c04b895902b2 0x14b459882188643 0x256420b815912de)) (q (w 0x1db21eec0970396 0x249c325865504fe 0x298c4f0882715b2 0xfbe2f2878b0f1e) (w 0x27846ef8ad90f3d 0x1fdc3f6813b0e2a 0x11342248557155a 0x206c23d82890c4a))) (q (q (w 0x17941ce83f1128e 0xc2c7ae89028513 0x278456c89270eda 0x20b441187630e2a) (w 0xfbc56782890c96 0x160c1ee81190e0e 0x17941ce897307e2 0x24744bd83210d7a)) (q (w 0x11ec0ac896f0b36 0x3844b6815512ee 0xb2c0e5809712b2 0x862144c4170a5a) (w 0x86604b8289040e 0x8643b48765133d 0x1c544f08ad9124e 0x160c41688230e6e))))) (q (q (q (q (w 0x17941ce897307e2 0x25bc2cd891d12f6 0x5544bb847b02b2 0x25c4ac80e112da) (w 0x105c29682cb0396 0x332476242198512 0xb2c1f88b3d09f6 0x1d3c0788fb687bb)) (q (w 0x166c1f883dd133e 0x3a7c6ef46458596 0xfc432283311fb6 0x1916165859b0bca) (w 0x249c64e83dd133d 0x1e0c38a8803109a 0xb2c2cd85e50c8a 0x155c2268fa287bb))) (q (q (w 0x278451f8927193a 0xf743c587910ffe 0x86432586551c32 0x11ec4b985830512) (w 0x24744bd85e5073a 0x5544bb815912de 0x105c070896d0a5a 0x1af40e5809712b2)) (q (w 0x46439d42198642 0x240c41f8c4313ba 0x25cc16582190616 0x24744bd85e5073a) (w 0x5544bb815912de 0x105c070896d0a5a 0x25e0e5809712b2 0xb2c58f84bf01ad)))) (q (q (q (w 0x242a06bc1211aea 0x2c4c3f640e18616 0x35a0aac39915ca 0x25c296858301c2) (w 0x35e20b815508f6 0x1cb445c84c90bad 0x339460f87170662 0x20fc27d8b31168e)) (q (w 0xfc423d80d700f2 0x25c58f85e50242 0x35e20b852d0596 0xcc445c8a730e5d) (w 0x2cc460f8145066e 0xfc403c81e3107e 0x5561658b1f0242 0x1e2c1f783eb1391))) (q (q (w 0x21a43838753042a 0xfc40a2814100ce 0x5661658b1f0bca 0xe6433786911af1) (w 0x27844e48ad9175e 0xfc4397872d14c6 0x3c40ac42198bca 0x55409082190282)) (q (w 0xbec140899e82b3 0x277c0a0872d13b6 0x6165800101e2 0xbb43f3846d0f29) (w 0x1d3c1de8ee90b36 0x398417d828119de 0x1ffc4f089db13ae 0x4841f8872f0e5a))))))) (q (q (q (q (q (q (w 0x5541658b1f0bca 0xfbc3ff8bb28433 0x1c1c3a982150f16 0x50403382df10d2) (w 0xcc40008219028a 0x5540708159066e 0xfc42c18b1f01ae 0x105c04b81210596)) (q (w 0x1e2a06bc5e50a5a 0x307c45c82fb1232 0x48416583f1052e 0x20fc19b833103c6) (w 0x35c4b0830b1202 0x72c20b852d0bca 0x117418240d7812e 0xb6c11e8b811dfa))) (q (q (w 0x2474002843b0482 0x390c006852d05ba 0x25c26381cb0b46 0x6fc62640e18aca) (w 0x1e4439a8b0310d6 0x384102805305f6 0x145de843b1102 0xc6af88ad1c86)) (q (w 0xb7410f849112b6 0x131c48e852d0596 0x190c20b80970242 0x72c4ae85a30aca) (w 0xc2c480405381ae 0x14e0e5805302ab 0x81417d8ba50f21 0xc2c4838d5f01c2)))) (q (q (q (w 0x190c090852d0596 0x105c04b805301ae 0x866248890482b3 0x35c0ac830b120e) (w 0x12c4273870482b3 0x7fc0f081c910c2 0x1da43b68cc90e7a 0xbec10389d707e2)) (q (w 0x7fe165812113b6 0x273c144c4911305 0xcc462e43059322 0xc141eec1ff0643) (w 0x27844138a11136e 0x1cbc396873314c6 0x14c0ac8079028a 0x25c09082cb01ae))) (q (q (w 0x14e2968643082e 0x298c4f089b707b9 0x35e165872f0e5a 0x2f0c32a842d0741) (w 0xaa423f87bd104e 0x56442486ae82b3 0x5663498331034e 0x18943e385eb141d)) (q (w 0x12bc0ac847b13b2 0x20642b187a7105e 0x2bf438386fb0e8e 0x3984620835d10d2) (w 0x1e416583f113b6 0x319407c80f10242 0x566349823901ae 0x1aba11cc7671fed))))) (q (q (q (q (w 0xcc434981591082 0x2bf41de8d9e82b3 0x1edc1168ec50f4a 0xfc40ff88b90eb2) (w 0x2a5438c430580f2 0xf7615381dd136e 0xfae07b8f751421 0x319407c80f10609)) (q (w 0xfac1ee80d702b2 0x35e165812100f2 0x2644144847b141d 0x35c2e985d90baa) (w 0x14b404b84170b06 0x1fac2a740d780a6 0x56623d8fef0a3a 0x41ac02b828f01a5))) (q (q (w 0x218c0708bbd016a 0xc2c5648fab114a 0x168c6af8159015a 0x28bc26381cb0aca) (w 0x152c32180d70336 0x14c0d18097033e 0xc2c4834289882e 0xa2606b8289060b)) (q (w 0x862182c0d70609 0x35c14483050616 0x92409380ac81af 0x105c04b80530a5a) (w 0x2412093c90b01ae 0x15ca093c1271c02 0xc2c09342198672 0xdac47c84fc824f)))) (q (q (q (w 0x15ca144c6430dea 0x229407b83391726 0x179429684170512 0xa2609385b101ae) (w 0x229210cc0f70431 0x1a3c10c83058a0e 0x105c2968289015a 0x49c2d880d70bca)) (q (w 0xe0c1508bbe8513 0x11ec0cd8573065a 0x19bc846442d8bca 0x105c04b81210d1a) (w 0xdac35b87df085a 0x14c12480ad0dc2 0x35c4858289120a 0x16c420b852d012e))) (q (q (w 0x2b646b8442d824e 0x27843c38e6105f6 0x1f043dc87930e2a 0x10b4078813d1aae) (w 0x11ec1ce8ab90492 0x16c44858289120a 0x48416583f1024e 0x105c04b80530a5a)) (q (w 0x315a093c0d70bca 0x22e463688031092 0xa5c3d1833101e2 0x78c41f8c4307ba) (w 0xb2c1f880d7024e 0x14b420b80970242 0x147474540d780a6 0xbec10388b90f3e)))))) (q (q (q (q (q (w 0xfc43c587d91cc2 0x256c48c81210596 0x48416582970a0e 0x78c20b809712c2) (w 0xce44568331066e 0x179441f81cb0a5a 0x3132093c0d70a5a 0x2d402b843b051e)) (q (w 0x390c0708005177a 0x68c6af88ad10d6 0x168c248895b033e 0x87c093895d0aca) (w 0x247420b852d05ba 0x28bc04b84c70396 0x35c029819b0c86 0x14e0e580d702aa))) (q (q (w 0x1ac44ee8c431661 0x201c426856f0cda 0xa5c0f180f10832 0x48416585e50f46) (w 0xbec637878e80af 0x87c03c80e1040a 0x190c090852d0596 0x25c0e58969082e)) (q (w 0x247402981d71abe 0x35e48e80531b92 0xe2476283150e1d 0x1df43fe8e6b1fb6) (w 0xb342f740e18eb2 0x3844eb8a010cb6 0x4a4621820b15fa 0xfc4056851d19ca)))) (q (q (q (w 0x276414b847b1362 0x244c3d180f100f2 0x266404b81210616 0x14c4b481d701ae) (w 0x14b4165891d0396 0x1ffc2ba40e1882e 0x3cdc2f383990f72 0x310432d8afd0f8e)) (q (w 0x11ec1f889db13ae 0xcb4528412793b2 0x39ac7ed82a10253 0x1b8409387590efa) (w 0x3cec07888bf01c2 0x1e43d1829703c6 0x35c4cc830b1226 0x14c0eb89691362))) (q (q (w 0x72c48e852d0596 0x14e20b80970242 0x26ec2d481df03ad 0x3b6206bc91d00a6) (w 0x109c2ce85010c52 0x177410282bf0766 0xfc44eb8e7d0cb6 0x38628e89b10242)) (q (w 0x143c0548cbf1db1 0x2e442938501142e 0x2c0c43c82c70f76 0x22fc0d680e10e5a) (w 0x244c55980f901ee 0x35c05686f30616 0x25a44d889bb0b52 0x247429681d711ea))))) (q (q (q (q (w 0x105c04b81210396 0x39ac43740d780a6 0x149c1c182a10462 0x2e42070c21f05ba) (w 0x14b4070837508ea 0x14c1e18079123a 0x131c20b81cb1c8a 0x2b5c43040e1812e)) (q (w 0x4841f887691992 0x1bcc070412781f2 0x49c4d488b70b52 0xc02983c318ca) (w 0x4842968b0301ae 0x26dc42f8417012e 0x1cb43ac877d1606 0xc090852d0596))) (q (q (w 0x38606b8417012e 0x25944ca82970715 0x3847f785a90b46 0x72c16583f10b06) (w 0xd6c28e80530242 0x25c2b5835f06ba 0x38620b80d70a5a 0x14c2d485b1121d)) (q (w 0x218456b8214824f 0x556090806f00ce 0x85630884431fb9 0x2bbc71d8c9f040a) (w 0x1f7c01e83bd10b2 0x113c3b4886115fa 0x48426383f10b06 0x10ac2b5835f06ba)))) (q (q (q (w 0x1fac28e868f1082 0x8c607c80f11fde 0x92619b825d0d59 0x160c11881550285) (w 0x1da4396851d0242 0x1df412487270ea6 0xb2c3478fef1082 0x242c2b5835d06be)) (q (w 0x38409383c30616 0x25c0e584170a5a 0x7fa070c0d700a6 0x5561658a11136e) (w 0x14c3118e01130d 0x22ea0ffc0ad01c2 0x261c03c83eb0a0e 0xb2c0ff85a9024e))) (q (q (w 0x105c04b81210a5a 0x2b407080d700a6 0x2594841895a83ff 0x14c0e580e103fe) (w 0x18cc36940ad815a 0xdac3708e090a8e 0x1e41f580e19176 0x14b416585a9024e)) (q (w 0x2b406b80530242 0x38204bc417012e 0x14c06b80ad0006 0xe04b80ad03be) (w 0xc3118dbb130d 0xe0568053012e 0x2b40018a4b12c9 0x1eaa001c1cb00a6))))))))) (q (q (q (q (q (q (q (q (w 0x35a4640892703d6 0x184c2f28d7317a6 0x27843478b430ffe 0x3772029c97510a6) (w 0x41d479540978bd6 0xa42056c493074a 0x2bc4507884108ee 0x1a3c2b086130bca)) (q (w 0x98a06bc68f0bc2 0x22141838f31000a 0xe9c2dd8003098a 0x114448140e19b6a) (w 0x346a093c5150a66 0x2c9c7aa41cb856a 0x322c6c641df90c6 0x7fe2e080030a8a))) (q (q (w 0x110c118c50f1dc5 0x108c25787090822 0x39d434686a10f8a 0x3984508835b114a) (w 0x23f418180390596 0xc484907d1216 0x1ffc3de8d1319c6 0x1f643ee87930e2a)) (q (w 0x359426b86110fc2 0x240c03483bb1226 0x190c1f485c103fe 0x24242da89070ac2) (w 0xe212ec5150006 0x145419f42898696 0x2e42147c8c509ae 0xd6c10288a7143e)))) (q (q (q (w 0x1bcc1658e6105f6 0x218c29682c70242 0x1f843c987371242 0x24241dd88c5051e) (w 0x48432183e90006 0x244a147c9051206 0x14541ad8dab0d6e 0x35f44e889df0e6a)) (q (w 0x67c181803901ee 0x242c482828f114a 0xc48483bb0d7a 0x240c090864307d2) (w 0x2c9c0cd84bc851f 0x244c19c83eb1ee6 0x3dc345825d0a0a 0x190c1f486f30596))) (q (q (w 0x14b414789030242 0x976522828f060a 0x7fe12e81ff1151 0x229423e81a11585) (w 0xaf4163834310c6 0x1a3c32183e9118a 0x9760ff8915065a 0xa3e01c82cb1505)) (q (w 0xa4618688830606 0xa4214bc26b120d 0x22940ff89150d1e 0xecc29381de856b) (w 0x150c1718dbd065a 0x1cbc3998a630f7a 0x45c4ef814106b6 0xb2c07b8fbb1b4a))))) (q (q (q (q (w 0x220c45283e1033e 0x240c1868511096a 0x24141f286f300d2 0x190c1f485691226) (w 0x198c22b8fba860b 0x16d42fc80af0cd6 0x23144898305120e 0x2dc0ef43058de6)) (q (w 0x8143ee829f0f7a 0x48465085dd0c22 0x2b0a0efc3bb1a02 0xc1e431847d0346) (w 0x4cc0988f490f85 0x2dc0ca818f0a86 0x240c25a80e7060e 0x9741b88b9103be))) (q (q (w 0x1a3c35388c5065a 0x159c32183e91212 0xb2c00182970ad2 0x29141818039035a) (w 0xad40ff8915120a 0xb6c5a040e7860a 0x15ac48184b50262 0x2454353835b06c6)) (q (w 0x1fdc12484e483bf 0xedc53189e10f8a 0x1c5c39787370732 0x68c4908cdd0626) (w 0x218c59382bd08fa 0x45c0ef88a70706 0x1bcc462890b11fa 0xa5c2b485670ac2)))) (q (q (q (w 0x38c4165864307d2 0x6b434780031212 0x241452283030072 0xc1415a81ff122a) (w 0x3fec69541df81ce 0x68c0598515018a 0x2c9c0c7819308fa 0xb1c1b9815d10c6)) (q (w 0x6b446282a1057a 0x23543528e7884bb 0x240c25a8a910a7a 0xe0c1ad83630ad6) (w 0x6b407381df04ba 0xf943798a450606 0x2454353864307d2 0xc1415a890503fe))) (q (q (w 0xc14b85690ace 0x140c6f58ee281cf 0x39c37981b909f2 0x218c5938cd481cf) (w 0x141424688a51226 0x77e2ae85071746 0x77c29c81271229 0x291418180390596)) (q (w 0x39c48780031212 0x36f2093c1b90dea 0xf8a0efc0031d22 0x34bc5d141ff9cca) (w 0x1bd40dc81271202 0xc295892a824f 0xa5e569897484bb 0xad62f285eb20b9)))))) (q (q (q (q (q (w 0x192c32a86170555 0xb541b18b9a860b 0x307448043078696 0x36f451f850f15ca) (w 0x279c35585151096 0x27541184313918a 0x1fbc54f82b50766 0x16ec480847b15ca)) (q (w 0x2e8418985e5120e 0x1a2c4878003096a 0x37fc73d89e48463 0x240c0908f1d1aea) (w 0x23f422787ad0462 0xc484890f1216 0xad66d189068463 0xf245e0890115e2))) (q (q (w 0xd0e00189090242 0x1fdc13e8793159d 0x240423d8ae51a96 0xc4c2f289070b76) (w 0x8441a189031742 0x1a2c48782310c2e 0xcdc16580031212 0x8c619c88a50662)) (q (w 0x3c9448185151479 0x1a343378313994a 0x39c09389050462 0xc0c01c86e1148a) (w 0x49c18989048463 0xc4e522866f0d1a 0x17942b6804518cd 0xb8c48380f10ac2)))) (q (q (q (w 0x1c5453488011b46 0x210442389010f26 0x1abc23d8477109a 0x242411883131586) (w 0x243c09389050006 0xb2c3708a4501ce 0x34a022c3030072 0x4ac65d42319e0e)) (q (w 0x2e46f88313832a 0x14042878ee30a8e 0x68c452886306d6 0x2914022819b033e) (w 0x49c48288c50dc2 0xd0e7508382808b 0x11ec02982b51201 0xd0c0958515052e))) (q (q (w 0x218c18180b90072 0xc48488c51216 0x49c48280e7121e 0x143c7718045122a) (w 0xc3444140538a02 0x49c48281a3056b 0x14c14888a48687 0x66c02289150d1e)) (q (w 0xfec40e40538686 0x14545aa868b1b7a 0xc4848469052e 0xa4648a8905121e) (w 0x140453d80b91dc5 0xc44441434b8a1e 0xd2c452819f1c1a 0x27bc49f885313c2))))) (q (q (q (q (w 0x14c1ad8363142e 0x23141a188630522 0x49c48280031212 0x11448a80e7121e) (w 0xc2029c3770336 0x1654081810f1a7a 0x278457889071012 0xa5c480885308d2)) (q (w 0x240c5aa806b1c76 0xc48486130d4e 0x143c48a868f121e 0x21142a183128523) (w 0x3b8c43180b90522 0x231428785010686 0x114093890501ce 0x2912029c0530336))) (q (q (w 0x241402988a5033e 0x33b41474053824e 0x4c46c68883002e 0x12d46df9049025a) (w 0x341428a8b551522 0x184c48286a7114a 0x245434780031212 0x352c74b8b26851f)) (q (w 0x11ec5558883002e 0x24040d6812d0262 0x36fc60e83b3084a 0x21145488dbd096a) (w 0x3414771851516aa 0x2414462850f0a02 0x1a3c00189090c26 0x114029828f122a)))) (q (q (q (w 0x116073890f024e 0x14e06b8a031a81 0x3b8a06bc1eb1719 0x12d428684ff19e2) (w 0x1a2c07380030b92 0xa3e02289130dd6 0x22940cf80f70b19 0x31cc6d281170a22)) (q (w 0x2404487847b096a 0xc34441828f1b46 0x244c37583030072 0x39c0938905008a) (w 0x244c0738c72851f 0x67c8334291808a 0x3772188c51d0242 0xc4415a4313971e))) (q (q (w 0x243c3098511114a 0x2424093890501ce 0x244c14789030006 0x67c4ef40e7808a) (w 0x22941ad812101ee 0x2454288893b148a 0xa3c481829101ce 0x244c37583030072)) (q (w 0x1160938905008a 0x15044ea845d155d 0x151409886fc81cf 0x18f2093c1ad06d6) (w 0x182411e826f1faa 0x3c406d428f8c1a 0xa462a38fd081b7 0x244215ac67d0989))))))) (q (q (q (q (q (q (w 0x3e40a14045808a 0xf2c575430380de 0xd0e6ee89cc8623 0x42aa1a5c3cb1a31) (w 0x2a453d80cb009e 0x151460b43638486 0x9cc00d8afc8713 0x2ccc0bb811f0236)) (q (w 0x1fb43a18141028e 0x3dc42185930e5e 0x6640bc81968037 0x11dc2f58ae08237) (w 0xb5e16b803882f3 0x36621cec69115cd 0x280c70643b78dba 0xbc411b43c992ea))) (q (q (w 0xd561aa803887bb 0xe216dc2dd05b5 0xbcc01c43498692 0x45616e811485e7) (w 0xe2082c1050071 0xbc401c41138226 0xbfe17f803885e3 0xe21acc2dd06b1)) (q (w 0xb5401c42eb85d6 0xd1e1a3803885ab 0xe20f9c1f30071 0x7ec01c41f783ee) (w 0x7f616e81fc83f7 0xe2086c10d0071 0xd5c01c43e197fe 0xfee23c803886af)))) (q (q (q (w 0x367220bca0b0071 0x33b401c441985ba 0x10b652d8038884b 0xe221dcbf10071) (w 0xb7465943ab8756 0x11466858038889b 0xe223ac2dd20d1 0x3a2401c44799a1a)) (q (w 0x12c616e8d928923 0x40fa25ec2dd1be5 0x33dc01c44bf85ba 0x10616e804089cb) (w 0xe2273ca210071 0xb7458844fb8c0e 0x158e16e891e89fb 0xd422b6caf30071))) (q (q (w 0xb74720435185ba 0xd361a680388ae7 0xe22bac9f90071 0xb74131459b990a) (w 0xa96152803884c7 0xe2080c1010071 0xf7401c42dd860e 0xc1e0f089dc8073)) (q (w 0xf7608b85391929 0x1db41fa83b90e0d 0x1acc34990870c92 0x2e2c1fa43b98d5e) (w 0x77417445a3845a 0x205c7ae8a588b53 0x175e03a8bd08b63 0xd622ecca11115d))))) (q (q (q (q (w 0x63c7d9817f0a1a 0x1e4c17d81170a7e 0x18f4409823d048e 0x18442308e130b16) (w 0xe0c2af86d11cea 0x76c150857f17d2 0xdac321888916e2 0x240c106852d0596)) (q (w 0x25c44be86e10616 0x24ec639417f8006 0x1404287850a847b 0x1f0408b8e3c86b3) (w 0x1b4c7098933032e 0x141c2a381ad12da 0xc370864306d6 0x14b41658079072e))) (q (q (w 0x25f41858903041a 0x25b2230c00312e2 0x20b417d83dd1aba 0x2dc43ac876313b6) (w 0x190c52882a104d2 0x14b4165897d0dc2 0x25c41858903041a 0x37f21eec5e30006)) (q (w 0x190c1ee8353087a 0x143c2ec897a86a7 0x3f044ac43dd8a1a 0x16042da85bb12ee) (w 0x1ae41658e5d12de 0x14144b682e903b6 0xc6c61d45d9865a 0x2b3c11689331936)))) (q (q (q (w 0x276c3af87bd02ea 0x1cbc39687330e82 0xe9c4ac8079028e 0x25b40cf85d9072e) (w 0xcb440682790a0a 0x25c410688d712e6 0x25bc45780430006 0xb2c09b83231cba)) (q (w 0xc6e18589030a5a 0x17660cf8b231265 0x25dc2ec850512d9 0xc2c48180791072) (w 0x17422ecc6eb072e 0x174616582fb1f7a 0x22bc2ec83a712b1 0x4dc1918e5d12de))) (q (q (w 0xc2c481852d0596 0x4fc0b687228bb3 0x4264762894715fa 0x16ec4ac807916e2) (w 0x162c339855f0afa 0x7846bf89770c26 0xb2c49a897303b6 0x25c41858903041a)) (q (w 0x1e2c296832f0006 0x1cd43c7880f0ebe 0x39744b782e50f22 0xc2c481852d0596) (w 0x2ee45c286d08c0f 0x25f434d8f671276 0x3e92304c6eb11ae 0xc2c481852d0596)))))) (q (q (q (q (q (w 0xcbc30385d08c47 0x25c4106893512e6 0x25bc30480430006 0x240c29682cb1cba) (w 0x176417186230616 0x4dc45783230636 0x25b218dc52d0596 0x144418d43239266)) (q (w 0x17663c58a630637 0x8ac153806d0ba1 0xd744f646078452 0x33f406c823c8c13) (w 0xdac49d853f198a 0x8f64be86eb11ae 0x1d7c44486070785 0x4744f6831b0f06))) (q (q (w 0x2b3c17d835d0232 0x24d44b9823d0bb2 0x240c106852d0596 0x8f600189710616) (w 0x345c1ae8dcb12f9 0xa9c151806d0b76 0x934114822b12de 0x25cc44489590786)) (q (w 0x1d7c11e897b126a 0x46456787831006 0xb2c3be89db05f6 0xc2c481820d0a5a) (w 0x2562114c00312e2 0x176603c831b9b46 0x109c1d085030645 0xc6c37d87a70f7a)))) (q (q (q (w 0x21b40da8291198a 0x1d7c2ec822d0552 0xd6c29f81170f06 0x2b3c304897d0dc2) (w 0x78c0f08973126a 0x46408e82291c6a 0xb2c3be89db05f6 0x25c41858903041a)) (q (w 0x160218dc52d0006 0x17ec150866b0862 0xedc03c8cc5045a 0xc6c4bb83c30b6a) (w 0x18244be86e10a7e 0x47411481db1c6a 0x2b3c17d835b0232 0x1df43c189db0ebe))) (q (q (w 0x14b4165893512e6 0x25c41858903041a 0x22a44bb42298006 0x345a18dc9770b6a) (w 0x18241ae82e501f2 0x8341658acf1f7a 0x1d62191c11d0232 0x38d45a985df2032)) (q (w 0xb2c4db820d12de 0x25ec114831b1206 0x14b40018971047a 0xee218dc30b0786) (w 0x222411682df0546 0x1e3c4f0875f0f7a 0x83449a89730f16 0xc4b882cb136e))))) (q (q (q (q (w 0xede07880f900f2 0x1da45b886171c59 0x2f5417d43b99d8a 0x1cd41db81428863) (w 0x83416582fb0f22 0x8a403c800312e2 0x14b418d823d12f6 0x162a2ecc30b1206)) (q (w 0xf7430988f70abe 0x16ec1d38dcb12fa 0x1e3c40785d912b2 0x83429682cb05f6) (w 0xc6c3218229047a 0xc2c481800312e2 0x281c0bd88088bb3 0x368c1bb835907ba))) (q (q (w 0x6b408b831b0c86 0x8a450888af0bb2 0x14b4165823d12f6 0x7844a383b887bb) (w 0x8346ef82e50662 0xee623d82cb136e 0x11843fb876302fd 0x4e41918ae506a6)) (q (w 0x141c4b683b9076e 0x25c449a897306b2 0xc2c48189b70006 0x17640d6831b0c86) (w 0x25ec1148a11115e 0x256429682cb047a 0x2b7c6c7413987ba 0x3e47d2417f9532)))) (q (q (q (w 0x285409c896e8647 0x251c76287690c2e 0xc6c4db893512e6 0x240c191800312e2) (w 0x8f44bd85df0616 0x8a629682cb0452 0x8a431785d912dd 0x240c296800312e2)) (q (w 0x4e471a42298616 0x4e6296830b0452 0x774567835d0ba1 0x1d7c444822983c2) (w 0x8f63be878313b6 0x253a18dc68f1505 0x28da1a9c0831b9a 0x12146fd43b781ee))) (q (q (w 0x1b7c12e850b0a6a 0x76212ecf450a06 0xd1c17941d9890a 0xf54273434785aa) (w 0x13942b285a5080a 0x139c3408d8e8773 0x1014207804f085a 0x1ec482a404f89ca)) (q (w 0x44c01d84c507bb 0x1186272894f03f6 0x3c4a242c2710681 0x27022e8c4690902) (w 0x147469d45d986d6 0xcdc0f38e628c0f 0x188e5458dde8c2f 0x18542c484470a9d)))))))) (q (q (q (q (w 0x1acc336908708de 0xbec108894d0d5e 0x276c5348a3f109a 0x377c3be87850e2a) (w 0x36bc61644478596 0x2702237c979096a 0x1c544268e0d0a8a 0x16264bc82cb1422)) (q (w 0xf4c203804b1711 0x16240828425129e 0x259c2868433137e 0x25e461684c312f2) (w 0x11be45e846f0b13 0x18962768433106d 0x302231ec40b0796 0x3bc4f94645896a))) (q (q (w 0x13e446880148c93 0x387c60046558a06 0x1f8a352c4c3080e 0x1a9426283a91bd2) (w 0x142c0ec8c1d0a5e 0x140c27c84b5145e 0x3245fe46558caa 0x135a064c6550352)) (q (w 0x28044eb8ad11e66 0x96612c8d3e8cab 0xde636683790da9 0x1a96350853b0d99) (w 0x90443b8c051899 0x17ec2db85788dd7 0xc3444643a5874a 0x7cc2c041398272)))) (q (q (q (w 0x41c420746fd8b7e 0x8447547058b6e 0x4e44bc470f8456 0xa6440789b28e47) (w 0x1ce61068e710f1e 0x363a39dc6b90c19 0x9d401d47478212 0x1b5201dc1f90afe)) (q (w 0xaa422241f986d6 0x25e44d18877137e 0x1040e88713135a 0x4dc443860d0afe) (w 0x1c4e25a86810076 0x351462081c900f5 0x28141af835d0eb2 0xb2c28e87390c0e))) (q (q (w 0x27044c48613041a 0x14144d689791346 0xf94022828b0e26 0x7e400c83b3026e) (w 0x2e7c1c8867d096a 0x117422d845f079e 0x16dc2d28413080e 0x221482c840f0b76)) (w 0x1ee63483a71b6a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17614339893546772234066331958608314387),(1,2040039),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,170158797699022537960076779590949470969881),(14,4685936921013209440297),(17,419248647526212502388084480795719975976966),(20,515044718053547161499015979150),(24,7674566192526900969608),(25,56825601668094157741260933),(28,70124191552762044386181172),(29,69219341984059481622904965),(31,15348082927576656674823),(32,92370050850869),(33,11363433064927097757716),(34,1376296),(39,594281345004065825439253545012),(41,21104030014092485154350856367310962754),(43,2535581006945598152879399384719385),(45,8560194581489681236103),(48,10330320810210796642311),(49,12101573059248230899719),(50,10330568516987066195975),(52,1139536063473451095),(53,4685981958111478079561),(61,69218788635799161119383605),(75,21104030014093391959346481738845511724),(80,1032479775422553786822154231825),(81,126035128835749417312296977),(86,8892375604549394178217),(87,1139543212245262498),(93,8523413693230765957263),(96,67103094448295342832271508),(100,15101255881),(107,30528992813381748808384517),(108,1148557009375174818),(109,1062177338641738441851440119827),(112,616563358463404093862654976148),(115,9445881522746920943823),(116,116010960257179),(126,19949194611138482535448580),(128,631416521395998294261552521268),(130,10000425012),(131,594271973283083419918869364882),(134,115461875507252),(136,10537312308),(137,10000310324),(138,5756068780064155664437),(141,8191210138977971642510),(147,140202162233491),(148,1153061704151834685),(149,67101913865685123478986894),(156,16711860310),(170,68627642574071256218776735125933989913),(172,574473998380481147200304914457),(175,9408825870374407446678),(176,139100771729555),(188,4612194978516762591264),(191,762641190346958612566964084786),(192,115465624213973144219402310),(193,1080948033208762500),(195,7674638251220450508936),(198,14428971029),(212,136905372737737),(217,1013423726082072711),(219,1013423728363749521),(221,7674552683927042113669),(224,34155733401243940500439048),(228,51509734987502575367690101888523583492),(229,596749969941091719748711989381),(230,1040449724912705683),(231,633902075796035834801705967778),(232,17047003262),(233,896314743211597958),(234,139103590490275),(235,138555176222816),(236,1080987620258488521),(239,77380439947316950916989088),(242,32644723813277031559536645),(244,13134568224772871004165),(246,1153051809486839968),(247,732948758531360015135107252228),(249,125905424130100),(251,125905692565556),(252,140204511707358),(253,125905155432500),(254,774711505958502453),(255,69521425946093487897444506),(256,1026915284316102788),(257,1396172512890789910),(265,3800358069446904061959),(266,574474001590606467129653715023),(268,4612235516959112011801),(269,95668787273862),(270,126455515512999),(274,1026936177184374916),(276,6287861445940965746732197856190489),(280,4340950691436439894696506841768078),(284,262473514794756239832709087236),(285,37480611392548597035008028),(286,51344007465686460214930985460915552281),(287,77077507516134644034109574),(289,126457260597391),(290,14056981996249889415216),(292,114859316620756203868667949),(293,34897455101275552221723189660698893114725278105644),(294,107599010140683813456879657),(295,102266259734690),(300,1603336999258169389),(301,37480611401557445557133340),(302,140203840512201),(304,16980090932),(305,70126147051750145118994485),(306,1040449725516685447),(307,515044717463179285298995593348),(309,16712081637),(310,1932092070642745363),(312,7674764372902751207569),(313,119687567288493311217205314),(315,2287567419519688425480),(321,128462463042712374295805999),(323,10957937993567776972841),(324,12684861492),(325,16107044936),(326,9408970012505484394658),(327,76171182149367635486802121),(328,9408771827179080302737),(330,1612459097813557295),(331,38388006967746292936851536),(332,4686022494356817559590),(338,1085494519158644788),(345,6936818032816577216652),(346,16845930644),(350,132503634845858),(351,465523892125557326400481637227177852452868),(358,210015244501051),(361,93695662009124756369096708),(362,12550823988),(363,12013690932),(365,102266595065909),(366,137451504115764),(371,7637744768020833730696),(373,12013838388),(374,1540298698364862486),(375,1400679964164538406),(376,11074183220),(377,846774597487591476),(383,1384500),(384,1253428),(385,10330505473188882989061),(386,7464679435843839591967667626770448),(387,309517048606306346713332621330),(392,118211393167513),(393,4103509998749607262774167229500387596228354092),(395,38387527307363277749952537),(396,1720444884831576111),(397,4686035973816061239321),(398,1860040527677186086),(399,11437445244293854076953),(400,208915598368821),(401,11363433067675876794373),(402,123707877187730),(403,7464808181607925262507409217552425),(404,124258908332187),(405,846789374361613980964590247961),(414,140204713017532),(415,1148550411030118557),(416,103915527094324),(417,63473212974266446517258737537123893292),(418,1148550411634647175),(419,842263300809064500),(420,12684992564),(421,7933032307332046069895),(422,9445588744786985230388),(424,623994323872435733182329192501),(425,74961075566974058556956809),(426,103915459944500),(427,1148557009375043636),(428,16107815069),(433,569512871704852527901645709457),(436,140200551743650),(438,14093884498193834295375),(439,68010121084113462272213138),(442,5192920853160968421677525428879517),(444,1148555359906676897),(450,1031448572636569773),(452,9445881516149850865826),(453,68623971425745345577507974570825662468),(454,126045163959114853190877234),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(462,4612122919274396745760),(463,1459208065542299657),(464,1459221259950268420),(466,1085493419445952713),(469,8560320698774203703348),(472,1026932878649892996),(475,3210012724991264792601),(476,594281042772610921781959868468),(481,16711024712),(482,886463599641378489965073776712),(483,12027736546106405347334),(484,38388006967746292735189021),(492,122060220784775),(494,76171182104317344890519693),(495,963883583378350214),(496,118208037281844),(497,1035945575865442438),(500,136905371811912),(501,37780887443024900887068680),(503,1000349550337257283003001471029),(504,67),(508,4686035996358532907030),(509,125357748543540),(518,16711753840),(520,15053020595190753755202),(522,923326993851793540),(523,115462210887732),(524,70126147096801535897665589),(525,932334193106534532),(527,7637744766371566289032),(528,986377388634980484),(529,15385134050510213914643),(530,118210989957172),(532,2576145827664243249198766473338924),(533,114860939934234693262360653),(534,896305396288897076),(535,15827792847988184350732),(536,1844845557902167146504),(539,4868332962466785707417612168863879),(541,9408623198495906701364),(544,138554371768461),(546,21104030014092485154287791127778426921),(547,5030347100871390480482254213791764),(549,15237582624165011775561),(550,9335092916379678318617),(551,1842030525603495980),(552,71335072983965762107768884),(560,623996742056116353014510436404),(567,9150589449044520140825),(570,9334737104521325355032),(572,6288118967999384559053204766490646),(577,4612235513113841639501),(578,62871669742812191066824756),(584,1062975421308510260),(587,4686035973815121715225),(591,1085494519158907081),(594,209460992057364),(596,1153054008509866045),(600,616566985794377865345715175477),(601,11363649242107861958661),(605,1837510434241421316),(606,1139537709519003701),(607,5756068781163868618805),(613,37728467801991923714179786448426309333592291033092),(618,7708048547674324777418367776727048),(625,136354073264285),(626,13154541620),(627,594281345004146868788713799732),(628,1040449725517078678),(629,1891581668591591450),(634,8892371100950639263949),(637,8449626711987856973876),(638,986396080735313973),(644,1261048029516038151),(645,131956026753228),(658,2150173131189928839054456693186604),(659,1153054008510218385),(660,1035951624051941576),(662,2039860),(671,140754602909886),(676,42207532655818064223487422742362464392),(680,76171218975285291726766216),(689,702645114753835061),(691,15436906723),(693,4686035998007800348697),(694,9335083949869669654580),(697,574473397017020715467392753717),(698,103365100068916),(707,89462023455653181838778389),(708,74961628735047511602077721),(710,3579028655863706599444),(712,8523427206779433664659),(713,1927609364018274324),(714,1121522215256924358),(717,1153061709319864372),(721,54504352009753514187713982967000145928),(724,11363464594522804396052),(727,1135025312054083607),(728,221503727867769223378922877402191958147041980997509145),(734,9408807840581996822660),(741,115154243088435036375621705),(744,614071458125209349542170599505),(747,10330505473189151449105),(748,16644563070),(749,999903581619535899),(750,12618144956902162350105),(751,1387177408666705956),(752,14093884496543895789647),(756,279807395833728110513388732462),(759,539068416266718458408634578121970246172713),(760,7748727257969004527485739950465046),(762,13429734148748914237484),(763,307042076661112988414421516332),(766,14899929235),(769,1139536614974398628),(770,14647043593583743614985),(772,51510160965148391766219091156899348486),(773,77380107959970117470109856),(774,1135039063399170220),(775,14093884498192760496175),(779,4612194981816908029997),(782,277331515939669825596911108140),(784,945896811412547764048678862926),(785,563017027657572372),(786,136354408833230),(791,3800484171886341857302),(794,14429184023),(795,1040455772629491847),(797,1144046262788341934),(798,614088385411302510548898840712),(799,1144046262788145326),(800,628946386297930151885490462885),(802,140202162643145),(803,139104865738967),(804,3468379716619109343251),(807,9408924972111030304968),(808,115462211051653),(810,124830151204862002740256790),(812,1148544912465666193),(813,1540284404982276118),(827,12618969110135473250311),(828,36876222449883555029352498),(836,131951932645510),(843,1878070867628875802),(844,262470492037476336092465086468),(846,9335137994714801209506),(850,1153061708313092311),(852,37782510954678815241306144),(858,11400551763843016368132),(859,1059714759403766823952855539732),(863,33854018585804027250196524),(867,8449545648294411444359),(868,8412661166796424061076),(885,74959784110218773909274640),(887,7464206541842064321420503518871568),(893,1751936540138848260),(894,8707894637619649519668),(895,1769950938648330244),(896,9408924972109419585698),(897,1080985970789654685),(898,72846230222462399590498437),(899,1823994134176776196),(900,1842008532686258180),(901,202866405654608),(902,3579060206902842753046),(903,7221270710536817952140875106910213),(904,3800452665382795550742),(906,3547445),(907,24181209932196912868540424),(908,10920801280799883427865),(909,3252489),(910,3350797),(911,3514641),(912,3547409),(913,1753174),(914,1855523183349235720),(915,1769972931565568044),(916,76473450466214450390384785),(917,1148550408748531869),(920,2892057),(922,3514649),(923,3547417),(924,4685968447310246879273),(925,1080994216388567212),(926,3318043),(927,4612122919274396909628),(928,3416349),(929,3514653),(930,3547421),(931,1031439776878928025),(933,3318049),(935,252559716987521837668862312452),(938,3252519),(939,1265573624207843345),(942,13023910245339240800273),(943,3481897),(945,3547433),(948,1783483730447679532),(949,1148555360108077278),(950,1819512527466643500),(951,140202833264782),(952,14794766178158820032578),(953,14942340130748496445506),(954,594257162724064806676216750104),(957,1117025213370474697),(959,72845455256526777952116878),(966,3137847),(969,3547447),(971,15237560095721782919194),(972,136353871487108),(973,1010191111911895880212456988738),(978,3252549),(980,3252551),(983,487302628465916385529830490323858858819628),(984,138554573168781),(985,3318087),(986,314470926228392185669124931588),(990,3481929),(991,2292184663154700393794776561139737),(995,14610298737421724516418),(996,10920936384940078211079),(997,8191075029339883053191),(998,1026900988382969956),(999,900800198816596040),(1000,4169401032363879858193),(1001,252565762797351157964002607108),(1002,127008492937417),(1003,4868332964281059952614886513688712),(1005,3449175),(1007,3514711),(1009,131951194325124),(1010,963850593599782998),(1012,1035908187637710950),(1017,255046176679795866753950859272),(1018,684627416702812184),(1020,1008886589873487968),(1021,1153061707843297487),(1023,3416421),(1024,3449189),(1025,3481957),(1026,38387453493361538668937248),(1028,76171514195260163705348244),(1030,139100905914530),(1031,3481959),(1042,1585320400316342304),(1043,3481969),(1044,107605761626495690282967060),(1048,13134568224770857803817),(1049,51177427936563469212387987541813526534),(1050,1085493419378811016),(1051,136354073264332),(1054,1012719580152844817852717539348),(1055,4612194980714644938793),(1057,1878069768117198868),(1058,14430118095),(1063,15237582613719651172374),(1064,9445872508951535780027),(1071,10804756496),(1072,119998505593084561550655492),(1074,1148557008570015906),(1076,14499438108649850052614),(1081,1085494518219399313),(1082,8855337954478413062225),(1087,13245334269153927553118),(1090,7785431311701242953865),(1091,548888),(1092,10920936402532599889945),(1099,12101424440460393652249),(1104,140204712960173),(1105,981900731069595794),(1108,16712081640),(1109,61964864639088881522802824),(1116,262463237744544753136515039236),(1121,1148557009375518910),(1123,140203907317905),(1124,1148557009375387855),(1125,115461677079162465094197310),(1126,76775645027646455489872070),(1127,1085494519158989007),(1129,4612235486722341052457),(1132,596752993325741072578050662535),(1134,1117003217700716560),(1135,8560226112736668975239),(1136,9150490364358582894632),(1137,80273342496820),(1139,1085498367919530129),(1140,103374595022298938863853593),(1142,1720444885033271343),(1143,14942159953224739758086),(1145,11400659856834096193609),(1148,9445881510652964102334),(1149,115458989695109),(1151,999917325649092740),(1158,15089828501747556081668),(1163,136905304703000),(1164,1878069771338817572),(1165,1932061834005872648),(1168,10330613570575056158737),(1169,980554901272097694701622673440),(1170,986406527840714899),(1171,1711436585125765173),(1172,7674638256168252833927),(1173,9445881515601102094555),(1174,255046175425313680353000628246),(1175,1148550411634589886),(1179,3579028678406580731912),(1183,102266460979345),(1185,79173158928400),(1186,130870131137938629264220189),(1187,1787965337627713540),(1189,13208440776058035019817),(1191,136349240836228),(1192,144295842390971137499199812168315419279364),(1193,136354408882333),(1194,9187564042126802657476),(1195,13134644792563942072388),(1210,14093884498193834369118),(1218,1657386792661942317),(1221,1153061707440677054),(1225,119989097659022580941733892),(1231,262474118076930293647676858374),(1237,38388006895683748143300637),(1239,140754603065569),(1241,1612356293946564646),(1243,11363757328498919055401),(1250,1585329197751148561),(1251,12618036870511105556559),(1253,154487894032416),(1254,1720444885033271358),(1255,1657456611449118793),(1256,28412966809682178847457300),(1257,28412966809682178847457288),(1259,3383639),(1261,3383607),(1263,2287634973514098982932),(1264,3416445),(1265,3121505),(1267,4612235516962065334304),(1268,37783433323428041827393568),(1269,14698602646),(1270,51510160965148391581751650419803832326),(1271,14093884498193834369086),(1272,1144046262788145343),(1274,232759024547822918320613670929),(1275,1589840493758890006),(1277,13023973340269412933726),(1278,170428463489046),(1279,17114521753),(1280,3383679),(1281,3137917),(1282,11474446833129337110566),(1283,932349587209011350),(1284,633902075796053850299794268351),(1286,3121521),(1287,4612235519711716933712),(1288,11363757328498918924313),(1289,141303955292256),(1291,12819202210),(1292,139103724937379),(1293,16644317280),(1297,1253416),(1298,999903581619470359),(1299,3137889),(1300,1724931989905735712),(1301,140204713124072),(1302,17114521750),(1303,1966243),(1304,140754603163863),(1305,17248010364),(1306,463918595072901145),(1307,3210012724991264759828),(1308,1044961021121839240),(1309,8707894651363880632489),(1311,3514721),(1312,16644685981),(1313,122060219670551),(1314,327704),(1315,15101255833),(1316,115465033918161135642271766),(1318,1153061709319610556),(1319,122060220735623),(1320,1153061704957296797),(1321,3121511),(1323,1153060608666992819),(1324,262470492037476332793191841836),(1326,707149264069918855),(1327,999887088206897294),(1328,16712081577),(1329,3416373),(1330,18135842874288826065534996),(1331,118211594494087),(1332,3383655),(1333,4612194981816908029993),(1335,31133566426180850310094889),(1336,38388006967750141026107440),(1338,13577312604388260651025),(1339,115465033918152339079282710),(1340,15348082922628854259732),(1341,62870636653085369849487502),(1343,169877902245910),(1344,3121461),(1345,4612235486722340921369),(1346,9335137995816192049314),(1349,169882936098876),(1350,4612235490570833002516),(1351,905307647808536721),(1352,14899929238),(1353,1477295585937137734),(1355,628941247698974383220416757902),(1356,1044961022799585444),(1357,15237582624166085640233),(1358,4686035973816061296669),(1359,3449161),(1360,16980582632),(1361,15385147562956551528489),(1363,2271904730338006202848682145497134),(1364,2892105),(1367,1153061709319880926),(1368,4686022485557972975654),(1369,2576128492271751832375075084115988),(1370,108202661339683947062591529),(1371,76171182117838041390874820),(1373,4612235516962065334352),(1374,37783433377471237355864141),(1375,229256563998780),(1376,194072191909948),(1377,4612235510913610252320),(1379,169328817643556),(1381,70126220505421030774538265),(1382,9335097462319832735945),(1383,170428463489062),(1384,1860038328989302806),(1386,1044961022798831685),(1388,114859316620751259287593005),(1389,10920927384338698674214),(1392,4612172460518827065376),(1393,1153018272368025661),(1394,1585329197751541792),(1395,4612235510914549776416),(1396,3579091736498079531030),(1398,3468379744108309430294),(1399,3468379737511440990233),(1400,1711436586065731685),(1402,3514697),(1403,9260828504096030097437),(1404,4686035998008270110752),(1405,12987016787982039621649),(1406,1787965337157812228),(1407,29319919442325929816432660),(1408,633901471333153050184327233708),(1409,10330613552982870114321),(1410,8707908163813708087502),(1412,12101573072442572193800),(1413,99136086609449551411879961),(1414,123314603042287727034376258),(1415,1085493418707771593),(1417,1878069771674361924),(1419,34156213124710336557350944),(1420,314470926117824320017806204976),(1421,4169450602749797728288),(1422,4169401049959085899784),(1423,30528070408622418444886021),(1424,127008023109785),(1426,900799097895395409),(1428,3579028655863706583048),(1429,8892371093253386739848),(1430,4686036004055785594960),(1431,4686035998007800332320),(1433,1585320401456832537),(1434,3800421130838011592726),(1435,693313524393284967880187912200),(1436,1148555359906652350),(1437,1261030437799796743),(1438,250085952787434856848778534932),(1439,8215069157966257656968425051930630),(1441,14020088513050473570349),(1442,226505905651744),(1443,10330505466592283009046),(1444,1044961022799282309),(1446,1860034479557951510),(1447,10330415389651463372805),(1449,89464237222577360865640473),(1451,1585320401457225801),(1452,14430027871),(1453,1035950524204638342),(1454,2576175538829833561149505236582446),(1455,1049454175321366676),(1456,14430011540),(1457,1661854653530554376),(1458,3984960646211441106985),(1460,15385071001762416197637),(1461,139104865697998),(1462,9445818464106941358256),(1463,1337586683192967176),(1465,1612349146651058246),(1466,15237506057473788264470),(1467,12101573059248230899720),(1468,1148531716178313370),(1469,8892267488468502978696),(1470,14093884496544566927454),(1471,3137895),(1473,1040455223410835663),(1475,12618036865012607426579),(1476,14430027926),(1477,1071983720074371111),(1479,13577312605488041173069),(1480,103915527094429),(1483,10330361346456203501573),(1484,15237474527328594370601),(1487,932334193576419462),(1491,762648444787428043440544718889),(1492,9445818456959444705440),(1493,1153045214095057056),(1494,9445818456958974943392),(1496,115154353777909426801123369),(1499,11438305440071300743187),(1501,8855401035659521876039),(1502,1044962122310688903),(1503,4612235519711582486576),(1504,1715931938080210966),(1506,4686036006805302804528),(1507,1878069768117198884),(1508,61151141169391593414703951042989858833),(1509,118211594543127),(1510,1116971880008785961),(1511,1085478021853487239),(1513,4686022494356817879087),(1515,13577375657532561612848),(1516,208915598696508),(1517,8855121781692070961176),(1518,8781650092015966797969),(1519,1148550411634221218),(1520,38387564200849228427501593),(1521,8855337954475728314409),(1522,1720444885033402430),(1523,1819512526996881452),(1525,9445881505701738938530),(1527,1612349146651205673),(1530,72845344589573134576918664),(1531,8560329696078257004680),(1533,3023129),(1534,16644841678),(1537,1117003218305556617),(1538,136351925542928),(1539,8412697197792869286036),(1542,2941239),(1543,170430141284371),(1544,1787976885251268612),(1545,1585336894333083680),(1546,77380587633869427754631340),(1548,122408425186410819356295234),(1549,9445881522749135503548),(1550,8043748802220925706402),(1552,119688342092277903713206338),(1553,1612345298024710185),(1554,14508622630536774728990728),(1555,7674777890300112208007),(1556,16980574236),(1557,1139547051676409881),(1558,136354408882380),(1560,1148550408748531872),(1561,1117010919182401686),(1562,37783101282034713646039072),(1563,532377689077271964643064283161),(1564,13208440776058035019846),(1565,33853833920188962826453008),(1566,10367579136663048814640),(1568,1396163716596441095),(1569,30528070408617471045279769),(1570,62871559003799854209179781),(1571,140204712902846),(1573,3800421132487279058966),(1575,1585329197751574560),(1576,8191250689517230866567),(1577,14020097521898996146236),(1578,1153024870512328767),(1579,25502392427),(1581,1333088032240345093),(1583,114860570999345521818648598),(1584,74961075566961964667256977),(1585,1878069771674361892),(1586,10330568534579856220180),(1588,15369576611),(1589,8191210140627306176654),(1592,64987400661665223802011784),(1593,16980508878),(1596,1540282755445891091),(1597,1459210814321369092),(1599,9408924972660920287408),(1601,37783101282034713645842464),(1603,34155733495824480477560849),(1604,210015244607582),(1605,17114734799),(1607,3468379719917845553172),(1608,12101424440460527869977),(1610,77380661375799826956157078),(1611,12101501009351378804744),(1612,11400231966485950660616),(1617,1148550410560356509),(1618,140204511797463),(1619,1265537886321950728),(1620,14508622630532926236950536),(1621,229256563884092),(1622,122060220711062),(1624,633901773896662860164956283042),(1627,210015244632123),(1628,9298167939327006572692),(1630,5172564160201938812955371760664718),(1631,8892262985418631422092),(1632,262463237855265752723526688774),(1633,14508622639543973983731720),(1635,3579091732649990455304),(1637,13577366650332836921392),(1640,1148548762098712766),(1641,1117010918779699332),(1643,29319919473846178935898120),(1646,24181209923189713613799432),(1648,1878069770868629549),(1650,240188780329932554224498057238),(1651,3800484180132679155720),(1653,15348254081409558028336),(1656,118211594543305),(1658,1044949476249747589),(1660,77380661420845722727334094),(1661,77380661434356521609445582),(1666,4686022494356415168544),(1667,1720444885033402462),(1668,8892267488468502978700),(1671,31133566403653505653219348),(1674,1148550411634614491),(1675,421967749342159459622477478531062644752388),(1677,7674638256168252850309),(1678,1612345298024652847),(1679,140202431144134),(1681,1076486768202145926),(1684,12986944728737324965905),(1685,12986944728737324933137),(1686,4612172460519565484064),(1688,4686036006805302992976),(1689,567659611894114294978831787170373013356594),(1690,1035941177416278153),(1691,77380144830940816776732848),(1692,1540298698834763798),(1696,1711437685778686053),(1697,8486470663288422318214),(1698,170430141087763),(1699,13208377720165357969481),(1700,14093884491596093440062),(1701,4169459609949052469280),(1702,4538335942979289874454),(1703,37782510954693659118010390),(1706,170159960956095204863065969667191207075865),(1709,12618036868861838041110),(1712,14093884491595489370191),(1713,465523892125557326400555437718122614956036),(1717,1148555360644874430),(1718,12101573059248096747537),(1719,1855527031841275912),(1720,4649056922774018555943),(1721,1603340847884836900),(1722,436899197472735254),(1723,37783101264009320020279328),(1725,1126026915805282482),(1726,10330568523584135995417),(1728,9445881516149313994914),(1729,1148541614467727495),(1730,1085494518957596873),(1731,136905372770529),(1733,9445881516150522241214),(1734,1035949974515990728),(1735,125908175888532),(1736,623991300413729154540505931863),(1738,1139543212245459092),(1739,13577312588992682000429),(1741,140204377366732),(1743,99143871148959455724503044),(1745,140754200338633),(1746,118211594543254),(1747,140204444623049),(1748,1855516035382657044),(1749,1148557009912316094),(1751,14094540948),(1752,1148555359436914863),(1753,4686036006804967432272),(1754,125907571515539),(1758,14899929286),(1759,122060220809351),(1760,14899929223),(1762,1040453574143393927),(1763,58488181990140950046975194948603789316),(1765,17114800360),(1766,936859236700397701),(1768,479164097896708586432611495419057954562068),(1769,4686022496006085001254),(1770,140754200436937),(1771,22065183820427447075282966),(1772,1261055726567235592),(1773,633898146381262183639914414249),(1774,314468809833471633322033012780),(1775,169328817643540),(1776,12987016787982039588881),(1777,968389382498730134),(1778,8560329692229227577479),(1779,138003609215111),(1782,1148557009912447198),(1783,125907571474579),(1786,1153045214564843673),(1787,4686036005155297280032),(1790,1135039063399170237),(1791,1010265461698437987236072407072),(1792,16712007905),(1793,1013429776953188487),(1794,1860038328989499417),(1795,9335133426783810166805),(1798,1711437685778194461),(1799,1040449725517127830),(1800,1878069767647412269),(1801,131957436235919),(1802,1585329197751713865),(1803,140203907670238),(1804,1657386790648406055),(1806,131957302001805),(1807,122060220211335),(1808,13208377720165357707305),(1810,1720444884026613847),(1811,125908511432852),(1812,2576128491667288936085707345477676),(1813,13134536689678197006341),(1815,1153061699789250623),(1816,572024229797994543),(1817,8412152194057900466201),(1819,118210654445701),(1820,115457101809203891151839319),(1821,14093884498193632993367),(1822,238047623168022),(1823,8892402627796626940069),(1828,4612194980714175078429),(1829,178283314408939000453610389508),(1830,2941237),(1831,84122707067016),(1832,13577312605487772540976),(1833,1008926177124515936),(1834,262470492037476332790507159556),(1835,812122821947332581836175253529),(1836,194072191590460),(1837,29319919505397218072068104),(1838,11363649242107862130708),(1839,1387164214124421140),(1840,1396163717401845785),(1843,3726512548007251353608),(1844,1148550411634647206),(1845,10920927384338698674184),(1846,1071984270166999175),(1847,12986944728737727979552),(1848,1396172513494868009),(1849,76775275948592059533041689),(1851,4685936921012739637289),(1853,309519165997544756919495245870),(1854,1860038328989302809),(1855,807226369888206533188024401961),(1856,76473450277056119081025696),(1857,13577366650333441073200),(1858,1062977070778040357),(1859,103374594950228147397926934),(1861,188022797295635),(1862,1603336999258267693),(1863,2251609936497299083896645445173292),(1865,13577366650331427348521),(1866,279808000370424893023302664236),(1869,1585336894333050960),(1870,12987079847173117632585),(1873,10367565622014466637846),(1874,15385147569556372758569),(1875,11363649245956354228265),(1876,8296352310013454361379438493581316),(1877,10920981420936351916049),(1878,9445881521099398504638),(1879,1765480327390117934),(1880,17114833118),(1883,38388006895683748143276049),(1884,123324527485173324740878398),(1885,402912933776448304326790602004431716425744),(1886,7305658333200229924999),(1887,16712081480),(1888,8892375605649576943782),(1890,14610330271413866733609),(1891,9335137994714801275044),(1892,208915598770227),(1893,12101455965657785245703),(1894,1612349146650951721),(1897,2576135922632181341784726577864765),(1898,10805313560),(1902,1148544363783618662),(1904,10805313564),(1912,13577312601638340788271),(1913,4685981949314176983048),(1914,115465993148859566883962927),(1919,76171182104311845520310405),(1920,99136086609449548123275269),(1921,72544367756494956485935258),(1924,136349710737540),(1925,1117016417277452433),(1926,10330613578271906013204),(1927,136354543165644),(1930,631422266376491896438263136413),(1933,6493961058811248705669),(1934,34155954870289456265691158),(1935,1157562008867946598),(1936,1612350795918622767),(1938,140204511797470),(1939,14093884496541143916583),(1940,9150657044827889516646),(1941,1085493418036633764),(1942,8781695141208057848015),(1944,70126184003803232857030790),(1946,1062975419631083653),(1948,76171182117838040384241860),(1950,93696400077055434808459286),(1951,51510140682745134901314672666249207830),(1952,34155954870293305093668937),(1953,77380144848956864352297136),(1954,17114792161),(1957,262474421489161483201370275844),(1958,7674777876553801015432),(1959,1117024113858846924),(1960,1085494517682479270),(1961,9445881522747994783951),(1964,1261090910469521416),(1965,486445391383273513),(1966,89464237222577361268318233),(1967,3210102804130436554759),(1968,963883583378350223),(1969,12101501001654058950673),(1970,1121528814003601508),(1971,1148557008569884834),(1972,99136086609449551411879953),(1974,51177427936563469212387985891740778502),(1975,9372067513853228646472),(1977,2213847997219260776468),(1978,1391626030229389320),(1979,9445818460256972906672),(1980,837764099563708551),(1982,1117003218775326857),(1983,11363757328497979400217),(1985,1711436585461194781),(1987,123314344747334449559576642),(1988,132506789404744),(1990,3800484171886341890070),(1993,38387564200847577482436649),(1994,38368834028402258560458009486572039735252995088410),(1995,1022576859608056048776135254020),(2000,1031446924644434117),(2003,1844890602695607746582),(2006,3023159),(2008,10330613578272711319569),(2009,124809201172684),(2010,77380144848943670346965168),(2014,1396185707030372393),(2015,125908712800453),(2018,279803768797938268057018507284),(2019,16980574304),(2020,626464762272005048428536184977),(2021,9408965504507206820030),(2023,99134869016251544262352917),(2024,8191286718314249896081),(2026,127008962584740),(2027,62568921720526574835605640),(2028,16980574414),(2029,1387164214594281513),(2033,15827815377531193335820),(2034,14905446626656480772125),(2037,1387141674538803220),(2039,124830151204862002941583385),(2040,1153061709319962855),(2042,1400689311288639550),(2044,1153061709319962814),(2048,9372085469422966480917),(2050,15200689136018263826505),(2051,9335061360393679216661),(2052,1062975419631083684),(2058,1540300897656692758),(2059,139654687866904),(2061,140204713115871),(2065,11474338740137854574621),(2066,3579060196456140087321),(2067,1117002668414541833),(2068,136350717378613),(2069,4612122915423555657753),(2071,140204444524745),(2072,9408884439714182652111),(2073,3800484176834949619741),(2075,3210003713942310035476),(2076,10330505459994743455761),(2077,463918595072925721),(2078,463918595274252313),(2080,9150485837116099338265),(2081,51510160965155645874642697679431630870),(2083,1261025489527685125),(2084,138553499181212),(2085,8191250689517230932103),(2086,8486204919017993150497),(2088,8560221605838170685575),(2090,1062975420302393508),(2091,14093884491596093415511),(2093,140204713033950),(2094,99143871148963304418385990),(2095,15089733919008555704326),(2096,7637857366808617689224),(2097,8449545644995675234440),(2098,1031448572972048548),(2103,1044949476249731207),(2105,12618036868861837647879),(2108,71939646596776410226475208),(2110,56630687506439),(2120,31133566489232894494941225),(2121,279805582297442755326731616278),(2123,1148557009375502524),(2126,84122438516868),(2127,734167012603887640),(2131,61147023387114284271687726732105170990),(2133,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec248873b05e5 0x2e7c1c8803b00f6 0x1a043428413079e 0x221420785b7080e) (w 0x1ee1d38db518d2 0xf8c02c84c11c9d 0x101c20785a5096a 0x1ec6348885074e)) (q (w 0x10cc289407b9b6a 0x12dc03d836f0983 0x1832303cc691b6a 0x28ec0f8877b086a) (w 0x1a041d39065061e 0x3e9a0f8c07b096e 0x41c08b82cb041a 0x24444dc82a9037a))) (q (q (w 0xec52e8392820f 0x41c0ed857f0c1a 0x114c43b83511346 0x384451877b0912) (w 0xe9c30381090a1e 0x31a403d88850d02 0x7c425a8db5096e 0x41e229800a81c3)) (q (w 0x210a0f8c2a31de1 0x114c451430f8672 0x16fc51d840b086a 0x221425b8681074e) (w 0xd4603d8db518d2 0x102c20c8acd020d 0x147458b41078d02 0x7e44e044358c26)))) (q (q (q (w 0x22f40d082a9086a 0x26244dc89a310ee 0x144425a87231222 0xaa421a41f98cfa) (w 0x268c43b88bd0342 0x1c8c48889891372 0x122422a81f8886b 0x16dc2d28c7308ae)) (q (w 0xe9c07081070b76 0x1ec1b78469110a 0xd446da84b718d2 0x309c285407b8602) (w 0xe9c27c85031c06 0x19446da87e3010a 0x15401840e180f6 0x16946f24107880e))) (q (q (w 0x31cc27684c083f3 0xf4c1a584df080e 0x642097c085025e 0x142c27684f3029a) (w 0x363c229805900aa 0x10cc3288db50fc6 0x70c3e5405580f6 0x142c31284f31e12)) (q (w 0x32f202cc4330956 0x3c2402e821d048e 0x115422c84351382 0x16ec02c841d0912) (w 0x7e423480550816 0x1f8c070812f010a 0x1ec3a386511b6a 0x156202ac309074e))))) (q (q (q (q (w 0x1fb402cc4810342 0x6c4083830f10ee 0x31cc4df808501da 0xf3c4c489b9117a) (w 0x15420784070b76 0x36d43f1808501c2 0x19443a383a7021a 0xe4202ac07b1b1e)) (q (w 0x41e2078405010a 0xe5420580990961 0x36d46348391129e 0x1ec32883a7021a) (w 0x7fa04cc0550b6e 0x13b427983d3029a 0x21400881f90816 0x121c2198d8f0132))) (q (q (w 0x1ec32885b7020e 0x15463483a71b6a 0x3ecc2fc8b0480ab 0x147475b407b8a26) (w 0x27044df88bd10ee 0x195c32f86cd1baa 0x8d480440998942 0xfa44c440998132)) (q (w 0x190c1f287230132 0x26c25f84df093a 0x13fc2788d8f0056 0x121c03d84b709da) (w 0x1014219849d0942 0x16dc02a83a70816 0x143427f807a8133 0x376a083cb0f0b6e)))) (q (q (q (w 0xac04d410d8dee 0x15742b981c71b1e 0x1541d38b5b021a 0x1bdc41a849d0b6e) (w 0xac2b98d8e821b 0x7f2097c3a70122 0x1a3c10c414d8466 0x26fc45e89c10387)) (q (w 0x197c34586a51136 0x103c2c085e30cae 0xe9c01580370e0a 0x71e71385b700aa) (w 0x1540e384bf09b5 0x125a0e3c4b51c4e 0x7420fccf2b03b6 0x144c79581f90a8a))) (q (q (w 0x7e6064810709da 0x369c32080ad03f9 0x22f2056cf2b0b6e 0x2b444d89bf03f2) (w 0x1304795840f005a 0x41c0e384ed0a26 0x1541d380c907a2 0xf8a056c0990b6e)) (q (w 0x4122083c413093e 0x264086c3e3021a 0x74c6bd41c7815a 0x1ec25b84f11b1e) (w 0x16dc0e383cd17fa 0x41e0568099020e 0x3cc471f814d0cc9 0x11343bd803708ba)))))) (q (q (q (q (q (w 0x13fc6ca85f91fb2 0x2642db83a7020e 0x2b44bc80551136 0x3f54763810c806f) (w 0x2b404c83a7006e 0x17e43748660806f 0xff422e81a92092 0xdc0018f3107c6)) (q (w 0x16dc1d38099015a 0xe9441a8512806f 0x36541318681010e 0x142b184fd1b1e) (w 0x16dc02a83a7006e 0xe4c24386c6806f 0x31a425c88a30832 0x237a043c5b7074e))) (q (q (w 0x26a04cc011090e 0x101454c84a1046a 0x40c1c883950816 0x15463480871b1e) (w 0xdc28785010132 0x1c12043c3a70b6e 0xdc2808087025e 0x106a01bc5b7074e)) (q (w 0x1a0445180990756 0x4442878d8f0a02 0xdc27285b718d2 0x127403d4087874e) (w 0xe4420a841b080a 0xdc27285b718d2 0x41ba03dc087074e 0x105a043c0990926)))) (q (q (q (w 0x1ea04cc3ab0d02 0xdc04c83a7010e 0xbc42c0407b8b6e 0xdc2db8d8f010f) (w 0x2b603d84b7074e 0x26fc4c48b2d1381 0x178c32b86cd0e46 0x13c427f84f9015a)) (q (w 0x10846df906f08d2 0x139463485b70132 0x12dc1d3803709da 0x1cc478640ad80f6) (w 0x226c4c4819f0ab2 0x41e02a8723117a 0x2b4043c65f010d 0x264210906f1b1e))) (q (q (w 0xdc2728c690b6e 0x2b603d84b7074e 0x41bc05680870d15 0x139463480990842) (w 0xdc03d84b71b1e 0x335a01bc3a70b6e 0x12dc451407b8a3a 0x17c47cb40878972)) (q (w 0x14740908e7d0bba 0x3ca204cca0113ae 0x2822056c205041a 0x141c4c4410d86ee) (w 0x363c02083dc825f 0x118401880cd0582 0xe9c002808d1a36 0x13e40ec8fc70336))))) (q (q (q (q (w 0x26245fe80b9006e 0x4bc45e819d10ee 0x37ba018c0551136 0x99c04187e314be) (w 0x2ff478780b90062 0x22f40ce88770a06 0x262427c81d9025e 0x66c02a889b006e)) (q (w 0x1060818dee8063 0x4ac22d8353080d 0xd6424480b918c2 0xdc1d38c690082) (w 0x22f40d188770336 0x15444d8031033e 0x275c5008a488063 0x20c02087e2829b))) (q (q (w 0x642020c037011a 0x18ea0c8c45502f6 0x119c08d829b06d6 0x26242408cd68237) (w 0x169408d85150a6e 0xdc4dc83a7080a 0x3b401880551136 0x43c4a783cf017a)) (q (w 0x2f402581910206 0x17c081810f129e 0x201208dc04110ee 0xdac24089c10a3a) (w 0x65c4c4861106b6 0x6464dc850708ce 0x71e3fb87371f61 0x14dc4c484810aae)))) (q (q (q (w 0x12c47081910a2a 0x3400280bd079e 0x1cdc6ec400d9372 0x12042ab81918fee) (w 0x145429b898903a7 0x15444d80371372 0x25e443b805f0062 0x14740e941f99c4e)) (q (w 0xc401b89b91382 0x389c4bc887700be 0x33420e9c0551136 0x16fc0ca8ab708ca) (w 0xe9c4a7809b02b6 0x7fe209803700aa 0x1c8406280b3166d 0x2712059c89b0e6e))) (q (q (w 0x244415480b30fee 0xdac28881ff0122 0x141c4c4848103a6 0xdc4dc800d03f2) (w 0x17c01880551136 0x389c4bc804110ee 0x144479c400d8236 0x46c00684031b1e)) (q (w 0xd6401b83a70826 0x64a006c1ad006e 0x10628a851d0bb2 0x154a059c2a31fc9) (w 0x87c04d81b50082 0x17c0a387370fee 0x662020c89b01ee 0x270482d8f671c26))))))) (q (q (q (q (q (q (w 0x12046f0807b0a2a 0x12fc06f804111ba 0x31a40158563022a 0x26fc22687370fee) (w 0xc40a3872f061e 0x3445e80f700be 0x15444d80371372 0x271460188768083)) (q (w 0x1cdc3fb80411bde 0x3dc02f8031028e 0xdc4dc800d117a 0x1392020c0551136) (w 0x21da03dc041074e 0x1ec3f1808d138a 0x25346278dc7007a 0xdc4dc8031135a))) (q (q (w 0x3445e80f501de 0x270203dc0551136 0x64403d409b9c72 0x15444d805f0062) (w 0xb44153844e80f7 0xbec661841104fa 0x4841068f1d04ee 0x2ef4272894e818b)) (q (w 0x268c2b285a50756 0xe9c0908d75018a 0x276c02089ad129a 0x1cdc3fb8c4f0e5a) (w 0x226c02f807b028e 0xdc4dc803100aa 0x31617f804480f7 0x136a020c04100f6)))) (q (q (q (w 0x25e425a83e50b12 0x22f402a889b01ba 0x1044bc8e27001a 0x1f8c2378e1e80f7) (w 0x25e4713802b00f6 0x226c01b83e50082 0x4fa020c00d00aa 0x1ee090820d194e)) (q (w 0x20c4d188770552 0x45447087e30772 0xe9c63480ed0056 0xc402a889b1372) (w 0x13e40ec800d00be 0x26240648979006e 0x3dc187402b8082 0x37f45eb82f31046))) (q (q (w 0x25a06ec57f0bc6 0x3e0c35589ef1c4a 0x1d6c3ac89e11402 0xaa406e81db1d56) (w 0x24441a9861310ee 0x16942df83ff1346 0x1a04221868f156e 0x142c4df89c10d0a)) (q (w 0x140c282825d1b1e 0x25344dc83a70056 0x22f44d680551136 0xdc27c81d9001a) (w 0x1044c480c912f2 0xc448d85928057 0x15444d80f700be 0x22f428289bf0672))))) (q (q (q (q (w 0xe9c01584e5001a 0x371a006c0411312 0x3c345cb8c4f01de 0x1ea015c72d0fd6) (w 0x1bfc47782a700da 0xd843ce87a10e4e 0x351433a82d11a3a 0x276c53482fd05f6)) (q (w 0x1f8a015c20d0056 0xdc7138425020a 0x41f45f0802a8083 0x2ff41e784608057) (w 0x13e40ec84070a0a 0x1b600683a7006e 0x44445e8589149d 0x16c4a740418082))) (q (q (w 0xbcc2ba80390226 0x10f43068dfd04d2 0x44c828894e8073 0x1ae47ec82f30aea) (w 0x4194341803900b7 0xe9c2df81f30dfa 0x41a01cc00d006e 0x102c02783d308d2)) (q (w 0x3b40888113129e 0x16c6fe82f30aea 0x3401b83a718d2 0x21da027c43d00da) (w 0x11a42448559038e 0x226c01c89110062 0x16e036898900aa 0xecc1e6903b1345)))) (q (q (q (w 0x3f644bc805b0812 0x7dc178860d1c4e 0x226c01b83a7009e 0xe4488800d00aa) (w 0xbac54c404f887a 0xecc81d405b8d06 0x15643ae887680f7 0x1ec20484690912)) (q (w 0x3764dc89891fb2 0xdfc36a8e130195 0x32e37c83690702 0x2c40658cf90135) (w 0x21dc24483590c4a 0x1fac3b18a011d56 0x11a421985590fee 0x26fc4dc89891346))) (q (q (w 0x26c03d84088137 0x268c713897901ba 0x76c0fd81f705e2 0x15e42c0867b0aca) (w 0xe9c634805b009e 0xc402a889b006e 0xe4488806d001a 0x14743098df6809f)) (q (w 0x1e4c4eb88e880b7 0x2c62a987f70fd6 0x18e405f807b08cd 0x262405885150876) (w 0x26e44c4805b1382 0x31a415a809a80f7 0x340188037074e 0x226c71389790b4a)))))) (q (q (q (q (q (w 0x1ec824409b80aa 0x484015407b937e 0x226c48889ad129a 0xd64058c8bd0057) (w 0xc4634809b00f6 0x76c4d180391222 0x15444d81f703f6 0xdc4dc806d1312)) (q (w 0x16941788e2712f2 0x1444058407b809e 0xbc4713897900f6 0xc402a80371372) (w 0x268c01c806d1312 0x21da03dc04f0b4a 0x1cd41c2841f1f62 0x15fc3c8860d0f62))) (q (q (w 0xbcc164868305f6 0xa2428883590a1e 0x83409088bd0222 0xdc4dc83a70056) (w 0x3401880551136 0xe4488806d1312 0x1ec02785a51346 0x25e40208e268057)) (q (w 0x15444d83e50056 0x83c1048f6c8057 0x202c426858f0e2a 0x184c34788430d5e) (w 0xd6c51b40398672 0xe44e086e70da6 0x116c22e80f70672 0x14145fe88bd137e)))) (q (q (q (w 0xecc4d189110a0e 0x101c4bc85a50b7e 0x13e406481d9081e 0xdc4dc83a71312) (w 0x26b402a889b129a 0x111a01cc02b001a 0x25e42a28a91022e 0xc3c3f6872f1ba2)) (q (w 0x24444a689ad01ee 0x101c68f84c08083 0xf4402089a2809f 0x24446e88979009e) (w 0x5a42a589ad129a 0x3dc18787ed0e5e 0xddc59c4041937e 0x24ac25f8f35051e))) (q (q (w 0x10cc2608a9109e2 0x389c1e8840f0c7a 0x3401b8055074e 0xe42a590490056) (w 0x5e400d406d8b7e 0x25e4036804e8037 0x26e41d380410036 0x15444d894d006e)) (q (w 0xac0068031135a 0x5a44df80390a96 0x33440ad8f028037 0xf40d6836b129e) (w 0x1f1c28a8eff15fa 0x353c07680f901e2 0x253409090371aea 0x26e44df8179135a))))) (q (q (q (q (w 0xe9c2df8ab70aca 0xdc01580551136 0x39fa020c0310072 0x1abc33782ed1d52) (w 0x1ccc4f089d70ebe 0x2434032872f0e5a 0x1ea407c80f115fa 0x164c39a883c809f)) (q (w 0xaa4830887680db 0x6b4036804f0542 0xf9428b82730822 0x25344d681790886) (w 0x10444868d4e809f 0x13c354839d03c2 0x25e40bc80411222 0xd6428784430c8a))) (q (q (w 0x226c4a6801b117a 0x3401889ad00aa 0x26fc01c80371372 0x19482f401b8056) (w 0x4ac2e84041907a 0x145443b81ad0172 0x13e2a989c50ab2 0x45c05c8b0310ed)) (q (w 0xdac6cd8193032a 0x1e5c0a9806d835a 0x104425786910a2e 0x110c4d6894d0082) (w 0x117422b906280f7 0xdac6cd809b99a2 0x1ec48885bf156e 0x1fdc39b802b074e)))) (q (q (q (w 0x19144bc804f0fd6 0xc40068039137e 0xdc4dc80551136 0x26c55b407b98d2) (w 0x26e01b83a70b7e 0xa84154841f10ed 0x2444036817d1636 0x17ac1b58d9b0136)) (q (w 0x1fdc39b807b08ee 0x22f41ac850f009e 0x226c634801b0672 0x26e4006803100aa) (w 0xac4df8039006e 0x25e41e5840a8037 0x2adc2b289a300b6 0x3401889b9074e))) (q (q (w 0x6c4e089bf0072 0x13e287803706b2 0x16c4bc8c2d0e05 0x143c02785a51346) (w 0xe401880371372 0x13e00d89c1137e 0x16e19c84a51c19 0x1ee45e806d81ee)) (q (w 0x226c00d89c1009e 0x6e4df802b00aa 0x1342027c0411bfd 0xf044eb8a6916e6) (w 0x6a04dc51b0c2a 0xc44e540b18a22 0x2c445e8d7d0072 0x154018802b1136)))))))) (q (q (q (q (q (q (q (w 0x145475889c08163 0x6c01c80b10a3a 0xf2c25f8c708197 0x25e47138fd90a22) (w 0x1541d380190196 0x32e00d802b001a 0x45c3298bfb027d 0x137c30980730552)) (q (w 0x11544d1891110ee 0x16942df84690912 0xf2c4e0840b080e 0x389c0768fd90c8a) (w 0x226c01b89b9074e 0x6c006803100aa 0x147482d89c080e7 0x3761d9845d15d2))) (q (q (w 0x18440bb80b30c99 0x17dc38e8bdd014a 0x10c62784110ee6 0x1d0453188270fee) (w 0x21dc39787330e6e 0x418c48887d10282 0x344d6894d0ad2 0x37407b80cb0d4e)) (q (w 0x3f6428888bd1aea 0x25e422689a31e3a 0xac01c801b00e6 0x26e402a889b0062) (w 0x11a42c6400d806e 0x144445e80f7001a 0x6c01580390062 0x2922006c0551136)))) (q (q (q (w 0xc650089d70a3a 0xe628e86130299 0x15444d81210019 0x35f2006c07312f2) (w 0x154c02ac7f70e6e 0x1cc0588978814b 0x362a006c00d0a2a 0x7dc17940738dc6)) (q (w 0x2ce08b8cac8163 0x26ca065c0e718e5 0x11c41f640dd9c32 0xc6413d89b281bf) (w 0x41e001852881cf 0x25e202ec0bd00b9 0x3cb208ac9671ab6 0x4844e8411b88ae))) (q (q (w 0x5361dd8ecc827f 0x12ea0bbc1af086d 0x15bc01085e70e12 0x21fc61c40218ae2) (w 0x24c04a806882f3 0x28047938ace80d3 0x1bea049c35f13b6 0x22220c8c119023a)) (q (w 0x248a0ccc07916de 0x504412806f128e 0x1be39a8a3f028e 0x3f420e3cb8f14b1) (w 0x2c9443a41d3835e 0x7e66068c2283e7 0x1aca0ffc00d132d 0x2dfc766420f9096))))) (q (q (q (q (w 0x263210ec61312ea 0x1aca119c6f50dc2 0x13fc00842358672 0x19ec3b542478a1a) (w 0x3a1a131c5412062 0x165c2cc83b3040a 0x14f4729427b8242 0x13fc60e427d8a86)) (q (w 0x10cc005428f8a1a 0x61420f80d509e6 0xa6e053837d06fe 0x34c2175c47b1b65) (w 0x3fd44fe42f18bd6 0x14ec2a0850a85ff 0x343c09d8ce68613 0x38cc0f182cb0c5e))) (q (q (w 0xf0c4a743198f9a 0xe3c0d488f08697 0x6a621c83b10fc6 0xe3c3f18d8711e1) (w 0x29843f141a98352 0xd4418c804486a3 0x1fa40d487f9072e 0x427c1c788f10006)) (q (w 0x427c1c741a9871e 0xf9400b834a8633 0xc81e87e88697 0x1f3c4a783190352) (w 0xc2c02241a98696 0xe3c47881a90617 0x6a413587e28353 0x9ae37987e28353)))) (q (q (q (w 0x230a0d4c1a9129d 0x1714022431986d6 0x76624e81d88697 0x5821a8c0031e3d) (w 0x1b6c2cd416185b2 0xd4e2a183d885b3 0x9f21b0c4550c49 0xc6c6427d8a66)) (q (w 0x7560ea869c86df 0x2a121c0c1b5179d 0x104c27a43859432 0xe4601b8808871f) (w 0x72a0efc0c903bd 0x174c30e41cb8012 0xe9630f8bd2873b 0x2a9a1d5ca2f09cd))) (q (q (w 0xe1c34c43b18baa 0xee60538f1a870f 0x396a095c1ad0255 0x4c08043cb8a36) (w 0x39e13f80e68203 0x121213fc61b16b9 0x1bb465843d38512 0x7260f081c887b3)) (q (w 0xc9a1bac37d06e9 0x170c02243278bce 0xade15b804487bb 0x11215cc2b90089) (w 0xb0402242af855e 0xb0e16180448583 0x1121f1c5c70089 0x169c02243e98b72)))))) (q (q (q (q (q (w 0xff62d6804487db 0x1121ffc5b30089 0x22c02242c5858a 0x20604080448117) (w 0x11210bc2170089 0x24402241f583ea 0x11611b80448123 0x80210dc21f0435)) (q (w 0x87c0fe4201843e 0x8de10f85ce83fb 0x1722201c21f0b99 0x87c04e4409843e) (w 0x27e10f809e813b 0x210fc21f2051 0x32241a140018232 0x103e3218bc88687))) (q (q (w 0x1a2a209c5451959 0x9bc0fe426b84d6 0x86a0fec5790afa 0x16d40fe42938526) (w 0xf761ee88a883fb 0x310c0cc44158fc6 0x9ac2e087cf041a 0x10540fe87cd03c6)) (q (w 0xc5b087e901da 0x1fd41ca81a90fc6 0x7f64a781a9a13a 0x8fe06484b5047d) (w 0xf0c3f4903d07b9 0x1f8c00b894f0006 0x7f43f2909d0fea 0x7f60c481de802f)))) (q (q (q (w 0x199a00bc01711c5 0x1a5c7ca426b8882 0x5c40b580ef15fa 0x1d3a1cac3f101ea) (w 0xc0e02383bb0606 0x3e40a1801f05c9 0xc1868892803f 0x6840b980c687bb)) (q (w 0x144463189be818f 0x1c7c72e80c7117a 0x399c3ad876114c6 0x1dc16582a91cd6) (w 0x602063c1e308fa 0x5a0b9c8591022 0x2e00a80110016 0x462fd83ad0b01))) (q (q (w 0x259c43b902716ed 0x1b4c14686d0802b 0x43c08180168303 0xa3627c850a8207) (w 0xeb607882cf05c9 0xc2a20ac10f11fd 0x16f41d7897f0c5e 0x36fc20a8b610262)) (q (w 0x223c4c088db0a8a 0x28b408b84b50006 0x260220ac9890a5a 0x105e2f280031eb6) (w 0x32a20ccda7130d 0x2f6461140cb896a 0x1c54534884d0843 0x7d45a444258efa))))) (q (q (q (q (w 0x8720fac3ed0aca 0x4cc28a84dd0766 0x2d8221ac4b51b82 0xecc5ac4437875e) (w 0x22c4287827c8873 0xbba13ec2cb1422 0x74c04e42ef8766 0x1dc61d443d91f6)) (q (w 0x3d6c143822b04be 0x8340f1801d1cee 0x137c1218196888f 0x7e60fc8e70889b) (w 0x25fa22ac5b50021 0x12d46a144579b46 0x116e0178e3688b3 0x5a230c4690b29))) (q (q (w 0x65c0ad815d1ef2 0xabc127446f8326 0x12161868988855f 0xa8c741828515b5) (w 0x124e3938eae850b 0x125e2f28ad9124e 0xba224fc3311fd5 0x147483944a59eea)) (q (w 0x12c62298fb48957 0x1aea25bc34b1e85 0x219463944bb84c2 0x136e81e89a4897f) (w 0x360c2168daf0519 0x14c425a8dbd0ff6 0x262c285428d945e 0x53444544dd91f2)))) (q (q (q (w 0x122c005414d9126 0xff41618c7f16da 0x2a272c6271a2a 0x37d4281848b09f2) (w 0x13e45d6800a8917 0x13b60dc84e79756 0x13c627c85370015 0x7662ae84f903b1)) (q (w 0x76429a852b0015 0x3e3444844f58a06 0x157227ec87d1126 0x365a289c50309e2) (w 0x348c26c425584aa 0x1b44369867d1bce 0x14a605c800a89b3 0x4c004800f002d))) (q (q (w 0xdac2a284d88013 0x4e282889c801f 0xe0c35182b7055d 0xa4400542af8da2) (w 0x1120afc1af02be 0x67c62740458582 0x1216242888e856f 0x1b9435282630015)) (q (w 0xae406a42638c4e 0x98a15cc1ab0152 0x1b9431383fd16da 0xef403142638586) (w 0x14ae046829a80c7 0x602058c3550161 0x1d340f7418186d6 0x4ee62d81910276))))))) (q (q (q (q (q (q (w 0x124a0c8c42b1e95 0xb4617e82fb05a2 0xa4e73483450525 0x2a1a2c2cb136d) (w 0x1b8c03986d10d42 0xa3c6de40738a62 0xc26517850d0612 0x206040808b0fc5)) (q (w 0x33ea1aac4ff0015 0x12c3eb45358db6 0x39416d405180a2 0xd9422e868709c2) (w 0x1b6c6238aaf0ace 0x2425a869b10ca 0xb6e16f814681cb 0x4272072c0e50a69))) (q (q (w 0x10cc20242df8216 0x34da1b2c3a307a2 0x14a406943d187d2 0xb141f4c1ab17ea) (w 0x2f8c0f98652858b 0x3a9c1ce41f392ca 0xa8c728439d936e 0x96c17244058c36)) (q (w 0xda4237425b85c6 0xda600480a70152 0x1dec46e82c510ed 0x233c1c78836858b) (w 0x11762a18fa0871f 0x123624684990015 0x8f224cc9ff1381 0x42ac066423d841a)))) (q (q (q (w 0x281410140cd8486 0x268418b89948487 0x14d619b8a588a53 0x1bba29bc3370b51) (w 0x384c369456380ea 0x15c625884e08acf 0x93a2b9c0270741 0x335a2bcc0b702c2)) (q (w 0x296460c902708d6 0xcb41978fe50a4e 0x1e1417282e303ce 0x67c4a689ad00de) (w 0x79e4b382cb01ee 0x31842e882b90af1 0x259c43b88dd0582 0x6b4234847b0902))) (q (q (w 0x10a44e642b98012 0x27845008b431a0e 0x10a634787ed0fd6 0x11ec4b389530e05) (w 0x7d400b45799372 0x37720fac4b51b8a 0x16267b989df066e 0x27844ed82492085)) (q (w 0x514397872d14c6 0x251c2c480f10c0a 0x1626165868f163e 0x11ae2358a290bc1) (w 0x5122c4c5890f8d 0x412c656458f928e 0x49c0d68799002e 0x265a2cac54506d6))))) (q (q (q (q (w 0x1ef42d14597907e 0x1bdc27645998ebe 0x13de27b88368b37 0x1bba2d1c6f709cd) (w 0xa5439b8cb70bae 0x1e4441588591022 0x2b940378d4b0fee 0x3a5406e8a58852b)) (q (w 0x17b453488271a8e 0x1fc433686910d26 0x35dc5618ae10fd6 0x26b44b3847b15ca) (w 0x184c14a40dd929a 0xa5623d80f7033e 0x259a072c54101c9 0xa564a689ad052a))) (q (q (w 0x3c8465b8985038d 0x1e0c5348a01104e 0x71e2b086130efa 0x27f22a0cf210f5d) (w 0x29a43c988210626 0xcd419785411026 0xb2c07b81c705c6 0x15520e3c5610c26)) (q (w 0x71c28c869513f6 0xea408b840708d2 0x334c4cb84df0122 0xa541f2800d183a) (w 0x131c07289c10a86 0x268c0cf894d135a 0x143400484431372 0x226c45e84ff18e6)))) (q (q (q (w 0x45c6f140919312 0x67c4b3847b0b1a 0xf5c25a8cf101ee 0x262404889b918e6) (w 0x7fa048c89b117a 0x2b9411a89670bca 0x210c38a87ed109a 0xce407b819f1bbe)) (q (w 0x22f404889bf01cb 0x2464dc89891136 0x1e64053808b083d 0xb040d680b9032e) (w 0x7fe2888090838f 0x29644f78a030641 0x17b428c851f1bba 0x15e41788d31052e))) (q (q (w 0x26e4718894d135a 0x163a14ac9a30d1e 0x43b48605169e 0xcc419b87370126) (w 0x2b9456187f70fd6 0x30b2000c68f08f6 0xb8e3ea83ff06ca 0x285c3cc808b0dd5)) (q (w 0xf5c05c81c709c2 0x21dc2878359185a 0x22e00484b5035a 0x259c04581a30001) (w 0x26e44a689ad05c6 0x24414a85831136 0x64c481ff137e 0x30c4908a430029)))))) (q (q (q (q (q (w 0x20414d429592ce 0x1cdc54f829510ee 0xcb43fb87ef055e 0x43c4b380dd15ca) (w 0x49c0d685950e06 0x244dc854506d6 0xdac0e38358821f 0xa560d188770a8a)) (q (w 0x352087c9a3021e 0x43c048429b8866 0x226c4c481ff137e 0xb6a087c0011382) (w 0x1fdc61a8c830e6e 0x259c03a89c5132e 0x49c171808b03ea 0x27044dc889b0a8a))) (q (q (w 0x44e0810f052a 0x7fc4df80911136 0xf444cb40019312 0x149c0f3880d04e2) (w 0x11f43fb88771826 0x1cdc1af846908e2 0xb0c0a089df0b1a 0x22f407b86ed033e)) (q (w 0x5d2045c00912ce 0x21dc7f281b50bb6 0x1d1414185d7167e 0x26b43fb87f10e6e) (w 0xb2c10980f7129a 0x149c0da8fc88123 0x2442ac847d10ee 0x1bc42c87910dda)))) (q (q (q (w 0x3dc4a6819f135a 0x22c08b81190012 0x3f62037c967117a 0x277c2ff81170ae2) (w 0x191c037835b142e 0x3dc376819f0586 0x1be00484b5117a 0x14347ec8c2d0ae1)) (q (w 0x285c4ef85ff022e 0x2425a86ed06b6 0x1dec67a8cd28117 0xd2c27f828f0123) (w 0x1be004806f0a1a 0x270406c88c91835 0x1be00486ed00de 0x18040da84b7204d))) (q (q (w 0x14fc0a988370326 0x15141b58c8b0712 0x1cd43a1814702ea 0x27043c281170dca) (w 0xce418d8a1114ca 0x67c161806f137e 0x2416588bd01ee 0x444d89891346)) (q (w 0xa7c05b84a680df 0x18ac7608b6d0cd2 0x10c206cc3fd042e 0x3b042708205022e) (w 0x3f648138c2d07ae 0x36440685270a1a 0xb2c1fe84b50116 0x67c00482c30dda))))) (q (q (q (q (w 0x22f417180f71312 0x22e000806f1136 0x2704045805b137d 0x22f407b806f04c6) (w 0x144402dc0011136 0x22e280800a80df 0x11f459440d98a1e 0x43e4b38877204e)) (q (w 0x46661681c70115 0x285c4ef83630165 0x143c616811906b6 0x240d682c3021e) (w 0x2a465f808a8167 0x21dc2878119142e 0xb0c059808b8346 0x402d8009035a))) (q (q (w 0x242059c89b1312 0xd2c2878501183a 0x405980918012 0x21cc06c40b380b6) (w 0x16c44d810f0233 0x43e05989890002 0x68c08cc11910ed 0x226c4c4805b021e)) (q (w 0x2cc17180010166 0xcc419b87688167 0x2b0c2388c20821f 0x84c57e810f15ce) (w 0x49e34782cb1c62 0x24840bac947021d 0x1fdc3f587370126 0x1a3c23e8ac30ab2)))) (q (q (q (w 0x26b409389a30232 0x259c65189c1129a 0x3c404580090122 0x262444d80b301f2) (w 0x1bc4df80010586 0x87c004805b035a 0x1aac41285b08003 0x1d7c3fb8537093e)) (q (w 0x1ccc39b8a6313c2 0x51c28c851f0e5e 0x16e347807915fe 0x1d7c1908c3b0459) (w 0x38c43c5878f13c2 0xb2c469820d0406 0x11c1fa406f8d1e 0x30ec3b4847d15fa))) (q (q (w 0x3d747358b5319c2 0x298c3af87bd0bbe 0x78c03c872f0e66 0x22e3478622808f) (w 0xce444d80f71382 0x2460008505137e 0x360c5fe87fb047d 0x12d445e80910dce)) (q (w 0x32646ef40918002 0x2059c33901ee 0x22f2000c0910a0e 0x46607b80918a0e) (w 0x285a0e3c009049d 0x241a041e78012 0x7fe0048b9083eb 0x2faa109c0091019))))))))) (q (q (q (q (q (q (q (q (w 0x2449f42178012 0x98e0048392849f 0x1ca2138c0090835 0x2438042838012) (w 0xa5600482bc851f 0x10b214fc00917bd 0x2419f42af8012 0xb6e004843a857b)) (q (w 0x1642171c0091e29 0x2444243138012 0x2be00480ae867f 0x73a1a0c0091d01) (w 0x2409541cf8012 0xd8e00483d88257 0xe221b2c00906e9 0x241e943758012))) (q (q (w 0xe4e0048d808713 0x12fa1d4c00908dd 0x2465143d18012 0x26004818087a7) (w 0x39420c0ca230001 0xf5e309820d16c6 0xf6625a8da518e5 0x5a20dc001025a)) (q (w 0x3eb420243138626 0x3b465c44059f7a 0xce409689eb1bbe 0x22f4706884d0e2a) (w 0x10b600084b5137e 0x10da21dc9ff0001 0x10ec4e0446f8216 0x106e20d842d08e3)))) (q (q (q (w 0x2216ce4d1cb9 0x30ca20dc41b148e 0x143400084b5025a 0x334c8248d34893f) (w 0x3b42378daf02a2 0x288c00e8ddf132e 0x213438a812d0362 0x127c4df83391c1a)) (q (w 0x268c45e8001096a 0x2c847ec447188e2 0x11bc189449f8002 0x99625a8265071e) (w 0x265c0f18a9d0931 0x106c45e800104ca 0x60424f89bf0596 0x7142d1426588e2))) (q (q (w 0x99620d800104ca 0x99400083111fb1 0xc4e01b89968623 0xc444df8339003a) (w 0x268c132841b117a 0x60621d89c10302 0x13a43bd833f1655 0x6040e6812d13d6)) (q (w 0x606000841b04ca 0x103a0e6c3d31381 0x9963b18a9f104e 0x352c3f886110b31) (w 0x12d46d284e28623 0x4096818113d6 0x4b665b876c8003 0x7c4151820916c5))))) (q (q (q (q (w 0xcfe7108a588303 0x39e10480e70459 0x82643782eb10f5 0xbe2175c30b0001) (w 0x10e42a743d39ae2 0x1cdc3de87f71616 0x9c220dc47b0e66 0x1174138c5fd06a6)) (q (w 0x3b421b84c518e6 0x106c1ec81170286 0x32a1a9c4b500f2 0x102455040cb8dae) (w 0xf621a9c00306a6 0xb2c1068431022e 0xc4d080790873 0x153a1a9c3531c0e))) (q (q (w 0xecc28a8b0b1552 0x10ee23d8b891522 0x14546e081310351 0x10dc2628397198e) (w 0x10ec08b814301da 0x12d423d80790836 0x106c7ac843a8353 0x1b84104441b80f2)) (q (w 0x36f4066894310e2 0xd40028cc70a2a 0x13141128397005e 0x3b407b819b0346) (w 0x1024345841b186e 0xc23d84b50352 0xc8c0ba400580f2 0x8f46ef8e3100de)))) (q (q (q (w 0x68c34780790596 0xc4d0805b80b6 0xd62037c9a91292 0x131445d845d04e2) (w 0x1bc07680f7086e 0x1b84007406f896a 0x1bc4de800f8006 0x14a44de406f9376)) (q (w 0x14037800f0006 0xbbc101400586a6 0xf642a181171b7a 0x184c037c20d18e6) (w 0x33600188931132 0x1406680cb113d 0x306408b8242819b 0xd7421a876d08b2))) (q (q (w 0x221c10684050e72 0x224c1788613112a 0x34c42f6847b0006 0x11ec0018893113e) (w 0x14066889d1132 0x1600082eb001e 0x257c309806f05d5 0x144b280010006)) (q (w 0x1bc065896a80df 0x1f3a037c0050002 0x11643448131086e 0xb2c18d8435115a) (w 0x25a44b2800312be 0x14c4ae888b12d6 0x258449884c712d6 0x25a44b2800312be)))))) (q (q (q (q (q (w 0x14175806f001e 0x12342ae40058002 0x35042e58d3080a7 0xdba037c6130bca) (w 0x420a90490a8a 0x13640fe8a2c819b 0x2602098c5310dbe 0x141480380030872)) (q (w 0x1fe4344843682eb 0x28446e088b10bfa 0x24e4165823d04fa 0x263400189811306) (w 0x6a603c817503ae 0x45c0cd80b31dc1 0x2ce37a8a9103be 0x7f629785030015))) (q (q (w 0x41c03c80010166 0x140ba81d70352 0x2ce17580790002 0x26344bf806f1425) (w 0x1bd40018981130e 0x1405984090d16 0x1be000800305d6 0x1abc42687930405)) (q (w 0x21f40eb83390d1e 0x2a442838505022e 0xc449888f03fa 0x1bc447889f020e) (w 0x1be00082eb000a 0x1bd40fe81b903bd 0x14037895b020e 0x32c066406f8002)))) (q (q (q (w 0x16000800500de 0x1bc00280030261 0x16000830d0002 0x1be25a8cf118e5) (w 0x124a059c3e50515 0x2a0411a40cb8502 0x10b45f740cd9422 0x157c1e241078596)) (q (w 0x28140bf880f0a3e 0xb2c1f282030f1e 0x251a098c20d0c26 0x1da43d981310646) (w 0xfc416580430eda 0x184c39c835f06ba 0x2a6c31a82028087 0x1a2445f413193b6))) (q (q (w 0x26642dd8e270086 0x184c4d884c7020e 0x4c43be84b514ce 0x22fa021c003134a) (w 0x33c402180f706b2 0xa2c03789c3096a 0x1bc44e404387ca 0xbac00280010086)) (q (w 0x18bc2c381068087 0x83430981e3050e 0x223c4c0898d12fe 0x75c5098da30a0a) (w 0xa2c00080030086 0x10e175800507ca 0x22d4037ccf106b1 0x12d416589a70636))))) (q (q (q (q (w 0x8a460c8a04820f 0x1aac172876d0bd6 0x21043be835d18ae 0x4c439c88d31c62) (w 0xfc416586130d1e 0x21148374175841a 0x33446083590d12 0x389c1d385810bc6)) (q (w 0x5d47b7899b03a2 0xf94001810714d6 0x5d61f2828b0596 0x41c535806f1165) (w 0x3dc00184b51c4e 0xa2c000817501da 0x10c175800507ca 0x1a24706887c80df))) (q (q (w 0x389c09884351082 0xc4498a6b1122 0xa2c000806f113e 0x10c175800507ca) (w 0x284434488b080df 0x25fc3be8e27086a 0x26044c68a6b0262 0x41e16580030192)) (q (w 0xa2a098c6f51b45 0x2242083c3e5020e 0x224c4478a6b0262 0xc021806f020e) (w 0xf9414582eb0002 0x16bc3174043800a 0x1be00189a51332 0x39242a287031169)))) (q (q (q (w 0x2a0c4594107931e 0x151465287030d1a 0xc0838a6b0596 0xf9414586bd00de) (w 0x2272083d02f0612 0x368c4488a6b0612 0xa2c00188930dc2 0xbac021810707ca)) (q (w 0x41868001000a 0x22d407b8b3c800b 0x1d7c75d4043a09a 0x1e0c0d183310126) (w 0x397c59e8a8d0efa 0xb2c34788d303c6 0x15445818870820f 0x369422d8035022e))) (q (q (w 0x1b241128b61008e 0x41c07680f901e2 0x263c0218511134a 0xc4ce83dd134e) (w 0x16d42a586430786 0x10e25a83f10596 0x3dc0058bcb0861 0x144427f88b30a1a)) (q (w 0xf0c448899900f2 0xbac16580050c86 0x2cf2023c001096a 0xc5c621806f2002) (w 0x83416586430786 0x13f45e5800a80df 0x227428884ff0a1a 0x14001804700de))))))) (q (q (q (q (q (q (w 0xbac1068001096a 0x16e1f8805a808f 0xd40d1855110dd 0x8945b0812708b6) (w 0x16c07680f10d92 0x8f418d83231166 0x190c44889911336 0x12d41f882cb0a96)) (q (w 0x63459e40358d4e 0xb2c03c8c4319ce 0x111a02dc1e3041a 0x743478331074a) (w 0x3d6c2e9805b113e 0xf0c0218047006a 0x1400085b50c86 0x14379868b05d6))) (q (q (w 0xc5c4c640358002 0x1bcc276404392fe 0x2604021888e808f 0x16d43218003008e) (w 0x437980350d16 0x400782eb000a 0x40028643081a 0x7e43368ab0800b)) (q (w 0x41868004801f 0xa7462883de8003 0x41e446689f10c7e 0x1ac4c440058236) (w 0x25e425e85051346 0x1ef476540358002 0x1ccc0f0857315fa 0xfac0a184a5059e)))) (q (q (q (w 0x1e9419c80f700f2 0x19bc3ef89c68087 0x14741e0817902e6 0x265c2f281c2808f) (w 0x39843c68be480b7 0x417c3be825a80df 0x41f4812835f0072 0x2df46a486710242)) (q (w 0x262428e89ad129a 0x44bc89bf0a0a 0x2bf40f582e8820f 0x1f6c2558c7920be) (w 0x147442d88550e2a 0x14144c4894d020e 0x41e0008979137e 0x377401c87fd1d19))) (q (q (w 0x14746a485610242 0x262402389ad129a 0x22f208dc9bf0a0a 0x3a6c2a982b9033e) (w 0x147408d8859147e 0x2f844df85051312 0x25343e38411020e 0x344cb8047135a)) (q (w 0x26fc282898912ce 0x2e3a023c00112f2 0x3412083c4770e16 0x26e430986951856) (w 0x11c28289890a3a 0x14740068997020e 0x141401a898912ce 0x12f44d186131136))))) (q (q (q (q (w 0x26e40008979137e 0x1b0473040359382 0x44bc89c1008f 0x192c1f68ad4820f) (w 0x1d8c23f840f1ada 0x209c4238a9f109a 0x243208dc5651092 0x69c7bf804303c2)) (q (w 0xc0c6cf40418082 0xbec5db801f0c0a 0x104165812106be 0x25340838be50236) (w 0x268c4dc89c112f2 0x1cdc3c9800112ce 0x2104500884d0e2a 0x1e943aa8847153e))) (q (q (w 0x3e46ef4043932e 0x1c5402181079ac6 0x1f1c20889d7109a 0x26b44a687710e92) (w 0x27044b388410896 0x10e00089791372 0x5482f84cf0285 0x2534061807500c6)) (q (w 0x1cdc000896712f2 0x18e4238a9f109a 0x18c2c48219034d 0x275c4268715020e) (w 0x10444258a3f1d3a 0x26b44a687710e92 0x1a3c35788410896 0x44bc889b1382)))) (q (q (q (w 0xd44dc85e512ce 0x28fc74e889b0086 0xd434786af1096 0x25e44b389b91382) (w 0x11c32540438002 0x259c4dc84730bd6 0x11e00089791382 0x25e41f681210ca9)) (q (w 0x46441940639382 0x18c6488e93077a 0x26b44a68ef5008e 0x280442687150f26) (w 0x209c4238a9f1082 0x28fc74e89891092 0x270434786af1096 0x11cc2f5800112f2))) (q (q (w 0x11e4cb89671372 0xaac3bb88690c45 0x35b41fb825700ce 0x3f8c77a8bc51062) (w 0x17ac23980470732 0x226c4d1894d0086 0x200454f88411402 0x212c4248827108e)) (q (w 0x270401a868f0d5e 0x375a021c9671372 0xa8c090835f040e 0x25e428e812e808f) (w 0x3bca033c0011382 0xd7c13f846d0ac6 0x48417f86ab1bba 0x253403188411042)))))) (q (q (q (q (q (w 0x1a3c4dc8979135a 0x18e00089671382 0x1c5423f847b0081 0x1d2442d8a710e6e) (w 0x104430d88ed0546 0x3bcc52c87c70ee2 0x2534033806300f2 0x26e44e08979135a)) (q (w 0x265c00089671346 0x377430d806e8083 0xcdc19885231c52 0xcdc198804080c7) (w 0xd444d8339117a 0x209c12540418086 0x21044248a010896 0x253402085e515e2))) (q (q (w 0x1a3c4dc8979135a 0xcc400089671382 0x10601a8043066e 0x212c51f8e9d025d) (w 0x270434785eb0d56 0x44bc89671372 0x10401a8339117a 0x3fbc09740418086)) (q (w 0x16c45e800112f2 0x2bc442080439136 0x1a3c353801b132e 0x265c41f83ff1382) (w 0xd0a02dc6a70036 0x16c19b806306da 0x265c57888411402 0x226c4d6894d0036)))) (q (q (q (w 0x1a3c353800112f2 0x268c01a89b91382 0x26e402189c080b7 0xffc01a86a70036) (w 0x17ac35588410087 0xd44e0868f1372 0x6c4cb89b9107e 0x2bf2031c0350d4e)) (q (w 0x3b1407c8673007e 0xc9c414856f075a 0x18c198804303c6 0x26b44a6801b132e) (w 0x1a9c00089791136 0x213438a89e11346 0x209c42388011082 0x16c2f586ab1092))) (q (q (w 0x270434789b90082 0x48480a403f806a 0x44bc884113ae 0x1f641c6810e8083) (w 0x48417f901506be 0x12bc290868f0596 0x1046a086af0087 0x1a3c4dc889b135a)) (q (w 0x25e401f89c1006a 0x4845ba403f8002 0x184c34786af1082 0x44bc89670776) (w 0x25e4035812e8083 0x10419c88bd0002 0xe1a020c89b12ce 0x255c6b98483004e))))) (q (q (q (q (w 0x265c2f285611b66 0x1a3c35389ad0036 0x20044ba852307ca 0x25e442088471402) (w 0x6c4cb405b8002 0x16c033cd4100c7 0xd401f80410d4e 0x19a02dc9b91382)) (q (w 0x16c82b885313c2 0x44bc803f0082 0x26e44e080350d4e 0x67c02a8ae4806b) (w 0x144428288bd1312 0x259c4dc8979137e 0x3cfa01fc89b0002 0xafa020c1210596))) (q (q (w 0x298c39a87df003e 0x262202dc78b0f22 0x184437740679e8a 0x1a4c17d86d51c32) (w 0x68c3c588230d1a 0xb2c7b988430c46 0x3f3a037c47b0242 0x2afc56183970f72)) (q (w 0x18cc36a868d056a 0x22f423d80ed06b2 0xdac28a89b901ca 0x210c53c806e80eb) (w 0x26b428a836b00ea 0x1be00089b912f2 0x381473e83210195 0x1fb43f589e11c22)))) (q (q (q (w 0x262423d806f0a9e 0xd435e89b9135a 0xb2c4d1803f12ce 0x1be00089791136) (w 0x23e445e835b076d 0x44bc8bfd0a0e 0x188c3ec8d3880eb 0x1d2061c1211086)) (q (w 0x268c01a806f0dce 0x18cc1ac406f9136 0x87c040841e80eb 0x65409580e302fa) (w 0x21dc1ac82910172 0x6b43c887351242 0x26b44c4804106d6 0x48401a89670d7a))) (q (q (w 0xcdc00089791136 0x145401f8339117a 0xfc19c88bd0a0e 0x1fdc3c980408103) (w 0x385409740cb866e 0x26e44d680810196 0x226c4b380350d7a 0xce445e800112f2)) (q (w 0xbb2037c03f00de 0x48431186b70fbe 0x17ac65587b88103 0x417c09e841107ea) (w 0x26b44a680dd0102 0x44bc907d0776 0x317a06ec96708f6 0x1e2c3c889e10fbe)))))))) (q (q (q (q (q (w 0xcc419b80411cf6 0x253428b851b01ba 0x28d41088121135a 0x259c00089790776) (w 0x26b408c808081bb 0x259c00089790776 0xfc03780dd1312 0x226c4dc80350d7a)) (q (w 0x20419c80908103 0xd435e80dd1312 0x1bc4dc889b007e 0xfd409e86b68103) (w 0x4841dd847b2126 0x3c401186b281bb 0x1b9c1c1832d1bbe 0xb040df80dd1312))) (q (q (w 0x284400a835b117a 0x1c544f087bd1cc2 0x1f643ee87df0f26 0x253404081150fc2) (w 0xfc01a86bd135a 0x40f409082cb0776 0x226c000897920fa 0x564b389b900de)) (q (w 0x81443b88dd0089 0x1e4c51f82fb138a 0x213442583ff03b6 0xb2c359883f158e) (w 0x179400089790242 0x21dc32c83588047 0x1043c88a3f138a 0x26e435e89ad066e)))) (q (q (q (w 0x125a01fc00112f2 0x278473e8e050502 0x20b441188210e2a 0x1acc5408022808b) (w 0x33445e803f0bca 0x26e400d89970bca 0x8e16589bf1346 0x262401a825d0029)) (q (w 0x5401a889b0046 0x44bc89a3097a 0xcd44ed80408047 0x67c7868a650e5a) (w 0x141445e898901ee 0x1af44d689bf0a22 0x44bc81210596 0x1be1988e94807f))) (q (q (w 0x1b9c040ca1b09e9 0x1f41cf80d6819b 0x1f6139871b0f4a 0x1f42139061106d) (w 0x271402f88770582 0x1adc39a8a3f0286 0xb2c1f289ad129a 0x1f600089790242)) (q (w 0x1a4c0d182ab177d 0x104108849315c2 0x1ddc1f782fb1cc2 0x417c4348707161a) (w 0x145c03e80f901e2 0x179416589ad129a 0x41f4090862f0ac2 0x265c00089790c2e))))) (q (q (q (q (w 0x22f40d686a70036 0x2da4725407d81ca 0x50c7458de10f16 0x1cd43ef8a3f0082) (w 0x179409086b70186 0x68c6a68aba8187 0x12bc33c40d78902 0xc145868c7b0d22)) (q (w 0x21a43d6877701ae 0x11406180f920be 0x26b44a6850100fa 0x179416583e50d7a) (w 0x41f4090862f0ac2 0x1a9c00d89970c2e 0x25e401f80e5117a 0x9744c4401b8002))) (q (q (w 0x5401189b90036 0xa1200ac89b006a 0x25e200dc75b1046 0x2daa011c00113a2) (w 0x8c28e89c11916 0x22f427f80f7033e 0x25e428285111312 0x8e00a889b0002)) (q (w 0x7c2c284231a2d 0xb2c17d82cd0492 0x183c68389e10d1e 0x1e4c39b871510b2) (w 0x4543f087d90fbe 0x226c4d6894d0a3a 0x268c1dd8023137e 0xd64b3800112f2)))) (q (q (w 0x226c4df807b1381 0x8c01a89890a0e 0x44bc89a30776 0x22f201ac9c112ce) (w 0x2dd442040459482 0x1b44308868d0d5e 0x1b9457485150da6 0x25e41dd819f0672)) (w 0x541b589670002 0x7b9136 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,2040039),(2,42207857218949957399025051988007649440),(4,1153061707843354796),(5,14631420108),(6,16644874441),(7,2576121063724194516544352386621478),(8,1085495068914720932),(9,123705259687960),(10,136355549216821),(11,9798992004),(13,125732897434902148344569897),(14,4685936921013209440297),(15,93097618525725993520513029),(16,59152937974807478257833098148273266694),(17,9335169477572202766358),(20,515044718053547161499015979150),(21,136354811420724),(24,15237582622516415488022),(25,56825601668094157741260933),(26,76775940166527388190416918),(27,16175112393),(28,124826276857168573766492182),(29,69219341984059481622904965),(31,1148554252743254041),(32,767560909431355221589128216601),(33,21104029996760115567810411951781486617),(34,16644685852),(35,38387564128778437565685785),(39,479164097896708586432611495425655628365849),(40,4868332964281059952614886916366471),(41,9445746397715870515345),(42,13023793158345730531353),(43,2535581006945598152879399384719385),(44,1585329197751181329),(45,3467910173715340959178941938939006758993207318),(46,7637843850511506276487),(48,10330320810210796642311),(49,138555109744740),(50,10330568516987066195975),(51,17114792032),(52,9335079406134445023319),(53,4685981958111478079561),(54,572025875709796377),(55,20771479621278345034845632212507205676),(57,9408924968811555815614),(58,1148549862415720605),(61,42374172898447858570521397351921459222),(64,9445881519998812889184),(67,14161658060),(69,572025876179755028),(72,16644841500),(73,1860056473280094255),(75,21104030014093391959346481738845511724),(76,124826276785102179809828868),(77,15237519568273341603919),(78,7379346223155702169641),(79,7379382251952721133609),(80,1032479775422553786822154231825),(81,126035128835749417312296977),(82,29319919505382921669419033),(86,9150657044827888492583),(87,139104396026033),(88,8449410521610939695156),(89,16107774064),(93,8523413693230765957263),(96,67103094448295342832271508),(98,426024),(99,614052415366631921813066948625),(100,15101255881),(101,874023753510959782718524006425),(102,1148554259522461792),(108,1687709),(109,1062177338641738441851440119827),(111,12101501003853417988164),(112,1080989819751440537),(115,945894399795930544750801002504),(116,116010960257179),(126,19949194611138482535448580),(128,77077212075463598836686900),(129,10537312390),(130,10000425012),(134,76775681939149551442665663),(136,10537312308),(137,10000310324),(138,103372308125991632708026390),(148,1153061704151834685),(149,999896434592587918),(150,122115601665567493672255532),(151,16644284512),(156,16711860310),(157,6003840850637946191236890502553621),(159,3468379737510031597588),(166,886434588742342355111477846040),(170,68627642574071256218776735125933989913),(172,574473998380481147200304914457),(175,77076548127784934516637841),(176,16980074643),(187,594278926082371299975776837767),(192,4169428075403597389832),(193,1080948033208762500),(195,7674638251220450508936),(200,34714588987925342034605839717266166789459553697796),(204,31132533264378840922398740),(217,1013423726082072711),(219,1013423728363749521),(221,7674552683927042113669),(224,34155733401243940500439048),(227,12483674284),(228,6287809446716622969688733140688914),(229,72845455315073572302602373),(230,1117025213168722046),(231,77380624486820780615442623),(233,8191286718313780134033),(234,1139543212245459132),(235,138555176222816),(236,1153045214564786336),(242,32644723813277031559536645),(243,1564844),(244,13134568224772871004165),(246,1153051809486839968),(247,732948758531360015135107252228),(248,13577312601638340780073),(249,911196411842562968386049474601),(250,12685000756),(251,125905692565556),(253,125905155432500),(255,12685000861),(256,1026915284114505769),(257,1396172512890789910),(263,235303877836860),(265,16980091054),(266,574474001590606467129653715023),(267,1153061707238981804),(268,4612235516959112011801),(269,95668719894569),(270,38388006967746292735328297),(271,136349642825769),(280,4340950691436439894696506841768078),(281,141303955308640),(283,9150666052578913615913),(284,262473514794756239832709087236),(285,37480611392548597035008028),(287,1148544363917926534),(290,14056981996249889415216),(291,16980230279),(292,114859316620756203868667949),(294,107599010140683813456879657),(295,12483698833),(298,1657386790648520749),(300,1603336999258169389),(304,16980090932),(305,116008275722372),(306,8783335734663158997689546611957777),(307,515044717463179285298995593348),(309,633901471333153047983961800845),(310,1932092070642745363),(313,119687567288493311217205314),(315,2287567419519688425480),(317,846844687403915383000097546265),(319,314474553079813667132507963450),(321,9335137996364068651153),(324,12684861492),(325,16107044936),(326,77380661375804778315702324),(327,1148550411634450633),(328,9408771827179080302737),(329,9408924972111030116393),(330,16174760113),(331,38388006967746292936851536),(332,4686022494356817559590),(333,7563957791725995524232),(335,140203907670193),(338,1085494519158644788),(343,109411407282228),(345,6936818032816577216652),(346,16845930644),(347,12987016787980898770969),(350,140203907596445),(353,16174686248),(354,74962293128645767057440784),(358,210015244501051),(360,93696400077047188068548630),(361,93695662009124756369096708),(362,12550823988),(363,12013690932),(364,140204713017396),(365,1148513574035103796),(366,137451504115764),(367,84122639941766),(369,77077913376036608451936413),(371,7637744768020833730696),(374,1540298698364862486),(377,846774597487591476),(384,1253428),(387,309517048606306346713332621330),(389,2039848),(391,1878069767647240212),(392,480517088134847774049673988372443145961480),(393,136355616727140),(396,140204713058535),(398,1860040527677186086),(399,11437445244293854076953),(400,208915598368821),(401,11363433067675876794373),(402,123707877187730),(404,124258908332187),(405,846789374361613980964590247961),(414,140204713017532),(415,3991987215781190081523141863065974379204935721),(416,9335137973273452036256),(418,1387177408263987241),(419,842263300809064500),(420,12684992564),(421,132506789158952),(422,9445588744786985230388),(424,141303955308646),(426,16980230348),(427,1148557009375043636),(428,16107815069),(432,16644825297),(433,9335178533710866284751),(434,76171219011327288455700637),(436,77077212075463599038013581),(442,1153061708514386092),(444,1148555359906676897),(448,132504641216647),(450,1139543212379906256),(452,936860885363859508),(453,68623971425745345577507974570825662468),(455,9150670555079096615127),(456,9298280535364602503316),(457,1153061708514320556),(458,2574904578716223888894788862364394205348266793294178197510),(462,419248647505930095806747381927993737068585),(464,1459221259950268420),(468,67102393526067036201074820),(469,72544109497576520995094580),(470,1387137824704372755),(472,277332120254960645426268094510),(476,792719855811887237),(481,16711024712),(483,12027736546106405347334),(484,38388006967746292735189021),(485,3579060206902842753032),(488,140204713050341),(489,767560909431238121950898610198),(491,314470925933356871581981548552),(494,16710942744),(496,118208037281844),(497,136904835670056),(500,72845824349043035194138760),(501,37780887443024900887068680),(504,67),(508,4686035996358532907030),(509,125357748543540),(510,132506789404712),(513,9150666052579047833641),(514,38387564173814434242093097),(516,8855486620552901754921),(519,7464738912279247193402483138699281),(520,15053020595190753755202),(521,140202162569366),(523,616561844022212776850608267305),(524,9408960997057878687840),(528,114861161295153130604298281),(529,15385134050510213914643),(530,11400650844135471153193),(532,58654761489548242540906641309271867445),(533,114860939934234693262360653),(535,15827792847988184350732),(539,125908510998661),(542,36890336701615811889449721337706758185),(544,138554371768461),(546,21104030014092485154287791127778426921),(550,69521425950593788385951894),(551,1842030525603495980),(552,71335072983965762107768884),(554,1121528813736009892),(555,9445854485205297692768),(558,125909048418501),(560,1121522214787137617),(565,314473646016451016044577366048),(570,9334737104521325355032),(572,6288118967999384559053204766490646),(578,15033171992),(581,1153054010859307161),(582,123709689569425),(584,1062975421308510260),(596,1153054008509866045),(600,9445818463005751959728),(601,11363649242107861958661),(605,1153060609606910004),(606,1139537709519003701),(608,1135030266031120540),(613,37728467801991923714179786448426309333592291033092),(618,7708048547674324777418367776727048),(621,76170812696489731849265177),(622,77380661375804778315612350),(626,9445881516150925041704),(627,1153054010859249824),(629,1891581668591591450),(632,15101321420),(635,1117015316960477339),(637,8449626711987856973876),(644,1261048029516038151),(645,131956026753228),(649,140752589553824),(658,2150173131189928839054456693186604),(659,1153054008510218385),(661,77680900222019817689981061),(662,2039860),(666,20771337592410081520240228794521526318),(671,140754602909886),(676,42207532655818064223487422742362464392),(691,77380661375804228358357135),(693,4686035998007800348697),(694,9335083949869669654580),(698,103365100068916),(713,1927609364018274324),(714,1148554258851012740),(715,74961813094416700242567209),(716,8620613410834464142582690921914376),(717,16175079639),(748,16644563070),(750,12618144956902162350105),(751,1387177408666705956),(756,279807395833728110513388732462),(759,539068416266718458408634578121970246172713),(762,13429734148748914237484),(769,1139536614974398628),(772,51510160965148391766219091156899348486),(773,77380107959970117470109856),(774,1135039063399170220),(775,14093884498192760496175),(779,4612194981816908029997),(784,945896811412547764048678862926),(791,3800484171886341857302),(795,1040455772629491847),(799,1144046262788145326),(804,3468379716619109343251),(807,9408924972111030304968),(810,124830151204862002740256790),(813,1540284404982276118),(827,12618969110135473250311),(836,131951932645510),(858,11400551763843016368132),(863,33854018585804027250196524),(893,1751936540138848260),(899,1823994134176776196),(900,1842008532686258180),(902,3579060206902842753046),(903,7221270710536817952140875106910213),(904,3800452665382795550742),(906,3547445),(907,24181209932196912868540424),(908,10920801280799883427865),(913,1753174),(914,1855523183349235720),(917,1148550408748531869),(920,2892057),(922,3514649),(923,3547417),(926,3318043),(927,4612122919274396909628),(933,3318049),(939,1265573624207843345),(943,3481897),(945,3547433),(948,1783483730447679532),(950,1819512527466643500),(951,140202833264782),(953,14942340130748496445506),(954,594257162724064806676216750104),(957,1117025213370474697),(959,72845455256526777952116878),(966,3137847),(969,3547447),(972,136353871487108),(973,1010191111911895880212456988738),(978,3252549),(984,138554573168781),(985,3318087),(986,314470926228392185669124931588),(990,3481929),(991,2292184663154700393794776561139737),(995,14610298737421724516418),(996,10920936384940078211079),(1001,252565762797351157964002607108),(1005,3449175),(1007,3514711),(1009,131951194325124),(1017,255046176679795866753950859272),(1023,3416421),(1025,3481957),(1031,3481959),(1042,1585320400316342304),(1043,3481969),(1051,136354073264332),(1055,4612194980714644938793),(1063,15237582613719651172374),(1064,9445872508951535780027),(1071,10804756496),(1072,119998505593084561550655492),(1091,548888),(1092,10920936402532599889945),(1099,12101424440460393652249),(1104,140204712960173),(1109,61964864639088881522802824),(1116,262463237744544753136515039236),(1123,140203907317905),(1125,115461677079162465094197310),(1127,1085494519158989007),(1129,4612235486722341052457),(1132,596752993325741072578050662535),(1139,1085498367919530129),(1142,1720444885033271343),(1143,14942159953224739758086),(1145,11400659856834096193609),(1149,115458989695109),(1163,136905304703000),(1164,1878069771338817572),(1168,10330613570575056158737),(1170,986406527840714899),(1172,7674638256168252833927),(1174,255046175425313680353000628246),(1175,1148550411634589886),(1179,3579028678406580731912),(1186,130870131137938629264220189),(1187,1787965337627713540),(1189,13208440776058035019817),(1191,136349240836228),(1192,144295842390971137499199812168315419279364),(1194,9187564042126802657476),(1210,14093884498193834369118),(1225,119989097659022580941733892),(1231,262474118076930293647676858374),(1237,38388006895683748143300637),(1239,140754603065569),(1255,1657456611449118793),(1257,28412966809682178847457288),(1259,3383639),(1261,3383607),(1263,2287634973514098982932),(1264,3416445),(1265,3121505),(1267,4612235516962065334304),(1268,37783433323428041827393568),(1270,51510160965148391581751650419803832326),(1274,232759024547822918320613670929),(1275,1589840493758890006),(1280,3383679),(1282,11474446833129337110566),(1283,932349587209011350),(1286,3121521),(1287,4612235519711716933712),(1288,11363757328498918924313),(1289,141303955292256),(1293,16644317280),(1297,1253416),(1298,999903581619470359),(1299,3137889),(1301,140204713124072),(1302,17114521750),(1304,140754603163863),(1305,17248010364),(1308,1044961021121839240),(1311,3514721),(1314,327704),(1318,1153061709319610556),(1320,1153061704957296797),(1321,3121511),(1323,1153060608666992819),(1324,262470492037476332793191841836),(1329,3416373),(1332,3383655),(1333,4612194981816908029993),(1335,31133566426180850310094889),(1336,38388006967750141026107440),(1338,13577312604388260651025),(1339,115465033918152339079282710),(1341,62870636653085369849487502),(1343,169877902245910),(1349,169882936098876),(1351,905307647808536721),(1353,1477295585937137734),(1355,628941247698974383220416757902),(1357,15237582624166085640233),(1359,3449161),(1361,15385147562956551528489),(1369,2576128492271751832375075084115988),(1370,108202661339683947062591529),(1371,76171182117838041390874820),(1373,4612235516962065334352),(1374,37783433377471237355864141),(1375,229256563998780),(1376,194072191909948),(1377,4612235510913610252320),(1379,169328817643556),(1381,70126220505421030774538265),(1383,170428463489062),(1384,1860038328989302806),(1389,10920927384338698674214),(1392,4612172460518827065376),(1393,1153018272368025661),(1394,1585329197751541792),(1396,3579091736498079531030),(1398,3468379744108309430294),(1399,3468379737511440990233),(1402,3514697),(1403,9260828504096030097437),(1404,4686035998008270110752),(1405,12987016787982039621649),(1406,1787965337157812228),(1407,29319919442325929816432660),(1408,633901471333153050184327233708),(1412,12101573072442572193800),(1413,99136086609449551411879961),(1414,123314603042287727034376258),(1417,1878069771674361924),(1420,314470926117824320017806204976),(1422,4169401049959085899784),(1428,3579028655863706583048),(1431,4686035998007800332320),(1433,1585320401456832537),(1434,3800421130838011592726),(1437,1261030437799796743),(1441,14020088513050473570349),(1442,226505905651744),(1443,10330505466592283009046),(1444,1044961022799282309),(1446,1860034479557951510),(1451,1585320401457225801),(1455,1049454175321366676),(1458,3984960646211441106985),(1468,1148531716178313370),(1469,8892267488468502978696),(1473,1040455223410835663),(1475,12618036865012607426579),(1477,1071983720074371111),(1483,10330361346456203501573),(1484,15237474527328594370601),(1491,762648444787428043440544718889),(1492,9445818456959444705440),(1496,115154353777909426801123369),(1501,8855401035659521876039),(1503,4612235519711582486576),(1504,1715931938080210966),(1506,4686036006805302804528),(1507,1878069768117198884),(1510,1116971880008785961),(1517,8855121781692070961176),(1520,38387564200849228427501593),(1522,1720444885033402430),(1523,1819512526996881452),(1531,8560329696078257004680),(1533,3023129),(1534,16644841678),(1538,136351925542928),(1539,8412697197792869286036),(1542,2941239),(1543,170430141284371),(1544,1787976885251268612),(1545,1585336894333083680),(1546,77380587633869427754631340),(1548,122408425186410819356295234),(1549,9445881522749135503548),(1552,119688342092277903713206338),(1554,14508622630536774728990728),(1556,16980574236),(1557,1139547051676409881),(1558,136354408882380),(1560,1148550408748531872),(1562,37783101282034713646039072),(1565,33853833920188962826453008),(1566,10367579136663048814640),(1568,1396163716596441095),(1570,62871559003799854209179781),(1573,3800421132487279058966),(1575,1585329197751574560),(1577,14020097521898996146236),(1578,1153024870512328767),(1581,1333088032240345093),(1586,10330568534579856220180),(1589,8191210140627306176654),(1593,16980508878),(1603,34155733495824480477560849),(1605,17114734799),(1607,3468379719917845553172),(1608,12101424440460527869977),(1610,77380661375799826956157078),(1611,12101501009351378804744),(1620,14508622630532926236950536),(1627,210015244632123),(1628,9298167939327006572692),(1631,8892262985418631422092),(1632,262463237855265752723526688774),(1635,3579091732649990455304),(1637,13577366650332836921392),(1640,1148548762098712766),(1646,24181209923189713613799432),(1650,240188780329932554224498057238),(1653,15348254081409558028336),(1666,4686022494356415168544),(1667,1720444885033402462),(1668,8892267488468502978700),(1675,421967749342159459622477478531062644752388),(1677,7674638256168252850309),(1678,1612345298024652847),(1684,12986944728737324965905),(1685,12986944728737324933137),(1686,4612172460519565484064),(1689,567659611894114294978831787170373013356594),(1692,1540298698834763798),(1696,1711437685778686053),(1698,170430141087763),(1701,4169459609949052469280),(1703,37782510954693659118010390),(1706,170159960956095204863065969667191207075865),(1712,14093884491595489370191),(1717,1148555360644874430),(1719,1855527031841275912),(1722,436899197472735254),(1726,10330568523584135995417),(1730,1085494518957596873),(1736,623991300413729154540505931863),(1741,140204377366732),(1745,140754200338633),(1747,140204444623049),(1748,1855516035382657044),(1749,1148557009912316094),(1752,1148555359436914863),(1759,122060220809351),(1762,1040453574143393927),(1765,17114800360),(1766,936859236700397701),(1768,479164097896708586432611495419057954562068),(1769,4686022496006085001254),(1774,314468809833471633322033012780),(1775,169328817643540),(1782,1148557009912447198),(1790,1135039063399170237),(1792,16712007905),(1794,1860038328989499417),(1798,1711437685778194461),(1799,1040449725517127830),(1800,1878069767647412269),(1801,131957436235919),(1802,1585329197751713865),(1803,140203907670238),(1806,131957302001805),(1813,13134536689678197006341),(1815,1153061699789250623),(1816,572024229797994543),(1817,8412152194057900466201),(1821,14093884498193632993367),(1822,238047623168022),(1828,4612194980714175078429),(1834,262470492037476332790507159556),(1835,812122821947332581836175253529),(1836,194072191590460),(1838,11363649242107862130708),(1840,1396163717401845785),(1843,3726512548007251353608),(1846,1071984270166999175),(1847,12986944728737727979552),(1849,76775275948592059533041689),(1851,4685936921012739637289),(1853,309519165997544756919495245870),(1854,1860038328989302809),(1858,1062977070778040357),(1861,188022797295635),(1863,2251609936497299083896645445173292),(1865,13577366650331427348521),(1869,1585336894333050960),(1870,12987079847173117632585),(1873,10367565622014466637846),(1874,15385147569556372758569),(1877,10920981420936351916049),(1878,9445881521099398504638),(1880,17114833118),(1884,123324527485173324740878398),(1886,7305658333200229924999),(1887,16712081480),(1892,208915598770227),(1894,1612349146650951721),(1897,2576135922632181341784726577864765),(1898,10805313560),(1902,1148544363783618662),(1904,10805313564),(1913,4685981949314176983048),(1920,99136086609449548123275269),(1924,136349710737540),(1925,1117016417277452433),(1926,10330613578271906013204),(1927,136354543165644),(1938,140204511797470),(1950,93696400077055434808459286),(1952,34155954870293305093668937),(1958,7674777876553801015432),(1959,1117024113858846924),(1960,1085494517682479270),(1961,9445881522747994783951),(1965,486445391383273513),(1967,3210102804130436554759),(1968,963883583378350223),(1969,12101501001654058950673),(1970,1121528814003601508),(1972,99136086609449551411879953),(1979,9445818460256972906672),(1982,1117003218775326857),(1985,1711436585461194781),(1987,123314344747334449559576642),(1988,132506789404744),(1993,38387564200847577482436649),(2008,10330613578272711319569),(2014,1396185707030372393),(2015,125908712800453),(2018,279803768797938268057018507284),(2021,9408965504507206820030),(2024,8191286718314249896081),(2027,62568921720526574835605640),(2028,16980574414),(2029,1387164214594281513),(2039,124830151204862002941583385),(2040,1153061709319962855),(2044,1153061709319962814),(2050,15200689136018263826505),(2058,1540300897656692758),(2059,139654687866904),(2061,140204713115871),(2065,11474338740137854574621),(2067,1117002668414541833),(2069,4612122915423555657753),(2071,140204444524745),(2073,3800484176834949619741),(2075,3210003713942310035476),(2076,10330505459994743455761),(2077,463918595072925721),(2078,463918595274252313),(2080,9150485837116099338265),(2083,1261025489527685125),(2084,138553499181212),(2086,8486204919017993150497),(2090,1062975420302393508),(2094,99143871148963304418385990),(2096,7637857366808617689224),(2105,12618036868861837647879),(2110,56630687506439),(2120,31133566489232894494941225),(2123,1148557009375502524),(2131,61147023387114284271687726732105170990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742652 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11203ecc8b17f9 0x322c03e898900f6 0xeec01189bf006a 0x259c00a89791346) (w 0x1cc469540238002 0x12bc02d40359242 0x9244cf82fb15da 0x1df43f5842b0a12)) (q (w 0xff432a88410e5a 0x1a3c16585831566 0x15ac1ae835f0a3a 0x8141fe8214808b) (w 0x2bbc62086211a0e 0xf41de879310b2 0x2bf440f87e10fbe 0x9243b4844f10c2))) (q (q (w 0x3c41c588410efa 0xd7c1ae804501f2 0x190c347851d0ad6 0xff201ec2cb0b06) (w 0xa7c52882e3043e 0xf44e086e50c9e 0x26b44a6902b117a 0x26fc44d8967002a)) (q (w 0x8c0008979097a 0x178c251866a807b 0x541f58219204e 0x1bdc048889b0596) (w 0xff400a82c30d1e 0x544bc84bd137e 0x87c27289c10002 0xf44c480150dee)))) (q (q (q (w 0x322c06c40238046 0x226c0908022807b 0x262011c00112f2 0x1cb44e08a630966) (w 0x40ac786803f0e5e 0x44bc82cb01ee 0x7c1248d16807f 0x1cb43be87930846)) (q (w 0xc442d88531082 0x1a3c2b5835d1c76 0x9e458089c10c22 0xe0c0ff834f05c6) (w 0xb2c00a89ad129a 0x44bc889b0242 0x1164df89970ac2 0x40dc6ba89e90a69))) (q (q (w 0x107422182c50346 0x48400a89ad129a 0x36400089791136 0x1a3c01b899700b7) (w 0x15ac1ae835f0a3a 0x14444df86e51382 0x226c0008979002a 0x1e443ef907280f7)) (q (w 0x9243b68d170e0e 0x3c404c88410efa 0x147434782cb01f2 0x1ec2b5835d06be) (w 0x26b44a686e51382 0x268c44d800112f2 0x1ee00a8511137e 0xd6c1b5856b1381))))) (q (q (q (q (w 0x6b44df807b008a 0x265c01f88bd0a22 0x226c0008979006e 0xb0c011834b1346) (w 0x18bc4cb403f802a 0x8c00a8037007e 0x44bc889b0242 0x1274289403f9346)) (q (w 0x286c00a80458dee 0xfe011803f1312 0xe0c4e0835b0ad5 0x6b44df83651862) (w 0x40ac02d88bc80f7 0x1a3c00a8037132e 0x15ac1ae835f0a3a 0x16e44d800112f2))) (q (q (w 0xb12030c1a300c1 0x3c438380610a02 0x7c124876d00b6 0x3fbc420872d0efa) (w 0x1a3c2b5835f06ba 0xb0c03d86e51382 0x48416589ad129a 0x5401b83e51f12)) (q (w 0x12f44df902b117a 0x87c00089791136 0x262450d8044803f 0x8c00a803f003e) (w 0x7e01e89c0802b 0x198c33584331e9d 0x275c80a402389fe 0x1161e7805c807f)))) (q (q (q (w 0x3ac202dca230029 0x117c7b0405d8a2a 0xb3445c4061952e 0x275c5008ad11d16) (w 0xb2c0ee81e11b52 0x23cc174407b8a3a 0x1c4780407b80f6 0x1ef441385ef10c2)) (q (w 0xb343048ac70f06 0x280417c90151d16 0xef480289db13ae 0x1ec28e82cb076a) (w 0x25344d6800112f2 0x135c4eb900480f7 0x25e44b3851d00f6 0x3fc203dc9b90002))) (q (q (w 0x268c03d89c11466 0x259c4df82cb1896 0x1ee02d800112f2 0x1f66e680b904cd) (w 0x2bec1e6846910ee 0x6c47ec850d0aaa 0x399a04cc511117a 0x25e402f8069179a)) (q (w 0x30e4cb8001002a 0xf3443b848900f9 0x2647ec850d0342 0x147428881b1117a) (w 0x27045198ff880fb 0x268c1ad80c300fa 0x276c51f820305f2 0xb2c7ed877d0f0a)))))) (q (q (q (q (q (w 0x265c4dc8979002a 0x44df807b001a 0x1684011407b80b6 0x134a03ec0af0bf2) (w 0x1f84403838b1c56 0x265c7ed89450efa 0x268c28888bd00fa 0x190c4d6894d0e22)) (q (w 0x14744b3800112f2 0x3f6206bc00112f2 0x276c17d82051ea2 0x3f6c00e877d1346) (w 0x35c01b89970596 0xb2c1068b34803b 0xdc02e811481af 0x1e4481187df132e))) (q (q (w 0xc6445e89a30406 0x16c00e89c10a22 0x44df807b0dda 0x38344f18e14803b) (w 0x36c433d80ba806f 0x14631c805080bb 0x27844eb8d390d5d 0x1ee70a87ed0fd6)) (q (w 0x23b42248b570761 0x28fc08a84d7202a 0x212c4eb8a010062 0x259c4a68e0d1082) (w 0x44bc89c10a3a 0x37628e807a8177 0x208c05a840f10ed 0x65c3f1875b0f72)))) (q (q (q (w 0x3fc0a4810b061e 0x26e44b3801501da 0x684188805881c7 0x16623d80770552) (w 0x2bf4079826d0b25 0x21c7af842704e6 0x54c0e38329095a 0x65c0c98fd700ba)) (q (w 0x61a02ec5150596 0x13bc2608087087e 0xec02e84c52092 0x1a9c2a58019075e) (w 0x10fc14d403b8aca 0x64c7eb8163106e 0x5dc01d8f090fc6 0x38c00a89ad129a))) (q (q (w 0x22f402c88770a2a 0x152c41f89970aca 0x26e4000897912ce 0xaec1bf82168077) (w 0x16443b803b0562 0x159445e807b0a2a 0x312c4d1883f132e 0x27041b581b10596)) (q (w 0x26e44b3801501ba 0x166202ec00112f2 0xbec56382210446 0x213442487930e2a) (w 0xb2c36a868d0d5e 0x11ec03d851500ea 0xb2c62589a30aca 0x27041b5883f132e))))) (q (q (q (q (w 0x25e44dc896701ba 0x12e465c40758002 0x21e04484f30fc6 0x145443b819300fe) (w 0x52c0a7807b00b2 0xdac03a88bd00ba 0x265c2b286a70362 0x26e406e89c1107e)) (q (w 0x541658c4b1346 0x152c000897912ce 0x268c1dd80d680bb 0x16a03ac00112f2) (w 0x165a02ec01d00ba 0x20fc03140d7801a 0x26e406b805c80c7 0x270202ec05b003a))) (q (q (w 0x35e28a851d1c2e 0x265c36781e315ed 0x1b94327862706d6 0x312c4d186430176) (w 0x44bc89670596 0x1ab4215839c8177 0x396420877d0fd6 0x135c22488d30d7d)) (q (w 0xd7407289d70062 0xb2c34783f906be 0x2ec45e801f020f 0x312c4d180d70c86) (w 0x44bc89670596 0x298c7ed8312803f 0x268c00f82030f16 0x44bc80d70177)))) (q (q (q (w 0xa3c6cd892e821f 0x41c4e0811586d6 0x44bc80bb0b06 0x174087801f0c86) (w 0x3d0200ec01d00b6 0x7e23d854f1cb2 0x1fbc3f88265132d 0x259c57d80c70fee)) (q (w 0x17600089790a3a 0x167411b85650b3d 0x15247eb821b0c7e 0x1860d8806102ee) (w 0x1a7c35d85e31631 0xa84127837b06fe 0x11ec4df854b00c2 0x25e44e0806b1346))) (q (q (w 0x232a030c9671372 0x34c50086bb08a6 0xb9c05c87eb04ea 0x5dc10d8fd91d3a) (w 0xddc0f3837106e6 0x21dc030835b06ce 0x45c2a588bd00ba 0x5400e81b100b6)) (q (w 0x270403589a3137e 0x259c4dc800112f2 0x2ee28889be80c3 0x1864df851100c1) (w 0x43e2628397198d 0x46603f808904c5 0x21dc05d805d1179 0x53c08784b90232))))))) (q (q (q (q (q (q (w 0x270428e806100be 0x11ec0008979002a 0x17602d89671372 0x1b6c450901b1929) (w 0x21dc1488fd880c3 0xdac0308997018e 0x16c08b89b900ba 0x26fc00a801d0362)) (q (w 0x1f44cb405d92ce 0x1c545cc8fdb1346 0x25e44df87f70fd6 0x84a05dc9670002) (w 0x31e16385270a92 0xb2c1dd820d001d 0x3f642478f4c801f 0xe5c3924119858e))) (q (q (w 0x268c26283bb1732 0x1a400b807d0972 0x1fc044805f029e 0x2ec69488770232) (w 0x540d889c10a3a 0x144445e897912ce 0x3f6203fc001137e 0x174376807f1916)) (q (w 0x26202ec9bf00b6 0x5428888bd0342 0x63c24a84f680ff 0xd6c0698fd7032e) (w 0x81456d8acf0542 0x1fc43b80b51d7a 0x14744a589a307aa 0x265c00a81b112f2)))) (q (q (q (w 0x91a03fc001001a 0xaa456d8205008a 0x21dc1488246808b 0x1fc4e0836b008a) (w 0x54407f810b0fc6 0x6c408b89b90186 0x1df453489db003a 0x1e1451f87830ebe)) (q (w 0x17400689971fb6 0x11600a805b137e 0x5c1ea84c30815 0x3e240a880ff0216) (w 0xa547bb408987ca 0x2144a781611fb2 0x2160d88089011e 0x268c106870f0d69))) (q (q (w 0x200c02286ed010a 0x78c7ed87830ebe 0x26fc02e800d132e 0x7400a805b022e) (w 0x1a3c5608e9c808b 0x81c34981c880bb 0x2784116822f0d5e 0x1f043dc87930ec6)) (q (w 0x1dc09184cf1ed2 0x15942cc40858552 0x352c3f889a30c22 0x11ec0d08d29003e) (w 0x226154896700ee 0xeec5cc87b71ed1 0x18cc2cc87f0811f 0x268c2b283591c2a))))) (q (q (q (q (w 0x21404488bd011e 0x11ec4d680770552 0x26e441f899712ce 0x3efa042c00112f2) (w 0x2d242be87e302c6 0x10946688ac703b6 0x265c4d184031c26 0x3252044c9b9107e)) (q (w 0xea047c2bb06fe 0x5a40718089010e 0x265c353854b002a 0x2d428a89b9107e) (w 0xec1ac88bc8077 0x133c0c98197011e 0x21443b82910a2a 0x25e40d8811706d6))) (q (q (w 0x134201dc0150002 0x19bc2f587090f36 0x275c35786b301f6 0x1fb43f589e1061e) (w 0x21e23d873f1c2a 0x21c45e850f02bd 0x253404288770076 0x4940918117135a)) (q (w 0x541b589b912ce 0x1744e0800112f2 0x11400e805b1372 0xee000897912ce) (w 0x1dc1dd8b991add 0xd74072405d88fa 0xb2c5cc800f1c62 0x27b2042c68f0a3a)))) (q (q (q (w 0x1c545008ac7059a 0x1abc42688410f26 0x25344e0851d0d1e 0x25e40928123135a) (w 0x17d406f40878002 0x1c2435988150822 0x7844f08af50df6 0xd14563880b1022)) (q (w 0x29bc30884251d9a 0x35c26786d31346 0x253428a85170a36 0x190c0928123135a) (w 0x44bc836b0dca 0x1a345458fda8113 0x43278ead132e 0x1c247c340bb8dca))) (q (q (w 0x1abc62d854f0d22 0x21043ac87eb1bbe 0xeec1068b99084a 0xdac04480bb1346) (w 0x48c4d6894d010e 0x44bc8967024a 0x11400e805b0076 0x16c03189b88077)) (q (w 0x18e01d80450d4e 0x24c56382cd0391 0x21043c987151402 0x147434786af109a) (w 0x21e0008979135a 0x2ad2044c4251fb5 0x202c2f984cd063a 0x3d6c2b080890efa)))))) (q (q (q (q (q (w 0xc4c1068fdb1546 0x21c4e081151346 0x18c00089790246 0x16c00e80450076) (w 0x7845e387b8803b 0x9cc3d28c1120ba 0x3ec11d403b899e 0x95445c81c905ca)) (q (w 0x2b44413835d1d16 0x27dc3c9871513ae 0x14743fb87eb0fe2 0x26b44a68e9d0596) (w 0x11ec0008979003a 0x288c4e089b9080a 0x9fa022c967002a 0x3a7455d87eb007e))) (q (q (w 0xd6c1c182a114e2 0x1a3c19883f90df2 0xcb44a680450d4e 0x152c0d8851d003a) (w 0x11ec00089791382 0xfe00a89671372 0x2c241cd82f51d71 0x1c1c0388cc70456)) (q (w 0x954227876d0392 0x280454f8827059a 0x1fbc3f887930ec6 0x147474e87f70fd6) (w 0x494091840508f6 0x26b44a689b9007e 0x25e44e08967003a 0xfe00a8a230002)))) (q (q (q (w 0xd6c1c2800f1345 0x464293848f00d2 0x6c44e0800112f2 0x25144cb400f802a) (w 0x34a44d187f700fa 0x3f64007887700ba 0x26b43768511117a 0x259c28e801d065a)) (q (w 0x44bc89c11446 0x1882007c03f002a 0x1fbc5008a9f192e 0x1dc23e8e9b0fd6) (w 0x3412022c51d0e22 0x1140d2870d0d7e 0x113c3b6881f0e96 0x26b438883f906be))) (q (q (w 0x2704347851d12ce 0x3a6c5138620808b 0x18e28e847d00ba 0x1a6307878d1f79) (w 0x63a03ec1e70751 0x2a405c817d03ce 0x18c43b82c7197e 0x113c40f80d90886)) (q (w 0x22f4022811700d2 0x1a3c19c8331066e 0xfc321800f137e 0x4dc4d68a230362) (w 0x27044b3801d002a 0x1d2007c00112f2 0x182c7a98061022e 0x540d8836b1b36))))) (q (q (q (q (w 0xcf452680151446 0xcb435e8a331836 0x259c00789bf003a 0x26fc5198c1b1916) (w 0x3c35e801d065a 0x39ec10382fa807f 0xaa42cc8bbf0f1e 0xee4784404580ee)) (q (w 0x11443b82910296 0x1b54668837f0d1a 0x25341ac86330da6 0xdac4dc81bd12ce) (w 0xce445e833100ea 0x26e423d801d007e 0x54165805b12ce 0x146c28b8515001e))) (q (q (w 0x8ba022c00112f2 0x1f043b1822d060e 0x18603b82a91ed2 0x18443b829101b1) (w 0x11408b8123099e 0x44bc8967135a 0xfc19c88bd037a 0x5402d89b9003a)) (q (w 0x2b42022c00f06d6 0x1fdc3f5879307a6 0x1af44b389ad1c2a 0x7401f8337001e) (w 0xb2c00089791372 0x81c0e44061808a 0x1dc154822f045a 0x1d6148835880c7)))) (q (q (q (w 0x1e4c3b1806310ee 0x45c0918e150fee 0x26b41b5804500c2 0x22f40de8331001e) (w 0x25e400e803f0672 0x26e44b3805b0002 0x145415e4045802a 0x21dc02e89a280c3)) (q (w 0x18461888c7053e 0x22f40de80451446 0x259c007803f0672 0xcb400a800112f2) (w 0x34305400f803a 0x26fc519833d149a 0x3a94411403f9382 0xaa400689971996))) (q (q (w 0x3c43b80458902 0x23c455406180b6 0xdac0d8815f06d2 0x5741274063812a) (w 0x14ac0538a51030a 0x6c403181491e12 0xfc19c88bd00c2 0x14744e081b106d6)) (q (w 0x5400089790a2a 0x26e4007801d065a 0x2a3c03f818280c3 0x1db438380191e12) (w 0x1d7c1368fbd1882 0x1df43c1878513b6 0xb2c0b681711cba 0x2bec43b80951026)))))))) (q (q (q (q (q (q (q (w 0xcd451189450fee 0x344cb801d065e 0x1844df8511117a 0x26b44dc800112f2) (w 0x2640078015129a 0x18457d8877012a 0x204c55a89a30fee 0xcd44dc89ad128a)) (q (w 0x25e4511800d132e 0x5428888bd065e 0x7400089bf001e 0x27041b5803e80c3) (w 0x3c00e832d00c2 0x3c2201fc0150362 0x2a3c05c84890376 0x1142808877106e))) (q (q (w 0x3c51181090a1e 0xce445e80151372 0x5201fc01d007e 0x2fdc4d140458362) (w 0x3df41b18e770cba 0xe0c0b0869f0542 0x7544cb80150682 0x268a030cfd9090e)) (q (w 0xd6c1b98f772066 0x7544cb8fd900c2 0xcb400789bf0dda 0x16c4e0803f003a) (w 0x26fc28888bd008a 0x178c7ad89a2808b 0x16c022833d0632 0xcb44df81d5132e)))) (q (q (q (w 0x11601f800f003a 0x18655a8c0d0405 0x3d4442d82051c79 0x190c03089a30c42) (w 0x432030c4430596 0x11042628d850802 0x3ac0c28a070d06 0x5447be815b0972)) (q (w 0x140441b8061022e 0x34084850f132e 0xcb44e08015037a 0x22f4353803f001e) (w 0x207c347851d0672 0x270402d8069089e 0x26b419b800112f2 0xf400e80450662))) (q (q (w 0xfc0228339117a 0x3fc16f400d803a 0x2dc0b281c6801f 0x74c0cb8193106e) (w 0x6cc5fe401d835e 0x26240b4800f007f 0x4152007c015001a 0x27447d802f005a)) (q (w 0x760f3860d003a 0x13cc074843d106d 0xc92016c1510326 0x1234060809d000e) (w 0xb41bb84f90aba 0x544282801d0482 0xfc2818f0f038a 0x5a47248997001e))))) (q (q (q (q (w 0x262428289bf002a 0x2444dc805b001a 0x19a003c00d1312 0x3cc265400f801a) (w 0x1e4c38a8ac71bbe 0x3924357884d1082 0x25e44d6894d0672 0x64347805b0002)) (q (w 0x262428289bf0122 0x7600a8f09001a 0x26e400e800f1381 0x3c3c2454007800e) (w 0x344c486f70a06 0x1e003800f802a 0x5472480e1132d 0x1c006898900b6))) (q (q (w 0x14144df40079372 0x141400389be802b 0x1e0068989117a 0xecc1e684451345) (w 0x4ba00ec9ad129a 0x1e0078007001a 0xb92006c3391585 0xf72007c2e11982)) (q (w 0x1ac456402d8242 0xbe45d88b51182 0x1ac01c81211115 0x22bc01b89588073) (w 0x25aa01bc97712fa 0x26ac4d389bd003e 0x401b802f0672 0x3201fc0070006)))) (q (q (q (w 0x25dc457895908f6 0x25ec01b851d0d1e 0x36444dd400d92fa 0x1c001851d007e) (w 0x270a01bc001001a 0xbc01b889f2056 0x1c0018001001a 0x11d402a8556806f)) (q (w 0x4e428e806b08f6 0x4fa01fc0070002 0x268444c8bbb01ee 0x4e428e8003007e) (w 0x413201fc0070002 0xbc01f819f0eea 0x1c00180010272 0xe43968d7c807f))) (q (q (w 0x257c4b2888b033e 0x4e4017803f0006 0xe600380030002 0x25ac01fd03d0615) (w 0xc01c89a7113e 0xe600380010272 0x1166be81211d45 0x256c02ac03f1301)) (q (w 0x409c8039090a 0x3201cc0070006 0x36457888d033e 0x227a01bc039006d) (w 0x413444c888b00d6 0x340178037033e 0xe400380030002 0x22c403681d6801b)))))) (q (q (q (q (q (w 0xe40068485131a 0xc34003400d800e 0x151c639400d801a 0x3434d80071e4a) (w 0xde0018054805f 0x269201cc0010e45 0x277a02ac8932056 0x484022813f1c5e)) (q (w 0x17ac01d404581ee 0xc2c6258ae1003e 0x225444e8339186a 0x11ec16586e1008a) (w 0xc3400180550776 0x294c0a6403b800e 0x1a34308830b0d5e 0x7c28a8d6b0da6))) (q (q (w 0x227419c86e106d6 0x67c18683dd0006 0xe41f8800d0076 0x245a006c007005e) (w 0xe400689bb2056 0x22d2006c007005e 0x44578003007e 0xc3443e401f800e)) (q (w 0x36003800d003e 0xc344ac902b1115 0x25a445680070002 0x25b2006c00d005e) (w 0x4242895b006e 0xc2a006c00d000e 0x35f439689db0406 0x405c00189a70242)))) (q (q (q (w 0xf74003401f8a3a 0xde1868894805f 0x291480b8a9b1689 0x2272017c007005e) (w 0x7c017403b861a 0x1c00f80a5000e 0x341f2828b0072 0x35140e4800e803f)) (q (w 0x1df41af835d1882 0x83454d8f93140a 0x1474522800f8596 0xf741458037202e) (w 0x341f2801f033e 0x7e003803907e2 0xbec4d2820d0615 0x1cb41ad89db1b56))) (q (q (w 0xb2c0908d7d13be 0x145407b80070006 0xf8c345402f814a 0x16e1868890808b) (w 0x201c3af80210455 0x25143c18d451882 0x15845d381e32046 0x28ac1f1820d00b6)) (q (w 0xdc01d8da30d36 0xf941ee828b0dc2 0xbc010c0070596 0x67c010402f87e2) (w 0x341f8801f005e 0x14741e4401f8072 0x8681583dd202e 0x2914817883f00b5))))) (q (q (q (q (w 0x1c14580212056 0x7c006833907ca 0x40bc459401f8072 0x22d45f0862f1182) (w 0x13a010c1210006 0x84185402f947e 0x22bc45d830d10fa 0x340038001003e)) (q (w 0x80c5098044803f 0x1cb453189db1422 0xb2c00189810e5e 0x16ec51c40218242) (w 0x40ec31783b312fe 0x48400189810616 0x484010814300be 0x12144b688b101ee))) (q (q (w 0x1c000800d003e 0x152c28281d6801b 0x257a00fc007001a 0x276c39a820318ca) (w 0x4846ef877d0f0a 0x13e28184f08043 0xc01c80f70041 0x7c1858339000e)) (q (w 0xc340094021800e 0x13e40294013800e 0x111476a851517b6 0x3e443854b001e) (w 0x1dbc29c836b0acd 0x203c2104053822e 0x80c3c5878f13c2 0x2914007901700a6)))) (q (q (q (w 0xc37a8339006e 0x1c8c186888b0776 0x4c00383dd0002 0x8448b800d0042) (w 0x1bd4022400f800e 0x39244c74013800e 0x8600186f51b46 0x8346ef812114fd)) (q (w 0x3dc01080458596 0x368c02d40218672 0x841ee86f514d6 0xa2c00380130072) (w 0x7c006800f07ca 0x22b46d188b2801f 0x22d4185903d14d6 0xc3443e86f50006))) (q (q (w 0x44578505117e 0x3c00688bb000e 0x3e1858006801b 0x3400185111349) (w 0x136c4b44013800e 0x409c800d0a22 0x7e0038003001e 0x7c010c5110075)) (q (w 0x3200fc007001a 0x2f844e140538a22 0x24b44cc406183ae 0x368c165820d0242) (w 0x4c02980610dc2 0x1c09c800f003e 0x1c00680210002 0xa2c01f89168027))))))) (q (q (q (q (q (q (w 0x4e400180131342 0x2a009c001000e 0x1fdc627401f8912 0x1cbc39687371a66) (w 0x51416580570992 0x3c94346802d0e2e 0x145428b851d134e 0xc23d899d1282)) (q (w 0x3392010c0790796 0x11ec010803f8242 0x4d402881fe8043 0x6540cb8a5102b6) (w 0x1b4c3518e13049e 0x269c1a8836b1e4a 0xc0d685150a3a 0x14e01680dc80a3))) (q (q (w 0x1fdc3f5871502a9 0x267402983311d3a 0x1ec4af40538006 0x15c0658e1480af) (w 0x21c40288053005a 0x3400080210346 0x4c4af899d026e 0x2bf2010c0070006)) (q (w 0x3b241768323023e 0xc843b48e7b0d56 0x3a4c70a83f10a2e 0x20ac3f88b87139e) (w 0x1c544f089d70136 0x1ee43db8af50f7a 0x1e458581810f82 0x4a2028c3bb08f6)))) (q (q (q (w 0x209c0f986af049e 0x8341018bc10f1e 0x1a8c36986110242 0x3c94370836b0d1a) (w 0x14428e896b0a2a 0x19bc257819080a7 0x3e407888410fd6 0x8340228ad115da)) (q (w 0x40ec4b082cb0242 0xcfa022c05300a2 0x19cc257880f0856 0x1e3c42087eb0cde) (w 0x8341018e7d15da 0x25841e082cb0242 0xcc402980511262 0x8481d8045066e))) (q (q (w 0xe4009800d000e 0x1e2c0204021801e 0x263c41f8ea5066e 0xc4ce83511b46) (w 0x22a022c51d0083 0x372c1c889a701da 0x20fc4c785bb0a1e 0x3a6a028c6a70006)) (q (w 0x1a3c5868abd0852 0x196c75287d880a7 0x1a422780530086 0x10401683370662) (w 0xc4ce894100a2 0x1cd40174041808a 0xbc3c8831e805f 0x36a017c3f10082))))) (q (q (q (q (w 0x1db439e870702ae 0x209c191832103e2 0x1e4453189e11c22 0xc7c264878b0f1e) (w 0xb2c090903b20fa 0x3b2419187068087 0x21243e4876d075a 0xcc43ad801b0e2a)) (q (w 0x3a9430b88071006 0x17940f1824d107e 0x145c2a680428037 0xe4017804102d2) (w 0xbe003800d0026 0x162c5a1842b00dd 0x21043f5880f157e 0x1e3c3378673095e))) (q (q (w 0xc7c5768e7d0f16 0xbc1658121041a 0x3c01c80210082 0xbe003800d0026) (w 0x372c2dd8a6b1321 0x10c5f089b48087 0x8402083f1005e 0x34009800f0072)) (q (w 0x40f44ad4021800e 0x652017c0031302 0x5ec6d180bd06ee 0xd6428783910d12) (w 0x10400d897e8083 0x24e435381691dc2 0xbc00189811306 0x105c22b401b8a2a)))) (q (q (q (w 0x1e4c18f40418466 0xc4c0897510b6 0x25b401780410036 0x4c00680010042) (w 0x268200dc00f000e 0x26845dd80032076 0x44bb80070006 0x6e007801b0166)) (q (w 0x384c5124021948a 0xdac36982cb1896 0xc4498515035a 0x1d442e402f8dc2) (w 0xb2c625805d022e 0x1ac44f836b035a 0x224c035889f005e 0x1c8c006888b0006))) (q (q (w 0x84000801b090a 0xbe003830d000e 0x405c8178a6b00b5 0x1182020c3dd0a3a) (w 0x405c10e82970766 0xf74535805b205e 0x1c8c010802f0082 0x4c00d8001090a)) (q (w 0x1c00d8917000e 0x4c283800c8027 0x4e28f846a801b 0x275c018832b15a1) (w 0x1e34365401b8a3a 0x37b431683548043 0xe2c396402f8a1a 0xb45598b4701f2)))))) (q (q (q (q (q (w 0x190c0038003133a 0x14741f8800f001a 0xe4007903d0072 0x40f4288904c8083) (w 0xb1c5714043826e 0x21c4379856b020e 0x66c28e8643005a 0x10402184db0346)) (q (w 0x1c0018039001a 0xe4007903d001e 0x3432180070786 0xc28289808083) (w 0x3c01c903d000e 0xfac28388b48087 0x1e44c0802d0596 0x104021c04309b6))) (q (q (w 0x3c00380030072 0x13c45d4800a8083 0x102022c50309f2 0xf0c01c800f207a) (w 0x1060068643000e 0xc2868edd005d 0x263c008800a805f 0x322c29f81db1eca)) (q (w 0x3cf42ef835b1fb6 0x276c1a281551cc2 0x34397872d14c6 0xb44d3899d001e) (w 0xb2c02083510072 0x342008c0070006 0x2c05b80ab0936 0x322c1b5853f03fe)))) (q (q (q (w 0x21c40cd82c70e56 0x22d40088fb1168e 0xd4401784db00aa 0x1c00189a7005a) (w 0x1040078137001a 0x3efc4aa40118072 0x40f4008402d8016 0xe4021800f0072)) (q (w 0x40f400780070006 0x190c1e1800f0072 0x30ea008c007001a 0x39dc12f835d06be) (w 0x29bc02e8f5b2122 0xeec01b800d0c86 0x1c8c28e800707ba 0x31a017c0010022))) (q (q (w 0x17e40e7866b1526 0xb1c2da86f30006 0x73c2544039836a 0x1edc01c803b010a) (w 0x1745cc811710ba 0x16c2da82cb1896 0x190c00186f3005e 0xf741dd854b001a)) (q (w 0x1c8c00390170a3a 0x1c18680010022 0x1fcc02d402f801e 0x304433d8071005a) (w 0x221c28a82731e4a 0x83401b80010e46 0x2c213801107ba 0x1c36e836b0a7e))))) (q (q (q (q (w 0x1152016c00d1916 0x29bc563805b03b6 0x21743be88c7065a 0x2c016805d1732) (w 0x312c645836b0a7e 0xeec00686dd0596 0x4391800707ba 0x1c017830d0022)) (q (w 0x3afc0064001801e 0x112000c001000e 0x1c007c6f10372 0x440008485001a) (w 0x186428f86c28003 0x3628a8dc4800f 0x8e43e3899307e5 0xb637389ae8023))) (q (q (w 0x1dca017cdc5002d 0x20946098c191cde 0xe62868354806f 0x7a01dc5431fa1) (w 0x311400b401f892a 0x10e02781d88083 0x6d416383810081 0x6e402140418942)) (q (w 0x13e0008300808b 0x12d41d7845d005d 0x429689be805f 0x14e089843680a3) (w 0x138202ac0010189 0x18c433383610f32 0x124422881f7038e 0x295c01c867b0962)))) (q (q (q (w 0x1bb405788510976 0x413084b50bf2 0x23bc500812c80af 0x16e44481990eb2) (w 0x180c0998c2d09c1 0x425a86830756 0xbcc07681c080bb 0x16c0ed857500ba)) (q (w 0xa9c3df83b3077e 0x26b413083d7041a 0x6043098403129a 0x144445e807908f6) (w 0x262402b89b91346 0x226c01589670a0a 0x40288055009e 0x226c28289891856))) (q (q (w 0x65202dc051009e 0x59c05f8877036a 0xe40f381c700b2 0x30b416a856d09fe) (w 0x15d430182f3005e 0x2624015896704c2 0x445e85650a0a 0x1e647078fd8805f)) (q (w 0x425a802f03f6 0x3f14006894e805f 0xbc07681050226 0x15c4dc84b50a22) (w 0x14144c4802b12ce 0x262402d8c2b0002 0x154027889b0a0a 0xf444e0400d80a2))))))))) (q (q (q (q (q (q (q (w 0x14b40288057001a 0x3b45af400d8002 0x14740cf845115fe 0x270445e867b0cfa) (w 0x144425d8a570046 0x17e437680af212e 0x2624130802b12ce 0xfa011c0010a0a)) (q (w 0x268a017c47b0a3a 0x306c6cd8f53207a 0xbc51989c1149a 0x26e428888bd033e) (w 0x14144c480550046 0xac4b3897904c2 0x34027889b137e 0x36000852d0002))) (q (q (w 0xbca011c3011135 0x249201fc2c903b6 0x4011405185ae 0x40fd8b488047) (w 0x4ac080823080af 0x7c2a380b90522 0xdac0df850101b2 0x81c5f340598002)) (q (w 0x14a02dc2fd05f2 0x1e6451640538002 0x1e64226405d9382 0x152c1ad8a1b0a66) (w 0x18e23f8cdc80c3 0x2362034c8cf01b1 0x3d8c43b82c70a1e 0x640128af5002e)))) (q (q (q (w 0xfc409d80fd0ec2 0xf8410685071312 0x408e88bd0a02 0x94c6098ddc8033) (w 0xb24116882505ee 0xbcc4ed875f0fee 0x76c39687330e6e 0xfc40098199028e)) (q (w 0x4347820d00f2 0xec3bf81e68027 0x21dc06c80b9091e 0x45c00c80130346) (w 0x6b41448111135a 0x445e85071312 0xbec01f88888027 0x1cb439989db0ebe))) (q (q (w 0x1f200cc001041a 0x123c3bf8d1b0f32 0x143c06c8c2d0172 0x644908877058e) (w 0x262408881ad0026 0x445e82890a0e 0x268a009c8bd039a 0x342b4801300d2)) (q (w 0x8c45e896700aa 0xa62009c0010056 0x1be415081ad18aa 0x1af434783d70c26) (w 0x83414480790d4e 0x1a0c17940198002 0x27042ca81fb1692 0x342c184030032))))) (q (q (q (q (w 0x2624088896700aa 0x26e401580230a0e 0x445e82890026 0x6140c581ec8033) (w 0x1e6424887b10c1a 0x6b406c850f1c1e 0x12d435386bd0df2 0x141c009800d0222)) (q (w 0x268c2b288bd0512 0x3f2a009c0010032 0x7ec17980d90cfe 0x27041b585950a8a) (w 0xa2400c89a30026 0x4e00088bd0222 0x28fc4128c211665 0x2e5c09d89470ec2))) (q (q (w 0x67c03c83f1028e 0xab200cc001041a 0xdc129847d0ef2 0x39c444822d0ab2) (w 0x29a4500875f0fee 0xfc439687330e6e 0xde106819f00f2 0x1e401b80190289)) (q (w 0x19ec27d4019833e 0xdd429f800b1f7e 0x1b941b58c8b1462 0x26e400c89c10002) (w 0x8c00989ad0ad2 0x402a802b12ce 0x1d8c3a881ee8033 0x1fdc1df802511de)))) (q (q (q (w 0x2b9458e8b29126e 0x15a4106801908f6 0x1544b3807907e2 0x4c011819f0056) (w 0x14ec36a40198002 0xe3c31382930d42 0xabc0288016804b 0x14f43cc8dc509c2)) (q (w 0x12d42d0838f00ae 0x1f4a01bc0010aca 0x1cdc5008b3b000e 0x1fdc3f580ef01ea) (w 0x26e45728b1d0382 0x1e41f8868f006e 0x67c015805512ce 0x268c009800d0046))) (q (q (w 0x1e00089790032 0x1cdc0a281170825 0x2b9458e87f70766 0x1c4e080251372) (w 0x1e40cf80191346 0x8c02a802b12ce 0x1e00089790026 0x1842cd8dd31371)) (q (w 0x17410685830d1e 0x14c0158055001a 0x44bc80071312 0x268c5c18bfc8027) (w 0x12d400389890026 0xf6c2ce400792f2 0xfa2009c09f009a 0xd443b82c7091e)))))) (q (q (q (q (q (w 0x270200cc1210a3a 0x4c00c80258c9e 0x15942d0862900ae 0x259c02a903d1346) (w 0x131c28785010016 0xac0118137000e 0xb7460240138002 0x66c144867d0706)) (q (w 0x1be401a810f06b6 0x1af428e856b005e 0x44409080790d4e 0xac4b3847b0a96) (w 0x8c00680131372 0xde0008055000e 0x18dc5bc815b0755 0x2c417982db0aee))) (q (q (w 0xdac36a867f056a 0x18cc6cd8289035a 0x2c00980371382 0x268c2b2850f0a02) (w 0x1540118007207a 0x4088802b12ce 0x67c5654013825e 0x9ec3148bfc806f)) (q (w 0x159439689db13ae 0x22f42d080371312 0x15481e89a30026 0x8c003802b12ce) (w 0xe24293403b8002 0xec81c88770946 0xdc4c486f70242 0x22f42d082a503ce)))) (q (q (q (w 0x1c81e89a30026 0x8c02a802b12ce 0xdc4c485030002 0x268c00988bd0b42) (w 0xac4b38055207a 0x940008023000e 0x1c81e89a3098e 0xac4b380550046)) (q (w 0x67c01740258002 0xde0ce8062805f 0xfc43b9852500b5 0x18347428c248077) (w 0x405401d8251054e 0x11cc4ed89d70caa 0x4840a28cdd0e5a 0x2adc1cb80791de6))) (q (q (w 0x10bc107403f8aca 0x3952026c5eb08e6 0x276c4eb8677202a 0x395c38c405187e2) (w 0x21043ac87b70d66 0x5bc0b8804d00a2 0x3bcc09080ef01ea 0x11cc01d404d80f2)) (q (w 0x19543de9015112e 0x1ccc15389db13ae 0x1346328ca90e5a 0x13603c8ef30242) (w 0x9a44a780051251 0x1ec46fe860d0aea 0xfc02681db0af6 0x2adc1cb803710ee))))) (q (q (q (q (w 0x131c4d686a700ae 0x1af481e89a30aca 0x140c78781211436 0x34017898900f2) (w 0x4c45e80251372 0x1540158967000e 0xa2002c0010046 0x93c05a8ddd04a2)) (q (w 0xb2416a894f05f2 0xebc2bb82f30aea 0x286c77989ad07e2 0x275c80a89db000a) (w 0x11a41c484730e5a 0x103c43b812100f2 0x1ccc3af87bd104e 0x26e401789890a06))) (q (q (w 0x1c00988bd004a 0x8c02a802b12ce 0xa8401440058002 0x76c0fb8c250053) (w 0x2c05c847905e6 0x11a41d9838909f2 0x40f44d18cdd07e6 0xbc4c485031436)) (q (w 0x1cb44ed8013117a 0x26e4413840f10ee 0x1ccc3af87bd004a 0x48402a8079028a) (w 0xac4b38023000e 0x25c32540378002 0xecc23386110d8a 0x1a3c1f887171d26)))) (q (q (q (w 0x1ccc413872d1402 0x32a201fc079028a 0x3d4013803b054e 0x11cc1f3823909ae) (w 0x3c2c00580b9007e 0x103c43b803709f2 0x1d7c3de8827202a 0x1cb439989db13ae)) (q (w 0x26b41f88569028a 0x140c7878ef30242 0x34017898900f2 0x4c45e80251372) (w 0x1540158967000e 0x50a013c0010046 0x275c4158677072a 0x2bd454f87930e6e))) (q (q (w 0x4843e087b90f6e 0x192a01bc0791de6 0xe842f586b3141a 0x3d40b886fb0f4e) (w 0x32dc853403f81de 0x275c5008827202a 0xfc632872d0e66 0x2c05c84670c22)) (q (w 0xecc1de84f91e16 0x4841f888971922 0x3c3c03c8ef3008e 0x13aa01fc19d10ee) (w 0x5ac00890150fb6 0x8ba008c0ef01ea 0x40ed81f70052 0x183413480d08053))))))) (q (q (q (q (q (q (w 0x2e4014857f0f62 0x143af84f90016 0x11cc0088c650e66 0x21dc01b803f08d2) (w 0x15a42818027033a 0x15944d683f10d4e 0x2624779903d1346 0x26e403c802f1436)) (q (w 0x22f402a800d004a 0x1c4b381210026 0x1600080230056 0x29dc169839b0075) (w 0x1b04430400ba02a 0x39ec2f7839b0c96 0x3a4c005835d1bba 0x3bcc02383f1112e))) (q (q (w 0x2e090901500f2 0xd6c0f3825100b5 0x99c3b9804b032e 0x3c3c005846908e6) (w 0x103c43b80b50a06 0x1d7c3de8827202a 0x1ccc4ed89d71402 0x44c632894f0e5a)) (q (w 0x286c00280ed020a 0xfc4779802f1312 0x944dc8079135a 0x4c45e8055001a) (w 0xac00389670242 0x1372002c0010046 0x262437385d90a06 0x51439b87f715ca)))) (q (q (q (w 0x26e481e89a300f2 0x259c0908055004a 0x2704011802b000e 0x19a003c001000a) (w 0x144e08007033e 0x160118013117a 0x2e5c03289511ba1 0x1e0cf8b33056e)) (q (w 0x14005c0010a59 0x363ab8fb0800b 0x46041808d002d 0xbca009c0010691) (w 0x408840258002 0xa60008104804f 0x982015c0010225 0x40fa402f8002))) (q (q (w 0xfe0008356806f 0x38ca026c00107f5 0x423c40518002 0x15e000834c80a7) (w 0xb6202dc0010ae9 0x4144405d8002 0x18e000834680c3 0x92000c0010519)) (q (w 0x41044bc402583b6 0xa9c151876c80cf 0x1ae005889a80d3 0x2b2036c00b1345) (w 0xbf45f283b30c22 0x1be4ed8a01169a 0xa6014802b002d 0xae19d8333089d))))) (q (q (q (q (w 0x226c4c4805100a9 0x1c60058005009e 0x5c05382b30395 0x265a00bc1ab0206) (w 0x1fac5994075800a 0x144445e89a30036 0x226c090851d137e 0xa0c43b401b809e)) (q (w 0x1cb47d889bf005e 0x48400d85ab0caa 0x154027889b0a3a 0x6e03883e50516) (w 0x1cb4293835b1c09 0x67c01a8b4710ee 0x1bb428888bd12ce 0x48428e89bf005e))) (q (q (w 0x1544dc804f1136 0x3a3a00dc0710036 0x341457483150676 0x35d46a789e915f2) (w 0x1de347851d033e 0x35d45978ed313cd 0xfc4347851d13d2 0x29ec053820080f7)) (q (w 0x10405c8cbf00b6 0x1ec0d18877058e 0xfe43bd80d90886 0x1840d685010a3a) (w 0x26b44cb8077117a 0x10600283f10242 0x5c025817d140d 0x2e465f8019091e)))) (q (q (q (w 0xd443b82c701b2 0x14040208967009a 0x1dc45e81ad00c2 0x26b44cb89b906b6) (w 0xfc4011812107f2 0x15400d80710a3a 0x79200bc00b000a 0x19cc2f487b300d2)) (q (w 0xd7c10583c70f6a 0x177426982cd1ac2 0x280442780311cfa 0x4845f0851d13ae) (w 0x19246ba8b4507e2 0x30a40cf81210a3a 0x56200cc9ad07ca 0x268c00c8967046e))) (q (q (w 0x5c3218be1137e 0x13c44d807500aa 0x66005800500e2 0x18c0ae80330401) (w 0x1840138383049e 0x1dc42f8057117a 0xd6c03a89ad10ee 0xfc402a856b190e)) (q (w 0x1af437c851d0242 0x6401186430d4e 0x2c0028071002e 0x262200bc00b1312) (w 0x2c4cb40198016 0x32400b401b800a 0xc6027806a804f 0x2e0c01484f9180d)))))) (q (q (q (q (q (w 0x1425a85331b8a 0xd62cd80168067 0xd400b800f12f1 0xd400589b8806b) (w 0xb4c3088020806b 0x1ac42f185f311ce 0x51443b80f502e2 0x2104396903918ca)) (q (w 0x1a3c09089ad1c0a 0xd400d8505137e 0x259c03c8507117a 0x5c0dc86f70086) (w 0x7a2010c0550046 0xec38486750be6 0x276c2088c0f05f2 0x1cb410587ff0146))) (q (q (w 0x67481c82770e5e 0x9aa01dc0790242 0xb1c5fe8cbf0c52 0x148401d88770946) (w 0x6c2a580210a46 0x14144df894d135a 0x268c28388bd12ce 0x6e437b804300ce)) (q (w 0x131c0118055002e 0x3772010c005006a 0x12bc1da80a30142 0x27d44e9872f0ce6) (w 0xd4090819d2072 0x342201dc0790036 0x149c01b862b04d6 0x6e437b84a3058e)))) (q (q (q (w 0x135452c4041800a 0x14844f080a30ebe 0xec39787330a46 0xd7402088772072) (w 0x268c010835b06be 0x259c03388bd00f2 0x15426380430a0e 0x8c090894d135a)) (q (w 0x26fc34786f7006a 0x5c0dc801b0a0a 0x2c4dc8017001e 0x9c01980168043) (w 0x5c0058014804f 0x9e013806c8067 0x17943098bb11a81 0x15401380358042))) (q (q (w 0x6e39180330036 0x6dc05c8c6b0021 0x140c787850b20c2 0x5c010864309f2) (w 0xee5e28020804f 0x119c589861119d5 0xe8c787850b017a 0x844cb8643072e)) (q (w 0x106002801709f2 0x124025855b032d 0x5c0218041080e 0x10601088770552) (w 0xee01085e50075 0x3aaa020c3d50081 0x1e4c3b18053004a 0x142c00e8d41109a))))) (q (q (q (q (w 0x13e402080290a06 0x21dc154803b08d2 0xddc1bf837d004e 0x48401086430086) (w 0x265c00b85070036 0x21046a0401d800a 0x11cc50740258042 0x1a41228c52804f)) (q (w 0x9c20887730056 0x195480a835d0d82 0x3bcc01289d700de 0x259c11b804700f2) (w 0x1794090868f0c86 0x26b401a89a30042 0xfc44cb80550036 0x7400280230066))) (q (q (w 0x152c28388bd1436 0x5c02a80351346 0x140118033132e 0x380402284088037) (w 0xc02a80210c86 0x1400b801b0dea 0xfc1c98038802f 0x3b2479e401b8db2)) (q (w 0xb4200ecf830d66 0x5c10682fd1a3a 0xf0c011402180aa 0x5c1e189c0804b) (w 0x6d45bd8036804f 0x140284029918e 0x1284014402b80aa 0x3ec40a2887700be)))) (q (q (q (w 0xf445e819f0242 0x15401280271b4e 0x9642f98b648053 0x4544d185610042) (w 0x276c534801b137e 0xa4397872d0ffe 0x26b4012802b0242 0x1540138da7132e)) (q (w 0x2622010c28b000a 0x8601380210832 0x84012c3c312cd 0x1b8c6d380808043) (w 0x842a580270516 0xc4e04021804a 0x13c44f80511ce6 0x5c002898d07ca))) (w 0x12c02100aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,9445881515601169227991),(1,2040039),(2,229),(3,58491711169031809867262145436896698393),(4,1153061707843354796),(5,249),(6,4169401057653721079825),(7,16712081633),(8,110510717673609),(9,1548461),(10,16644841596),(11,127),(12,1835104),(13,17114833137),(14,7708083210297767209715777971396630),(15,119860794826897),(16,917576),(17,2031640),(18,17047486576),(21,6510264345),(22,17114710241),(23,2072765),(24,24),(30,17114734749),(38,15302459539),(40,1026874047126118425),(42,40),(43,1153025969822630033),(44,9408803358423584538769),(45,12617810067),(46,17114833132),(50,10330568516987066195975),(51,9150548940838270214169),(57,9408924968811555815614),(102,1148554259522461792),(107,9150670555070237237335),(108,1687709),(283,9150666052578913615913),(287,1148544363917926534),(328,9408771827179080302737),(444,1148555359906676897),(504,67),(516,8855486620552901754921),(627,1153054010859249824),(671,140754602909886),(900,1842008532686258180),(1043,3481969),(1071,10804756496),(1164,1878069771338817572),(1257,28412966809682178847457288),(1261,3383607),(1264,3416445),(1293,16644317280),(1302,17114521750),(1305,17248010364),(1338,13577312604388260651025),(1414,123314603042287727034376258),(1477,1071983720074371111),(1533,3023129),(1546,77380587633869427754631340),(1549,9445881522749135503548),(1566,10367579136663048814640),(1607,3468379719917845553172),(1628,9298167939327006572692),(1637,13577366650332836921392),(1640,1148548762098712766),(1686,4612172460519565484064),(1706,170159960956095204863065969667191207075865),(1741,140204377366732),(1759,122060220809351),(1806,131957302001805),(1846,1071984270166999175),(1878,9445881521099398504638),(2008,10330613578272711319569),(2044,1153061709319962814),(2076,10330505459994743455761),(2078,463918595274252313),(2083,1261025489527685125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2742652 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3b44e98b8b191d 0x19ec33e8cb9033e 0x35c756853f117a 0x1b941b5803d0c4e) (w 0x131c03381211346 0x2c02a801b0056 0x6402a807907ca 0x6601280210062)) (q (w 0x1402a903d00a1 0x9631980d88037 0x6c4d080031371 0x644c380210062) (w 0x140c0c480728033 0x6e3718a2d09ce 0x5c00c800f1381 0x2c03389a2801f))) (q (q (w 0xb2013c05507ca 0x3c00d80270c4e 0x3e01880190042 0xc36f84090d15) (w 0x26f44dc8055000a 0x841f28019001e 0x1444c44003802e 0xde2007c055000a)) (q (w 0x33c06a846308ca 0x3443b801f0022 0x3874137826900b6 0x17434d8c1b182a) (w 0x28cc4df84ff005e 0x3c4e0898912ce 0x1401180030c86 0x29d2006c01700aa)))) (q (q (q (w 0x4602a8fb117f6 0x270426380591179 0x4443b813712ce 0xc01189970bca) (w 0x332a00cc017000a 0x24644138b0d044e 0x3bc3f687f10e12 0x1948238141000e)) (q (w 0x17940cf8d2d028a 0x276c00e400780aa 0x1c397872d13c2 0x265c2f281210032) (w 0xfc40078989135a 0x5c00680230006 0x3fe44df4007800a 0x3600b89c11466))) (q (q (w 0xa446688e6d0269 0x143c06c80251b36 0x4445e887710be 0xdac00685e51aaa) (w 0x26b44cb80671346 0x131c02689c11312 0x8c09b83f1001e 0x190c00383e5046e)) (q (w 0x5c00280550006 0x46df823e800f 0x63738531096a 0x1c4e0854b0199) (w 0x30f481c400d802e 0xe0c43b82a108fe 0x24308801300ae 0x286c29c802d06d6))))) (q (w 0x1b9c2a580270242 0x22f400a89970bca 0x25e400689670a0e 0x190c00389c10002) (w 0x1400b80230006 0x16 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  intro h27 h28 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h110 h122 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,Z932,Z1860,Z2795⟩,⟨⟨Z173,Z3921,Z173,Z173⟩,(R u21 Z1140 21),Z2031,(R u121 Z2942 121)⟩,⟨⟨Z491,Z4022,Z491,Z491⟩,(R u96 (R u92 Z1432 92) 96),(R u110 (R u106 Z2362 106) 110),Z3321⟩,⟨⟨(R u110 Z715 110),Z4134,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u96 (R u92 Z1651 92) 96),(R Z2593 u122 122),Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u101 Z1898 101),Z2829⟩,⟨⟨Z261,Z3941,Z261,Z261⟩,Z1182,Z2056,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z522 27),Z4042,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1470,Z2394,Z3399⟩,⟨⟨Z792,Z4150,Z792,Z792⟩,(R Z1737 u42 42),Z2674,Z3611⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z2858⟩,⟨⟨(R Z349 u69 69),Z3960,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1225 96),(R u110 (R u106 Z2150 106) 110),Z3231⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4089,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u96 Z1527 96),Z2425,Z3452⟩,⟨⟨(R u96 Z819 96),(R Z4166 u60 60),(R u96 Z819 96),(R u96 Z819 96)⟩,Z1782,Z2690,Z3660⟩⟩,⟨⟨⟨Z146,Z3899,Z146,Z146⟩,Z1102,(R u101 Z1998 101),Z2906⟩,⟨⟨(R u65 Z440 65),Z4003,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2222 u123 123),(R u96 Z3297 96)⟩,⟨⟨(R u79 Z656 79),Z4108,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1577 u15 15) u32 32),(R u57 Z2490 57),Z3514⟩,⟨Z897,Z1814,(R u101 (R u85 Z2746 85) 101),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,Z1867,Z2800⟩,⟨⟨Z178,Z3927,Z178,Z178⟩,(R u21 Z1144 21),Z2044,(R u92 Z3096 92)⟩,⟨⟨(R u106 Z498 106),Z4027,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u96 (R u92 Z1437 92) 96),(R u110 Z2369 110),Z3327⟩,⟨⟨(R u79 Z756 79),(R Z4138 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1906 37),Z2838⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,Z1201,Z2060,Z3167⟩,⟨⟨Z542,Z4046,Z542,Z542⟩,(R u85 Z1493 85),Z2409,Z3412⟩,⟨⟨(R u79 Z804 79),Z4154,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u106 Z1753 106),Z2678,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R u37 Z1970 37),Z2875⟩,⟨⟨Z386,Z3984,Z386,Z386⟩,Z1235,Z2181,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u92 Z594 92),Z4095,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u96 Z1537 96),Z2429,Z3472⟩,⟨Z830,Z1791,Z2696,Z3666⟩⟩,⟨⟨⟨Z151,Z3905,Z151,Z151⟩,(R u85 Z1106 85),Z2011,Z2910⟩,⟨⟨(R u65 Z450 65),Z4008,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2296 37),Z3301⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,(R u96 Z1588 96),Z2541,Z3521⟩,⟨Z902,Z1822,Z2766,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z954 27),(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨Z183,Z3932,Z183,Z183⟩,(R u85 Z1159 85),Z2048,(R u57 Z3111 57)⟩,⟨⟨(R u106 Z504 106),(R Z4031 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 (R Z1444 u91 91) 92),(R u110 (R u106 Z2374 106) 110),Z3335⟩,⟨⟨(R u79 Z772 79),Z4142,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2626,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1020 92),(R u101 Z1932 101),Z2842⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1216 96),(R u57 Z2080 57),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u79 Z551 79),Z4079,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1507,Z2414,Z3434⟩,⟨⟨(R u96 (R u79 Z809 79) 96),Z4158,(R u96 (R u79 Z809 79) 96),(R u96 (R u79 Z809 79) 96)⟩,Z1761,Z2682,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z1983,(R Z2883 u64 64)⟩,⟨⟨Z403,Z3993,Z403,Z403⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2191 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨(R Z613 u108 108),Z4099,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 Z1541 96),(R (R Z2457 u44 44) u46 46),Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),Z1799,Z2700,Z3677⟩⟩,⟨⟨⟨Z157,Z3911,Z157,Z157⟩,(R u85 Z1110 85),Z2022,(R u57 Z2925 57)⟩,⟨⟨Z462,(R Z4012 u60 60),Z462,Z462⟩,(R u92 Z1328 92),(R u110 (R u101 Z2310 101) 110),Z3307⟩,⟨⟨Z683,Z4126,Z683,Z683⟩,(R u96 (R u92 Z1633 92) 96),(R (R Z2565 u52 52) u58 58),Z3528⟩,⟨Z922,(R Z1841 u52 52),Z2770,Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z981,(R u101 Z1892 101),Z2814⟩,⟨⟨Z187,Z3936,Z187,Z187⟩,(R u85 Z1169 85),Z2052,(R u57 Z3124 57)⟩,⟨⟨(R u27 Z515 27),Z4037,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u21 Z1456 21),Z2385,Z3351⟩,⟨⟨(R u79 Z776 79),Z4146,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1724,(R Z2642 u123 123),Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1050 21),(R u110 (R u101 Z1936 101) 110),Z2852⟩,⟨⟨(R u79 Z335 79),Z3956,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1220,(R u121 (R u106 Z2100 106) 121),(R u110 Z3204 110)⟩,⟨⟨Z566,Z4085,Z566,Z566⟩,Z1519,(R u79 Z2418 79),Z3445⟩,⟨⟨(R u96 (R u79 Z813 79) 96),(R Z4162 u60 60),(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,Z1772,Z2686,Z3653⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2889⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),(R (R Z2217 u108 108) u123 123),Z3292⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4104,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1551,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3508⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R u37 (R u21 Z2720 21) 37),Z3718⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,Z1129,Z2026,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4016,Z473,Z473⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u110 (R u106 Z2356 106) 110),Z3311⟩,⟨⟨Z698,(R Z4130 u60 60),Z698,Z698⟩,(R u96 Z1642 96),(R Z2588 u122 122),Z3550⟩,⟨Z928,Z1847,Z2790,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,Z1863,Z2796⟩,⟨⟨Z174,Z3922,Z174,Z174⟩,(R u21 Z1141 21),Z2034,(R u121 Z2943 121)⟩,⟨⟨(R u106 Z492 106),Z4024,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u96 (R u92 Z1433 92) 96),(R u110 (R u106 Z2366 106) 110),Z3322⟩,⟨⟨(R u110 Z717 110),Z4135,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u96 Z1656 96),Z2594,Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u101 Z1901 101),Z2830⟩,⟨⟨Z262,Z3942,Z262,Z262⟩,Z1189,Z2057,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z528 27),Z4043,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1475 85),Z2399,Z3401⟩,⟨⟨Z795,(R Z4151 u60 60),Z795,Z795⟩,(R u106 Z1749 106),Z2675,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),Z1958,Z2859⟩,⟨⟨Z353,Z3981,Z353,Z353⟩,(R u96 Z1226 96),(R u110 (R u106 Z2161 106) 110),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4090,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u96 Z1529 96),(R u79 Z2426 79),Z3456⟩,⟨⟨(R u96 Z820 96),Z4167,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1785,Z2691,Z3661⟩⟩,⟨⟨⟨Z148,Z3900,Z148,Z148⟩,(R u85 Z1103 85),(R u101 Z1999 101),Z2907⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3298⟩,⟨⟨(R u79 Z657 79),Z4109,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u96 (R u79 Z1582 79) 96),Z2511,Z3515⟩,⟨Z898,Z1817,Z2753,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z944 27),(R Z1868 u108 108),Z2802⟩,⟨⟨Z179,Z3928,Z179,Z179⟩,Z1154,Z2045,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z500 106),Z4028,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u96 (R u92 Z1438 92) 96),(R u110 Z2370 110),Z3328⟩,⟨⟨(R u79 Z762 79),Z4139,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u52 52) u59 59),Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1908 37),Z2839⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,(R Z1203 u32 32),Z2061,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z543 79),(R Z4047 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1496,Z2411,Z3417⟩,⟨⟨(R u79 Z805 79),Z4155,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1754,Z2679,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),(R u37 Z1971 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z400,Z3990,Z400,Z400⟩,(R u57 (R u27 Z1239 27) 57),Z2183,(R Z3237 u59 59)⟩,⟨⟨(R u92 Z599 92),Z4096,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u96 Z1538 96),Z2435,Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,Z2697,Z3668⟩⟩,⟨⟨⟨Z153,Z3906,Z153,Z153⟩,(R u85 Z1107 85),Z2016,Z2911⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,(R u92 Z1316 92),(R Z2299 u46 46),(R u96 Z3303 96)⟩,⟨⟨Z672,Z4113,Z672,Z672⟩,(R u96 (R u79 Z1589 79) 96),Z2560,Z3522⟩,⟨Z903,Z1831,Z2767,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z956 27),(R u101 Z1889 101),Z2811⟩,⟨⟨Z184,Z3933,Z184,Z184⟩,(R u85 Z1166 85),Z2049,(R u57 Z3112 57)⟩,⟨⟨(R u106 Z505 106),Z4032,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1447,(R u110 Z2379 110),Z3337⟩,⟨⟨(R u79 Z773 79),Z4143,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2630,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,(R u110 (R u101 Z1933 101) 110),Z2849⟩,⟨⟨Z300,Z3953,Z300,Z300⟩,(R u96 Z1217 96),(R u57 Z2083 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4080,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1510,(R u79 Z2415 79),Z3436⟩,⟨⟨(R u79 Z810 79),Z4159,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1765,Z2683,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z404,Z3994,Z404,Z404⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2193 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,(R u96 Z1542 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),Z1800,(R u37 (R u21 Z2710 21) 37),Z3680⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,(R u85 Z1111 85),Z2023,(R u57 Z2926 57)⟩,⟨⟨Z465,Z4013,Z465,Z465⟩,(R Z1339 u122 122),(R u110 (R u101 Z2311 101) 110),(R u96 Z3308 96)⟩,⟨⟨Z688,Z4127,Z688,Z688⟩,(R u96 (R u92 Z1637 92) 96),(R Z2566 u58 58),Z3540⟩,⟨Z924,(R (R Z1842 u44 44) u52 52),Z2771,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z983 u91 91),(R u101 Z1894 101),Z2815⟩,⟨⟨Z188,(R Z3937 u60 60),Z188,Z188⟩,(R u85 Z1170 85),Z2053,(R u121 Z3132 121)⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,(R u21 Z1461 21),Z2387,Z3353⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1725,(R Z2644 u123 123),Z3602⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z2854⟩,⟨⟨(R u79 Z343 79),Z3957,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1222 96),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨⟨Z567,Z4086,Z567,Z567⟩,Z1520,Z2420,Z3446⟩,⟨⟨Z814,Z4163,Z814,Z814⟩,Z1773,Z2687,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z2893⟩,⟨⟨Z429,Z4000,Z429,Z429⟩,(R Z1282 u91 91),(R (R Z2219 u108 108) u123 123),(R u96 Z3294 96)⟩,⟨⟨(R u79 Z645 79),Z4105,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1553,(R u110 Z2464 110),Z3509⟩,⟨Z883,Z1810,(R u101 (R u85 Z2736 85) 101),Z3719⟩⟩,⟨⟨⟨Z163,Z3917,Z163,Z163⟩,(R u21 Z1130 21),Z2028,(R u121 Z2939 121)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u110 Z2358 110),Z3317⟩,⟨⟨(R u110 Z704 110),Z4131,(R u110 Z704 110),(R u110 Z704 110)⟩,(R u96 (R u92 Z1643 92) 96),(R Z2589 u122 122),Z3551⟩,⟨Z929,Z1850,Z2791,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R Z1865 u108 108),Z2797⟩,⟨⟨Z176,Z3923,Z176,Z176⟩,(R u21 Z1142 21),Z2042,(R u121 Z2944 121)⟩,⟨⟨(R u106 Z495 106),Z4025,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1435 92),(R u110 (R u106 Z2367 106) 110),Z3323⟩,⟨⟨Z718,Z4136,Z718,Z718⟩,Z1659,Z2607,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,(R u101 (R Z1904 u69 69) 101),Z2832⟩,⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,Z2058,Z3155⟩,⟨⟨(R u27 Z532 27),Z4044,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1487 85),(R Z2406 u15 15),Z3403⟩,⟨⟨(R (R Z798 u15 15) u32 32),Z4152,(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,Z1750,Z2676,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u37 Z1960 37),Z2863⟩,⟨⟨Z378,Z3982,Z378,Z378⟩,Z1227,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4092,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u96 Z1530 96),(R u79 Z2427 79),Z3458⟩,⟨(R u96 Z822 96),Z1787,Z2692,Z3663⟩⟩,⟨⟨⟨Z149,Z3901,Z149,Z149⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z2908⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2287 37),(R u96 Z3299 96)⟩,⟨⟨(R u79 Z660 79),Z4110,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u96 Z1583 96),(R u121 Z2516 121),Z3517⟩,⟨Z899,Z1818,Z2764,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z945 27),(R Z1869 u108 108),Z2803⟩,⟨⟨Z180,Z3930,Z180,Z180⟩,(R u85 Z1156 85),Z2046,Z3105⟩,⟨⟨(R u106 Z501 106),Z4029,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 (R u92 Z1439 92) 96),(R u110 (R u106 Z2372 106) 110),Z3331⟩,⟨⟨(R u79 Z768 79),Z4140,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1911 37),Z2840⟩,⟨⟨Z289,Z3949,Z289,Z289⟩,(R Z1206 u32 32),Z2064,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4048,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1500,(R u79 Z2412 79),Z3432⟩,⟨⟨(R u96 (R u79 Z806 79) 96),(R Z4156 u60 60),(R u96 (R u79 Z806 79) 96),(R u96 (R u79 Z806 79) 96)⟩,(R u106 Z1755 106),Z2680,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z401,Z3991,Z401,Z401⟩,(R u57 Z1242 57),Z2185,(R Z3258 u123 123)⟩,⟨⟨(R u92 Z603 92),(R Z4097 u60 60),(R u92 Z603 92),(R u92 Z603 92)⟩,(R u96 Z1539 96),Z2444,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,Z2698,Z3670⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,(R u85 Z1108 85),Z2017,(R u57 Z2923 57)⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,(R u92 Z1317 92),(R u110 (R u101 Z2304 101) 110),(R u96 Z3305 96)⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,(R u79 Z1595 79),(R (R Z2562 u52 52) u58 58),Z3524⟩,⟨Z906,(R (R Z1839 u44 44) u52 52),Z2768,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u101 Z1890 101),Z2812⟩,⟨⟨Z185,Z3934,Z185,Z185⟩,(R u85 Z1167 85),Z2050,(R u57 Z3117 57)⟩,⟨⟨Z506,Z4033,Z506,Z506⟩,(R u21 Z1449 21),Z2382,Z3339⟩,⟨⟨(R u79 Z774 79),Z4144,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2636,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1029 92),(R u101 Z1934 101),Z2850⟩,⟨⟨(R u79 Z331 79),Z3954,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1218,(R u121 (R u106 Z2093 106) 121),(R u110 Z3194 110)⟩,⟨⟨(R Z562 u91 91),Z4083,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1517,Z2416,Z3437⟩,⟨⟨(R u96 (R u79 Z811 79) 96),Z4160,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,Z1770,Z2684,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z405,Z3997,Z405,Z405⟩,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4101,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1543,(R (R Z2459 u46 46) u64 64),Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),Z1801,(R u37 (R u21 Z2716 21) 37),Z3689⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,(R u85 Z1112 85),Z2024,(R u57 Z2927 57)⟩,⟨⟨Z470,Z4014,Z470,Z470⟩,(R u27 Z1358 27),(R u101 Z2316 101),(R u96 Z3309 96)⟩,⟨⟨(R Z694 u46 46),Z4128,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u96 (R u92 Z1638 92) 96),(R (R Z2567 u52 52) u58 58),Z3545⟩,⟨Z925,(R (R Z1843 u44 44) u52 52),Z2776,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z984 u91 91),(R u101 Z1895 101),Z2823⟩,⟨⟨Z190,Z3938,Z190,Z190⟩,(R u85 Z1171 85),Z2054,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z520 27),Z4040,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u21 Z1462 21),Z2388,Z3380⟩,⟨⟨Z788,Z4148,Z788,Z788⟩,Z1728,(R Z2645 u123 123),Z3608⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,(R u85 Z1060 85),(R u110 (R u101 Z1939 101) 110),Z2855⟩,⟨⟨(R u79 Z344 79),(R Z3958 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 Z1223 96),(R u121 Z2106 121),Z3211⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,(R Z1521 u32 32),(R u79 Z2421 79),Z3447⟩,⟨⟨(R u96 Z815 96),Z4164,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1774,Z2688,Z3656⟩⟩,⟨⟨⟨Z139,Z3895,Z139,Z139⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z2898⟩,⟨⟨(R u65 Z434 65),Z4001,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R (R Z2220 u108 108) u123 123),Z3295⟩,⟨⟨(R u79 Z647 79),Z4106,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u27 Z1566 27),(R Z2486 u108 108),Z3510⟩,⟨Z894,Z1811,(R u101 (R u85 Z2742 85) 101),Z3721⟩⟩,⟨⟨⟨Z164,Z3918,Z164,Z164⟩,(R u21 Z1131 21),Z2029,(R u121 Z2940 121)⟩,⟨⟨(R Z484 u42 42),Z4020,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u110 Z2359 110),Z3318⟩,⟨⟨(R u110 Z706 110),Z4132,(R u110 Z706 110),(R u110 Z706 110)⟩,(R u96 (R u92 Z1645 92) 96),(R Z2591 u122 122),Z3563⟩,⟨Z930,Z1851,Z2792,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z941 27),(R Z1866 u108 108),Z2798⟩,⟨⟨Z177,Z3926,Z177,Z177⟩,(R u21 Z1143 21),Z2043,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z496,Z4026,Z496,Z496⟩,(R u92 Z1436 92),(R u110 (R u106 Z2368 106) 110),Z3325⟩,⟨⟨(R u79 Z755 79),Z4137,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2613,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z1905,Z2837⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1195,Z2059,Z3158⟩,⟨⟨(R u79 Z539 79),Z4045,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1490 85),(R Z2408 u15 15),Z3408⟩,⟨⟨(R (R Z801 u15 15) u32 32),Z4153,(R (R Z801 u15 15) u32 32),(R (R Z801 u15 15) u32 32)⟩,(R u106 Z1752 106),Z2677,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u37 Z1969 37),Z2869⟩,⟨⟨Z379,Z3983,Z379,Z379⟩,(R u96 Z1228 96),Z2170,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4093,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1532,(R u79 Z2428 79),Z3470⟩,⟨(R u96 Z823 96),Z1788,Z2693,Z3665⟩⟩,⟨⟨⟨Z150,Z3904,Z150,Z150⟩,(R u85 Z1105 85),Z2009,Z2909⟩,⟨⟨(R u65 Z449 65),Z4007,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1313 u58 58),(R u37 Z2291 37),(R u96 Z3300 96)⟩,⟨⟨(R Z669 u69 69),(R Z4111 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 (R u79 Z1587 79) 96),Z2537,Z3519⟩,⟨Z901,Z1819,Z2765,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z946,(R Z1870 u108 108),Z2804⟩,⟨⟨Z182,Z3931,Z182,Z182⟩,(R u85 Z1157 85),Z2047,(R u57 Z3106 57)⟩,⟨⟨(R u106 Z503 106),Z4030,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1440 92),(R u110 (R u106 Z2373 106) 110),Z3333⟩,⟨⟨(R u79 Z771 79),Z4141,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1015 u28 28) u52 52),(R Z1931 u46 46),Z2841⟩,⟨⟨Z292,Z3951,Z292,Z292⟩,(R u96 Z1213 96),(R u57 Z2076 57),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z547,Z4049,Z547,Z547⟩,Z1506,Z2413,Z3433⟩,⟨⟨(R u79 Z808 79),(R Z4157 u60 60),(R u79 Z808 79),(R u79 Z808 79)⟩,(R u106 Z1758 106),Z2681,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),(R Z2882 u52 52)⟩,⟨⟨Z402,Z3992,Z402,Z402⟩,(R u57 Z1245 57),Z2188,(R Z3259 u123 123)⟩,⟨⟨(R u92 Z605 92),(R Z4098 u60 60),(R u92 Z605 92),(R u92 Z605 92)⟩,(R u96 Z1540 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),Z1798,Z2699,Z3672⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,(R u85 Z1109 85),Z2019,(R u57 Z2924 57)⟩,⟨⟨Z460,(R Z4011 u60 60),Z460,Z460⟩,(R u92 Z1325 92),(R u110 (R u101 Z2307 101) 110),(R u96 Z3306 96)⟩,⟨⟨Z682,Z4125,Z682,Z682⟩,(R u79 Z1599 79),(R (R Z2563 u52 52) u58 58),Z3525⟩,⟨Z908,(R Z1840 u44 44),Z2769,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z1891 101),Z2813⟩,⟨⟨Z186,Z3935,Z186,Z186⟩,(R u85 Z1168 85),Z2051,(R u57 Z3118 57)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u21 Z1452 21),Z2383,Z3341⟩,⟨⟨(R u79 Z775 79),(R Z4145 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,Z1712,(R Z2641 u123 123),Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u101 Z1935 101),Z2851⟩,⟨⟨(R u79 Z334 79),Z3955,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1219 96),(R u121 (R u106 Z2096 106) 121),(R u110 Z3198 110)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,Z1518,(R u79 Z2417 79),Z3439⟩,⟨⟨(R u79 Z812 79),Z4161,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1771,Z2685,Z3652⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1079 21),(R u101 Z1987 101),Z2888⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,(R u121 Z1271 121),(R (R Z2195 u44 44) u59 59),Z3291⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4102,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1544,(R (R Z2460 u44 44) u64 64),Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u37 (R u21 Z2719 21) 37),Z3716⟩⟩,⟨⟨⟨Z160,(R Z3915 u60 60),Z160,Z160⟩,Z1128,Z2025,(R u57 Z2928 57)⟩,⟨⟨Z471,Z4015,Z471,Z471⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2317 101),(R u96 Z3310 96)⟩,⟨⟨(R Z697 u46 46),Z4129,(R Z697 u46 46),(R Z697 u46 46)⟩,(R u96 (R u92 Z1639 92) 96),Z2583,Z3546⟩,⟨Z927,(R (R Z1844 u44 44) u52 52),Z2778,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u101 Z1896 101),Z2824⟩,⟨⟨Z191,Z3939,Z191,Z191⟩,Z1180,Z2055,(R u121 Z3138 121)⟩,⟨⟨Z521,Z4041,Z521,Z521⟩,(R u21 Z1467 21),Z2390,Z3397⟩,⟨⟨Z790,Z4149,Z790,Z790⟩,(R Z1734 u42 42),(R Z2646 u123 123),Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),(R u110 (R u101 Z1940 101) 110),Z2856⟩,⟨⟨(R u79 Z346 79),Z3959,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1224,(R u110 (R u106 Z2148 106) 110),Z3225⟩,⟨⟨(R Z586 u28 28),Z4088,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1524 u32 32),(R u79 Z2424 79),Z3449⟩,⟨⟨(R u96 Z817 96),(R Z4165 u60 60),(R u96 Z817 96),(R u96 Z817 96)⟩,Z1775,Z2689,Z3658⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z2899⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,(R (R Z2221 u108 108) u123 123),Z3296⟩,⟨⟨(R u79 Z648 79),Z4107,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u27 Z1571 27),Z2488,Z3512⟩,⟨Z896,Z1813,(R u101 (R u85 Z2745 85) 101),Z3722⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,(R u21 Z1133 21),Z2030,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z489 106),Z4021,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u96 (R u92 Z1431 92) 96),(R u110 (R u106 Z2361 106) 110),Z3319⟩,⟨⟨(R u110 Z707 110),Z4133,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u96 (R u92 Z1650 92) 96),(R Z2592 u122 122),Z3564⟩,⟨Z931,Z1854,Z2794,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
