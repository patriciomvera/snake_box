import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2543380 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201423896) (lf 286725) (lf 286725)) (lf 1466531) (lf 13758931077) (lf 16040911055)) (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 828759099802173576) (lf 1712333) (lf 16846282943)) (node (node (lf 12013756563) (lf 14362173526) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 188022797295638) (lf 3375401)) (node (lf 153933305774088) (lf 12685107355) (lf 15906414757) (lf 3359079))) (node (node (node (lf 873787397950718084) (lf 10469859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 127007083520135) (lf 141303419363505)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 13893165199) (lf 3162371)) (node (node (lf 10537312403) (lf 16107044971) (lf 10537312403) (lf 10537312403)) (lf 33538661720085) (lf 16846151899) (lf 3473717)) (node (lf 120407194837147) (lf 8389107757) (lf 131407143297191) (lf 3539313))) (node (node (node (lf 13221601413) (lf 10604077086) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 12101532526851584983048) (lf 137454121795762)) (node (node (lf 9961593105864873598982) (lf 15772074038) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 132505178595529) (lf 3211529)) (node (lf 30238650343447) (lf 170428463505430) (lf 53332690034775) (lf 3522881)) (node (lf 103914386186381) (lf 4228243487) (lf 1925227) (lf 3383707))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 16846119099)) (node (node (lf 6493974569610265067656) (lf 16107044931) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 8855446076609906933904) (lf 3424537)) (node (lf 118207768879239) (lf 101717107974297) (lf 14967070879) (lf 3293515)) (node (lf 8191210140627843072142) (lf 1597507) (lf 139104396091565) (lf 131951059927056)))) (node (node (node (node (lf 548871) (lf 138548666662936) (lf 548871) (lf 548871)) (lf 29139809902597) (lf 56630687899719) (lf 1974385)) (node (node (lf 110510650499207) (lf 109962437656616) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 15906480325) (lf 140753462083774)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 122609976631447) (lf 3506473)) (node (lf 101715631349909) (lf 16845889723) (lf 129757540286628) (lf 3178861))) (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 127008023044231) (lf 1153054011731837136)) (node (node (lf 1155085) (lf 12080472116) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 1712209) (lf 3252619)) (node (node (lf 10537345173) (lf 16912449643) (lf 10537345173) (lf 10537345173)) (lf 103916265447589) (lf 1843419) (lf 3473719)) (node (lf 981871590655615122) (lf 103916399665309) (lf 130857387475110) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 138549069316126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 110514274869385) (lf 2039929)) (node (node (lf 113810124972175) (lf 13422362691) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 132505178595473) (lf 3293453)) (node (lf 47832447000599) (lf 101717107957927) (lf 53332689936415) (lf 3342661)) (node (lf 12684894365) (lf 12819325087) (lf 1958123) (lf 9663963152))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 1695939) (lf 141304224768189)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 1728659) (lf 3391773)) (node (lf 118209782145171) (lf 136901614297241) (lf 14966972575) (lf 3424599)) (node (lf 88521357598865) (lf 1630403) (lf 9298240007368015970476) (lf 86871619387416)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 56630687883271) (lf 13577312605488510992464)) (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 1695823) (lf 17249050849)) (node (node (lf 29139004465157) (lf 131956428636256) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 122060220711062) (lf 3244331)) (node (lf 828746454143238280) (lf 1548349) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 56628540137479) (lf 8486466157489704943750) (lf 1153054011731607728)) (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 53331750395977) (lf 3350935)) (node (node (lf 10537312389) (lf 138555109113976) (lf 10537312389) (lf 10537312389)) (lf 846777897163571348) (lf 2072801) (lf 3277119)) (node (lf 1286173) (lf 139100905971869) (lf 62129454243881) (lf 3187075))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 113811198828687) (lf 15033172035) (lf 113811198828687) (lf 113811198828687)) (lf 7449468943) (lf 132506252353741) (lf 3522833)) (node (lf 84023517546408279781031942) (lf 100617327796375) (lf 123710025195679) (lf 3375433)) (node (lf 52231030431771) (lf 12819226783) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 40134925950983) (lf 1335403) (lf 40134925950983) (lf 40134925950983)) (lf 101716168335497) (lf 1053962173398220994) (lf 16980484285)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 3288702993) (lf 1728709) (lf 3522847)) (node (lf 118209782145159) (lf 136901614182553) (lf 193520556818512) (lf 3318163)) (node (lf 123705863905425) (lf 1459208065340948484) (lf 13503521126143666798638) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 11342749829) (lf 127007486189767) (lf 13577312604388730732592)) (node (node (lf 110511187370117) (lf 138549740404776) (lf 110511187370117) (lf 110511187370117)) (lf 1532067) (lf 16040730831) (lf 141304224751857)) (node (node (lf 86321931657363) (lf 15772467302) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 1794259) (lf 3211569)) (node (lf 32437673631771) (lf 4094074925) (lf 1612345848116068390) (lf 3441009))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 57729259970569) (lf 2056371)) (node (node (lf 112711552835717) (lf 117659958689846) (lf 112711552835717) (lf 112711552835717)) (lf 12684992653) (lf 53331750363153) (lf 3514795)) (node (lf 1237015) (lf 1499191) (lf 2072733) (lf 3408193)) (node (lf 1279055281468424212) (lf 4228341815) (lf 66528037642313) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 57727112241161) (lf 647245) (lf 16980599003)) (node (node (lf 10035389090457605750792) (lf 876611) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226791) (lf 132505178546321) (lf 3293461)) (node (lf 87421443301511) (lf 828762948696850582) (lf 123710025097375) (lf 3539273)) (node (lf 7010483411371519295630) (lf 175926021685296) (lf 16980517101) (lf 117657408552976))) (node (node (node (lf 22541666230281) (lf 16643981347) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 5436448781) (lf 17249034431)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (lf 62125695639569) (lf 14094467220) (lf 3326245)) (node (lf 1261021641035644936) (lf 1531963) (lf 17248821409) (lf 3473761)) (node (lf 303139) (lf 1646789) (lf 132507192058031) (lf 109961363914776))))) (node (node (node (node (node (lf 548869) (lf 15771828248) (lf 548869) (lf 548869)) (lf 1859747) (lf 1613957) (lf 16040911023)) (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 828759099802157192) (lf 15906513101) (lf 140754267521246)) (node (node (lf 14161240211) (lf 15772336214) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 188022327394326) (lf 3408169)) (node (lf 101715094462613) (lf 16845873339) (lf 15839543492) (lf 3457383))) (node (node (node (lf 1089541) (lf 15771861020) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 127008023109831) (lf 141303419347153)) (node (node (lf 110512261243017) (lf 117659824472116) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 16040845519) (lf 3187075)) (node (node (lf 12147925139) (lf 16108052592) (lf 12147925139) (lf 12147925139)) (lf 1387141674136010772) (lf 14967070875) (lf 3506485)) (node (lf 102815008776339) (lf 8389107741) (lf 130857387704518) (lf 3252619))) (node (node (node (lf 11074183301) (lf 15771877406) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 12101532530700077023240) (lf 1024121)) (node (node (lf 87420906365063) (lf 131953610063926) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 114912858284177) (lf 3227913)) (node (lf 47830836387863) (lf 170427993604118) (lf 53332690034719) (lf 3547567)) (node (lf 10537361549) (lf 11732412989545260630046) (lf 893035) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 10920940888539839889416) (lf 1695949) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 8855446076609772716176) (lf 3473689)) (node (lf 118209782161559) (lf 136901614297269) (lf 14967038159) (lf 3342667)) (node (lf 8191210140077751713934) (lf 565315) (lf 16980484301) (lf 136349106503696)))) (node (node (node (node (lf 548883) (lf 86871887822876) (lf 548883) (lf 548883)) (lf 10773096719422698307588) (lf 47833655336967) (lf 62129856716849)) (node (node (lf 92919001325703) (lf 117659019165736) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1941709) (lf 137454927200446)) (node (node (lf 15944596496389) (lf 126458870415456) (lf 15944596496389) (lf 15944596496389)) (lf 132503030800529) (lf 122060220809414) (lf 3522857)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 15839297700) (lf 3309933))) (node (node (node (lf 4630585349) (lf 10603487262) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 7896134315035445444742) (lf 1153054011731837104)) (node (node (lf 9887652997286160605188) (lf 15772057652) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 7315365933) (lf 53331750412361) (lf 3260675)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 101716973625493) (lf 2072795) (lf 3506487)) (node (lf 981886983952629915) (lf 139100906021045) (lf 1071983720075411622) (lf 3473785))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 114912455614601) (lf 25233924200)) (node (node (lf 113811198713999) (lf 13423370312) (lf 113811198713999) (lf 113811198713999)) (lf 3154436111) (lf 123709085556937) (lf 3293455)) (node (lf 47832446984211) (lf 101717107957911) (lf 52232909938719) (lf 3227975)) (node (lf 10537312397) (lf 105015642808479) (lf 1925347) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 15435874339) (lf 13745036271623) (lf 13745036271623)) (lf 101716168335525) (lf 1794255) (lf 17249050861)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 14698602707) (lf 3490077)) (node (lf 100615985488007) (lf 101716973658265) (lf 8265145767599913156766) (lf 3473751)) (node (lf 123705863954585) (lf 1728707) (lf 1957999) (lf 10200834072)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 11611218085) (lf 98530627489893313900199942) (lf 13577312605488510992432)) (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 6375989319) (lf 17249018097)) (node (node (lf 10182728842672787832836) (lf 136354475212896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550840499) (lf 999917328870719638) (lf 3260715)) (node (lf 828750302635278472) (lf 4094124085) (lf 61029808136231) (lf 3309935))) (node (node (node (lf 4630814725) (lf 100066161770526) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 1646665) (lf 1153054011597390000)) (node (node (lf 112709673787525) (lf 12214362166) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 62128917192781) (lf 3416479)) (node (lf 12147990677) (lf 828761849185206420) (lf 1843357) (lf 3326271)) (node (lf 33537050976269) (lf 851282596235411612) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 110514207752328) (lf 2039992)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 123709085556881) (lf 3178773)) (node (lf 87421443301523) (lf 105015642742935) (lf 123710025162959) (lf 3424585)) (node (lf 10551960982613777399830) (lf 860289795624386718) (lf 68727060930605) (lf 9664225296))) (node (node (node (lf 22541666164741) (lf 1925283) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222821) (lf 1679437) (lf 1153060609606910140)) (node (node (lf 1812127763) (lf 13422649416) (lf 1812127763) (lf 1812127763)) (lf 7583703085) (lf 1728661) (lf 3178789)) (node (lf 6715326495144419672198) (lf 833265998702641304) (lf 193520556818512) (lf 3375457)) (node (lf 1008894837821505688) (lf 13758963909) (lf 13503516619794991923246) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 12148121765) (lf 113812943986823) (lf 141303419363565)) (node (node (lf 110512261111941) (lf 100067638165556) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 14027448463) (lf 141304224751841)) (node (node (lf 99516071190675) (lf 131956831289446) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 2056411) (lf 3309873)) (node (lf 50029859676187) (lf 4094074909) (lf 13208364209916567142438) (lf 3457393))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 57729796874249) (lf 1859795)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 62127843385361) (lf 3547567)) (node (lf 30238247673875) (lf 34638307581975) (lf 16980222109) (lf 3440961)) (node (lf 1279055281468424204) (lf 4228341791) (lf 66528037642281) (lf 3473789))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 57727112224777) (lf 630851) (lf 16980598971)) (node (node (lf 10035389090457605734408) (lf 1925187) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11745419407) (lf 132506252353681) (lf 3277079)) (node (lf 100615985504407) (lf 855785096552431766) (lf 15101321375) (lf 3162443)) (node (lf 8191075032088930599054) (lf 21475344444) (lf 16175177933) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 16644333688) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173604) (lf 7315497029) (lf 17248936159)) (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (lf 7583703057) (lf 1761367) (lf 3211559)) (node (lf 153933305790484) (lf 4228358203) (lf 1153045214564843680) (lf 3490145)) (node (lf 319523) (lf 13490495621) (lf 16175194319) (lf 117657945423896))))) (node (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (lf 1351717) (lf 1630279) (lf 16040714415)) (node (node (lf 84122371432583) (lf 11274838056) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 14027432077) (lf 140754267521214)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 1540282755446259734) (lf 3424553)) (node (lf 101715631349911) (lf 12819325107) (lf 15839543460) (lf 3506535))) (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (lf 56628003282983) (lf 118211393151111) (lf 141303419347121)) (node (node (lf 6198790635083801870468) (lf 123157382692916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288702989) (lf 16040714383) (lf 3195139)) (node (node (lf 86321931657349) (lf 16643981419) (lf 86321931657349) (lf 86321931657349)) (lf 101716973740197) (lf 14698569883) (lf 3522869)) (node (lf 120407194820755) (lf 68723570745373) (lf 130857387704486) (lf 3375481))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (lf 100617059360903) (lf 12101532530700077006856) (lf 991285)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 4228259887) (lf 132506252353743) (lf 3326217)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 53332690001999) (lf 3178821)) (node (lf 12684861595) (lf 105015911309471) (lf 909419) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929608) (lf 1679555) (lf 208915598770236)) (node (node (lf 7674638247921714299016) (lf 16643981379) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 1761491) (lf 3490073)) (node (lf 100615985488019) (lf 101717107875993) (lf 122609976598687) (lf 3457357)) (node (lf 88521357631641) (lf 581699) (lf 16980484269) (lf 138548129792016)))) (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773132750418740527108) (lf 56629748359175) (lf 62129722499121)) (node (node (lf 110511187370119) (lf 123156577386536) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 1679501) (lf 17249050873)) (node (node (lf 29139004497941) (lf 15033262176) (lf 29139004497941) (lf 29139004497941)) (lf 797232803100295312) (lf 122060220809366) (lf 3162411)) (node (lf 720660063086346376) (lf 16845856923) (lf 1892455) (lf 3342701))) (node (node (node (lf 2483134469) (lf 10940039198) (lf 2483134469) (lf 2483134469)) (lf 30239724199943) (lf 8486430125394151096454) (lf 1085498367919390896)) (node (node (lf 9887797121270329483268) (lf 131953475846196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 62128917192783) (lf 3293443)) (node (node (lf 10268876933) (lf 136355548954736) (lf 10268876933) (lf 10268876933)) (lf 103915996881045) (lf 1794205) (lf 3522871)) (node (lf 981886983818403986) (lf 103915996946589) (lf 66528037642343) (lf 3506553))) (node (node (node (lf 1006706695) (lf 11275624488) (lf 1006706695) (lf 1006706695)) (lf 8486322024707362447522) (lf 114362699792580) (lf 2097401)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 7449468967) (lf 132505178579145) (lf 3440913)) (node (lf 47832447049751) (lf 105015777091751) (lf 123710025195735) (lf 3293511)) (node (lf 12684861581) (lf 12819292335) (lf 2056427) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 15436374118) (lf 22541666164743) (lf 22541666164743)) (lf 92919941079177) (lf 1925327) (lf 141304224653501)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 14430134419) (lf 3522845)) (node (lf 118208171532423) (lf 136901614280873) (lf 1843297) (lf 3490135)) (node (lf 123705863954577) (lf 1859779) (lf 62129856897103) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 98531217785703672605851654) (lf 13577312605488510795824)) (node (node (lf 110510650499205) (lf 131952670539816) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 14027448519) (lf 17249018081)) (node (node (lf 10182836929063844724740) (lf 138553498501216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12148170899) (lf 1794139) (lf 3309867)) (node (lf 828750302635262088) (lf 4094124061) (lf 1612349146718330950) (lf 3342703))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 44535120453701) (lf 2056419)) (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 53331750395921) (lf 3449251)) (node (lf 12147925125) (lf 846776247694688404) (lf 2072781) (lf 3350935)) (node (lf 10478020865789331144716) (lf 1135011022429847708) (lf 66527500754985) (lf 3375485))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 114362699792520) (lf 17181909176)) (node (node (lf 44533509398543) (lf 15435874371) (lf 44533509398543) (lf 44533509398543)) (lf 12819243183) (lf 132505178579089) (lf 3227925)) (node (lf 100615582834835) (lf 855785096552530086) (lf 15101321431) (lf 3457353)) (node (lf 10551960982613777399822) (lf 4228358193) (lf 13429734148749316948012) (lf 13087408144))) (node (node (node (lf 40133852209157) (lf 16107044899) (lf 40133852209157) (lf 40133852209157)) (lf 97318121808009) (lf 5436448837) (lf 17249034479)) (node (node (lf 10134659219) (lf 15772221512) (lf 10134659219) (lf 10134659219)) (lf 3288670225) (lf 14161584277) (lf 3227941)) (node (lf 1253401) (lf 1116994424628641944) (lf 23623114832) (lf 3408225)) (node (lf 1008894837687255184) (lf 13758963909) (lf 16175194343) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 127008023060679) (lf 132507192107217)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 14966972615) (lf 141303956250849)) (node (node (lf 10268876947) (lf 136354877866086) (lf 10268876947) (lf 10268876947)) (lf 6863008549520194945170) (lf 1794203) (lf 3375413)) (node (lf 87421711769747) (lf 8389107765) (lf 1612349146650951718) (lf 3482023))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 12101532530700077023300) (lf 1859763)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 62128917192721) (lf 3383707)) (node (lf 47830433718291) (lf 1396149973036613654) (lf 1135030266031079580) (lf 3473729)) (node (lf 1279055281468375052) (lf 4228309039) (lf 62129453998121) (lf 3506557))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 57727649128457) (lf 745549) (lf 2056411)) (node (node (lf 88520417992845) (lf 1597547) (lf 88520417992845) (lf 88520417992845)) (lf 16040452263) (lf 8855446076609906966728) (lf 3375385)) (node (lf 118208171548823) (lf 855784546461073558) (lf 14967070935) (lf 3195211)) (node (lf 8191210140627843104918) (lf 21475344432) (lf 16175177901) (lf 9664552976))) (node (node (node (lf 40134926016521) (lf 16912449571) (lf 40134926016521) (lf 40134926016521)) (lf 792726454291169416) (lf 12249124497688531337228) (lf 17248936127)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 52232641372183) (lf 3227943)) (node (lf 1261021641035644936) (lf 4228341787) (lf 1892579) (lf 3514795)) (node (lf 1351843) (lf 13490495621) (lf 16175194287) (lf 123155503644696))))) (node (node (node (node (node (lf 286727) (lf 136349643374616) (lf 286727) (lf 286727)) (lf 29140078370853) (lf 47834058006599) (lf 8855513644349823500462)) (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (lf 385059) (lf 1679557) (lf 140754267390142)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 122609976631495) (lf 3457321)) (node (lf 101715094462601) (lf 12819325083) (lf 15168209060) (lf 3539303))) (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 127007486173319) (lf 132507057660081)) (node (node (lf 7379454317793297612932) (lf 126455917625396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315267629) (lf 8781650092566125265038) (lf 3227907)) (node (node (lf 99516339658901) (lf 16644923512) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 16846119067) (lf 3359031)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 127008761233574) (lf 3424633))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 114912455614661) (lf 1024053)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 123709085573265) (lf 3178765)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 53332690001951) (lf 3227973)) (node (lf 10805813389) (lf 12819325111) (lf 1941739) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331913224) (lf 1794253) (lf 17249050875)) (node (node (lf 7674638256168252850316) (lf 16644595832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719401) (lf 1794259) (lf 3522841)) (node (lf 118208171532435) (lf 136901614297257) (lf 14967038111) (lf 3359063)) (node (lf 88521357631633) (lf 1614019) (lf 15906480301) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 56630687948871) (lf 62129454063665)) (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 15906480269) (lf 17249050865)) (node (node (lf 29138736029701) (lf 15772418144) (lf 29138736029701) (lf 29138736029701)) (lf 1080961229026328744) (lf 118211594469526) (lf 3195179)) (node (lf 828750302635278484) (lf 9224227824150620029082) (lf 61029942616103) (lf 3211631))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 8486466154191170060422) (lf 9445818464107209818288)) (node (node (lf 86321394720901) (lf 136351522422836) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 53331750412305) (lf 3326211)) (node (node (lf 12147957909) (lf 138554572243056) (lf 12147957909) (lf 12147957909)) (lf 846777897163571364) (lf 1843405) (lf 3277117)) (node (lf 981886983952621714) (lf 139100905971885) (lf 62129454243913) (lf 3539321))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 8486285992611741450374) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 113810124955783) (lf 14362894422) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 114912724066449) (lf 3457297)) (node (lf 47832446984199) (lf 101717107859607) (lf 15101321435) (lf 3342663)) (node (lf 1302559) (lf 12819292319) (lf 1941613) (lf 98965710602256))) (node (node (node (lf 40133852209159) (lf 1925155) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222823) (lf 1794243) (lf 17249050813)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 14698569875) (lf 3490079)) (node (lf 118209782210711) (lf 136901614280857) (lf 23623114846) (lf 3539287)) (node (lf 88521223381137) (lf 1613893) (lf 62129856897071) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 12148088997) (lf 118211393167559) (lf 13577312605488242360368)) (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 14966989007) (lf 17248952545)) (node (node (lf 10182836931262867980292) (lf 15435915366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550856883) (lf 1827035) (lf 3326251)) (node (lf 1269787) (lf 8389107771) (lf 1612349146718330918) (lf 3375473))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 44535120453641) (lf 2056403)) (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 62128917192777) (lf 3482023)) (node (lf 6641530511650192507012) (lf 846777897163456660) (lf 1679517) (lf 3375425)) (node (lf 1279038238836817932) (lf 1564735) (lf 57731273269289) (lf 3391869))) (node (node (node (lf 9597689991) (lf 548899) (lf 9597689991) (lf 9597689991)) (lf 57727649128487) (lf 114362699776136) (lf 2072827)) (node (node (lf 44533509398537) (lf 15436636262) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 132506252353737) (lf 3277077)) (node (lf 118207768879251) (lf 855785096552530070) (lf 15101321423) (lf 3490121)) (node (lf 10551960982613777367054) (lf 175926021685296) (lf 13429788191944845393964) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 16107462768) (lf 40134925950981) (lf 40134925950981)) (lf 101716168319113) (lf 7315529805) (lf 17249034463)) (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (lf 7583703081) (lf 1613973) (lf 3309861)) (node (lf 13745439023113) (lf 1116994424494424216) (lf 17248821457) (lf 3440993)) (node (lf 1335331) (lf 112713432342661) (lf 132507192058063) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 118210990497927) (lf 141303419363537)) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 16040714439) (lf 1157563659344281824)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 14967070931) (lf 3391797)) (node (lf 102815008792731) (lf 4094009373) (lf 127008828350631) (lf 3506545))) (node (node (node (lf 11074117765) (lf 126454441230366) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 12101424440460528091144) (lf 1728691)) (node (node (lf 9961593105863934074886) (lf 12214689846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 123709085573321) (lf 3178761)) (node (lf 17044108140551) (lf 170428463505446) (lf 1826911) (lf 3506497)) (node (lf 103914654638235) (lf 4228309023) (lf 66527500509225) (lf 3539325))) (node (node (node (lf 13355835527) (lf 13422362659) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 647235) (lf 2056379)) (node (node (lf 97317584773263) (lf 1925315) (lf 97317584773263) (lf 97317584773263)) (lf 16040583343) (lf 8855446076609906966672) (lf 3408153)) (node (lf 100615582834823) (lf 101717107974313) (lf 122610245099679) (lf 3244363)) (node (lf 8191210140627843104910) (lf 21475328048) (lf 139104396091597) (lf 15771762704))) (node (node (node (lf 40134926082057) (lf 16912769148) (lf 40134926082057) (lf 40134926082057)) (lf 828755251310133384) (lf 14027432133) (lf 17248805055)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 188022797295686) (lf 3309863)) (node (lf 153933305790472) (lf 12819341499) (lf 15906660517) (lf 3539297)) (node (lf 1368227) (lf 1679557) (lf 132507191861423) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa499c3bf07b5 0x151427f49358812 0x16b44614937881e 0x14e44134939917a) (w 0xd74284856a9277 0x1dda284c63f0a3e 0x15ae370851f8f52 0xc441ab493d8ade)) (q (w 0x23404c8020927f 0x1af43b385049283 0x151c4a1c17f0dba 0x251e2a38504928b) (w 0x1d9a4a4c5630a15 0x1e0c2cc494b8f82 0x14144a6c76b0d6e 0x253e20485b70452))) (q (q (w 0x1b744a8c7c10e4d 0x25563dc87b692a7 0xcd24abc63d0b49 0x18fc27a8959842e) (w 0x257631b868292b7 0x14044afc94b0db9 0x258e0a6834092c3 0x824b2c15d0a19)) (q (w 0x140a4b3c15302b2 0xfec27c4969829a 0xc5c0d6496b826a 0x50c4a3496d8632) (w 0x22b42ec88b0928f 0x25c61b6865292df 0x25ce1fc82170b15 0x1ce2374c7b90dd1)))) (q (q (q (w 0x1f043b949758f72 0xdac1b7889692ef 0x25ee346864c92f3 0x25f627285670a19) (w 0xd6a4bfc8a31062 0xf3c1ab4981879e 0x26161fc84529307 0xfe44c3c5d90b05)) (q (w 0x262e4bb87669313 0x10744c6c2410b4d 0x264620e85a6931f 0x1cfc4c9c77d0ef5) (w 0x143a4cbc573132b 0xdc44574999883a 0x19ca4bcc9791102 0xc444c1499b8cae))) (q (q (w 0x267e20f8510933b 0xcfc4d0c9510e6d 0x83c14e49a387ba 0x269e0978810934b) (w 0x22824d4c12f1101 0x1f043cb49ab825e 0x4bc44d47978f02 0x26be0978190935b)) (q (w 0x22b2375c6b90dd5 0x1dc43b049b1825e 0x26ce14484610e2a 0x48c4dac3150661) (w 0x26e60918020936f 0x1c5a4ddc41f0041 0xd6a38bc2890d62 0x159c4b249bd847e))))) (q (q (q (q (w 0x269e09489a692cb 0x26fe296853708e1 0xcc24e0c1e5105d 0xd9444d49c38622) (w 0xd8444149c59102 0x11524e2c9c506d6 0xa7223fc45308fe 0x1ee438f49c7855a)) (q (w 0x21ec47380209393 0x272e20f850e91cf 0xa724e6c23906b5 0x1a3432749cf878e) (w 0x26ee1f489ba93a3 0x274e0fe81ff04fd 0x1cec3d3c7a90f4d 0x1e063e0878093ab))) (q (q (w 0xc8c39186eb0369 0x1c5638a828893af 0x27660f5855b0af5 0x276e28b848708e1) (w 0x7824eec21704f9 0x1d9c28049df879e 0x278e3b989e18d7a 0x27960b081570041)) (q (w 0x20de41688370041 0x279e0ae816102ae 0x219446789671075 0x1064476496793ce) (w 0x26841ed49e78846 0x3fc201802093d3 0x121c238851b0c82 0x27ae47a81ff09f2)))) (q (q (q (w 0x27b635e87270685 0x8402280430b0d 0x7fc28689eb01ea 0x4d44dc404589ca) (w 0x122c24385829373 0x11447a851708e2 0x167c03283e90856 0x139c2458470808b)) (q (w 0xadc10f804309f2 0xfe42c1858704d6 0x27ae329890303fe 0xed422b80390669) (w 0x841f985350902 0x18fc27384e908e2 0xc5428d864093df 0xfec1f9802108e2))) (q (q (w 0x27be4dc89ef09f2 0xd8c125828b052a 0x7fc0d889eb06da 0x206a4f5c6531206) (w 0x115a4f5c9eb137e 0x25041f989f18902 0x250627384e908e2 0x25044f9c3f909f1)) (q (w 0x474010494187d2 0xfa44a089f5825a 0x27de04f818c9283 0xf7c17b86931209) (w 0x27ee20184f893f3 0x26fc200851b0a79 0x139428649fd89f2 0x276e4ed84f893ff)))))) (q (q (q (q (q (w 0x4d44fd49f593ea 0x13941f481670042 0xcf64d0833c9403 0x280e27289f50a19) (w 0x13940c189fd13c9 0x1fc41b187f293cb 0xda41b7889a940b 0x191c4044a05940a)) (q (w 0x28263338640940f 0x1612505c9e9067d 0x1a345034a0d8b9e 0x1ede4ba87b6941f) (w 0x25d638287a90e75 0x26fa508c4890bd1 0x10644a04a138832 0x161a4a0c06503fe))) (q (q (w 0x19843204a1587f2 0xa544df89ee942f 0x281a4f7c24b0516 0xd8c4f74a198a6a) (w 0x27be32981ff06da 0x281a50cca190fe1 0x139c4f946598cb2 0xe1428b868a9437)) (q (w 0xd2450d80f9063a 0x11c427386590c82 0x194c4f787f11432 0x1940ff83e90832) (w 0xe16401859f0b42 0x15ba32cca0f0c99 0x1d9c35e8a0f8ee6 0xc8a50ec4ff1433)))) (q (q (q (w 0x287e35982050e3e 0x283232cc6590fe1 0x16f41308619040a 0x26fa510c4b705ee) (w 0x1e6c5104a2387d2 0x1cf435a86b70e0a 0x8142c246b78e76 0x16f417b8a2184c2)) (q (w 0xfbc19584f8944b 0x1d5c30c843d141a 0x1c2435a86b90f32 0x1a2c31b8a250e0a) (w 0x1014231849d0bd2 0x16f417b84b71006 0xe8c1ef4a0d900a 0x283451187e7144b))) (q (q (w 0x202440282f70d6e 0x200c110868d0d26 0xa2c3f7864d0ff2 0xdb41b1824b05b2) (w 0x1ade03281ff0ca6 0x19623b4c7a90ed1 0xe142cf85a10d6e 0x19663d48752870b)) (q (w 0x1d4e22186b78eee 0x195c3414a0d8ae6 0x1c443d186a6944f 0xadc2f44a29801a) (w 0xa0a515c5830b0e 0x28b62f482b3056e 0xcda517c3af0539 0x1ea43824a318cde))))) (q (q (q (q (w 0x28ba51ac7991467 0x79c4b64a2f8756 0x28de1ab81e103c6 0xc64320867906ad) (w 0x15cc4bb87269473 0xd1e1df8547068e 0x28aa4bbc9a50665 0xc4419949a58806)) (q (w 0x28f62f185829477 0x190251fc5e30b09 0x1aba520c31b0cb6 0xc5408246af8d62) (w 0xacc3128a108d63 0x85c2c282830b0e 0x47c010462586da 0x290e18b86409423))) (q (q (w 0x1cac522c77d0ed9 0x26d608f89b4948f 0xf6a524c3170539 0x29362b78a4b932a) (w 0x18a2527c4b70ae9 0x251a528c6310566 0x79c0744a539432 0xb4c137824a94ab)) (q (w 0x296632f829c94af 0x2512523ca470685 0x255436f49458286 0x29763be875694b7) (w 0x9942218a5f8e12 0xbdc2de84b714c3 0x299635d86e694c7 0x4e40bf4a678302)))) (q (q (q (w 0x29ae254857494d3 0x1a9e35486a70019 0x602354c48b0b05 0x1fc531493d927a) (w 0x29be0cf81dc94db 0x285a538c07902fd 0x1c5c3ca4a7389d6 0x29de09c817a94eb)) (q (w 0x7fc1238a4906ad 0x29e6188832e9493 0x15d428fc51f0e09 0x1c2e35d870a94f7) (w 0x10fa396c6bb0e59 0xa7253ec5750d6e 0x16f42214a7f847a 0x2a0e03f8a81896e))) (q (q (w 0xa22392c6bb0e49 0xd8c51d4a299452 0x2a1e35b8574950b 0x12e4544ca7b04bd) (w 0x1fc53187e105ea 0x1e425e8a889517 0x2a2c47b87d705ee 0x29f625c8a7c8faf)) (q (w 0x2a2603f8a631159 0x2a2e10283ef0b0d 0xa22546c4b70879 0xedc34547118e22) (w 0x1102548c33f151f 0x1d7c2304a9380fe 0xeb41d4829c8ebf 0x18e41c18976952b))))))) (q (q (q (q (q (q (w 0x1e743cd43838b9a 0x15d430c87790f37 0x12dc5438a8092ef 0x2a6635b843c952f) (w 0x2a6e3468693125d 0x290254ec3050539 0x1ee436f4a4189da 0x1aec3d047b98e3e)) (q (w 0x29a35dc7410c32 0xad41984a9f8072 0x1d563ce87549543 0x40418e4aa38dc6) (w 0x2a9e5518180954b 0x2a02554c36314f1 0x15d2553c07f154e 0x2ab60c08aab8ad6))) (q (q (w 0x1612557c363127d 0x5041a24ab18bca 0x254e4a9817e9567 0x1a8e35186a10019) (w 0x2aa419880431421 0x28461888363152a 0x1b8c55ac79d0e0d 0x2ae61028586956f)) (q (w 0x524523ca470a05 0x3ec07a8a389577 0x2aa419880430042 0x294a51cc31106c6) (w 0x173452c4a538a8e 0x2aa62b0868a94b3 0x91c5084abd8cba 0x5140bf4a1183fe)))) (q (q (q (w 0x2b063d486e0957f 0x2b160bd8ac38e76 0xd12563c10702f5 0x195c3424ac9877e) (w 0x295e0ff8a569597 0x602566c1431065 0x1dcc2ba4acf80ea 0x279c4f588ec95a3)) (q (w 0x240c482888b14da 0x194110840507d2 0x1ec437949e78b3e 0xbcc006820b0d42) (w 0xf7c014813b028a 0x1cfc191817b0302 0x1ad435c871f0dc2 0x1dd43bb877b0d66))) (q (q (w 0xe6c25b8a6d0ae6 0x10644f746a1821a 0x1ad62cf806507d2 0x92c370c3630ca5) (w 0x20bc52a87cc93d7 0x1cac0bf8ac900f6 0x1db435e86b90dba 0x2a7c28181490ece)) (q (w 0x1a2c31c83350a7a 0x118c2358495093a 0xfa4445842b0292 0x1ae6444856d080a) (w 0x121c238851b0d15 0x108c27289db09f2 0x1db644985a107d2 0x71452981df105d))))) (q (q (q (q (w 0x1ae424e83b50392 0xb643b6888b0856 0x220c145829505b6 0x194c1b1824b14ae) (w 0x88420288930d6a 0x1944dc83850b42 0x25ec4b883e903fe 0x211453688388d73)) (q (w 0x7240e28a5303be 0x1014344869313ce 0x12741c285a10442 0x71603283e90856) (w 0x843b6c4030b0d 0x25c40e283b493cf 0xa5414586b912f6 0xa5c35a82d905b6))) (q (q (w 0x279e18a89e6838b 0x140a4f7c21d0041 0x26fc1da47678ece 0x25ec1f481c50846) (w 0x71614b82950516 0x190418a8a0102e5 0x143424384710a36 0x108c27289db09f2)) (q (w 0x7fc03289b90b3e 0x26fe14b824707d2 0xcc419b831513dd 0x279e19289e693df) (w 0x1f5c07481c701c9 0x13a427c85810c5a 0x81454f821d0042 0x14f44f789e7066a)))) (q (q (q (w 0x167c2d08221080a 0x25c40ff89b9070a 0xb6c35c856d12f6 0x11ac23181c505a6) (w 0xfa44df842b092a 0x71603282970d6a 0xf7c0e3cac302fd 0x5fa3ebc07f0d73)) (q (w 0x7144f549bf80fe 0x71603281ff12e2 0x1a2a4f3c1490ecd 0x14fc28649eb879e) (w 0x280632388c693df 0x280252ac0b501cd 0xe745054a9f92f6 0x143409c834295a7))) (q (q (w 0x1af429f872715ab 0x12dc4148ad10d42 0x108c27288fb1446 0xe141108405083a) (w 0x25ec474887d1256 0x1a8455d89088d43 0x88420286471536 0x1a8654f897b070a)) (q (w 0x1af6282898b0ae5 0x39a393caa302fd 0x29b454d4a9f8612 0x884202841911f6) (w 0x1a841208899070a 0xfe422b4a6d92f6 0x1ce450f8a149547 0x43454d82f707be)))))) (q (q (q (q (q (w 0x288c21588290736 0x167c03283e914da 0x90444c892b070a 0x2ae250fc97b0d42) (w 0x1acc38f832307fe 0x60428d86df08e2 0xd241cd810d0c82 0x288c329807f1052)) (q (w 0x107421184e511f6 0xfa44958899143e 0x1a84120897b0b3e 0x1c7e32386b3870a) (w 0x287e27483190c81 0x484536c19d0209 0x22043498a889573 0x1014110871f1142))) (q (q (w 0x2a2620c81c5070a 0x22b255dc3c90d15 0x1f043b98693149e 0x228444d81490ece) (w 0x2a2412086a11146 0x108c0e28385080a 0x1dfa544c64d0832 0x15bc0838a6794ce)) (q (w 0x143403f853f13b6 0x13941b3834f1102 0x22ac03283e90856 0x8408389fc93b7) (w 0x4e40b3868b02f6 0xedc418897f0ace 0x1cfc37383db1266 0x1dec3bf877d0e86)))) (q (q (q (w 0x1a4c45684b70aea 0x13ec2b681ff0746 0x226c45888ab09ca 0x22ac511881113b6) (w 0x10ac32980450e3e 0x25ec1c285a107d2 0x194544864d038a 0x1a42548aa2808b)) (q (w 0x1b743b9817f0aea 0x228c0a487670f82 0xe1420286a11136 0x11420e864d038a) (w 0x11c41f986a8870b 0x22ac29f868b0cba 0x18b42e786648d43 0xbdc3e788ad09b2))) (q (q (w 0x1ef41ef82e505ea 0x15bc3bd877d0e7e 0x288c40883a30d42 0x167c1f488ab1102) (w 0xd9c54481c50b42 0x1143298385069a 0x1acc45840458c8e 0x25ec0e2864d008a)) (q (w 0xdbc34688b0808b 0x71602286530c9a 0x38407480b709b9 0x26542ba434d83de) (w 0x1a8604880e2870b 0x194a359c07d14c5 0x1c7e02286e786d2 0x3a4070848509b9))))) (q (q (q (q (w 0x276e1b886528ef7 0x1f921a3c14d068d 0x268a4fec3dd05ea 0x1f9442482fb077e) (w 0x1f924d1c1ef03ca 0x298c034807d069a 0x295c125889905b6 0x108c47d865306e2)) (q (w 0x10140ff8221083a 0x1a4c54d856d00ca 0xd3638f897b008a 0x284e1f4892b1425) (w 0x125403480e90fc9 0x23ec2158a630d66 0x92c44c82db1426 0x884329837114ae))) (q (q (w 0x1941f4840503fe 0xd3438f80451536 0x231c11089a312f6 0x11438f897b1536) (w 0x118c235853c869b 0x1941f4842b1347 0xd3449589410ada 0x280a509c04512f6)) (q (w 0x284c2118653030a 0x24ac03283e903fe 0x1f92509c04512f6 0x298c35980690ef6) (w 0x295c125889905b6 0x108c47d865306e2 0x10140ff8221083a 0x1a4c54d856d00ca)))) (q (q (q (w 0x284c38f897b008a 0x6b408186408ef7 0x76433b8561154a 0x4e40a6884903c2) (w 0xf7c39b87c10ece 0xa5416d82d905ee 0x10140ff824b1132 0x276c48488c700ca)) (q (w 0x20a41cd8a130ef6 0x1142cf8a9b069a 0x1c7c4bd81c5063e 0x27fc48141c58c9a) (w 0xfa42118a02869b 0x1d9e32381c48e3f 0x197c12583c70d15 0x2aea3bdc1ff052a))) (q (q (w 0x28c0ca4a038cbe 0x288e09c85029427 0x1a2a544c2f507bd 0xb6438f89f513ca) (w 0xda41b8824b052e 0xfa40ff865309ca 0x198c2b685a100ca 0x7162118045038a)) (q (w 0x13e238fc36f0ca5 0x6240f780bb0082 0x1a431b80e901ca 0x1acc531868b0f9e) (w 0x2284231849d092a 0x101411089410856 0x22ac2d0806507d2 0xb6c16c8693115a)))))))) (q (q (q (q (q (q (q (w 0x25e452b824b0516 0x7fc1b4836f06e2 0x1d9c02280650c92 0xad41da4045838a) (w 0x2a1451c877b038b 0xfa40ff8a110482 0x167e2d0859f00ca 0x11632680450ca5)) (q (w 0xf72359c6471149 0x191c48a433d867a 0x193a3bdc8a50ecf 0x12242c2494186c6) (w 0x1c7c3bd49e58b0e 0x193434a80450d1a 0x41c2cf86b28ef7 0x1a3448a890f02fa))) (q (q (w 0x1c1c3ce86e3093a 0x1c043e089e71176 0x16f417b807f04ca 0x106447786931222) (w 0x1dec3fe842311fa 0x1a540228221080a 0xe741ef459f8c9a 0x20f41e78aaf114a)) (q (w 0x22ec2cf81390286 0x1ea43e0873b13ce 0x16f413287050e02 0x106447e88ef00fe) (w 0x245420282210846 0x1a4c48882f70d1a 0x193434a877b0ffa 0x2b141ef459f808a)))) (q (q (q (w 0x1ad635a842a8e0b 0x1c1e34a868d0ecd 0x1f0602287a98c9a 0x243c03283e90d69) (w 0x1a543e088a50b3e 0x13e22cfc0450c9a 0xfbc4dc86b589ca 0x1c243be87570882)) (q (w 0x23bc03f85bd04ca 0xfa4202859f083a 0x24443bd87fd05ee 0x1940ff82210d26) (w 0x193434a87c1114a 0x25c4359459f808a 0x167c446868d122a 0x167e022864d0d2a))) (q (q (w 0x1ace0a089531565 0x16f41328ab70301 0x1fc132475780fe 0x1f0625d84428ef7) (w 0x169a4f3c0c701d1 0x180c14e49f58afa 0x28e62a9850a9423 0x5a452bc4ed0a1d)) (q (w 0x2ace272850e950b 0x6b255dc16911cd 0x156c3434ac589ce 0x18c032835895a3) (w 0x26e61f489b895af 0x6b256cc57d0b49 0xe41994adb8a3a 0xcca56ec12b032a))))) (q (q (q (q (w 0x1e743c14adf825e 0x7460e881b88f07 0x712570c03b09f1 0x716199833106fe) (w 0x1e92571c12f0661 0x67c1c74ae59296 0xdc01c8336871f 0x2ba62ec867295cf)) (q (w 0x169a4e3c2d5138d 0x4bc27c4aeb80ba 0x2bbe31e832e95db 0x2bb2578c63d0665) (w 0x123c05d4af389ca 0x1abe357800c95eb 0x211257bc07d0889 0x78257cc8c3029a))) (q (q (w 0x17d41274afb818e 0x2bf634283550bfa 0xed21e6c3cd139d 0x87419949cf852a) (w 0x2c0616e835495ff 0xc4449f82d906b1 0x2c1621084549607 0x1a2a550caa10665)) (q (w 0x2c261db8b078bd6 0x1d02585c5790329 0xf3449f47418e86 0x2c3e2048598961b) (w 0x160a588c06106a9 0x168a589c5db07ea 0x1d0c3784b158afa 0x2c5e0ad818e8de3)))) (q (q (q (w 0x1a2434385fd14b1 0x2c6e3a083dc9633 0x2c762df85bb11ed 0x2c7e188815b1305) (w 0x1a1a590c6350b11 0x2c8e52c829d0792 0xc72126c1ff0499 0xfa4218431d8402)) (q (w 0x181e2e486068863 0x10aa216c3e90859 0x7fc125442b87d2 0x9460ff82508497) (w 0x10ba127c1ff049d 0x171c2f4442f87d2 0x87e0fe821e8bd3 0x2c7a552c38b1549))) (q (q (w 0x7f44e34b1f86c2 0x175e2e185d6938f 0x8ca2eac5c30ba9 0x7ec11b423383f6) (w 0x8d60fd8234846f 0x104a1f8c3e307e1 0xf9420a441387ca 0x17c62e285f0882b)) (q (w 0x82a2f9c5c50be5 0x7e4106420b83f2 0x2c961b38652841b 0x28b2564c14d1591) (w 0x1ab40064a2d8b8e 0x1a96352800c8d5b 0xa22006c6ab0019 0x1c3c14446ab8e1a)))))) (q (q (q (q (q (w 0xa2638982888e1b 0x1182387c75b08c1 0x1d8423047138eba 0x11863b184608eb7) (w 0x1b3a23ec76508f9 0x1e7423e46cf8f3a 0x1b963be86e488fb 0x1bb2377c77d0ddd)) (q (w 0x1d0c36846ed8e86 0x1aae3d886aa8da3 0x1a92387c7b10e1d 0x1ecc38646a58f66) (w 0x1c4e3d987128e1b 0x1b52361c7a30d85 0x1e8c37a46d58f46 0x1bf63d186fc8deb))) (q (q (w 0x1d2a3a1c7a30e8d 0x1e4400647478f46 0xa263c88288801b 0x1b2a364c7710d91) (w 0x1dc436c46cb8ee2 0x1d2e3b8874c8db3 0x1d6a356c7710d59 0x1cd4399474d8ee2)) (q (w 0x1be639a86f88e67 0x82362c7350d89 0x11a4010473591be 0xfae1f5802088d3) (w 0x821f3c3e70041 0x2374010475b90b2 0xf861f080208ebb 0x821f4c3e90041)))) (q (q (q (w 0x119401043ed87da 0x11be237802088cb 0x823b0c8870041 0x23ac01047639196) (w 0x1dc647180208ecb 0x823bec8cf0041 0x235c0104791916a 0x1e8e3fb80208f3b)) (q (w 0x823d8c8d30041 0x1f5401047b3913e 0x8640b80208fab 0x11c200fc01f08e1) (w 0x5423847f790ba 0x6e00d8470802b 0x1cd2238c8730fed 0x804552473590e6))) (q (q (w 0x1d6e0fb875a8fef 0xf823aec8710eb9 0x80c1f643e190b6 0x1d86426876087db) (w 0x1d923b1c8610ec5 0x21dc3b8476590fe 0x1df6432877c8ee3 0x1e723c8c8550f21)) (q (w 0x1fb43d1479d90da 0x1ec643487b08f47 0x1f523d9c8510f65 0x203401047cb8f96) (w 0x1f56524835a8043 0xefc4b189a107ad 0xe6c1ce882887af 0x205e26b8aa2901b))))) (q (q (q (q (w 0x5400d801f11cd 0x5541f34859924e 0x554473485d82be 0xefc4b1488782be) (w 0xc4c2ee83b4913f 0x2bc419b83330b0a 0xed419848b5842e 0x232e31c865f1542)) (q (w 0x233e10b83150665 0xf6a469c3cd06ad 0x102445348d793aa 0x17d431548dd9142) (w 0x1a1c16f83d291bf 0xcca471c657144e 0x258e18888eb842a 0x29261ce83a31021))) (q (q (w 0x2a8e41c83bf116d 0x1eca1ebc39b07ad 0x1692552c15f02aa 0x15f42fa8b278482) (w 0x28d651a86189653 0xbe403c84bd04ce 0x2cb60a088469657 0xcba597c1390a1d)) (q (w 0x12dc2224b318086 0x2a1e54384449667 0x28a259ac53f0a25 0x1a1a514c2250456) (w 0x4ec3534b378cae 0x12b425984609673 0x2cf608581809677 0xe3a59fc5430add)))) (q (q (q (w 0xcec132438f8626 0xbdc1ef4b4182fe 0x170c2e286129687 0x7ec0fc8260968b) (w 0x2d260b38104968f 0x47c0ce831509da 0x1c2c5328b40823f 0x54400686da9683)) (q (w 0x1d343c585d682a3 0x2d2e09d83408db7 0x2cda5a6cab50f55 0x157442c4b4f8ace) (w 0x2d4e034826696a3 0xe9e1d382890e5d 0x142a006c00d0dad 0x159c28546d7883a))) (q (q (w 0x2d5611485988e5f 0x2d5e091813507c1 0x25225acc41b089d 0x4243564b5b882e) (w 0x2d7e113834296bb 0x18425b0c0b501c1 0x2ce25b1c5c30b8a 0x5bc4be4b39828a)) (q (w 0x13940fd8ad492fb 0x267e0b6899e95ab 0x15d25b2c6f103a5 0x41c27c460d8c1a) (w 0x59c0b688e696cf 0x2aee0b88aba96d3 0xcdc19a831106e9 0x2db63478a2696d7))))))) (q (q (q (q (q (q (w 0x27fa5b7c3cf166d 0x1a3c59b4b718272 0x172416e8a2e96e7 0x3408b4b7583fe) (w 0x2dae1028b6a801b 0x165a029c0530b31 0x14a5bbc2c70586 0x29943d7405380a2)) (q (w 0x2dee2b3884896f3 0x98a5bec5f50c61 0x2de43254b7f80fe 0x192a5c0c17f16f3) (w 0x1eac3254b838f5a 0x10742d14b85956a 0x21225c4c5f5170f 0x1fc2214b8b879e))) (q (q (w 0x2e3e077800c971b 0xf6a5c8c04707cd 0x11125c9c3970776 0x1b455f4b958972) (w 0x2e5e0178262957f 0x26625ccc5f50d15 0x4d43b24b9b89ca 0x2e7e5bc817a973b)) (q (w 0x2e863258b4d04cd 0x2e8e0c08ab704cd 0x2e425d2ca5d0f59 0x27543254b9183fa) (w 0x5041a149d587be 0x13e4243853c974f 0x2eae2f0899a9753 0x13240734bad875e)))) (q (q (q (w 0x14e43f24baf8192 0x7c1f44bb18f8a 0x1d343c585d49767 0x2ede2b5817e976b) (w 0x2ee617382ef0e29 0x2eee2fc82470b49 0x1df25dec68f1759 0x240c00f80150036)) (q (w 0x1cc639883c2977f 0xf745e0c97504c9 0x2f1631a868a9787 0x27ca5e3c3a3104d) (w 0x5c42874bc98246 0xf343434bcb883e 0x2f3632b868f175a 0x10145e7c4e50a25))) (q (q (w 0x1d4e3a9857497a3 0x2f4e560873b07b5 0xd02561cac30301 0x264c2ba4bd592a2) (w 0x2f6629a885897af 0xd125edc22904c5 0x139436b495392a6 0x2f7620b850a8daf)) (q (w 0x21625e8c13917a1 0x19ca5efc4c1099a 0xb7c5914be18cb6 0x2eb65d68b37144e) (w 0xa7451785e10ce5 0x2f961f7844097c7 0x16925f3c01b1721 0x1a4c2fa86830c6a))))) (q (q (q (q (w 0x1a0c31a85a297d3 0x1a4c5f485f5008a 0x1e1e396878697d3 0x2cba5f5c3d11631) (w 0x159c41c4b2f880a 0x2fbe349864c97db 0x15ba359c3bf0d65 0x159c41a4bf1932a)) (q (w 0x2fd6346899a97e7 0x99455bcab702fd 0x1d045a083dc97ef 0x2fe617b85730efe) (w 0x13725fdc49f0d15 0x2b040bc4bfd892a 0x2ffe25a857482f3 0x300610081fd065d))) (q (q (w 0x144a601c6390665 0x15ca602c139080a 0x30260c08c078ad6 0x82605c4290a1d) (w 0x2eca606c133026a 0x1dc25d9c417083e 0x303e491801f0036 0x25aa608cbd50e6d)) (q (w 0x15942854c1389ca 0x1dfc2ba4c15882e 0x30360918c0c982f 0x169c2d182dd0495) (w 0x306e26c84549833 0x190260ec73707b9 0x2a1428583ed0cee 0x2a16114833c8cef)))) (q (q (q (w 0x48c27c4c1f877e 0x308e1148bc29843 0x181a598cb310661 0x2cdc5138c2585be) (w 0x2fd62458bf4984f 0x113a614c3bf0679 0xfde04a83f7099e 0x1a12615c4ed07d5)) (q (w 0xcc2616c5fd07a2 0xcd2617c133152a 0x1a643264c3189ee 0x30d60a0883a9867) (w 0x15ca5cac07b1729 0x124e255843d0926 0xf7261bc06f02fd 0xe841ef4b7796ee))) (q (q (w 0x5041df83409873 0x104e02a84129877 0x75e0a083bf03ad 0x30f61de822f067d) (w 0xf941f1843d1191 0x3a401a80e6987f 0x15262a485729883 0x1902621c23906a9)) (q (w 0x15742854c4589ca 0x168c2cf85a4988f 0x3d400a83e88b3f 0x18c27c852f0a52) (w 0x312e4c987ac9893 0x2ea626c7890ba9 0xd607380e9006a 0x1942627c13906b5)))))) (q (q (q (q (q (w 0x72c05d4c518d2a 0x3a4158803d091a 0x5643b0403d81c6 0x18fc57640bb82a6) (w 0xac656e803b0397 0x2baa246c5cf0b15 0x16c0c84add80b6 0x14e44074aeb86b2)) (q (w 0x278e4f1856e98a7 0x93a62acc4b0ae5 0x315e03282dd0b42 0x186262cc0910329) (w 0x2341f54c5b897a 0xbec25e897698bb 0x318624e842c98bf 0x318e276850f0a1a))) (q (q (w 0x2140f481590325 0x63c02c81948327 0x319e578858698cb 0x3aa634c4a908a1) (w 0x19144404c6b816a 0x31be29f868698db 0x31c62ee821b0b09 0x1692639c5b91129)) (q (w 0x15ca022c5a3008a 0x15f42c24c758a8e 0x31e62be858298ef 0xb7c5804c7b8b9e) (w 0x4d4091876085bf 0x31f612489f49603 0x2c461888b11155d 0x20ba63fc061049d)))) (q (q (q (w 0x15f40224c818ace 0x32160a485009907 0x2962643c41d0899 0xf34344868705be) (w 0x322e4a585029913 0xcfa646c54113c5 0x5242814c8f83f6 0x324e4a887a49923)) (q (w 0x2e4264ac57d0c81 0x325e19b8331062a 0x221264cc10d02f5 0x326e1b6817f00fe) (w 0x1a2264ec0f707c1 0xb840f04c9f8bfa 0x4b464e4ca18d12 0x328e32288e4993b))) (q (q (w 0x2272652cc911199 0x16e45464ca78c8a 0x192a654c3e307ca 0x25a2572cc9115ca) (w 0x2e6446a496987ca 0xf9447085f10b3a 0x195c345459d88be 0x32b610e83349957)) (q (w 0xe2c1c08645113a 0x32c61f08caf835a 0x446574cb381fa 0xbc453a859c995f) (w 0x29d646c885705f6 0x22142ce85bb04c1 0x1c5c1b582050f2a 0xe441cf8331066a))))) (q (q (q (q (w 0x140c19d8a7507be 0x1d04385894b0f02 0x215c1f287af0f4a 0xee41de83b711b2) (w 0x1a3c64f8be28b3b 0x29d632b88db10b6 0x180465ac4190b45 0x232465cc57d196f)) (q (w 0x23842d685b911aa 0x192c29a801f14ea 0x68c322889d0b3a 0x236c65783e10202) (w 0x205432b8c9d076e 0x167632188e90a72 0x32be46d8535003d 0x7a40f080c91962))) (q (q (w 0x32cc1db859d0fa6 0x327432188e90a72 0x32c629c88148b3b 0x1674659c53f1439) (w 0x4540db459d87ca 0xbd436486d9015a 0xc46c88571772 0x6b2001c45b0016)) (q (w 0xdac1988313062a 0xe5444e8003110a 0xa8c29c88150736 0x1bb41ed83dd0722) (w 0x5d40cb87af0e82 0x85c19b4003993a 0x17d4341400b86d6 0x238446a868f022b)))) (q (q (q (w 0x6de32b85bb0b6a 0x233c1c083b10359 0x6dc442836b0016 0xc322864b113a) (w 0xf946598003993a 0x116e459851d0b3a 0x116c2cec64311d1 0x5345b2876e88b7)) (q (w 0xefc36cc9690a8e 0x65c22d8857906a 0x1b2c38d445b9166 0x183c12b80bf05fa) (w 0x192c15182c301aa 0xf7419f81d50ae6 0x1bc43b987a507b6 0x1dbc4a587410e5a))) (q (q (w 0x261df800908be 0x8841b5821704f5 0x1cb4322833f113a 0xefc3a083dd05ca) (w 0x1eb44c9856e817f 0x95c0eac64b01ab 0xf7405f8885067e 0x2fe1df87410e5a)) (q (w 0x2fe05f877f0add 0x14fc321800311d1 0x234441a83bf017e 0x2fe27289648007) (w 0xa12bc0910319 0x234422d88cd017e 0x1102001c51d1166 0x155c344445b974a))))))))) (q (q (q (q (q (q (q (q (w 0x14c4474445f8bf6 0x7c00a83e08c1f 0x183e321860e8e37 0x16fc22040038006) (w 0x306246cc3e307ca 0x232446a841d0afa 0x259644285bf0b6a 0x6425b2c2b7043d)) (q (w 0xf945aa4cb38146 0x2e965d2864a9977 0x236603f85bf11b2 0x1a2265ec99911a9) (w 0x324265fc5fb0ad2 0xf82660c7a51296 0xdd2661c0f70262 0x33161988335042e))) (q (q (w 0x40407b86490762 0x6ac1c08cc4998f 0x6ae08080f70c92 0x19241ed83911989) (w 0x252c2868ca4998b 0x2852652c3e50f4a 0x332e10b8cc98afa 0x16b444288c911aa)) (q (w 0x329432581b70b72 0x32bc2b48a7511c2 0x68c07e8103076e 0x6de1fc858a8347) (w 0x32a43388a759192 0x23242d988d4994b 0x162c2c283f90afa 0xcd465288e10bb2)))) (q (q (q (w 0x192c4668965042e 0x252c3d386591922 0x68c66287370e76 0x331c30788d10356) (w 0xc3fa851d07ca 0x40407b859d1166 0x8541ba40f7994e 0x329c5ab8331066a)) (q (w 0x6c40d6838b0702 0x3dc1f086490a3a 0xe2ce8cb10006 0x30b207bc1e510ad) (w 0x257c0bd41018cae 0x143424e850e8347 0x68e0d185028357 0x27da1c5c53111a1))) (q (q (w 0xdbc198485783d2 0x7a404e818a93ef 0x32be3468b36994b 0x3316001897b11c9) (w 0x2ea2663c48709f1 0xb941ef4ccd89ca 0x326c03f88850502 0x122667c17f00d2)) (q (w 0x40c1f583fb043a 0x88466788c91752 0x5fc034874110b6 0x6ec054814914ca) (w 0xf94648876f0dda 0x22745ab8ccd119a 0x205447481970c8e 0x23341f28149148e))))) (q (q (q (q (w 0x191c44e8b57199a 0x205447483a311d2 0x232453e87d28153 0xf9403480990122) (w 0x191c44e481587c6 0x6b41c089f714fb 0x32745d4863f0206 0x2a647480a90fea)) (q (w 0x3dc0ca836f14f9 0x33144748197102a 0xc47283e11986 0x27ec45984e5119a) (w 0x27ea07bc3e11986 0x147466280a91986 0xf8400188e51166 0x194c64d8a7c902b))) (q (q (w 0xf94648876f14ca 0x12a422b49f78292 0x27dc46483fb0aea 0x29943b9817f00d2) (w 0x524648876f1296 0xf9440a84e5119a 0x3dc3fa83e111d2 0xc4728cc50152)) (q (w 0x3de46888b30a3a 0x233240ac4231291 0x7c1df86d90356 0x3f40ce8835198e) (w 0x2a466180f70206 0x14740cb88b311b6 0x2344662800311ca 0x1a4c52788e08153)))) (q (q (q (w 0x3f660883da81ef 0x1a1a36cc2f507b9 0x22721c6c38d070e 0x23a464dc6470e3e) (w 0x330e34a864c993b 0x3316442836d14f9 0x2a2666c69d0c99 0xe00188e51986)) (q (w 0x142a054c1ed0af5 0x18c2864ccf89ca 0x10942884cd18a16 0x6c66ac16d19a7) (w 0xefc1ee4cd78352 0x336e2728cd099b3 0x74c377c6ef0e55 0x5045d38cdd877e))) (q (q (w 0x8a464d87f517e6 0x337461d4cdf8a7e 0x25c444e4cdd8282 0x337c4428ce18c8e) (w 0x23a266fccdb032e 0xc4598cdf12f6 0x125c275801a99bf 0x115423f850f0a22)) (q (w 0x144a23fc05b00c2 0x19ec2d44ce382da 0x19342878cd100c2 0x1612672c63b0852) (w 0x1845594ce78bb2 0x23542148ce50b4e 0x261266fc00319be 0x2b744fb88c90842)))))) (q (q (q (q (q (w 0x179c10f49f78afa 0xffc2c1858719cb 0x1fdc32085250036 0x27dc3fa83710e3e) (w 0x15f464186010cea 0x3c45988db0ca6 0x234466f88cd0006 0x193434688e91986)) (q (w 0x1fde03d817e8a4b 0x27de3418c250d0d 0x3242612c3f90b05 0xc2c3184ce987ca) (w 0x12dc2f587d311c2 0x10f42ca84a90972 0x23a23e9c3e307ca 0x3272675c68d19c2))) (q (q (w 0x291467487f50d1a 0x23842d88cbb0f0a 0x193467588850d26 0x337c466852511aa) (w 0x16e45d245259166 0x1a3c2ce4ba59952 0x32a64648ba511c2 0x2bb431f866f0661)) (q (w 0x85c4424cdf825e 0x192c08385bb1462 0x252c53287a502f6 0x1fd40a48c910ede) (w 0x191444e83f919be 0x190c474868f11c2 0x19ac2c54cdf87ca 0x23a41ba821719d7)))) (q (q (q (w 0xfe4322889d0c86 0x19ac2c14ced91ca 0x33b4576863b19df 0x1914474889d07f2) (w 0x23946548cdf0c86 0x1ad266fc8b30a4a 0x337c4668ced87f2 0x1fd4532817b020e)) (q (w 0x32a629288e51952 0x16cc13e824311a9 0x33b444288c9042e 0x1a408382e504ba) (w 0x1cdc0bf817b07ba 0xd0439589510dca 0x2fcc0b689fe84bb 0x227412e83bf106a))) (q (q (w 0x32a43d786450c96 0x22cc66f88cd0006 0x97629288e50fea 0x144a5f9c5650035) (w 0x149c0d64ca9884a 0x2dc412e4cf18cb6 0x20d42b38cdf119a 0x22cc3fa825d0282)) (q (w 0x6a212eccdf119a 0x14d4288852317e6 0x58429c8017083e 0x6a429c859c97e7) (w 0x139405f850d0a46 0x233412e8161002e 0x1494472800319be 0x2b6e1c08ada84bb))))) (q (q (q (q (w 0x2fce46d8bf30b39 0x33c42ec8adb0ce5 0x238432188e90a72 0x5c5f988c9174a) (w 0x97429288e50006 0x337e29a801a97e7 0xe34679c5230ad2 0x23a400b88db035a)) (q (w 0x23a429c851d0c86 0x244b44cf58c86 0x233467a88350a8e 0x2394001819717e6) (w 0x2612e88b30a4a 0x33a4466841f1309 0x23924b4c7731296 0x2fce29289858b3a))) (q (q (w 0x109467ac53b0035 0x33c431b88db0a26 0x5c32d81af02da 0x159467a4cf78a4e) (w 0x149c67881af19ee 0x6be00b88db0cb6 0x14e40d4856519bd 0x6a600b88db0a46)) (q (w 0x19cc28e848b19ad 0x5c56d801711b6 0x9745f981af0352 0x6a65f985390006) (w 0x20d41db8cf3166d 0x1dbc396889f0682 0x6a4466814919d2 0x97400487f517e6)))) (q (q (q (w 0xe459800311b6 0xe2a004c42108a5 0x268444f40038006 0x27d20d7c9330353) (w 0x235412ec4290486 0xc4c2438b8b66 0x6c38d40038a4a 0x14962ec8be08a47)) (q (w 0x18ba291c8db0a45 0x584669452785aa 0x1c6e15e85e88cb7 0x161a4c2c4e913e5) (w 0x12643444adb8afa 0x10642264be1892e 0x334e2728a3897e7 0x30ea66bc36f0ca1))) (q (q (w 0x19344724cdf92a2 0x156c0544cf18c1e 0x33ce15d85e88153 0x183c472869519e1) (w 0x33c62758cd08c1f 0x1cea67ac11d07c1 0xbdc30b4cf78cb2 0x33ee3cd861499f3)) (q (w 0x28aa67ec2f71109 0xfe463c8cff8916 0x1a342be860911b6 0x32743fa4d018c9a) (w 0x32ec3c28a4519d2 0x22cc67088850b62 0x1e16326868d11d2 0x1e163c28d0111a9))))))) (q (q (q (q (q (q (w 0x1d6464ec74107bd 0x22141ce85bd187e 0x194c38f8371113a 0x194c1b88cfd1192) (w 0x12dc4748ce90fea 0x1e1430788d11192 0x30fe459864d0d1a 0x22142be862514f9)) (q (w 0x16bc2de806911aa 0x1dac3aa843d087e 0x1e1446484b7187e 0x236c1f2868d11d2) (w 0x193430788d107c6 0x19645418cc4887f 0xf9432980f70eee 0x183c46888c90c9a))) (q (q (w 0x3dc64d87f481ef 0x122c2ae852281ef 0xcac5ab858b19a2 0x13941fc8b5b13e6) (w 0x10fc466865314fa 0x1e042cc40f781ee 0x27d423f8c18887f 0x18962be847f883a)) (q (w 0x23a23b5c1390681 0x3de32680f70d1a 0x3de07b8bef11c1 0x1e1626a80b701d5) (w 0x29f632b83b115d1 0x18c261fc3730ca5 0x12643154c9b8982 0x100c2c54cbb8c66)))) (q (q (q (w 0x3dc32188e4998b 0x406347810099c3 0x338447485d91989 0x232446c8885042a) (w 0x331607b88e51826 0x25925d6c68f1759 0x24cc325839112b2 0x239445987370f4a)) (q (w 0x2d2441a8cdf01ee 0x2d5c66283e1062a 0xe27288b30006 0x11521f0ccbd1191) (w 0x234420f808f14d6 0x166446a49598c1e 0x2d2629f856e92cb 0x239446c88c9133e))) (q (q (w 0x32f630788d101ee 0x13dc3e9866f0669 0x18f42be838b11aa 0x25642c2858b1192) (w 0x176465e8885042e 0x190c61d88e9106a 0x22cc3d68a5d1326 0x183c46880f711ca)) (q (w 0x1f4e3c089510006 0xe2e10b838b14e9 0x221446c85b507c1 0x20d42ec816d0716) (w 0x192c3218c3b11d2 0x239445989510fa6 0xf8600184e501ee 0x232446a83f918f1))))) (q (q (q (q (w 0xe2c44288d90b6a 0x192c32188e90bb2 0x239400183e10f4a 0xc044ee400381ee) (w 0x1a412c8a2f110a 0x8840bf864b15d2 0x29943d2868f0cae 0x1dbc4a58a4711d2)) (q (w 0x233467481490c86 0x236c42d83e50006 0x329c07b88e51166 0x113a001c0f711ca) (w 0xfe44b4825994d6 0x191444e8b570836 0x23a429a852b0a46 0x23845d288c919c2))) (q (q (w 0x183c46888b30006 0x2e0a1c5c0f711ca 0x60444286e50b76 0x2d5c1c58069011e) (w 0x23845d288c9020e 0x2394322889d0006 0xe2e30788d101ee 0x16b4228841911a9)) (q (w 0x15d432580690952 0x29943b987a502fe 0x33a40a4876f1296 0x148c1c58ced119a) (w 0x3384474852b0a6a 0x23845d288c907f2 0x183c46888b30006 0x1132001c0f711ca)))) (q (q (q (w 0x105c260838b87f2 0x1dbe1cd89d487c3 0x12a434785fb0c51 0x192c3d68a5d087a) (w 0x3dc47283e307ca 0x85c65347d38bb2 0x221446a857d0b0a 0x17643e985bf0b66)) (q (w 0x1f4e47080f711ca 0xe4459ccf513e5 0x113422b863b0836 0x25661fc85830b16) (w 0x1f4c46484c10bb2 0x1f4e00187f511c2 0x27cc01c808d19e9 0x162c24a863b08a6))) (q (q (w 0x25661fc89590b06 0x23404c895d1165 0x113422984970932 0x127c34148b387f2) (w 0x22cc4eec49d12d3 0x23244ac866b0cae 0x14ac29187d3174a 0x239430788d10a6a)) (q (w 0xe00187f501ee 0x1672291c497089d 0xe07b88e50006 0x142a07bc5470add) (w 0x2f84317459d885a 0x1f4e275850c8c1f 0x160a459c16313fd 0x2d942c149598c76)))))) (q (q (q (q (q (w 0x2d5e31d8a758b0e 0xd841b48ca31139 0x4744c24b658006 0x2bb43388958930b) (w 0x2274188812f0662 0xc321864511d2 0x194c4724b8396ca 0x2baa5b2cb651706)) (q (w 0xbdc64e4aeb82be 0x2e9612083589707 0x239258dc3b71635 0x151c27f4c9d8dce) (w 0x2a845864ca387ca 0x22741888361025e 0xc46d885b0c8a 0x217264ec003193a))) (q (q (w 0xc42d8c9d0806 0x46c199485b96ca 0x1bf411b485d842e 0x32761e7835c96cb) (w 0x28ea653c35f0661 0x1fd265ec35f042e 0xf6a46cc85b11b2 0xf241c74cc5873a)) (q (w 0xa7452c8a95071f 0x30aa66fc3090606 0x30ae288850d0852 0x338610b8313065d) (w 0x115c24f805d0861 0x17d42d44ce9889a 0x33f6023821e99eb 0x9fa15ac583056a)))) (q (q (q (w 0x28bc196828305a6 0x16641668232865b 0x15f44c642338b2a 0xd8c0998332931b) (w 0x16e43254d018622 0x6c00f87a29a07 0x6b2682c803002a 0x132c00d4387870e)) (q (w 0x16e448d4d07897e 0xf345654d098b66 0x34360a483409a17 0x14e44124d0f92a2) (w 0x248c00a8c0e9a23 0x311e2758c46981f 0x9f21c3c38703b5 0x344e0498211060a))) (q (q (w 0x82a68ac5e70b11 0x1ab437a814f16be 0x181a68bc7150e22 0x213a170c2e1094a) (w 0x254460e4d198c8e 0x1f2404e884a983b 0xf6268dc2fb05ee 0xbec5124d1d8e6e)) (q (w 0x1d6c0958afe9a3f 0x3486188815f02aa 0x25125e9cbd302f5 0x1d4a691c07f0812) (w 0x7ec5874d25896e 0x349e0b1850e961f 0x2dfe0fc81fb16fd 0x21e2475c13511d5))))) (q (q (q (q (w 0x4ac3ad4d298c86 0x23ac3ad4d2b8236 0xd6411f81231a5b 0x9fa697c35f0622) (w 0xf32698c215006e 0x1d6c02c827f041e 0x21bc0fb83531a62 0x34b21a9c0f506be)) (q (w 0x3d41a9835500c2 0x32f41af83111a5e 0xd7c18888ea86a7 0x2b661238ad89a5b) (w 0x2dfa60dcc1b0f91 0xfe42284b7f970a 0x101460d8874970b 0x166417b82f500d2))) (q (q (w 0x1c2c3c08b4704c6 0x7e40fd87af0f4a 0x190c4c4887c9837 0x16d443589898afa) (w 0x21d42df8d2f90be 0x21e41a9884b0b76 0x1a44d74d318dc2 0x192c3d7870b04c6)) (q (w 0x7e40fd86e110f2 0xd841a9884b1a62 0x18b24d7c3611a42 0x1e43e484d90bea) (w 0xb940fc81fb04c6 0x1c2c5a382f710ea 0x192c60d886b0f5e 0x34c43f58b7f10be)))) (q (q (q (w 0xd4c42589af10f2 0x176443e49af8dc2 0xbdc43a8b7f8c86 0x1ebc3858b47135e) (w 0x34c437088790c96 0x2e221a9c3531096 0x165c43549af8afa 0x306e03c81809713)) (q (w 0x16ec690c2f7168d 0x34ce2ec8c769a63 0x16cc4358d35842e 0x1ca43c185969a6f) (w 0x34e631f83328f07 0x34ee5178d2b192d 0x2bc457780a30659 0x176469b858510be))) (q (q (w 0xcb610b886f03ee 0x161c11e82431a75 0x21d269dc57d04fe 0x21aa69bc5b91a6e) (w 0x16b442f8d3d9996 0x34f669e884a9a7f 0x34de69b85bf1095 0x2ac26a0c1490685)) (q (w 0x33b442f4d438436 0x2d3a6a2c64b1a6e 0x2e9c647882b076e 0x6c1f64d4783f6) (w 0x304c295812316b6 0x217c50a84e50a6a 0x192c6a28d370656 0x218c6a389510f4a)))))))) (q (q (q (q (q (q (q (w 0x1fac1a9885310de 0x9626a2c64d10f2 0x10141fc817f00d2 0x192c69b885f1922) (w 0x2914372853110ce 0x25443d2872b1326 0x1fac6a281490686 0xd4c429864d10f2)) (q (w 0x34dc697425983f6 0x34c443a8a458c96 0x1ca44a88ab50f4a 0x29142dd88749a5f) (w 0x17d45654a458c96 0x1e5436280809a8b 0x98c5a385f105ea 0x2c3c2cb8599081e))) (q (q (w 0x351443580818b6a 0x1c2c3c08d3110ea 0x218c52287af0f4a 0xedc1df882b169e) (w 0xdac4258d2f191e 0x40fd825902ea 0x21e414381f9000e 0x9661a988530c9a)) (q (w 0x1c00081fb0101 0x1ebc385828703f2 0x15ca000c7a50f02 0x2dfc31440078952) (w 0x16642f584fd000e 0x1e943c081fb0b2e 0x212c19687ad1326 0x218c0a487eb0002)))) (q (q (q (w 0x219c1df882b169e 0xedc30482590a62 0x21e43d7872d0686 0x7ec1a988530c9a) (w 0x212c4b9885e8003 0x192c5228d3716fe 0x193443c80010103 0x2046498c8e8003)) (q (w 0x214c32688790002 0x262442f400186a6 0x25443d2864b1a6e 0x21ac6a283b7191e) (w 0x214c32688790002 0x34f442f400186a6 0x34dc2dd80818b5a 0x21e400088750c96))) (q (q (w 0x85c69d41f98c9a 0x217c425886b0146 0x7dc69b85bb0b5a 0x964326887910de) (w 0x21d2143c00110ea 0x1ebc38580011a62 0xcb6326887903f2 0x1f2411d8d2b1949)) (q (w 0xb9468d82fb04f2 0x7dc1c88a2f13aa 0x443a825910de 0xa1c0fd83430272) (w 0x20ac196884b042e 0x1ebc3968c8f077e 0x214c326887903f2 0x4bc00541f986a6))))) (q (q (q (q (w 0x7e6196884b03f2 0xd0c0a48d4710c5 0x34dc69f425983f6 0x9644a887a50c96) (w 0x7e43f5832d1096 0x443a835310a6 0x15d2000c64d10f2 0x348442541f9897a)) (q (w 0x21e434c836d10ea 0x254455a87a50c96 0x2e1a12cc0010e52 0x19413c42878afa) (w 0x218c03485670a26 0x18fc0a481810eb6 0x1fac08381350246 0x85c0f48337065e))) (q (q (w 0xefc09c884b1056 0x323c1a18d310f92 0x2994385899303f2 0x192c3d787ad0e5a) (w 0x219c1a9885303f6 0x194c43c432d8a62 0x2684647432d865a 0xbfc54e432f87ba)) (q (w 0x7e442587c919c2 0x1eb438589931a62 0x1a3443c864b0f5e 0x14c4433886f03ee) (w 0x782196c32d0002 0x52406188630ace 0x4d409187eb0eb6 0x20ac10b8337025e)))) (q (q (q (w 0xefc09c884b0f92 0xd0c69881f9076e 0x1cb43858993191e 0x21e432587af0f5a) (w 0x214c0fd832d0d1a 0x4298886706a6 0x17ac3018b88865b 0x182c2ba45f183f6)) (q (w 0xb8c11e886b0b2e 0x20ac1db80c70be2 0x212c3e4893307b6 0xbec3a087811326) (w 0x1e943d682e505ee 0x21e432589d50f5e 0xe4451781fb0d1a 0x214c43781f7065a))) (q (q (w 0x4298886706a6 0x218c2b38ad483ef 0x212c1b587eb0292 0x20ac3d7870b1a62) (w 0x1a3443c83bf0c96 0x7dc12c8c8f0686 0x41a9885303f6 0x7dc347887483ef)) (q (w 0x1c7c3f541f78002 0x16ec2dc808084b3 0x1a3c346887510f2 0x2f42000c00103ee) (w 0x20ac1a185990ace 0x1c041df89510f02 0x7ec17b8b47065e 0x21d2040c35310a6)))))) (q (q (q (q (q (w 0x212c32680810d26 0x14fc344408186da 0x2fbc43a41f78bd6 0x212c04085b1065b) (w 0x1e8430b408186da 0x12dc2de832f1682 0x1fc2fa887505ee 0x320c31285eb10be)) (q (w 0x330c433808110d6 0xdb41b7884b0fd6 0x194c1a9885310de 0x1a2c31b85128103) (w 0x4e42028b34865f 0x9640fd8d408be3 0x214c690870112a2 0x218c4b8884b06a6))) (q (q (w 0x15f467f40818102 0x16c41fc886b18f2 0x21bc329836d1096 0x7ee04086090002) (w 0x2042de89711095 0x2040fd885e8103 0xdac6524081865a 0x9665a6826283f7)) (q (w 0x2f22196c4b90ae9 0x204694435389d2 0x3464000c00110fa 0x1d6e24f842a8103) (w 0x17ec64d47958b4a 0x1fae4f687008f93 0x288a415c64510f1 0x120c22b484b880a)))) (q (q (q (w 0x217e241858290a7 0x1b1604186c51675 0x21f2431c69b0c99 0x279a040c08112f6) (w 0x204415486785fe 0x31e2000c001109e 0x20ae1fc80818cd6 0x15ea427c57d131d)) (q (w 0x2b2a2bdc1f109b6 0x216c3fa486b8bfa 0x123e247871a8feb 0x351238dc3631621) (w 0xd7c4b1485b8d1e 0x21d627281aa90df 0x217243cc68f14f9 0x195c465485d86d6))) (q (q (w 0x232e00b8c6290fb 0x138236dc5c30db5 0x2172270c4e308c6 0x2843f144e3862a) (w 0x23c473485d912e 0x3d452b4963912e 0x40858b5c92e7 0x263e00f8be69313)) (q (w 0x288e115806d04c5 0x193a522c691144d 0x257c6484a5786ce 0x102409e850292bf) (w 0xb1e163859694fb 0x190254ec4090b29 0x4f42804ad58cae 0x2c462048502961f))))) (q (q (q (q (w 0x6b259ac4eb0a25 0x2d1e0f081e303ca 0x17ca5a6c14b0685 0xa8410642cd859a) (w 0x2d76379820c969f 0x249a5bfc12b18b1 0x19d43204b878c86 0x2f26301868a9713)) (q (w 0x24225e8c6431229 0x17245084be78c86 0xa9c36d4a118b56 0x329a62cc6110c2e) (w 0x48c4674c638622 0x16402e8510919f 0x50c2a58500991f 0x1d3e3a784148a97))) (q (q (w 0x324e26984c70029 0x28a264dc14302fd 0x43514a298002 0x1a9600086a48d47) (w 0x1a9a357c0010d5d 0x435646a78002 0x1c5600087148d5b 0x1c4238bc0010e2d)) (q (w 0x435547118002 0x1c36000870c8d57 0x542144c0010511 0x44d941518002) (w 0x2ee60008bb89367 0x321d3c001074d 0x45c7400d8002 0x2ce60008b38971f)))) (q (q (q (w 0x18ca000c0011a2d 0x23fa652c2e50952 0x1c52653c8ed1992 0x255c1ac4cff8d5a) (w 0x2c9e2be8b269a2f 0x346647d84b90fc9 0xab615b82ad0c59 0x1afe04186a30d7d)) (q (w 0x1ec268dc4b70c2d 0x243c00f80150036 0x34a635784609a43 0xf6c1ef83b91771) (w 0x34be2958d049a57 0x1e64698c7a70c95 0x13b40b4850c9a6f 0x34f6240844e9a77))) (q (q (w 0x34fe1f98cc7006e 0x2b1253fc1ff14fd 0x10b428841038206 0x35061af8a78958b) (w 0x351612184290b4d 0x351e2a285410ebd 0x3526095836115fd 0x24ca6a5c3cd0d15)) (q (w 0xefc1a08d4d9342 0x172c2e38c249a9f 0x3546321892a984b 0x31941988c970395) (w 0x1942d141cb825e 0x354e2e585c90b4a 0x1d1e3af87470829 0x22aa671c42919c5))))))) (q (q (q (q (q (q (w 0x8a419f4d558c8a 0x172c2e38a209aaf 0x309661288f49443 0x356666d84e50b39) (w 0x9926adc5d31365 0x10146344d5d8452 0xd5463f835698d3 0x357e204843c98ff)) (q (w 0xc442e585cd1889 0x1d3e357874e988b 0xa442c28cfd0b05 0x12267ec5cb0b8e) (w 0x16226b0c0af0806 0x52c2804d638806 0x46c09587349acb 0x1a7426d86289acf))) (q (q (w 0x171c2e48045121e 0xf3c421469d8b96 0x173429f85470d16 0x1a3c6a84d698b92) (w 0x35b626c86291ad7 0x35be2e585c90b45 0x11b427d8d6d0855 0x354c34e89270b8e)) (q (w 0x4641f4446d8b92 0x4660f7818d024a 0xedc42d83a31255 0x46441183dd07be) (w 0x1a403f880302c6 0x1ebc3a0870b04ca 0x107447a85bf0c96 0x884125846d1206)))) (q (q (q (w 0x249c6b785a51aa6 0x172c43985c90d3a 0xc3c186889305ca 0x2b7a08cc2970522) (w 0x1a12092c31106c2 0x85c2c2446d876e 0x191445585cb0b8e 0x2a3a411c1190d3b)) (q (w 0x194a439c5c90b9a 0x208c49385a504de 0x46608c85cb0b92 0x9be1b2815b06b5) (w 0x1cd2411c5670d15 0x210a47ac153042a 0x17341db83bf1046 0x9cc32948238b92))) (q (q (w 0x249c2e585c70b0a 0x252c49a42738d3a 0x2a3e03f8bc28d3b 0xf725e1c3a11365) (w 0x35b61728d53876e 0x1d046b68d6b0d09 0x17242e6864b0f5e 0x16d414b8291061e)) (q (w 0x46448c82731126 0x10440a785028233 0x4645f789269ad7 0xa5c1488273061e) (w 0x9ce1b486508233 0xa462e485cd0d09 0x99a568c3cf15a1 0xedc6274d6d80fe))))) (q (q (q (q (w 0x10fe21f87a4989f 0x26ca6b7c0650859 0xc841ef4d718bde 0x254417b8d1c8643) (w 0x35ce32388aa9a3b 0x28824f4c9e91a19 0xbdc1ee873b1466 0xdc41b78cfc9aeb)) (q (w 0x252c5884cfd8ca6 0x8cc35686fe9aef 0x252c29f8c849af3 0x208c380868b1206) (w 0x8a46ba8a21076e 0x230444982f70b62 0x200c2e6836306da 0x167c48c865319fa))) (q (q (w 0x1a4c49185cb0b92 0x25ec4958d730c9a 0x1e5e3cb8a9c8b97 0x1b7248ccbf107bd) (w 0x2a760bf8a219916 0x25d61ef897504cd 0x10b2533ca67149d 0xc40064bf180be)) (q (w 0x2e1e2e58b86990b 0x2e3267ec031171d 0x1aac3c44b8d880a 0xc640b28ab89ae7) (w 0x12c42ba4ab989d2 0x24ac34789229aeb 0x2f5c3d64b87970e 0x18aa6bdc64b17af)))) (q (q (q (w 0x4642e385c9170e 0x1a9438c4b879246 0x35f617e807500de 0x3544487c531121d) (w 0x1ab26bfc5cb124e 0x11126c0c18100e6 0x16ec0ea444580fe 0x361617b83d89b07)) (q (w 0x249c6bf8d831125 0x1aba6c1cb870b96 0x21ca6c3c13d028e 0xf746c188738a7e) (w 0x16ec32587af0e82 0x2e1c2e589271126 0x360e5c3889305ee 0x13fa6c4c4770bad))) (q (q (w 0x243c4954d8b880a 0x3636031842a921f 0x363e1d082f307b1 0x364630b82a70c21) (w 0x2e1c612c5b91849 0x7546c9c5cb124e 0x36562e589271afe 0x365e0a4804f0685)) (q (w 0x351c3618a4f0105 0x94c5c388db0b82 0x1b0e0138d951b06 0x1b0a6c1c4b30ae9) (w 0x5ec0bf81f91b2e 0x36546b488c10292 0x360c3d78a650e5a 0x249c32587ad1326)))))) (q (q (q (q (q (w 0x2e1c48788030b96 0x208c3b589fe8d87 0x31144608d950a7e 0x1ebc39686c31206) (w 0x35542e589270c96 0x249c61285cb124e 0xf6a361cb870b96 0x190c3614803876e)) (q (w 0x4bc361c5cb124e 0x18b40038d7e9047 0x1e08c85c70b92 0x264c6bf8d690add) (w 0x172c493864b0f5a 0x264c439856e921f 0x172c493864b0f5a 0x1d0417b83dd1afe))) (q (q (w 0x172c493864b0f5e 0x29ae535862e90e7 0x172443989230d1e 0x1eb44c981190b8e) (w 0x35fc2e589270c96 0xbdc6a9829090e7 0x1d042b689230d3e 0x172c493864b0f5e)) (q (w 0x21cc6a842919afe 0x2e1e2e589271126 0x26ca612c56f1afd 0xee461285450a82) (w 0x27541ed82c505e6 0x1ebc3a088db0b82 0x192c3d689931b06 0x172c493890f1182)))) (q (q (q (w 0x23d419b4c459afe 0x3a40618d6703f6 0x31141c885750952 0x1f7c1b581e9013a) (w 0x46443981f91126 0x1eb44c988ab0d86 0x1ebc396889f1086 0x249c48788c10c96)) (q (w 0xf6a439cd7f0b96 0x1d042e485cd08da 0x172c493864b0f5e 0x23d61c8800a88db) (w 0x1a7c411889308da 0x1b0c49188730522 0x35fc2e588ab0ada 0x1724347862a8523))) (q (q (w 0xa0a236c1190b8e 0x54c0ac8735042a 0xdac08c809d03f6 0xee44d941198d86) (w 0x27541ed82c505e2 0x1ebc3a088db0b82 0x249c48788c10c96 0xef41ee41fb8b96)) (q (w 0xe5c1d0871705d6 0x15045ff846103f6 0x4643ef80070a8a 0x2e1c236892b1046) (w 0x264c44f88430522 0x1ebc3d687410e5a 0x35fc46d85c10c96 0x243c46085cb124e))))) (q (q (q (q (w 0x1b4c08940079156 0xb3c2cb41138d46 0x191400341198592 0x192a003c5cb124e) (w 0x264c61241fb91ae 0x172c493864b0f5a 0xbc615586188523 0x14fc2e485cd0d15)) (q (w 0x17c0ed446d8522 0x14fc003834c8b83 0xf4c23642918522 0x5740b1829b052e) (w 0x1b0c00389030522 0x1a4459b40079b26 0x1abc20885028523 0x1a5c34442979b0e))) (q (q (w 0xd361e7885a8537 0x98c13382c3046d 0x11b603c82668587 0x231c42483111939) (w 0x172614282368b8f 0x9922e5c6111241 0x20e22e6c263169e 0x1d92348c8b7163e)) (q (w 0xbdc5a246c3811a 0x1cd65b287108da7 0x1f7e4618b1f1089 0x2e5a411c2490b4d) (w 0xbc1334843804e 0xd844634873804e 0xe6419148939012 0x30c03348ab840e)))) (q (q (w 0x23062fa8b1480cf 0x1c4246bc5d90b15 0x162246dc3bb0782 0x2dbc42249038ce2) (w 0x248e2a38848921f 0x2cec230847b0c31 0x8040ff8354924f 0x15f42fa85a49257)) (q (w 0x2e5e0af8764970f 0x2a840fe8b0d02aa 0x224c1888a3b15fe 0x1c4588809118e) (w 0x31160a58340984b 0x35464538b871159 0x31e26aac5e5043d 0x4b7c8a712de)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017640905964235219188644524998660),(1,1491011),(3,235),(4,1040442027995627655),(5,846776247090618516),(6,19949194611137382822494212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,515044718053547161499015979150),(30,7674566192526900969608),(34,1121527164602957921),(41,1612345848115683335),(51,59847953106111429574983815),(64,141304224604356),(84,1153045213624918161),(93,6198822165229935296552),(95,14429708441),(106,25300836446),(123,193520556761119),(126,34088887443478),(128,139104395583647),(129,116010960257179),(137,19948309149407446254534660),(138,1153058959735447774),(140,1612345848116011055),(143,968373436358566035),(146,100617461989529),(168,212945636025492529259076435972),(188,1896029188494884872),(201,828749752879423623),(209,391851652166107156),(212,176477455179807),(213,118211594543254),(215,47832782790687),(219,15839338660),(226,76169374120719644240347284),(227,176473294159880),(229,846777897163423897),(232,85837238357772440172732436),(234,66527433597022),(235,10551960978765486694414),(251,140750239948895),(252,193521630584849),(253,66527433310268),(261,1315075283132653572),(262,1315079681447600132),(271,810742502202318980),(281,886453928013460628651850924038),(282,10847144907794660253702),(283,10847144912193109417990),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652230),(299,5903647236803349586053),(300,13909313428480787251208),(302,127008022798471),(311,7010586999661312336025),(313,140754199961753),(323,130857387614409),(324,1806001728584532012),(328,139103322226878),(331,1012738319093439244299231444996),(333,1085498367181308094),(342,1085498366040055973),(344,6789217058628868055173),(346,8707881120222623891621),(353,6004321182859828938078344638955526),(355,13208337187765423038502),(358,1648378493358686247),(367,1076461478293684399),(368,131957436235919),(376,111225344837124888237309997),(398,837769598330101906),(400,1441181021038223381),(406,193520556646417),(407,8781650096413811916950),(414,279253416688271382),(419,3579060207451390656543),(422,1139543212379529375),(425,13490364563),(449,621503028255454755554388623508),(450,21542740048),(451,4503234731599910820776388678795406),(453,13960290502),(454,140752388055195),(455,9224218816401206665373),(467,307041168527758110209454997532),(486,1053947328447479970),(491,3209981195945246973981),(496,132505581248713),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(504,178125984538628),(507,923348437818286213),(521,12027664488512367419431),(522,12027736546106405347334),(533,963883583378350214),(534,1035941177416278150),(535,1035945575462789254),(536,1035945575865442438),(543,1697914241036107814),(546,99135754491495030840434713),(557,13909313446075121041416),(559,1153054010859184318),(560,15053020595190753755202),(562,923326993851793540),(564,932334193106534532),(566,89464347790445215033270289),(567,986377388634980484),(568,119860593524899),(574,15680218895398507937804),(575,70730683861149587309248680),(582,13154680941),(583,138554573168781),(585,106397573658627413702680644),(624,1080987069898621072),(625,99517144965267),(644,554664542999747723825853546654),(655,2892073),(657,8228180212511533465736),(658,1153060609002537147),(659,77380144857966262831538351),(676,1585320400517718047),(677,1540281106178498585),(693,2892057),(701,9445818456959444263057),(718,69521425950599287018160262),(719,136905171460322),(736,67102725513416617487417479),(739,76169005104756330701701150),(740,10847144912193042309126),(741,111230030337156604477898832),(742,732948758678933967724783665156),(746,1639371844329504812),(747,1639378441399271468),(756,1135039063399170220),(760,968389374981496855),(761,1648378493358686254),(771,1080995317645164718),(774,1585329198557044785),(775,77380144857966262764421296),(786,8634116676220983099560),(812,3449161),(813,999917328669024391),(827,636366167704014071917781762180),(840,7379512865133846511646),(846,1860043277261791305),(848,62870046267194771252543621),(849,1751936540138848260),(850,1769950938648330244),(851,1787965337157812228),(852,15168282820),(853,1751958533056086060),(854,1823994134176776196),(855,1842008532686258180),(856,7748447747163028619411),(857,247718872306884616),(858,14430011540),(859,2892105),(860,270242367599198216),(861,11843318661460032880688),(862,3579091736498750930966),(863,178283314408939000453610389508),(865,76169742915970285777748092),(866,1260136399559269751729759626670037723579990020),(868,3318029),(869,3318031),(871,3481873),(872,3547409),(873,1657386792460812329),(874,3252501),(875,127008492937417),(876,175926021529617),(877,37480722203628425615786028),(880,16711606453),(882,3514649),(883,16711606425),(884,3416349),(885,3514653),(886,3547421),(887,2547999),(888,3547423),(890,3252517),(892,3350821),(894,3252519),(898,270242367599198228),(899,141303955062837),(901,3547433),(902,1769972931565568044),(903,14352044320389790793794),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(909,1121500773102297223),(911,16711590041),(914,3547445),(915,180871340670984),(918,3547447),(919,118211594469535),(920,14757679017633627095070),(921,3350847),(922,262474118076966323544475885574),(928,3547457),(929,3252549),(931,2150187984958800258232302042628102),(933,3318087),(934,14942340130748496445506),(935,252563344724350999821138575364),(937,3837359660480806305800),(938,3481929),(939,34154847844943360432480276),(941,1076477972109123718),(942,80273342496875),(943,14610298737421724516418),(944,756685010740740136),(945,900800198816596040),(946,1134987379439861884),(947,138553498271797),(948,3449175),(949,170434436251703),(950,15167946885),(951,544992733073637405),(952,1080944183911415920),(957,89464347903039054343880729),(958,963850593599782998),(960,3383655),(961,1400679964231917606),(962,72845344589573134576918664),(963,2941239),(968,819735405523927094),(970,69823804974946436332699782),(971,13614192579538177417289),(973,3481969),(974,1035908187637710950),(977,684627416702812184),(979,3449209),(980,16710893621),(984,1008886589873487968),(985,810728206269186100),(987,3121473),(988,2531609),(992,99136086640974748803276808),(996,1153054009651175600),(997,657604719426961424),(1001,122060489285782),(1002,70730683699002957085638806),(1003,2693494877130267500566),(1007,8855252391033294995486),(1013,163281168023574),(1018,548888),(1019,1261048029516054545),(1025,21476401212),(1030,138548934582325),(1034,127008023134415),(1035,132506252288136),(1041,1040455772025577607),(1045,141304224604361),(1051,711649014467035166),(1057,10920940888539839766533),(1061,188029844250711),(1063,1040449724912951465),(1065,1067465825119142024),(1067,7416307274094698725521),(1068,1117012568181407864),(1069,139104396042430),(1070,9150490359409638965264),(1071,124258841370820),(1073,16980582625),(1075,62870599741582824055120008),(1077,1153060609002553519),(1079,824258248953725061),(1081,10920940892388331790341),(1082,14430101654),(1084,139104395632797),(1086,1130504673687732372),(1091,9150409303414520447096),(1097,9297992278594801811480),(1103,170430141227039),(1109,1387137825308483604),(1113,122060220588185),(1114,76171218795127014591529108),(1120,16175128774),(1125,1035946125218201747),(1127,101167217844371),(1129,70728949673531531723030678),(1131,139104395755684),(1132,66525352976425),(1133,1783483730783207455),(1134,8486403092793753395252),(1135,1153054011597578416),(1137,9445872498503289585822),(1139,1116972980930379896),(1141,828761849185247365),(1146,815244451555475517),(1153,1139534963693559972),(1159,77380587588823532855754782),(1164,53332622671920),(1169,9297870650066969813079),(1171,555401969594952438438998576675246869856304),(1173,104465954168995),(1177,175925887426591),(1178,1540287703718486089),(1179,1540287703919812687),(1180,8855473083358559150134),(1181,139104864895004),(1182,436900842579329032),(1183,855785096552554646),(1184,140754199961781),(1185,3468379737509561810952),(1186,3579060201952221798408),(1187,12618009843414641926169),(1188,118211594543302),(1189,3383639),(1190,1544791853705510950),(1191,31133308234815862091358230),(1192,3383607),(1193,2287643984011888607240),(1194,3416445),(1195,130857387319462),(1196,15839420612),(1197,950367835888459945),(1198,140753462083795),(1199,1265559328744988697),(1200,154487692648470),(1201,74960817064825511073480744),(1202,13208904641869636984870),(1203,689133764974657566),(1204,1153058958460182727),(1205,115462211281029),(1206,981885336094474395),(1207,7231934393004308873268),(1208,16711590057),(1209,118210788761747),(1210,3837193009700259790856),(1211,4169450606599229538352),(1212,833250051756556328),(1213,2072825),(1214,14429905055),(1215,810730402070560798),(1216,828762947891486870),(1217,828762948696793238),(1218,13490135187),(1219,139104396001476),(1220,14942159953224739758086),(1221,2892119),(1222,127006882062505),(1223,8634058124478226407589),(1224,1040455773166575782),(1225,3514721),(1226,2892097),(1227,176478126587984),(1228,1040449725517078678),(1229,140754468831420),(1230,828762948898119830),(1231,999917328266420359),(1232,2629943),(1233,138553499181212),(1234,9298240005718211657861),(1235,84122639171612),(1236,756688860037414952),(1237,900804048113434676),(1238,819739254820618292),(1239,132506655056073),(1240,1080948033208582196),(1241,262470492037476332793191841836),(1242,846777897163399315),(1243,103366442524819),(1244,896315842521899142),(1245,7933005284632488460420),(1246,7010591510957722353799),(1247,1261048030589820950),(1248,6198831174628346757150),(1249,846777897297813652),(1250,833250047327371304),(1251,1053947328648847525),(1252,3416373),(1253,968389382095683719),(1254,7010591510958125162646),(1255,1135011021691650204),(1256,16980582584),(1257,101166412488840),(1258,66527433293872),(1259,18135842811236782081998860),(1260,1153045213624918169),(1261,16711491737),(1262,140754267267271),(1263,8191178615430451478670),(1264,227055460081686),(1265,53332622893078),(1266,15168282788),(1267,62870636662092569238446216),(1268,391847256468676633),(1269,1126030763625996447),(1270,227052842434582),(1271,118211594076255),(1272,112713432334472),(1273,14094508180),(1274,15503769766),(1275,9445858997602965242062),(1276,96723548317138181417304105),(1277,14094073989),(1278,11807051193453369606185),(1279,14899929238),(1280,138550679355445),(1281,130856783405215),(1282,1121498015665127448),(1283,138548666081304),(1284,1157564207623454898),(1285,34088887443494),(1286,31435650401713008532832264),(1287,27649646686),(1288,69823804902881143901438114),(1289,7416419872882147139732),(1290,15168250020),(1291,1017933926403367090),(1292,23019135070),(1293,14698487956),(1294,53332622893126),(1295,137454121574547),(1296,154487222747158),(1297,89464348038143194538647559),(1298,175930249445405),(1299,140754468847838),(1300,2150190453584585897409895756611588),(1301,9298240005718211657924),(1302,76171182140342292813521032),(1303,9335106447525834768546),(1304,9482765965759652069524),(1305,3449129),(1306,10957874945921974403120),(1307,4503234731298564917676309767921806),(1308,1013428127752904902),(1309,828762948898160788),(1310,139103389196484),(1311,139103389196452),(1312,1139534964968611987),(1313,1126024165750956215),(1314,139104194666718),(1315,391851654179504150),(1316,98966516506685),(1317,23689936956),(1318,53332622688316),(1319,193521630584905),(1320,1153054011731607725),(1321,436896997308620825),(1322,62870636653085369849487502),(1323,140754199961769),(1324,138000387637410),(1325,3121433),(1326,3514697),(1327,2695465),(1328,257515709381291302889053274120),(1329,34155733401264832295256072),(1330,3547417),(1331,4169401049956065902600),(1332,153941761531912),(1333,106394917944551474583699553),(1334,63475173286816934754680979),(1335,67102393593621030745907350),(1336,1261030437330010129),(1337,1017933926738911410),(1338,1017921280006226052),(1339,153941761531924),(1340,846777897297813668),(1341,19932127312),(1342,12618036865012607426579),(1343,8634116660276118233255),(1344,99136086609449551411879944),(1345,99136086609449551411879961),(1346,3800308532600855928854),(1347,3837359660480806289416),(1348,175925887311889),(1349,15167168549),(1350,99136086640987943144570948),(1351,31434764813864688064708633),(1352,11438107356463546949670),(1353,99135754459968184181399577),(1354,8633927506343123763357),(1355,4169401049959085973512),(1356,13023869734385554604100),(1357,141303955292272),(1358,391851652166107144),(1359,72845455256526777146785932),(1360,828761849185280148),(1361,900819991636017215),(1362,6752319063033396625460),(1363,34155733401264832295149588),(1364,1126030763424727199),(1365,18858385488),(1366,436893145997934600),(1367,1121500773102297238),(1368,139103388934308),(1369,14430027926),(1370,3481897),(1371,163279154626568),(1372,100615985537171),(1373,9150553435095270719608),(1374,130856582103199),(1375,1261038134985170951),(1376,3449113),(1377,176473294143496),(1378,69521425950597087591841926),(1379,153941627314198),(1380,1396163716931960863),(1381,140754468847806),(1382,6715326459403781218327),(1383,1261048029516038149),(1384,1153058958661312671),(1385,562984041973194790),(1386,139103389237426),(1387,896317493198864519),(1388,130857387352239),(1389,15503753380),(1390,127008760733831),(1391,828761849185206425),(1392,115458654150789),(1393,846777897163571353),(1394,4464580488032411901977),(1395,846777897163235461),(1396,1153060609606951100),(1397,6789226075723727536263),(1398,115461875736729),(1399,1022420481855627428),(1400,1022418282630906004),(1401,118210654806169),(1402,1067447680156934276),(1403,99135754491495030840434705),(1404,8855256897381701705751),(1405,67102393539577835217404049),(1406,42540367064262750551738875853703233670),(1407,828761849185075333),(1408,815243901531111464),(1409,828762948898250902),(1410,1040445876621869191),(1411,137453853196399),(1412,137453852549183),(1413,9482639864968206516360),(1414,70728949673533180990472342),(1415,1540282755445891091),(1416,1540287703248609302),(1417,132506319429833),(1418,15973802182),(1419,6789226065828525580436),(1420,9445818455308029493410),(1421,29059702832),(1422,1080973869852729385),(1423,100617461948569),(1424,138004548583588),(1425,77379886531457549583270047),(1426,16711606441),(1427,130857387352233),(1428,132506654793897),(1429,279807093712985176152765308945),(1430,9150296695275450998807),(1431,118211593429015),(1432,846777897163571333),(1433,99136086640987943144554504),(1434,999919528229519510),(1435,140754468716734),(1436,14647012062339038109700),(1437,123314603042287727034376258),(1438,1261023840260128773),(1439,193520556793887),(1440,1072087508416986776079123554312),(1441,175929444237353),(1442,1657386792460812336),(1443,4503234731298638596562915014361230),(1444,23624147041),(1445,1396149973036507155),(1446,1396163716931960851),(1447,1315079681783144452),(1448,9150589481488167305336),(1449,10921089541962830520356),(1450,13208337187766832390185),(1451,950367285595668612),(1452,7674777890300112208007),(1453,118211594543305),(1454,1747425245675167748),(1455,1396146123806261255),(1456,53199119357155448965939336),(1457,1657386792460812368),(1458,14647174191377277050886),(1459,14094467093),(1460,9150553421901131186296),(1461,74960337607122625355743269),(1462,139104396099806),(1463,1153060607727427743),(1464,14899929111),(1465,139104395968702),(1466,1139542110049312935),(1467,13209309965838314881071),(1468,18858582120),(1469,1135029716073283614),(1470,1153054011261845680),(1471,6789217058628868120709),(1472,544992731194376200),(1473,238051851206697),(1474,114362699792520),(1475,16175128742),(1476,1157556511042060466),(1477,1135012121739755550),(1478,99139259480959275338375193),(1479,19949194611138482535448580),(1480,108312969494662),(1481,175930249535519),(1482,99135754568056224505602065),(1483,76169078833186381616939132),(1484,1126032413497737406),(1485,127008023060630),(1486,9297974246605583335548),(1487,544992731194376212),(1488,4464580466589988847624),(1489,31433842382078812268691464),(1490,8523224525002509721750),(1491,1396146123605008409),(1492,9298167939327006572692),(1493,1153060609002537133),(1494,76473450475233194047455391),(1495,72845418376549429549342860),(1496,79173158928400),(1497,579421832775745762476176982148),(1498,277331515939624790701357154348),(1499,194065480204296),(1500,1819512527466668073),(1501,1085494518957400239),(1502,139104395632813),(1503,981902380337037398),(1504,11843278096073809510408),(1505,2535563670948496279326199804018734),(1506,130857119236286),(1507,1116978477884440637),(1508,1126026915335356591),(1509,968389382095954055),(1510,76473450475233194181828770),(1511,122060220711062),(1512,138553498476640),(1513,279256163923705876),(1514,227053312335894),(1515,25300836432),(1516,1139547059797999736),(1517,89464348038150891455676424),(1518,999917328870793417),(1519,9150670547930928717944),(1520,140751515803838),(1521,5192923331761462141452026243301538),(1522,12101951378659562012680),(1523,138552827387990),(1524,1121528813870366817),(1525,77380144785875131272806559),(1526,1004420927825969182),(1527,2040049),(1528,1035941177416278159),(1529,1040445877025054916),(1530,139104932700348),(1531,31433842382079911780335624),(1532,2292169806060729590862042806558728),(1533,1126021966526472382),(1534,8855446076609772716231),(1535,193520556679185),(1536,103366442524835),(1537,1130504673687797908),(1538,999917328869679127),(1539,154487894032464),(1540,3579091732646768836616),(1541,1040449725516660871),(1542,99515802632220),(1543,1080983771162443888),(1544,176475777458198),(1545,118210990350469),(1546,968389382498754719),(1547,28991823952),(1548,8523413684433464918150),(1549,1261030437329993745),(1550,20871364656),(1551,3800277003554703794198),(1552,115461875736723),(1553,31435871618512959398289416),(1554,9297825614067810074648),(1555,9445872508401847353550),(1556,247724370334834710),(1557,8523395679379461947524),(1558,1153058959734988959),(1559,70728949664524332602507421),(1560,887312492833161380),(1561,16980582641),(1562,7895918079571503816727),(1563,1261048029516054535),(1564,175930249445421),(1565,170427993546777),(1566,170431214968879),(1567,1121496374854353048),(1568,7674638256168252850309),(1569,7010591510958326538409),(1570,1396163717401862163),(1571,14698602694),(1572,579423948211471653439678988439),(1573,3088737),(1574,1747458235386396716),(1575,828762947890700311),(1576,16711950520),(1577,139099495530524),(1578,207264452165712),(1579,131404995559591),(1580,61147003104704681136571173945312116802),(1581,111225344855152483302244369),(1582,63778253305456582278062212),(1583,508966138500882449),(1584,1035950523265114246),(1585,846777347407683732),(1586,828750302635262087),(1587,882806694182420628),(1588,905331286368460871),(1589,62870636653085369849487496),(1590,98967321780264),(1591,140754267127903),(1592,132506319233197),(1593,8855193826645483528232),(1594,1585320400987488287),(1595,15839584420),(1596,15839584452),(1597,15503753325),(1598,127006882062471),(1599,69520245219352135872135336),(1600,1004420925678223390),(1601,136905171460193),(1602,20856405592772658119983110),(1603,1040449725382860996),(1604,633896030465745288230809731234),(1605,227054990180374),(1606,53332421566486),(1607,122060220211335),(1608,1540278906014588953),(1609,8634089656273022886021),(1610,137454457340082),(1611,7268863942938726662278),(1612,1261037034668236822),(1613,1261055726500126728),(1614,824256599485046934),(1615,1153054010657718447),(1616,77379443665485141428658326),(1617,1540284404713676831),(1618,1153054011596349489),(1619,963860487056572488),(1620,8191322758109539254407),(1621,139104194642110),(1622,846776247694557317),(1623,139104932839614),(1624,16979091484),(1625,7416419872881677353108),(1626,1071983720075485385),(1627,127008761307337),(1628,15503843529),(1629,1153054011597381808),(1630,100617462030484),(1631,1153054009651085471),(1632,1697904892972556313),(1633,2040033),(1634,175930249560117),(1635,14094540948),(1636,15503794340),(1637,127007083372713),(1638,16712081633),(1639,14899929286),(1640,122060220809351),(1641,123709488226502),(1642,999917328669073543),(1643,140754199945369),(1644,175925551824927),(1645,14899929223),(1646,423368603623178265),(1647,596757827774519329196113895569),(1648,846779546632364201),(1649,8523395679382683246727),(1650,8744680027829260558468),(1651,139104396001444),(1652,8818579612809165349060),(1653,141304224317604),(1654,14430052500),(1655,141304224563396),(1656,122060489285767),(1657,1135039063399170237),(1658,132506654916774),(1659,2695489),(1660,13577312605488242360361),(1661,15680241429891399680048),(1662,20856405592772658254225414),(1663,262463237744553761983627837444),(1664,1121496924677243037),(1665,206716307120201),(1666,981897982155882520),(1667,8634089656273023344775),(1668,1080990362527146057),(1669,77380587579822930671272098),(1670,1396163717401862169),(1671,1860034479021023257),(1672,139104327958556),(1673,779215655408902277),(1674,1017926228882333860),(1675,8781690611767021191318),(1676,9298059812248247607377),(1677,111225344864159682557190192),(1678,1400681610680434729),(1679,1441220607818833937),(1680,1008926177124515936),(1681,31133418915280303409061913),(1682,4169432588350818664456),(1683,968389381894627481),(1684,262470492037476332790507159556),(1685,14906410421716219519017),(1686,100617462030469),(1687,1139523969113849880),(1688,28253823080),(1689,139104396042404),(1690,1139543212379513001),(1691,24764162152),(1692,950360688592978068),(1693,122060220588179),(1694,923348437818704008),(1695,945868635180155013),(1696,846777347407683748),(1697,139103388999853),(1698,1040455773166313607),(1699,119687567288493311217205314),(1700,824258249557745797),(1701,75566645430057780043415714),(1702,170978085101599),(1703,32989040074774),(1704,810739199908823092),(1705,21476401200),(1706,9335119953376042066052),(1707,1396172513494884393),(1708,1035949974515990728),(1709,20771479616327491572077834781940203566),(1710,89464348038150891925479432),(1711,99135754595085519656919108),(1712,6051239202691822452869),(1713,129757540024453),(1714,1540282755446136851),(1717,1540287703248461831),(1718,89464347903039054343864345),(1719,1035941177416278183),(1720,18777597050402363529304283675741339692),(1721,1643872141999194156),(1722,193520556679241),(1723,1860043276791914518),(1724,59485062437010571816014483202435497988),(1725,66527433597008),(1726,152458630924802334858062705820768063848457),(1728,1002816059063685925770140729350),(1729,193521630584909),(1730,1441214007326769193),(1731,15089828501747556081668),(1732,1639378441399312428),(1733,188029843783767),(1734,963883583378350231),(1735,1441220607819104301),(1736,13577312605488242360365),(1739,11437373169105750794247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543380,get4 s2543380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269214ec0070539 0x1c3ea49a5800e 0x2a560038a948fab 0x271a515c0071455) (w 0x1c1e649c7800e 0x28be0038a2e879b 0x2c32591c0071645 0x1c4694b0d800e)) (q (w 0x56003801491a7 0x7a00dc0070035 0x1c5e6401f800e 0x2eb60038bac979b) (w 0x30ba5f1c00717c5 0x1c6244c2f800e 0x2ece0038bb29893 0x11fa644c0071911))) (q (q (w 0x1c685447f800e 0x189600386249a17 0x341a66fc00719bd 0x1c6494d07800e) (w 0x263e003898e9927 0x29fa6a5c0071a95 0x2e1c4364007800e 0x186253fc1ff10ee)) (q (w 0xba630885f305d2 0x1eca6b3c1530ec9 0xd841984d69802a 0x18626bfc8bb0622) (w 0xef438a4d9385ee 0x366616f8d4a9b2b 0x366e00a801f0f21 0x113a6cec01f0ec9)))) (q (q (q (w 0x10142814d9f8142 0x319e10b8c669b43 0x35a600f801b1ad1 0x368e10985dd0b09) (w 0x369610985dd0b15 0x369e00a801f0ec1 0xa7264fc3d1193d 0xe1c0f04da987a2)) (q (w 0x8ca1c3c159019e 0x6c6ce405380a6 0xe6438a4233802a 0xe8c40743938726) (w 0x8040fe83329b3b 0x36b61e88b369b57 0x1a22650c3d11941 0x195c6cc4daf87a2))) (q (q (w 0x2f261e88bc89b33 0x1f126d8cca11645 0x1f1a3e2c1e503d2 0x1f163e2880b03de) (w 0x203a3e3c09d0329 0x85c56d49c19382 0x310e1e68c429b67 0x26f2035c06b02fd)) (q (w 0xc1c14e49bd82be 0x11ac5a34db58602 0x35025a3c2e10c0e 0xf1414e4d41842e) (w 0x277421843c58796 0x7c00d802093bb 0x32f44524db7802a 0x25c27187ca9b73))))) (q (q (q (q (w 0x34826ddc08b013a 0x231a6dec5610ad2 0x18d45084b97972e 0x2f2614e80071792) (w 0x17cc16683bd067d 0x369e00d8da69b7f 0x2e926cdc01b1b35 0xb2411a4ba58622)) (q (w 0x370e5a68c451b83 0x22ea6e2c24304fd 0x29bc14e4db99b72 0x5944734a6f878a) (w 0x1e542d34dc782d6 0x372624780488f2b 0x221c5864dcb8b16 0x373617081de910f))) (q (q (w 0x239a109c2131561 0x16926e7c15302b2 0x134c42c4dd18bf2 0x29641c74dd3898e) (w 0x2534648438f853a 0x37560a4817a929b 0x18ba6ebc55910b1 0x28bc33883010bfe)) (q (w 0x37662b088588bff 0xa7214dc55b0535 0x28bc6708aef1562 0x2ac613f828305a6) (w 0x28ba670c2170146 0x2c426d6c3371b5a 0x54c3c8498b9316 0x25c04587649bb7)))) (q (q (q (w 0x161424485e89bbb 0x49c54a83369bbf 0x36ac6d688e2824f 0x1e826d6c3370756) (w 0x274c5584de18e82 0x262c5274ab1842e 0xc4c107829c9317 0x1af26f1c331066e)) (q (w 0x37962a284ad081e 0x379e2f7822f0b2d 0xf726adc5d11ab5 0x151c4f14de19bc2) (w 0x170603185c093c7 0x1a2a6f4c2ed07b9 0x2fac5914deb8c0a 0x35de6bb86dc97d7))) (q (q (w 0x37b62a7855710b1 0x37626f7c3130539 0xb643444dd98ad2 0x28bc6da85fd0502) (w 0x37c61b5800b0756 0x37426dac3c91b69 0x5f26f9c29d000e 0x5646b34df580de)) (q (w 0x115c24a84309acf 0xff42c54df788a6 0x5646ed4df98432 0x15d44ca83de9bb7) (w 0x37f656b83e89bf7 0x1d926ffc2210685 0x1752700c16502d6 0xfbc63d4d739ae6)))))) (q (q (q (q (q (w 0x131442c4c7b8c22 0xf2e1e5835c9c07 0x351a561cac307b5 0x34a2029c0530dfa) (w 0xf72207c411081e 0xbfc14e4d2985f6 0xbec62d42ff860a 0x36561dc8d9498b7)) (q (w 0x381630183d11595 0x5ea703c5e51335 0x128c59b4e098286 0x3062705c6570d0a) (w 0x1e6c68d475b8eb6 0x101411089f49c1b 0x28bc7038b229c1f 0xa72703cb3707a2))) (q (q (w 0x35542c340cd819a 0x8742c34d558b06 0x1842d34e1187fa 0x7f41018ce69c27) (w 0x385e58e88889c2b 0x220270cc6030b49 0x246a70dc8ad0b76 0x2b6a70ec88f0b76)) (q (w 0x211a70fc3fd0432 0x1e0c1a14e218286 0x385670a88768f07 0x6c3b14e238b76) (w 0xc8a712c01f002a 0x1c70c47b98f72 0xfd451e4e19853a 0x389e1e4829c947b)))) (q (q (q (w 0x38a62f082af0c55 0x32d24f3c30313cd 0x13046b44cb58bee 0x38b66ec8b6e9c57) (w 0x36a2717c00f043d 0xf140f04da98792 0x38ce26180e29c63 0x2e8a71ac6071595)) (q (w 0xda458b4e3780f2 0x14fc2a3890e962f 0x15842b48e24921f 0x38ee036817e9c73) (w 0xeca71ace0b1c69 0x91c1e54e3d86fe 0x2d143cb89168797 0xbb41c947978b8a))) (q (q (w 0x38fe68786dc8727 0x9c4398a5f1665 0x2b663018ad894bf 0xefc1e08b6511b5) (w 0x2d962f68d7091b7 0x9924cbc99707bd 0x157459a407180e2 0x35261888d48966b)) (q (w 0x2e924dec3651379 0x56c6ed4ba586be 0x1b4e2dd86d29ae3 0x35726edc5671759) (w 0x198c4b74d5d8b6a 0x1d3e1f2874e92df 0x33821c7ca95071d 0x30046f14ce186d6))))) (q (q (q (q (w 0x1d1e1f287469bc7 0x36621c3c017070d 0x170c6ad4d998516 0x103e1f2840e9ab7) (w 0xb1a5b2c5c516c9 0x146e142c7845e 0x249e1f18926800b 0x36621c3c46b070d)) (q (w 0x50c4f14d998526 0x249e5a2892693c7 0x6521e4c3c917c5 0x12542d14be383de) (w 0x16f42db891a9b87 0x390e31c835c9c83 0x11f22a8c5511bad 0x36d434440ab8156))) (q (q (w 0x140a23ec5fb0f92 0x36323e4c3430b22 0xaac3094d8d893e 0xf1457d8a6e9b6b) (w 0xcfc3c3859894df 0x38141e4885a8f0f 0x266a57dc68f0cae 0x16c41304dd78916)) (q (w 0x39164f686dc9c0b 0x298a723c66b0b09 0x1a42284e498452 0x8a448d4e4b82fe) (w 0xe3c6ec8dae9c9b 0xe146944e4f90f6 0xf446f54e51897a 0xb645c34deb8ad2)))) (q (q (q (w 0x2a844434e5390b6 0x21ec1b083111a92 0x38ce0648e32910f 0x39562be86010b3d) (w 0x1cda72bc2d50d11 0x365c0bf4e599a1e 0x1cec72dc9511582 0x28bc6f14e5d8e6e)) (q (w 0x22342da890a9bc7 0x16b42da88949cbf 0x22342dd89109cc3 0x2ef41e6885a9cc7) (w 0x2c746398e169ccb 0x385e711884c98e7 0xf342f08e290ce5 0x195c347885b0bea))) (q (q (w 0x22442dd892090b7 0x399e31e83569c53 0xad62be82b518ed 0x237a734c42107d1) (w 0x31dc3478b8704d2 0xd9473342698bb2 0x2bec41948df82b6 0xc5c70c4afb90aa)) (q (w 0x22b42d688a69cd7 0x85c338858a9cdb 0x16b44784e6f9a82 0x193447c4e7191ee) (w 0x25864b0817a9ce7 0x13a45364e75827a 0x39de29c881894db 0x39e649688631221))))))) (q (q (q (q (q (q (w 0x39ce477869b1ce5 0x33be1fc8cef0c99 0x243c2b74e7b8afa 0x604532877f1536) (w 0x198c47b88c300fe 0x2a9c7078756921f 0xe6c73b4e7d85ee 0x38e41028a3e9cff)) (q (w 0x20e44e48b6f0646 0x1c141ef81430e72 0x39f445b868d1cfe 0x39ec619890f05ee) (w 0x10145f2490f8afa 0x1d544fa858717cb 0x2e8c3718221040a 0x1fc2be81810eae))) (q (q (w 0x14e440e4e398b7a 0x39e417b8e389cff 0x243c73d8e731866 0x290c2738858921f) (w 0x195c56c8cb7053a 0xfe450a8583056e 0x28f643d857d147a 0x24b242dc87b10b5)) (q (w 0x29943bf885b149e 0x28f447c807f0302 0x14c4489485b918a 0x216e487885b147b) (w 0x243e29585351b4d 0x216e42d88971caa 0x30cc4528e7d1159 0x220467788631142)))) (q (q (q (w 0x216e2be885b115e 0x15cc1db853f195d 0x14e43f34a4387ba 0x1d044c98a429c73) (w 0x17ac30b87a10f3e 0x320c17b85bd096e 0x1fe461987fd100a 0x201c3f78cef10c6)) (q (w 0x5ea30bc57d10b6 0x15ac07b479f8ad6 0xd34418485b9c12 0xd3632288ad10b6) (w 0x16fc431cb790301 0x17943394a4380fe 0x4e43ea83570c72 0x29941ee817b076e))) (q (q (w 0x27543d783910e82 0xd342dd82f70c96 0x19ce322889a869b 0x19241bb8c6d069a) (w 0xfe4450434d8c2e 0x2cea4b7c64512de 0x19144184b798d5e 0xd5c4b681dc99df)) (q (w 0x5ec2b781390a7e 0x1ebc3d68a651326 0x192c2dd896e9ce7 0x544c78d5492df) (w 0x37406f80c9057e 0x39cc73381f5146e 0x29940bd81390ada 0x264c2b7853f0f5e))))) (q (q (q (q (w 0x14ac1e787d50f5a 0x19bc33585350a72 0x29940bd813906ee 0x1634521896f0f5e) (w 0x33bc30b834d0c92 0x185c636861710b6 0x22b206ec6170ce6 0x91c14e40df8c8a)) (q (w 0xd3632287f083eb 0xf7206ec61701ba 0x185a1bbc3db0726 0x14c445243938c8a) (w 0x78206ec0dd0726 0x185e2ac83938192 0x1cc23eac6451149 0x14ac5ec42898512))) (q (q (w 0xf14735835c8e63 0x90409c8143108e 0x84c20281a310f6 0x374592857d131a) (w 0xf1616a829c8347 0x68e0d1897b1189 0x25be29585351b6d 0x14d46b4498f8a72)) (q (w 0x2f662b48561146f 0x31b62be82190ed9 0x33be0b581650f66 0x18f418b82131c31) (w 0x216c4188cef193a 0x9043228851114a 0x33be29880dd0346 0x1c520e0c1c101c1)))) (q (q (q (w 0x19ca733c395073e 0xd340d1c1a319de 0x19cc59288068ce7 0x37606e81a30fe6) (w 0x252c1a18e0f0a05 0x5246ea86dd12a2 0x4843d940dd81ba 0x19ce0a489e08347)) (q (w 0xe6419182a107bd 0xe6602a8c908543 0x124f0ce0b0e61 0x1638886ad0dfa) (w 0x1bf63f88645100d 0x39546824cef81ba 0x374677852b0a6a 0x6c00f83e681bb))) (q (q (w 0x33be20183ff08e2 0x37408686451275 0x13fe1f284fe81bb 0x383e037840b1285) (w 0x36e06d86d10efd 0x315668184b718a9 0x383a71dc1471c75 0x14e44084e0f828e)) (q (w 0x32462028c909cd7 0x99a000c2070001 0x2ad439f83218642 0xbdc0bf86e30dca) (w 0x11162de84449ce7 0x619c80030001 0x39ce03f85bd1ce5 0xc4418d970d7d)))))) (q (q (q (q (q (w 0x2b360a48acc9cf3 0x32420c84c3094d 0x1d0438583209cfb 0x2a0c27e85728643) (w 0x39cc19087590efe 0x16f403f84b705ee 0x2a0e603817e8643 0x27aa06ec97b01b9)) (q (w 0x312c5274c078bd6 0x2282740cd031ce7 0x39443e78e811cfa 0x18042b4868b076e) (w 0x22b429585351ad2 0x22bc29888a50cae 0x2f6408a4e5181ba 0x37472886570d1e))) (q (q (w 0x14c44f188a497b3 0x2f6606e8bd91062 0x35a251bc52b146d 0x2f6429585351caa) (w 0xec0714bd981ba 0x1fd4089403b8082 0x44e5ec86fc8083 0x1bf62de803114bd)) (q (w 0x265a52fc2f70edd 0x394625b899785ee 0x3252089c97b0225 0xbec3e64e7d89ce) (w 0x30c0714e8385ee 0x3a1e32288e69d0b 0x27ca5afc14f16bd 0x25662ec83f912b2)))) (q (q (q (w 0x5ea744c5690e61 0x3a2e0a482291c8a 0x2582105c02d0415 0x1dca4b0c149021a) (w 0x176415a469d8d3a 0x3a3631f8354856b 0x1622538c14914e1 0x254444f4c319862)) (q (w 0x1f8c03d88f89d1f 0x3a4e27386409d23 0x125c2f082af0c5d 0x18be0788cdc8bc3) (w 0x33760a681490fd1 0xf4e145828f07a5 0x4343dcc7b90301 0x1c9c2214e958736))) (q (q (w 0x291e1148a468e4f 0x17845134e978812 0x4522f0c5fb1a16 0x1fc64d4e998a9e) (w 0x3a762b48c9e9d37 0x14ac74fc5351a41 0x3a8e114894c9d43 0x3a9611484091299)) (q (w 0x4da738cd091ce1 0xbdc1eb4ea781ea 0x11c623883ea9d53 0x38fe1df8e3f1c11) (w 0x390447b85b111e1 0x22242d7888e9c83 0x3242755ce41112a 0x88436e85a91296))))) (q (q (q (q (w 0x32460a4895302fe 0x389a756c5b71d49 0x2ee2713ccbf1d3a 0x399c6954eaf8e9a) (w 0xef417383dc9a57 0x3a741e44d2b9a56 0x243c1e4c657197e 0x3ac64268881105e)) (q (w 0x3ace4ea81191ccd 0x3ad6747877301ed 0x36064c48e751b01 0x39d607382b90069) (w 0x220c75bce8f0ee5 0x3ac448785e101ee 0xedc3074eb1909a 0x16d44ea81fb05ca))) (q (q (w 0x35a415a85fb114e 0x160a15ac3910bb2 0x6c00a801f07da 0x29aa307c5d919de) (w 0x27543d682e51326 0xb545f04a6b8c96 0x385c3158629145e 0xad430785fb14d6)) (q (w 0xe4429a852b0bb2 0x17644cd86451d62 0xf240d7883c856b 0x21a42f088bb0722) (w 0x17644cd8ea10faa 0xc0c14e41af856a 0xc0e1db8e0a856b 0x26cc167c2cf0c25)))) (q (q (q (w 0xfb4481462b8db6 0x6c00a8cef003e 0x2142481c5350a56 0xc0c6074a6b9802) (w 0x6bc2958535149a 0x18146d74be18722 0x303c32288ad145e 0x151c422852b0a6a)) (q (w 0x6bc43b8be10a7e 0x1e0e114878297c3 0x29326d7c5bf03f5 0x243a181c90f0606) (w 0x20bc1e886890c0a 0x28bc181853f0a8e 0x21341c886451102 0xbdc2dd89d48607))) (q (q (w 0x2f841c883030c0b 0x14fc70380de8607 0x264c07b856f108a 0x2f8643b864b0f5a) (w 0x39846398cb91c39 0x178c2958c0f17c2 0x2f8618181af1336 0xb5e18782d71cad)) (q (w 0x5fc08581091cf1 0x7a43f781491baa 0x12dc44182d7006a 0x3242ba8b6f0952) (w 0x3dc407882f0ad2 0x178c29c890f0f9a 0x1cb44cd81f90bca 0x1eb44c987af14ca)))))))) (q (q (q (q (q (q (q (w 0x7dc2b740358c96 0xedc4cd85cf0c26 0x264c3d7874107ba 0x1eac3cd82f70f5a) (w 0xc0c0d780350c96 0x32dc487403597c2 0x39846398e1d0afa 0x2f840d780350b76)) (q (w 0xbdc1c889d4806b 0xd44888e63111a 0x354c34241f7835e 0x1d043cd86130bd6) (w 0xbdc32b87af0f56 0xc0e20d845285af 0x398c44682d70c95 0x266c2e781af1222))) (q (q (w 0x35fa01ac03503ee 0xbcc6ca41af825e 0x6d20fbc3df07b6 0x29940858181004a) (w 0xdf40dd80ad0dda 0xb5e042818a815b 0x2cf25f0c0731b0d 0x1b4c4904b3d80e6)) (q (w 0x1f7e3ef88ac9973 0xf7a6bfcd870a05 0xfc270bc39f05de 0x12dc540843d00ee) (w 0x17cc14286da9503 0x1e3c540840905d2 0x171438787130e8a 0x297446c84b718b2)))) (q (q (q (w 0x192c3d5879b0f5a 0x1b414b874e85d3 0x140c0bd817f0212 0x2cf43d2894b1b0e) (w 0x118414bc7af14ca 0x8145a984508e9f 0x387246cc3f91992 0x162a415cc731056)) (q (w 0x99c1f785cf040a 0xbe403e8af70c32 0x2bde35187449503 0x2d4e26784c31b4d) (w 0x162262cc645114d 0x398441545898c76 0x1eb44c980f69057 0x78270ec64b01ef))) (q (q (w 0x34ac46183cf02b6 0x1f843a680c903d2 0x22544908845181e 0x395e0ba87f50d1e) (w 0x12e4255853f0a82 0x14d42ba856f096e 0xd46ba8e1d0a56 0x264c3d787410ada)) (q (w 0x15ba70ec64b0f5a 0x1b6c1674e638a82 0x22846958690859f 0x23dc6c18a5f0e9a) (w 0x7542a285470d1e 0xd470e888911e6 0x1fd43d787410ada 0x1eb44c98e6302ea))))) (q (q (q (q (w 0x1dbc3ef4e1d8c96 0x395c3a682f51a56 0x248444a81750fea 0x212c42b47df8d1e) (w 0x7a4064803d089e 0x1f7c25a87e1013e 0x14d42ba8c0f0952 0x15b401a868f108a)) (q (w 0x1e944a587af0e82 0x14ac3d689931cc6 0x151c2a2853f07f2 0x1f7e3258e1d01aa) (w 0x1f3404f8b5308ad 0xe7c1678e669097 0x18143a682cf87ba 0x7e44258cb905ee))) (q (q (w 0x151434787df1b06 0x38741fc852b01aa 0x15b401a86631cc6 0x1eb44c987af0e82) (w 0x1fd432587ab0f36 0x1a3c68847df82ea 0x1f7c2b680351097 0x215c5278e7690af)) (q (w 0x1f7c32587ad1326 0xfc2c484f890af 0x27c01080e3007a 0x202c26183870192) (w 0x14e4335896f1762 0x1a3c68881f90f8a 0x261406a853f0a8e 0x198c3ef885707f2)))) (q (q (q (w 0x1eb44c9856d006a 0x361c0bf403d8c96 0x35d403f8b3d08c2 0x238444a8921100a) (w 0x1ebc532868f11ee 0x15143d689931cc6 0x101427e8e4a81ab 0x2484470874e8b13)) (q (w 0xc4456a474f8c96 0xfe453285888fbf 0x25b464e4589900a 0x166c09c822103c6) (w 0xf3c4f585eb1916 0x3242c48ea31186 0x1e043d7852b181e 0x211429f81b10f4a))) (q (q (w 0x12a423986570a8e 0x1d3c2ba84b50fc2 0x15142198895100a 0x1a3c3d689931cc6) (w 0xf40ea864b01aa 0x246a2c4c56d006a 0xfe434785890102 0x15b401a81d501aa)) (q (w 0x7ea040c64b007a 0xbcc73389b3015a 0x1d343d786ed05da 0x264c6c1870f0d8e) (w 0x2752056c64b0f5a 0x1fbc3a680ad059e 0x1d0433188851122 0x264c0fc8d830f5e)))))) (q (q (q (q (q (w 0x192c3d5879b0f5a 0x315c46c88d481ab 0x4e42f58c9d0b2a 0x20d428189eb0622) (w 0xf9400188c9113a 0xe542ba84a90c56 0x297c17483dd073e 0x35465c82f70c0a)) (q (w 0x75429f85450a8e 0x2043048d830cae 0x1c2c3a086631cc6 0x1e943c0894b0f5e) (w 0x1eac3cd87ad1326 0x314c01ec03d0c96 0x184c11482cc8103 0x1ccc3c983c304c2))) (q (q (w 0x1d3414282a90556 0x12cc1bd862b1676 0x18141ee85751962 0x20442582f70da6) (w 0x7542a285410a8e 0x15b401a8663007a 0x264c3d7870b0e82 0x192c3d5879b0f5a)) (q (w 0x2063478034807b 0x15b401a882b0ada 0x7a4433403d807a 0xa161b58de281ab) (w 0xa12167c6911141 0xba643b88ad1362 0x7dc73383bd1bd1 0x28c22b43c38e9a)))) (q (q (q (w 0x13c353458987f2 0x170c2e285ca8c57 0x20b409782848b8b 0x399c0fb42859062) (w 0x35d4348c74d0b97 0xa1429c82c11016 0x5d43fa8841108a 0x15d465289d48d8f)) (q (w 0x195c3478ae90722 0xac1f8470f8bb2 0x192a015c443087a 0x36b2387c70f1896) (w 0x36ec06a47339462 0x12e445682e90fc2 0x1b1c6bd84a9096e 0x1ebc3d687411326))) (q (q (w 0xf4322870f0c96 0x7542a385410a8a 0xa141888d9881ab 0x94c4e288331062) (w 0xac3a18d468d8f 0xf432286c68057 0x3540ea85470a7e 0x26b410b87328e87)) (q (w 0x1cce12989c51136 0x90450f8317168d 0x9bc46f8357139a 0x1ccc1e7815b13d6) (w 0x1d0c3878645138a 0x14fc01e82530cae 0x37c206ac0d503aa 0x20b441880a3025e))))) (q (q (q (q (w 0x2282137c68f1072 0x35a2399c861175a 0x28c3478df108fa 0x21441b589d288fb) (w 0x12a422b84f708fa 0x1ccc051852b0aea 0x1a42137c53504de 0xb04405847d9b06)) (q (w 0x210414288450a72 0x11f2142c1750fea 0x14e46f188190582 0x23dc45089ab06d6) (w 0x5d43fa88f310c2 0x14d46f58c0e88fb 0xba632b82e90a56 0x4bc1b581e91425))) (q (q (w 0xf0a348c8a90fba 0xdac73547339b06 0x1ccc4d387c51426 0x11f417481f90d22) (w 0x1fd401e826f050a 0x15042a2853f02ea 0x1d0406a81d50a8e 0x192c3d689930f5e)) (q (w 0xf3c4de426f8c8a 0x4b408e89ad0f66 0x18fc4754285825e 0x56c1fd889b15da) (w 0x28c14281911ae2 0x19144e286c7059e 0x151c29f803d04a6 0x35613780d503aa)))) (q (q (q (w 0x3262137c4091981 0x10dc28242858292 0xb3e6ba8d470ae6 0x20c2b78bff1a8d) (w 0x1a9c35286c1059e 0x1cca041c0270212 0xb3e19c80031cc6 0x1a3c29a83c91a5d)) (q (w 0xb3c71c42e98fda 0x7542a282e9100a 0x1d0440087e90fe2 0x264c3d28e8f0f5e) (w 0x191406a864b0f5a 0x20c3878920859f 0x1e944a5803d04a6 0x29940bf87ad1326))) (q (q (w 0x202a174c64b0f5e 0xf26418884510f2 0x34443478cbf131d 0x345a583b70792) (w 0x9c747800305d2 0x5fc3d2872d1b2e 0x192c3d78a6502f6 0xce432282cf0292)) (q (w 0x1afc25b8b6285d3 0x1e944a581090106 0x1eac3cd87ad1326 0x12dc3624083804e) (w 0x20c29c882117ae 0x7542a082e903f2 0x5ec0bf8d97004e 0xf412982cf0292))))))) (q (q (q (q (q (q (w 0x1ebc532872d0006 0xce432587ad1326 0x10543a586fe8107 0x310c5174235846a) (w 0xb3e188835f075e 0xf43f682e99a82 0x1fc404180d50fe6 0x2e121e4c0d50c8a)) (q (w 0x195c58344159b16 0xc41a83cf0b2a 0x3acc1ee447d87ca 0x1e043d78741015a) (w 0x39ac3a6864b0f4a 0x22b40fc8d7b0966 0x22a44188b6f0d1e 0x264c23e86451136))) (q (q (w 0x192c3d287ad0f02 0x151429f83c90106 0x31640ea85470a82 0x204a06ac0d50226) (w 0xe441d889d5015a 0x7e445f85410a8a 0xf2432587ad1326 0x20c0ea870f1186)) (q (w 0x360c02940ad81aa 0xcd4083817b09fa 0x3a0445b8a150c7a 0x1c3c4618217015a) (w 0x1ebc5328253117e 0x1eb44c987a50f02 0x20c06a81d50c96 0x24aa029c3c9007a)))) (q (q (q (w 0xe4416781fb076e 0x29dc46940ad86be 0x29e46008107041e 0xd7c18880ad18c6) (w 0x1ebc5328053015b 0xf2401e80d50c96 0x328c29f847c80a7 0x1e944a5878109fe)) (q (w 0x22da029c0530c96 0x3a0446142cf9996 0x22f42a380d515f6 0xb3c04181d500a6) (w 0x354041803d117a 0x2994056405380a6 0xf4029864b0f5e 0x37a029c0d50792))) (q (q (w 0x14ac00d40838b5a 0x35608987fe815b 0x26141fc8e6908a5 0x39b2167cc6d0146) (w 0x38ac2c443b18c8a 0xf432288a10a56 0xd3429a80530b66 0x3162041c0530106)) (q (w 0xb3a134c03d04d2 0x22821a6ccc903fa 0x214445682cf0b72 0x3541348c590c8a) (w 0x20e029803d0106 0x36946b48e3d1c15 0x2ba41fc85390a56 0x1a3c29a86451142))))) (q (q (q (q (w 0x14c2d9803d0cae 0x2f6462c85ad01be 0x20e029808302ea 0x17fc2fd8497144d) (w 0x85c70a8ae91206 0x35634786570c12 0x1e9206fc083007a 0x15411a42699d1e)) (q (w 0xd041a18503077a 0x201202ac94b12a2 0x141211ac7ff0b5a 0x283c4a589ed0b22) (w 0x252c3e442cf8292 0xcd21e4c6dd12a2 0x5ec0838e070cda 0x151c42283c908fb))) (q (q (w 0x162c2d682cf0a7e 0x8d40a4863d07f2 0x85c50a820319c2 0xb3e029803d1ce2) (w 0x1b721e4c673141d 0x151c41f847d00aa 0xb3c1e4853f0a8a 0x80c67082350292)) (q (w 0xfe450a858b0c7a 0x14c1298e711a12 0x190202ac03d042e 0x38641d5831312b6) (w 0xb3e43b82358cae 0xb3c2dc88610469 0x36cc2be8cc91a86 0x14c01e821700aa)))) (q (q (q (w 0x16e41fc88b680ab 0x15449c88c31b66 0x14c01e808301be 0x10c429a801a80ab) (w 0x16242958453092a 0x2282041c3f90146 0xfb2167c8a70b66 0x14ac2f0801f0036)) (q (w 0x1764347899b0a6a 0x7f41018a148793 0xfe473783b088fb 0x154029803d1ce2) (w 0x85c089405381be 0x26f206fccc9069a 0x2e9400c8113079a 0x84c06f842b00c6))) (q (q (w 0x2c9c4c6857d093e 0x13ec01e805500a6 0x14e2048a92807b 0x1f5202ac5310101) (w 0x41c5214081807a 0xec62048b54869b 0xec40d7839107bd 0x1d0417b803d0ffa)) (q (w 0x192c3d287810f5e 0xfbc1028cea8763 0xec403f805304ce 0x1eb43858a5d0102) (w 0x23bc17b864b0f5e 0x242c01a888d1222 0xec602a8c73007a 0xfc427ecd870e91)))))) (q (q (q (q (q (w 0x399a27fcb3d02fe 0x14c41d845919312 0xf4298888c8763 0x19ce3b788a48bff) (w 0x113c24b84991521 0x1c04046841b12a2 0x81410e82610f62 0x8a431f863b1862)) (q (w 0xbdc33981af15da 0x19ac3378667103a 0xfe44c285391d42 0x17fc73083b10ffa) (w 0xf402a8911006a 0x14fc5118d808ce7 0x175c14b878c8d23 0x1e6c67c861308ee))) (q (q (w 0xbdc1ef839f0f56 0x1a2a14bc7af0e82 0x1c4437a820d0d22 0xa5c2f585ef1cce) (w 0xf741ca839f076e 0xbdc3b78b3d07be 0x3a84333881d0922 0x1d04532870b0a72)) (q (w 0x2444339864b0f5e 0x198c468890d006a 0x39841d88433007a 0x113202ac5ff00aa) (w 0xd7214bc45700ba 0x1521d8c24502d6 0x14c448540558a62 0x15601e805508ef)))) (q (q (q (w 0x175e26084cd0029 0x14122ffc0310881 0x172a339c1470822 0x35e2348c17b1312) (w 0x322a360c40914fa 0x20c3fe46c5881e 0x1b1e2d9853111de 0x24cc41e8deb1d41)) (q (w 0x18e432587af0e82 0x36e41998de30722 0x85c097836b066e 0x191443487fd114a) (w 0x13ec01e80550d8e 0x1a4473f46c78a62 0x22ec0a48d6b1bce 0x234406a891105d2))) (q (q (w 0x29943a08869121a 0x1e943c0894b0f5e 0xf432288a50c96 0x235c10b87d481ab) (w 0x16cc48888ef07f2 0x35601e80d50b5a 0x1bfc3528989159d 0x14c406a42e98df6)) (q (w 0xf423b80550d8e 0x35617c846c80ab 0x11b64c48acf0d59 0x287c581815f07d5) (w 0xd843348a2f0c82 0x22ec0d78d490622 0x1a2a0d7c8690afa 0x227c41e8dbd1aa6))))) (q (q (q (q (w 0x1a3c48882f70c02 0x6bc29a8ea10cce 0x1d04040803500aa 0x16fc32587af0e5a) (w 0x6be01e88ef111a 0xf43fe814902fd 0xb0c5178b6a88ef 0x4e40a382e90796)) (q (w 0x1924521817f0212 0x1ebc3858a650b1a 0xc4403f85bf0c96 0x20f423b88bb1cfe) (w 0x6bc3fe807f1936 0x20443488d100aa 0x16fc32587af14ca 0x6be01e88ef111a))) (q (q (w 0x6bc097834d0ff9 0xf4477888d0102 0x20411a8db2835f 0xf443481af0426) (w 0x358a01ec0550afa 0x14c401e4081843a 0x14c43358034807b 0x37c2be83f90b06)) (q (w 0x1b0201ac03d00aa 0x2a9a01ec94b0f02 0x3adc63a40558642 0x1a43e2819481bf) (w 0x168424f8606835f 0x18dc721851305ba 0x23ca11ac6870d12 0x248471485b9109e)))) (q (q (q (w 0x22442df88f28587 0xb0c2fa8b29050e 0xb0e2aa89fe850f 0xba649084b70b89) (w 0x255c1ad867d0c9d 0xd3632389288643 0x4d43ae43cb8d1a 0x193223bc16902e2)) (q (w 0x1b8445443cb8796 0x29e22e2c8bf0796 0x190c10d8929075e 0x2404438847711a6) (w 0x290c44844778622 0x11dc1b0835f1002 0x190c4944477820e 0x1e6c65c8e650c9f))) (q (q (w 0x245c438864b0f56 0xa1c23b8cbd1122 0x2bfa23bc901122e 0x34dc3694669826a) (w 0x26bc42789211122 0x245c143847711e6 0x191445442879202 0x22fc2e28925050e)) (q (w 0x22a41888668850f 0x5a40b8875d0c8a 0x2bba23bc901117e 0x2c3410d8641075e) (w 0x22a432b84e50622 0x21c432186451252 0x11de48088bf08ee 0x24922e2c993149d))))))))) (q (q (q (q (q (q (q (q (w 0x22a223bc4770ca6 0x24921e5c3630796 0x22fc23b83cb0c9e 0x158c2ae80148c9f) (w 0x32e429a8bcd0792 0x16d432587ab0f36 0xc441af8ad51122 0x21c432288a909ca)) (q (w 0xa1c23b83cb124a 0xa1e480864f117e 0x2c521e4c495199d 0x3aa442443cb8bee) (w 0x22644148a9b1212 0x19ec6414477918e 0x228c11489ff114e 0xd0444f833f0272))) (q (q (w 0x1cdc4a88695114a 0x193e1d183bf1266 0xfe44508a4f1aa1 0x8a42e788a718f2) (w 0x264c19f86650442 0x1ce439f895112aa 0x27d2352c3db0e6e 0x8a419d88a71b42)) (q (w 0x16f413046c18442 0x16141fc82051142 0x982363c57d18f2 0x229c2d882650052) (w 0x1b045a686ad0d8e 0x19942e785d31b2a 0x252c4aa8a3316be 0x1cdc39c873b12a2)))) (q (q (q (w 0x22b445182f707be 0x1fd43528693017e 0x28141b888811152 0xe8c1b7883102ea) (w 0xdc44408a050c9e 0x2292327c36f02ea 0x2044458864f0d2a 0x1a5448a464f86de)) (q (w 0x2262352c64f0c8e 0x330c3b346c18c8e 0x1b4e2de8d1a8d8f 0x320c31285eb11f6) (w 0x25443cd8d57123e 0xefc49987370e7a 0x2a6c424847705ee 0x280440686471132))) (q (q (w 0x1a941b883690c9e 0x5fc602844288ef 0x1ebc3d68a6514ba 0x80410186408c4b) (w 0x1c3e032835c8e03 0x2f723a1c03510c9 0x7fc0fa474f8aa6 0x2eda0fac57d0b56)) (q (w 0x16bc6af45ab80fe 0x180421185a28ebb 0x5c40b483e68ecf 0x5fc013817a8edf) (w 0x8c4208894c804f 0xbbc1d089748823 0x2d2c01386ae8f1b 0x1cdc39d89511582))))) (q (q (q (q (w 0x75c3778ac88f8b 0x5fc006804d009e 0x38fc36e862f004e 0x1360a485471d1e) (w 0x1dcc0bf80d70ae5 0x35e0a48d0f0dba 0xd14013862b02fd 0x1dfc3968a651696)) (q (w 0x35c2a2846117fe 0xe5c17587110e2e 0x32341ed83dd0742 0xa4206bce590292) (w 0x146429e42918aaa 0x27c45042eb89f2 0x1945c3409f8f9e 0x18fc663462b9182))) (q (q (w 0x1f261c083b48ddf 0x13b418c81690209 0xfa41f5850a820b 0x1e7469a87608fab) (w 0x16cc2df87710eca 0x192c68186430f66 0x190c3b247dd8c8a 0x1d94711864a9003)) (q (w 0xf6c39d87a70c86 0x202e3b083e7077e 0xe4440580bf106d 0x2a02405c7910efa) (w 0x269c19848218976 0x20ae18f83910746 0x434416cd7702f5 0x7fc10185a6906b)))) (q (q (q (w 0x212e432841d1083 0x213e2b1855d1ad1 0x2e0242bc0351145 0x191c3d9486780fe) (w 0x22fe323887e90e3 0x139438048d592f6 0xdbc56f48d98cae 0x1eca46fc1fd0402)) (q (w 0x7443d88df11aa 0x38d246ac0190026 0x22fe45f88df8d1a 0x1d8246ac8d50fd9) (w 0x12dc35e48e185ee 0xd043c849038812 0x7fc00c8794922f 0x190c43f49398406))) (q (q (w 0x1554667495b806a 0x8041b58ade92db 0x256c46a496f83fa 0x22cc630850e92b7) (w 0x202a4bac4e502c6 0x2bb44b7833506c2 0x1914428812f15be 0x1df40fe820109ca)) (q (w 0x202e00c8013003a 0x25be32b868f15d1 0x78425084a5065d 0x23544ad880a865f) (w 0x10342cd44a58fda 0x125421647ed8462 0x80c0fe89e49017 0x256e6f08d1a91ab)))))) (q (q (q (q (q (w 0x23562c288d50bd1 0x26363448cab0d3d 0x239a46cc8d90ef9 0x6400e80131d02) (w 0x3a044bd887a931f 0xdb447083dc9357 0x238600c8013003a 0x29ac19981330769)) (q (w 0x331442888e1135b 0x804146877f0e82 0x3a0443d829903fa 0x238652789ab10fe) (w 0x8040228b890c99 0x263c43684e50406 0x21b6219886d1272 0x23841db88bf131d))) (q (q (w 0xa4c436858d0c12 0xa341b689ac917f 0x237c14c81fd0402 0x21b42c68609076e) (w 0x263c45f88510526 0x2d0460b429391c2 0xa4c3b0807f05ee 0x21b42d784a5096e)) (q (w 0x238400c801d0026 0x1e441b1892a8527 0x263c45f88510526 0x4c00e88e1076e) (w 0xa3446a42938032 0x239a101c20303fa 0x303419a428d8c86 0x104c2ca429990a2)))) (q (q (q (w 0x11f443044138b2e 0xbdc5d142938526 0xe741d1829890db 0x30741a042998722) (w 0x641008298917f 0x182410141fd83fa 0x80614988690a62 0x5f2101c2fb07bd)) (q (w 0x5bc537404f809e 0xa4e10087d482fb 0x20dc4b385670a25 0x7dc1d08d948533) (w 0x8041f4896c91ab 0x143c52b817291c3 0x38942548d9e9257 0xfa41f38a4f0aea))) (q (q (w 0x348432587ad1326 0x11bc232846911c2 0xe6c3d948e18402 0x8629c8af30042) (w 0x2164346872f1255 0xfa41f3802111c2 0x34a43e583db07d6 0x11a41ee82f70ec2)) (q (w 0x86100846f08ca 0x16e471280a108a5 0xf9c237897b11ce 0x804232846907d2) (w 0x1f2c17b87610042 0x114a010cd2907ba 0x1e7450a899104da 0x16ec2d68e250ec2))))) (q (q (q (q (w 0x11bc1f6864b1a06 0x119423483e907ce 0x159c0b9426d8402 0x143c27c834b0306) (w 0x216434686510a16 0x1cec3d3864104da 0xf9c23783ed0042 0xfac232846907d2)) (q (w 0x349a010c6570402 0x60e10083eb07d2 0x2002136c39d01f9 0x254448b46518042) (w 0x4e41ce83db0e6e 0x250418886768e5f 0x159c57981728cef 0xf9c33b850b0a1e))) (q (q (w 0x194442c83eb07d2 0x804232846f08d2 0x19de397850e8ca3 0x58c3d18b6717a5) (w 0xe7428786770272 0xfa41f386510f66 0x804010876507d6 0x19462b387d48043)) (q (w 0x8410083bf106e 0x1e443ef8a2a8cef 0xfac1f383ed0cee 0x21c4304820108ca) (w 0x16b42d3879c8cef 0x1cbe10083e907da 0x239c3978b67173d 0x19041a8834b13a2)))) (q (q (q (w 0x4e4149856702e6 0x8041f583e707da 0x5d433b87650cae 0x8041f583e90a1e) (w 0x1e441df82988527 0x13ec1f583e90306 0x1e8a010c0210402 0x7e2010c0210526)) (q (w 0x35543b241839326 0xf9c1f686470527 0xa661008253063e 0x113422980a109bd) (w 0x38941f483e70c12 0x804232846908de 0x1d9214cc2990ec2 0xa6614c85310c8e))) (q (q (w 0xd2e47380351001 0xf9c1f686091455 0xd46331820108ca 0x19de1888a091281) (w 0x1dfc2ba84a90899 0x19dc3c88dd514ca 0x14c408387a31a42 0xd442c84f915da)) (q (w 0xf9c1f683510eca 0x845df83eb07d2 0x1194234846f1c4a 0xa6614c87b30402) (w 0x16f43ce8db30ec1 0xa6410083e70b5e 0x1e441b18c508cef 0x3062397c7611d4a))))))) (q (q (q (q (q (q (w 0xfb4397879d0dc2 0x1e8c4b8867707d2 0xa641f383eb15da 0x11942348021177e) (w 0x3062397c20108de 0x8044b883e907da 0xa5416f81f48f4f 0x36dc6068c2f1542)) (q (w 0x14f20fac31106c6 0x1f7c3b281b10cc6 0xfa41f687a703ea 0x1194234872f07d6) (w 0x293a0fac20108de 0x102422187550ef2 0x348425b81f50f3a 0x2bb43d1807f0e5e))) (q (q (w 0x845df83eb07ce 0x804237846508d2 0x25c43b086770532 0xb7e1db8c6e83eb) (w 0x44a33bc1f510e1 0xdc44e8472f93b6 0x20d429c8db68f4f 0x27441b387910292)) (q (w 0x1e743d987a70f46 0x7d41a887650e5e 0x11a40108bbf0532 0xa66100846f08ca) (w 0x7d414c86770525 0xd2c10083e707da 0x11a42328021177e 0xe1a0fac20108de)))) (q (q (q (w 0x3a4a149c55903d6 0x299434842998cba 0x217c515434b8e82 0x83233bc44d06a3) (w 0x1ab437986ff0b92 0xbc0a4813d0d46 0x99c0c0817f00a2 0xbdc2de807f0ef6)) (q (w 0x8363218808805f 0x1df22e4c12d09f1 0x1df2397c15502be 0x2dda3c8c08b012e) (w 0x22474241198232 0x1ce44aa86648f3b 0x19943db8b428f4f 0x172a3e5c3a30f6f))) (q (q (w 0xf23efc13b08da 0x99a01ec07500de 0x1fc5414801956e 0x217e21183ca906f) (w 0x360c2a085450785 0x1cfc3bf83c38ade 0x2a6a438c6e514ca 0xfe45ab48e19686)) (q (w 0x3ac24d80e0922f 0x25b62ed85829257 0x381248bc91713e5 0x157c3e9498f85ee) (w 0xbdc2de895a9357 0x12e41c28a8892b7 0x4b401c8b0a935b 0x26c62a38902935f))))) (q (q (q (q (w 0x1af2416c1491059 0x5fa4dec5450956 0x8c603782311c8a 0x1394023804309f1) (w 0x148e2918510808f 0x143c28b849d19dd 0x142a4e2c4e51856 0x2f6a251c5a30946)) (q (w 0x1440bf49cd80fe 0x1fc312405180de 0x27967098c1893a7 0x282629b852d0029) (w 0x3082509c4231471 0x2242284a3189d2 0x199251cc4d90842 0x34aa1d2c3a50ba6))) (q (q (w 0x1ac17e45d39312 0x1c343568719028e 0xf7c1ed82c50e2a 0xbf62df8d6c80d7) (w 0xfc238cc9891771 0x157c677447588ea 0x297e1fd85c894af 0x161a535c62308ad)) (q (w 0x29de1fc89f30c76 0x167a540c369031d 0x26422b4a838afa 0x274462889149523) (w 0x2ade34b8b7c9527 0x22ba567c0a10f9d 0x18247368ad592f6 0x1b5c24b84de95d3)))) (q (q (q (w 0x2ba408988a30a6a 0x34e069856d0c12 0x215c73683f9190d 0x1824069897b115e) (w 0x16e456a40d39142 0x52069c0d315ab 0x14ac574cbb3082e 0x2bbe27285350a16)) (q (w 0x2b3c22b4afb90a2 0x22042c483f901a6 0x106424a88a70b62 0x34c26187ce8b13) (w 0x16c444080830716 0x22ba041c589114e 0x20c51b40d39cf6 0x228457d885701a6))) (q (q (w 0x1ecc52080068107 0x387c6a282131322 0x1e70d8e6d0afa 0x1db2041cad50105) (w 0x34e2d788a70afa 0x17a414582511a25 0x18242b6808309be 0x31244524083801e)) (q (w 0x1b5c60a8df90106 0x21444ff850b02e6 0x44329836713b6 0x26c22b8481001e) (w 0x11c06988a107f6 0x145c574408389ca 0x115c240808308a6 0x34c45083fb0136)))))) (q (q (q (q (q (w 0x35a2041c851008e 0x34e28b84970902 0x1a6c32985330c9d 0x55c3d945898c9a) (w 0x18c3d9469b82c2 0x1b5e31d84e913ca 0x2646295852d0c9d 0x1b5c4f289f31b19)) (q (w 0x2a9434d8c830afa 0x1b5e4ed8589114a 0x10044f84a4193f6 0x11424f8d690856) (w 0x18ec27284e713ca 0x194c37381871482 0x3c4ed8589114a 0x25ec45846d78dae))) (q (q (w 0x5b40b387d493e3 0x101439347d59856 0x13944ff850b0272 0x20dc5978a0c9483) (w 0x4da552ca410a7e 0x5bc1b94acf801e 0x190c4584ad582ba 0x20dc29f8a4095f7)) (q (w 0x295a41bc5bd00fe 0x12dc41b4a418aca 0x295e2028b34906f 0x269a57fc85715f5) (w 0x14843204b038362 0x3e607a80f90a1a 0x146c4e280ff0c81 0x15f427280f909f2)))) (q (q (q (w 0x14862ed8c7881f3 0x1e7c2ba49c599de 0x2c1e51b8afa8f3f 0x4dc214869b0a1d) (w 0x33bc35441378f66 0x108e21184a28d53 0x2f3a251c84f0a19 0x33c42164b0b8272)) (q (w 0x6ac5834b27988e 0x2ca60b78512960f 0x2cbe03a806f0d4d 0x30ac288844b1015) (w 0x137259ac0170022 0x1d4c46e8be91caa 0x22bc24080d30952 0x2d4e03488a51142))) (q (q (w 0x1ecc428869b1669 0x22b259ac0850122 0x16f44538c830bea 0x2cd44518b530b6e) (w 0x229445080d3115e 0x22c4321809d1102 0x22940038d7a966b 0x215c25484bf0982)) (q (w 0xb3e58a82ce800f 0x1a6c20184e50b91 0x14c46bd88a48b93 0x126424a8007059e) (w 0x10aa003ca370952 0x2f22167c8c10c56 0x1a2a17fc2ff16c2 0x14b46b4469b9b9a))))) (q (q (q (q (w 0x2d7e4ae894896a7 0x1932003c00715f5 0x15de00388af0aee 0x2d86003864d115d) (w 0x2d7a2bbc5771149 0x31e25afc499092a 0x2fbc4574b638bba 0x356a5b5c00716cf)) (q (w 0x17bc2f682890a96 0x364c1ee83a1072e 0x22b417b8b4319f2 0x1e6c454889d16d6) (w 0x252c59288810ef2 0x15d43bf87410ee6 0x15dc44d89f10952 0x22b22f6c007115e))) (q (q (w 0x17b42d88b6f97de 0x22bc44d8b251102 0x34c5f445ed800e 0x2dde00388af0aee) (w 0x14642d383491711 0x39545158d69088e 0x12043298c830afa 0x22bc4f886630aee)) (q (w 0x229c5bb8b61000e 0x277a1a4c89b0bda 0x138424d89a303ce 0x20c4349848109ba) (w 0x1fc4df8c9b0272 0x2d842b6866301a6 0x12a42ba877f14ca 0x1c45789f10aee)))) (q (q (q (w 0x2c9444045ed9142 0x22bc1a485ed13bf 0x22ba1a4c89b000e 0x1fc444d80070dce) (w 0x36a40ef43498692 0x2d4e2408b528bdb 0x35a43498a1b09b9 0x12045b08007115e)) (q (w 0x194a50dc5770ada 0x21c46ea49919322 0x286c08389910fe2 0x1a4c4568b531022) (w 0x1204454889d1ad2 0x2d8400388af0aee 0x265410148718692 0x18ec515499183f2))) (q (q (w 0x286e4f983f9132b 0x18244f886630252 0x17cc2c7834296a7 0x1e6c30a8c5f0f1e) (w 0x1de46ad870d0e5a 0x7e464683bd0efe 0x2d4c3f8814901ae 0xbec4c883a1072e)) (q (w 0x22a444e84c30f9e 0x268c24883490952 0x15dc2b6848110e2 0x1c45789f10cc6) (w 0xbfc53e88a68b1f 0x220400681e71406 0x9c034806f1062 0x5fc02689bf02f6)))))))) (q (q (q (q (q (q (q (w 0x6c4428889d0292 0x1b5c58888a6809b 0x4a459a818d0272 0x252c02687f103de) (w 0x15d43bf877314ca 0x18242c788a109c2 0x12641a480d30952 0x21c44d1849b092a)) (q (w 0x27c433185770ada 0x2dac4568007115e 0x12045fe8cce809b 0x1344518b610d26) (w 0x15b400388af01a6 0x173c0db42ff8aee 0xf6c58486108693 0x1efc3dd87410f36))) (q (q (w 0x22b404183490cca 0x11c5248ad50d26 0x59c237852d0ca6 0x146c5b084a910a2) (w 0x35a417f87d319e2 0x228c24089f10792 0x34c00388af009a 0x41c0e883da8693)) (q (w 0x14b435a88111492 0x1bb44c9857113e2 0x22bc3df87bd0e82 0x10c246866483a3) (w 0x1ad4524864f1d4e 0x20c40e8852d0ca6 0x142c3e984470692 0xf246b4851905fe)))) (q (q (q (w 0x15dc5b0804d1146 0x1c45789f10cc6 0x1e25480d30902 0x136235854d1ab1) (w 0x28da069c643115d 0x22bc42b84e516b6 0x31720e8c66313e2 0x158c5b642ff8132)) (q (w 0x79c0be43498bf6 0x23c20d8b8482fb 0x126e27289ca891b 0x213c1f98007089d) (w 0x107c24d805919a2 0x2bea24dc4e51142 0x14c457d41d183a2 0x14660968ae089c3))) (q (q (w 0x1ad20e8c1d11141 0x150c4d9454d8806 0x17242728b068aef 0x17ce25c8d7a8b1f) (w 0x2202327c58f16cd 0x2d9467c87bb93b6 0x6e41d2819b0332 0x1de437689550f36)) (q (w 0x12dc2b8877f0eea 0x126c32788ad0b5e 0x4dc1f483a3114e 0x4b44d38129023a) (w 0x128c2398cc7020e 0x13ec428889d12fe 0x17244ff853f0a1e 0x27c42c488a509ca))))) (q (q (q (q (w 0x68a09bc58f115e 0x3d41f441a38262 0x128e6678cdb13fe 0xf722b8c017159d) (w 0x19744fb458f8546 0xf7c1e08bc28b93 0x1522327cb9307ba 0xdc22b45498956)) (q (w 0x4dc67683f91d4e 0x15f407f8b888f7b 0x20c45387b31906 0x1ad41f7843d0b5e) (w 0x299432c817b020e 0x20dc3bf87771102 0x2fbc4568a4f096e 0x4dc3f884e50c9a))) (q (q (w 0x101466188a50272 0x22bc6678cdb13fe 0xdc440440839142 0x112456d48379132) (w 0x15f413882770b4e 0xdfc15783c484e3 0x1126267879c878b 0x3092267c5bf0c95)) (q (w 0x4bc18f8175077e 0x254444f8c248f3b 0x1e741ee48578e6e 0x4bc18f817510ae) (w 0xd4497889905ee 0x10ac24e8bfa90e3 0x25fe2108822913f 0x17a428d8cb50465)))) (q (q (q (w 0x287c2c1821b0916 0x38443b283f91992 0x285a4e5c57d12fe 0x296432044ef89de) (w 0x742be831109d2 0xcd250bc28f052a 0x161415d8acf8246 0x15f4123829d0436)) (q (w 0x91e50b801d0622 0x3ec1ae86810c81 0x91c2d2831101ea 0xaec19a40fb8afa) (w 0xa72123c21b0b0a 0x285c07d824715b2 0x3ee188857d003a 0x6a49cc47d1271))) (q (q (w 0x19042738cef12da 0x10ac031835d0712 0x31c414e83110b42 0x17dc49c857d1776) (w 0x87414687648713 0x1db41f345a18492 0x25042d04a178b0e 0x92450b85d90c36)) (q (w 0x15f407d83890b4e 0x285c5c885831272 0x15f41c485a70492 0x285a1c4c93901f6) (w 0x168c12483e9043a 0x24e407d857d0b4a 0x1dc60fa87708b43 0x161a56aca17043a)))))) (q (q (q (q (q (w 0x190410d824709ea 0x18c1ae8681079a 0x15f456a82490b4e 0x168449c80fb0622) (w 0x272c4a0828c848f 0xfe42c185d90c36 0x91c1c4897f1c22 0x91e07d857d0b42)) (q (w 0x107442588c115a9 0x13ec07d857d12fe 0x9643ee428d848e 0x1fc4a088e70b7e) (w 0x168c3d1861b0442 0x1d8c579858313ea 0x8745c8876107d2 0x285c56a8205042e))) (q (q (w 0xa342be824701f6 0x16fc22d84ce81f7 0x2e1c43b425980fe 0x3ec0ffc1ff0402) (w 0xa36214882281f7 0x3ee2be824701f6 0x2d0a123c20110ed 0x190c49741c7838e)) (q (w 0x116e32188988713 0xebc19a44f5806a 0x86c68a45a18436 0x1a0629988268b4f) (w 0xa6630082990035 0x1d8e1888aa111a5 0x22bc3d1c6471261 0x208e67785828fbb)))) (q (q (q (w 0x9241b4832115ad 0x191457d432180c6 0xc8407d85350fba 0xc863b8801b0ee2) (w 0x1f7637785370ae1 0xd741e685e718f1 0x91c07d8cef0fba 0x1dc4031801b0492)) (q (w 0x14b42b842498642 0x2b6a190c4e709f2 0x15f4677882319ca 0x212e18b89c68fbb) (w 0x239a43bc2f51449 0x2d8a08ec11d025a 0x2a4410f493987f2 0x2cf471d86a6938f))) (q (q (w 0xb5e0ac82d69397 0x874198831503e9 0x7f40fd4a17866e 0x7401a88d883fb) (w 0x29fa46cc0190026 0x21fc0fe82010b66 0xedc23e886111b2 0x45c027834483fb)) (q (w 0x13e36a8b390d4e 0x45e1a08dc10685 0x806294852f10b1 0x1cba36ac5311d41) (w 0x4cc0d1472f82c6 0x7b60f686168347 0x2d7a30bc68f1755 0x1a3c2f048618ac6))))) (q (q (q (q (w 0xcbe2b4832e8bc3 0x14a46cc1311ac1 0x125c1e440538b6e 0x29fe1238db08793) (w 0x26f2537c1e714dd 0x16dc4e649bd880e 0x1d8e6d58762939b 0x38da548ccc3100d)) (q (w 0x5141184ad785ea 0xf603f803c8463 0x247a1f1c3e309fd 0x24ba27fc8fb0b66) (w 0x247a56cc8990b76 0x1482570c92f0b5a 0x197474c452187ea 0xf3458c4afb8d2e))) (q (q (w 0x7f60fe83cc960f 0x18d452c82d30b49 0x23ec2dc892e966b 0x2d7e00a877096a7) (w 0x2d8647d85bf1131 0x27624e7c28b139d 0x191c48f4b638d2e 0x2db61fe858696d7)) (q (w 0x23ba5bbc37b0681 0x29dc47e890b1d5a 0x100c09a86b515b6 0x109c1e54b7d843a) (w 0x139c1f5801b1456 0x15f427c8a310916 0x2de05b84488797 0x3342213c71f1141)))) (q (q (q (w 0x2cbc38844498aaa 0x16ae2d58a4e9703 0xc3e1478295061d 0x110e22184750881) (w 0x11d632e85210465 0x1f1a200c4010091 0x2bdc22147c783e2 0x2e8e1b1876295ef)) (q (w 0x37725d2c0790fc9 0x7ac0ca4bab919e 0x2ec610e88b0975b 0x2a243f281e90329) (w 0x22645d883370722 0x4ac18f87af0e82 0x1f941c88a888257 0x2264095809115ce))) (q (q (w 0xd5a095c7af0e82 0x18d4638467f8cfe 0x13645d28c0895cf 0x10ac60c4ba58952) (w 0x19740d0869a8857 0x26604c86c28343 0x1a6e32e85610d0d 0x21bc361c155172d)) (q (w 0x2ece1b586529763 0x2e5a5dbc4b71af5 0xf72437c8c710de 0xbec43783bf10ae) (w 0x37740c88bad1092 0xc7c3e388cf0fca 0x1f1e497836b02ea 0x2d4c3e38bb71229))))))) (q (q (q (q (q (w 0x1f1e497893111f6 0x25aa437cbb1118d 0x24ca475c8eb0c7e 0x5d418f885711ea) (w 0x21bc4758d671092 0x22d41b587c71966 0xa723e3cbb306d6 0x26dc5508381139e)) (q (w 0xe0627483150d62 0x231a437c2b11acd 0xefc0fd46c38d86 0x23ae68c8d7a916b) (w 0xe045b08765010a 0x23aa1c0c87f0f8e 0x1e740fd48eb96c2 0x1ac41c8819d1092))) (q (q (w 0x2143b284e9136a 0xe061c08b6111d6 0xe061c084e31bb9 0x1e7604880850ec9) (w 0x2543b28353043d 0xfe451c89391992 0x16d448f8ad916c2 0xc5464a48eb9132)) (q (w 0x38443b2851b11eb 0x2e624dac4e70afa 0x21fc2a388491b52 0xfe447584569473) (w 0x23ae56c8b6109b2 0x1d94273804313e5 0x114c26084210466 0x33244c2809908ae)))) (q (q (q (w 0x2e925a9c52107f2 0x145c4148a39021a 0x874458852d0a36 0x135c48a89391992) (w 0x28e629084c10466 0x32441db84750d09 0x28e410f80fb118e 0x3324260861d0c46)) (q (w 0x1e41fc8c791272 0x2d4c40488eb0fca 0x2d8444c85b5123e 0x27ac18e4a3995b2) (w 0x212400885611406 0x139c4a2821f192a 0x11d41198405136a 0x32dc31588c10bea))) (q (q (w 0x148449c8cc90afa 0x202447587e500f2 0x22642da891f16a6 0x39f223acad916c2) (w 0x8cc18b86618cc2 0x21fc5dd8cb5053a 0x23ae29089390afa 0x24542948bf30465)) (q (w 0xfe42908a3908ea 0x16d448f8b6115b2 0x23ac4f244759132 0x242420e857d1736) (w 0x2d842da891f08ea 0x28aa20ec89915b2 0x351c2b744758916 0x55c3b246a78d4e))))) (q (q (w 0x9a4325493982c2 0x26d64988269883a 0x1f1c6b388490ca6 0x1b0c0d889391212) (w 0x28e41b789b49473 0x212449c89090f8e 0x26d60d886c31ace 0x160411985fb0c59)) (q (w 0x28c42978529066a 0x136c0c6879d062a 0xe443f282e503e2 0x21c449986d907ba) (w 0xc7c44c83bf10ae 0xf8c1751126 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1491011),(2,36997716954740925359774937684648262051865944965124),(3,14027227188),(4,1040442027995627655),(5,846776247090618516),(6,19949194611137382822494212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,968354193227153521),(19,153933305790469),(21,446468079780826202061856857903898064109634),(23,49187115198536189462117949517523656729),(26,16979533911),(29,7674732831760427630725),(30,8376892688969361161531980815474697),(32,1033125766064871882756),(34,1121527164602957921),(35,14429757573),(38,1035951624051941576),(39,540419911934525061317946868104186550173700),(40,1261048030455603207),(41,99135717629532080812924953),(42,279803768539683866969412804633),(51,59847953106111429574983815),(53,29233155003409967067571155160699942528771351003140),(56,89464347903039054343880711),(64,129757540163717),(65,8191322752610168930356),(76,9298064320797154025596),(79,6641516992599805034512),(84,1153045213624918161),(85,70620673229266664238827656219510046724),(86,139102047010951),(91,61964864567030738534408327),(93,6198822165229935296552),(95,14429708441),(102,6862963503626974257287),(105,136351522463796),(106,89464680084040120937947153),(107,2535563673064448460006931931799569),(109,13023761630398553096200),(110,76473081297118850762317849),(111,436896997979906079),(123,207264452108319),(124,8523382168580579811460),(125,15503646901),(126,34088887443478),(128,139104395583647),(129,116010960257179),(130,968374535534575763),(137,1139537711398584407),(138,1153058959735447774),(139,93702598165046503502168070),(140,1612464595439247407),(142,1116976830227726456),(143,968373436358566035),(146,100617461989529),(147,55617266207344130883035289),(149,7647092397973745761806446629003388),(155,118209580834868),(168,212945636025492529259076435972),(188,1896029188494884872),(190,549710363957796167558068674705),(193,235852828254225),(201,828749752879423623),(208,594280740282951134638903648413),(209,86321663098932),(212,176477455179807),(213,118211594543254),(215,55616233072508736563707913),(219,15839338660),(224,467994533489602041545992814728),(226,76169374120719644240347284),(227,4169234399177667166216),(229,846777897163423897),(232,98964167262260),(234,66527433597022),(235,10551960978765486694414),(246,8301967182756440096913),(248,2810200179887156295109158199925509830205956127),(250,80273342496881),(251,14906410425567597264951),(252,193521630584849),(253,66527433310268),(254,105015642783865),(255,1892515),(256,136354543026296),(257,175929444237329),(261,1315075283132653581),(262,138548666638360),(265,139103388934313),(271,810742502202318980),(280,463910897484767239),(281,1135026966690889852),(282,77380107892408975294390422),(283,10847144912193109417990),(291,1966243),(292,594281042366773543860710817924),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652230),(299,5903647236803349586053),(300,4464440867097980248089),(302,127008022798471),(308,76168525300243284502175775),(310,562984041973194774),(311,13909308950172276285465),(312,1040442027257700489),(313,140754199961753),(322,10330568524685056909337),(323,7181353014),(324,32038858770779428822024222),(326,1040455773166428295),(328,139103322169534),(329,8301967165713808564359),(331,114362699776135),(332,8818584123005593862279),(333,1085498367181045919),(334,102266259734690),(336,1441321209106374676),(342,1085498366040055973),(344,6789217058628868055173),(346,8892168410377017901201),(353,15101255830),(355,13208337187765825708079),(358,1648378493358686247),(359,1085494518152282312),(363,55616491376532992417734791),(367,140754266349631),(368,131957436235919),(372,13577884560991651110985),(373,9298167931629485654164),(376,111225344837124888237309997),(382,89464975092337560468619289),(383,7785431311701242953865),(385,932355636938735751),(391,131953946140840),(398,837769598330101906),(400,986396082614501511),(406,193520556646417),(407,7933032301282316247190),(414,279253416688271382),(419,3579060207451390656543),(420,139104395911375),(421,71946757446607021893549752472572182534),(422,16912310325),(424,1135039062661013700),(425,13490364563),(443,14906410425567597281333),(448,23020881112959472964817628623578399207455502114903),(449,621503028255454755554388623508),(450,21542740048),(451,67103020661321796974485639),(452,138554572218480),(453,13960290502),(454,140752388055195),(455,6678505075586893078685),(457,67103020796430335752716433),(460,12617964789824101752839),(466,1711436585461194781),(467,307041168527758110209454997532),(472,7010587004609718640775),(481,7140200496266596183359265542955037),(482,105016045478050),(484,14430118095),(485,623993417177922392425212575876),(486,105015642783906),(489,105015575683230),(491,3209981195945246973981),(496,132505581248713),(497,693272718940605442248134565896),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(504,178125984538628),(507,923348437818286213),(512,7563903741933061734533),(519,262474421489161483201370275844),(520,3837386685925652897799),(521,886463599641382996313480216648),(522,12618509805649872535639),(526,1134999473396588649),(529,1040455773166649551),(531,1121506268646277172),(533,571996610354788228586070671494),(534,1035941177416278150),(535,1035945575462789254),(536,1035945575865442438),(543,1697914241036107814),(545,99143871166973854233985028),(546,99136086532888357612363801),(548,123709488251015),(557,138549740380200),(559,1153054010859184318),(560,15053020595190753755202),(562,923326993851793540),(564,932334193106534532),(566,1002816059322052934992117514246),(567,986377388634980484),(568,65894242622850078675615876),(570,1135039063399350468),(571,77682782190751096734187673),(574,1646755),(575,8523413693780588937384),(582,936862535436804231),(583,138554573168781),(585,106397573658627413702680644),(589,968372884991442996),(593,999917325649092740),(594,1335320),(615,206716306792489),(624,123707138711604),(625,99517144965267),(631,1017933924859789459),(634,92367097618472),(638,11990775497364351410180),(639,9298194951023394496617),(644,554664542999747723825853546654),(652,115458989695109),(655,2892073),(656,132506654974153),(657,64987400661665223802011784),(658,1153060609002537147),(659,77380144857966262831538351),(676,1585320400450560031),(677,1540281106178498585),(678,14429618309),(680,9150598493085333971064),(693,2892057),(696,810733705035423879),(699,17614238573113873849913672600012554271),(701,9445818456959444263057),(708,136904298405940),(711,175926021693485),(712,262463237855234218180017823750),(718,69521425950599287018160262),(719,136905171460322),(720,1139510223473844372),(723,1017926228882399405),(725,4169401049957139685398),(736,8191250673024489439367),(738,235852828254281),(739,76169005104756330701701150),(740,9445813956108596502734),(741,122113314206249756458860573),(742,732948758678933967724783665156),(745,6490633536406168386434417777876998),(746,1639371844329504812),(747,1085487370991116421),(752,9335137982619367956642),(756,1135039063399170220),(758,67101729398244386517762190),(760,968389374981496855),(761,544992736026632209),(767,99135754459968181027012613),(770,66528037273641),(771,1080995317645164718),(774,1585329198557044785),(775,1139543211507302604),(779,139104395690157),(786,7647018130941633363885791708913672),(789,16175128711),(791,3468235600881009205267),(807,6490680590218210865775342847918111),(808,7932829622255714615428),(812,3449161),(813,999917328669024391),(816,127008291381426),(820,101167217918085),(825,12618036868861837647879),(827,9298240001318487376068),(831,9482630857770965287062),(832,136354542321692),(840,435607954930828453738943761955108021256198),(845,140752186753183),(846,1589827299619561545),(848,62870046267194771252543621),(849,1751936540138848260),(850,77682782190751096599945312),(851,7139670653093377691281150787502084),(852,124259445358797),(853,1751958533056086060),(854,1823994134176776196),(855,1842008532686258180),(856,7748447747163028619411),(857,247718872306884616),(858,14430011540),(859,2892105),(860,270242367599198216),(861,11843318661460032880688),(862,3579091736498750930966),(863,178283314408939000453610389508),(864,138549739823144),(865,9297848146914588983350),(866,8376897640729629046573412863066116),(867,138555175993397),(868,3318029),(869,3318031),(871,3481873),(872,3547409),(873,111225344864155832655675433),(874,16980230240),(875,75264155477504775639171124),(876,175926021529617),(877,37480722203628425615786028),(880,16711606453),(882,3514649),(883,16711606425),(884,3416349),(885,3514653),(886,3547421),(887,13758783636),(888,3547423),(890,3252517),(892,3350821),(894,34155733401252737667211269),(896,16778936483),(898,270242367599198228),(899,141303955062837),(901,3547433),(902,1769972931565568044),(903,7342659925882862485639),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(908,2150098843603495085129571208699910),(909,1121500773102297223),(911,16711590041),(914,3547445),(915,31435023117833409453539336),(918,3547447),(919,824242854582845526),(920,139104865599608),(921,58492522465415955934092620724577951773),(922,262474118076966323544475885574),(928,3547457),(929,139102583545977),(931,262474119257666047147497807878),(933,3318087),(934,14942340130748496445506),(935,1013428127752904905),(937,3837359660480806305800),(938,3481929),(939,34154847844943360432480276),(941,591805162583386717836973244550),(942,99136086636478846428848196),(943,14610298737421724516418),(944,756685010740740136),(945,828762948898046100),(946,1134987379439861884),(947,127008761372879),(948,3449175),(949,170434436251703),(950,15167946885),(951,7932987261437885997188),(952,131951194325124),(957,89464347903039054343880729),(958,963850593599782998),(960,3383655),(961,4058752127205888040982),(962,72845344589573134576918664),(963,3837386676580274069542),(966,4612154417530397818888),(968,7895967656007152246870),(970,8523413693230765883526),(971,69517404073944176476626992),(973,3481969),(974,9297848144166682435708),(975,436893145997950996),(977,138555109081141),(979,176480005750844),(980,16710893621),(984,1008886589873487968),(985,810728206269186100),(987,563012083076530217),(988,2213847999418284015624),(989,1121495273529835560),(990,64987437555143472932118580),(992,99136086640974748803276808),(994,1012731970867714610003559235590),(995,623976489928871363097584959575),(996,1135011021490192539),(997,563012083076374557),(1001,122060489285782),(1002,8523395679379462021252),(1003,2693494877130267500566),(1006,69823509791015207464927364),(1007,3568500366793346710363912726053465708610904070),(1013,163281168023574),(1014,108202919607636518232317959),(1018,548888),(1019,1261048029516054545),(1024,31433842382078812268707848),(1025,21476401212),(1029,1035942826683719814),(1030,138548934582325),(1034,127008023134415),(1035,132506252288136),(1040,911223011752229737491532685329),(1041,129757540466894),(1045,6789217068524472606781),(1046,3800421132487614472212),(1050,31133049917337438513209366),(1051,9298280511169976664088),(1056,15503769763),(1057,10920940888539839766533),(1061,860288146155643045),(1063,1004420928095289396),(1065,1067465825119142024),(1068,1117012568181407864),(1069,436896994691325972),(1070,9150490359409638965264),(1071,132506655056079),(1072,140751918473423),(1073,544992731194359816),(1075,4464580480333884104726),(1077,1153060609002553519),(1078,34155991511547983381561352),(1079,5111622836764474978597890939756668),(1080,594265928949115221608973918239),(1081,10920940892388331790341),(1082,14430101654),(1083,1441220602986995729),(1084,139104395632797),(1086,1130504673687732372),(1091,9150409318807817584760),(1097,9297992278594801811480),(1103,9224335917139552092294),(1109,1387137825308483604),(1113,122060220588185),(1114,544992733543456799),(1119,34088551841814),(1120,16175128774),(1125,1035946125218201747),(1127,101167217844371),(1129,6789226075725002719382),(1130,122113314260296803700695095),(1131,139104395755684),(1132,738676660283441285),(1133,32040297639329678275895302),(1134,8486403092793753395252),(1135,9335174029561080299694),(1136,11807073769175866900521),(1137,9445872498503289585822),(1139,1116972980930379896),(1141,9298244507666893693052),(1146,1126026914529976467),(1153,34155954870293305093595158),(1159,139102046715944),(1163,905322492423471236),(1164,53332622671920),(1169,9297870650066969813079),(1171,8276134276314787336632057165553712),(1173,7637744768020833730696),(1177,175925887426591),(1178,1540287703718486089),(1179,1540287703919812687),(1180,9298127371192272715900),(1181,139104864895004),(1182,436900842579329032),(1183,855785096552554646),(1184,140754199961781),(1185,3468379737509561810952),(1186,3579060201952221798408),(1187,12618009843414641926169),(1188,118211594543302),(1189,3383639),(1190,31435871731111196889497625),(1191,31133308234815862091358230),(1192,3383607),(1193,2287643984011888607240),(1194,3416445),(1195,130857387319462),(1196,139104395796628),(1197,4169459609948582821929),(1198,140753462083795),(1199,1265559328744988697),(1200,3468379729265103708185),(1201,74960817064825511073480744),(1202,13208904641869636984870),(1203,689133764974657566),(1204,1153058958460182727),(1205,115462211281029),(1206,132506319429828),(1207,16980517052),(1208,16711590057),(1209,118210788761747),(1210,8486470657789723353222),(1211,4169450606599229538352),(1212,833250051756556328),(1213,2072825),(1214,14429905055),(1215,1040455772226904199),(1216,828762947891486870),(1217,828762948696793238),(1218,13490135187),(1219,139104396001476),(1220,14942159953224739758086),(1221,4169428084752130842646),(1222,9150666055327424430270),(1223,10920981455021548027940),(1224,62128917020689),(1225,3514721),(1226,1135039061654339780),(1227,4169401061504629309481),(1228,1040449725517078678),(1229,140754468831420),(1230,828762948898119830),(1231,999917328266420359),(1232,2629943),(1233,138553499181212),(1234,1135039062660972677),(1235,84122639171612),(1236,756688860037414952),(1237,120410952949910),(1238,436889300056219665),(1239,9482639864969011863685),(1240,34155954870289455863029782),(1241,262470492037476332793191841836),(1242,623976489338553031990889644061),(1243,103366442524819),(1244,896315842521899142),(1245,7933005284632488460420),(1246,436896997912944662),(1247,1261048030589820950),(1248,6198831172421740118044),(1249,846777897297813652),(1250,1085494518420717773),(1251,515043812097088248870411215001),(1252,3416373),(1253,983009019209995691254937231378),(1254,89464311009554755215458329),(1255,138551150108828),(1256,16980582584),(1257,7647018130941633363885791709044761),(1258,66527433293872),(1259,18135842811236782081998860),(1260,1153045213624918169),(1261,16711491737),(1262,9445858992104333172870),(1263,1121496924609216552),(1264,1153060609472315512),(1265,53332152672281),(1266,8523413684433464918167),(1267,72845455265533977341075592),(1268,391847256468676633),(1269,1126030763625996447),(1270,227052842434582),(1271,118211594076255),(1272,136901278269492),(1273,14094508180),(1274,15503769766),(1275,9445858997602965242062),(1276,96723548317138181417304105),(1277,14094073989),(1278,11807051193453369606185),(1279,14899929238),(1280,138550679355445),(1281,130856783405215),(1282,1121498015665127448),(1283,138548666081304),(1284,13825712261),(1285,34088887443494),(1286,31435650401713008532832264),(1287,27649646686),(1288,69823804902881143901438114),(1289,1040455223410835663),(1290,15168250020),(1291,6936804533561963102321),(1292,23019135070),(1293,1135039061184553108),(1294,53332622893126),(1295,137454121574547),(1296,154487222747158),(1297,89464348038143194538647559),(1298,175930249445405),(1299,140754468847838),(1300,2150190453584585897409895756611588),(1301,1135039062660972740),(1302,76171182140342292813521032),(1303,1139514621721690274),(1304,13154820243),(1305,3449129),(1306,10957874945921974403120),(1307,139102046814260),(1309,828762948898160788),(1310,139104864895072),(1311,139103389196452),(1312,122609976516767),(1313,544975689837912084),(1314,139104194666718),(1315,3800421130838347161622),(1316,98966516506685),(1317,23689936956),(1318,53332622688316),(1319,193521630584905),(1320,1153054011731607725),(1321,436896997308620825),(1322,62870636653085369849487502),(1323,120410952876103),(1324,138000387637410),(1325,3121433),(1326,3514697),(1327,115462211051653),(1328,257515709381291302889053274120),(1329,34155733401264832295256072),(1330,3547417),(1331,4169401049956065902600),(1332,153941761531912),(1333,9482711951702524199048),(1334,6567757048903082606739),(1335,549700692145365843257385468049),(1336,10330568524684251570193),(1337,1017933926738911410),(1338,1017921280006226052),(1339,13490225300),(1340,846777897297813668),(1341,19932127312),(1342,12618036865012607426579),(1343,77380107892385333780930710),(1344,9187302795410364612756),(1345,16712057063),(1346,3800308532600855928854),(1347,3837359660480806289416),(1348,175925887311889),(1349,15167168549),(1350,99136086640987943144570948),(1351,31434764813864688064708633),(1352,123705259655192),(1353,136901546704992),(1354,851279847053607069),(1355,4169401049959085973512),(1356,13023869734385554604100),(1357,141303955292272),(1358,391851652166107144),(1359,72845455256526777146785932),(1360,828761849185280148),(1361,900819991636017215),(1362,4361238031037259339522879969763336),(1363,34155733401264832295149588),(1364,1126030763424727199),(1365,18858385488),(1366,436893145997934600),(1367,1121500773102297238),(1368,1139511872942579848),(1369,14430027926),(1370,3481897),(1371,1085494518890496176),(1372,100615985537171),(1373,9150553435095270719608),(1374,130856582103199),(1375,1261038134985170951),(1376,3449113),(1377,279256163923689480),(1378,69521425950597087591841926),(1379,153941627314198),(1380,1396163716931960863),(1381,140754468847806),(1382,819741999438700567),(1383,846776247694688403),(1384,1153058958661312671),(1385,562984041973194790),(1386,8855455068413045653638),(1387,3837107434709196111889),(1389,15503753380),(1390,127008760733831),(1391,828761849185206425),(1392,9298240003512342618217),(1393,846777897163571353),(1394,4464580488032411901977),(1395,138004884005037),(1396,8043748802220925706402),(1397,6789226075723727536263),(1398,115461875736729),(1399,1139532765945471138),(1400,1022418282630906004),(1401,118210654806169),(1402,1067447680156934276),(1403,6652887863591398307536650763288580),(1404,8855256897381701705751),(1405,132506655138011),(1406,42540367064262750551738875853703233670),(1407,117659824758836),(1408,815243901531111464),(1409,86321931657268),(1410,1040445876621869191),(1411,9445818455307559731362),(1412,137453852549183),(1413,122060220710935),(1414,6789226077374270161046),(1415,1540282755445891091),(1416,1540287703248609302),(1417,132506319429833),(1418,15973802182),(1419,9187302795410767290516),(1420,9445818455308029493410),(1421,29059702832),(1422,1080973869852729385),(1423,100617461948569),(1424,138004548583588),(1425,9445732860525622345887),(1426,16711606441),(1427,8486502193434623328456),(1428,8191322758108935544991),(1429,279807093712985176152765308945),(1430,9150296695275450998807),(1431,14647043593583743614985),(1432,846777897163571333),(1433,99136086640987943144554504),(1434,9261337508718981775522),(1435,140754468716734),(1436,14647012062339038109700),(1437,123314603042287727034376258),(1438,1261030437598470149),(1439,193520556793887),(1440,1072087508416986776079123554312),(1441,175929444237353),(1442,1657386792460812336),(1443,326710787595978910934708934924408722735250),(1444,23624147041),(1445,1396149973036507155),(1446,1396163716931960851),(1447,1315079681783144452),(1448,9150589481488167305336),(1450,13208337187766832390185),(1451,950367285595668612),(1452,7674777890300112208007),(1453,118211594543305),(1454,1747425245675167748),(1455,8855419053362740609158),(1456,9298059825442387337321),(1457,1085491219214360729),(1458,279808000370424893023302664236),(1459,132503231725620),(1460,9150553421901131186296),(1461,138553900974133),(1462,124258304163973),(1463,136901278171188),(1464,14899929111),(1465,139104395968702),(1466,1139542110049312935),(1467,1396149423549374486),(1468,2292174757820739162940198124306436),(1469,1135029716073283614),(1470,67706524218805447330963481),(1471,6789217058628868120709),(1472,2150116177182228783602249391816713),(1473,238051851206697),(1474,114362699792520),(1475,16175128742),(1476,1157556511042060466),(1477,1135012121739755550),(1478,99139259480959275338375193),(1479,19949194611138482535448580),(1480,108312969494662),(1481,175930249535519),(1482,99135754568056224505602065),(1486,9297974246605583335548),(1487,544992731194376212),(1488,4464580466589988847624),(1489,1121496924677128340),(1491,1396146123605008409),(1492,9298167939327006572692),(1493,76169115852785214676869244),(1494,8301863582922177675400),(1495,72845418376549429549342860),(1498,277331515939624790701357154348),(1499,544997684298915913),(1500,1819512527466668073),(1502,139104395632813),(1503,981902380337037398),(1504,11843278096073809510408),(1505,2535563670948496279326199804018734),(1506,130857119236286),(1507,1116978477884440637),(1509,968389382095954055),(1510,9335137990865302495394),(1511,122060220711062),(1512,138553498476640),(1513,279256163923705876),(1514,227053312335894),(1519,9150670547930928717944),(1520,123615875086324775648419849),(1521,6789108968389184987272),(1522,12101960436988187844616),(1523,138552827387990),(1525,9445818455306821451935),(1526,1004420927825969182),(1527,2040049),(1528,1035941177416278159),(1530,139104932700348),(1531,31433842382079911780335624),(1532,2292169806060729590862042806558728),(1534,8855446076609772716231),(1537,1130504673687797908),(1539,1126021964915531887),(1541,1040449725516660871),(1544,176475777458198),(1545,118210990350469),(1547,28991823952),(1549,1261030437329993745),(1551,3800277003554703794198),(1553,31435871618512959398289416),(1555,9445872508401847353550),(1556,247724370334834710),(1557,8523395679379461947524),(1558,1153058959734988959),(1561,16980582641),(1562,7895918079571503816727),(1563,1261048029516054535),(1564,175930249445421),(1565,170427993546777),(1566,170431214968879),(1567,1121496374854353048),(1568,7674638256168252850309),(1570,1396163717401862163),(1571,14698602694),(1573,3088737),(1574,1747458235386396716),(1575,828762947890700311),(1576,16711950520),(1578,544997683829129289),(1581,13577312604388730871825),(1586,828750302635262087),(1587,882806694182461588),(1588,905331286368460871),(1589,62870636653085369849487496),(1590,15503532165),(1592,132506319233197),(1594,1585320400987488287),(1595,15839584420),(1596,15839584452),(1597,111229698309275175898185797),(1598,127006882062471),(1599,69520245219352135872135336),(1600,1004420925678223390),(1601,136905171460193),(1602,20856405592772658119983110),(1604,77379443638467942919012514),(1605,227054990180374),(1606,53332421566486),(1607,122060220211335),(1609,1013429776952729733),(1610,137454457340082),(1611,7268863942938726662278),(1614,824256599485046934),(1615,1153054010657595551),(1616,9445732861074572828822),(1619,963860487056572488),(1620,8191322758109539254407),(1622,846776247694557317),(1623,139104932839614),(1626,1085494518957596873),(1627,127008761307337),(1629,1153054011597381808),(1630,100617462030484),(1631,1153054009651085471),(1632,1697904892972556313),(1633,2040033),(1635,14094540948),(1636,15503794340),(1638,16712081633),(1639,14899929286),(1640,122060220809351),(1641,123709488226502),(1642,999917328669073543),(1643,140754199945369),(1644,175925551824927),(1645,14899929223),(1646,711652309847171095),(1647,72844459150362295791755409),(1649,8523395679382683246727),(1651,139104396001444),(1652,8818579612809165349060),(1654,14430052500),(1655,14631420101),(1656,122060489285767),(1657,1135039063399170237),(1658,132506654916774),(1659,2695489),(1660,13577312605488242360361),(1661,15680241429891399680048),(1662,20856405592772658254225414),(1663,262463237744553761983627837444),(1664,1121496924677243037),(1665,206716307120201),(1666,981897982155882520),(1667,1013429776953188487),(1669,9445872507299181199522),(1670,1396163717401862169),(1675,8781690611767021191318),(1676,9298059812248247607377),(1678,1400681610680434729),(1679,1441220607818833937),(1680,1008926177124515936),(1681,31133418915280303409061913),(1682,4169432588350818664456),(1685,14906410421715883859997),(1686,100617462030469),(1688,28253823080),(1689,139104396042404),(1692,950360688592978068),(1693,122060220588179),(1694,923348437818704008),(1695,945868635180155013),(1696,103366375415977),(1697,139103388999853),(1698,1040455773166313607),(1699,119687567288493311217205314),(1700,100617461899397),(1701,9224444015624163000482),(1702,170978085101599),(1703,32989040074774),(1707,1396172513494884393),(1709,309519165997544756919495245870),(1710,89464975227449398050234376),(1714,1540282755446136851),(1715,9297875169613139968124),(1717,1540287703248461831),(1718,89464347903039054343864345),(1719,1035941177416278183),(1721,33853944816841031409844268),(1722,193520556679241),(1725,66527433597008),(1726,152458630924802334858062705820768063848457),(1727,123625283020393905364606980),(1729,193521630584909),(1730,1441214007326769193),(1731,15089828501747556081668),(1732,1639378441399312428),(1735,1441220607819104301),(1736,13577312605488242360365),(1738,1819512527802261548),(1739,11437373169105750794247),(1741,981897982156128310),(1742,756690507694317608),(1744,188029843726358),(1745,132506319167657),(1747,981897982156013608),(1748,105014904504479),(1751,544975691247484969),(1754,111225344864159680141066285),(1759,13504412838869617721399),(1761,1071983720075501775),(1762,8523224517304988532871),(1763,9150409306713055330424),(1764,623994324093648022934819766405),(1765,76171181955672715442585733),(1767,9150301217023463555192),(1768,1085494518957334694),(1769,9150598490336890331256),(1770,1261055728110739476),(1771,140754468577468),(1772,1117015316825890936),(1773,9335137987016877424799),(1774,9297920205609078169724),(1775,9298240001318218727588),(1778,4169428084752130891798),(1781,137452846440607),(1782,1117016417612955768),(1783,815249950523097250),(1785,72846304045459243500118178),(1786,10330505457795518857223),(1787,8486466154740724072582),(1789,53331683147824),(1790,60150848751903525773131908),(1791,170435509936150),(1792,9297983259302731743356),(1793,74962293160180313788874872),(1796,1261055726500126740),(1797,140754468593854),(1798,128452537793668148296753200),(1799,423386198627786759),(1800,124258304303237),(1803,175924880678941),(1807,127007083274373),(1808,9150296695277598482455),(1811,9445818447060484243615),(1814,77380587624842434270453880),(1815,810742502202318983),(1816,549700692145365843807275499662),(1817,62569327476838052316414088),(1821,1261055727171215367),(1823,391843406231576596),(1824,1080990367828746281),(1825,1130507972356915350),(1827,141304224563364),(1828,279805582297348170387500113928),(1830,8855473044871222468647),(1831,5192910948732926531045456912556152),(1832,4169401061504159547433),(1833,139104396042415),(1834,16711999695),(1837,127254679916888010556358663),(1838,11843201538727361036295),(1839,8486511172590022500448),(1841,193520556793943),(1843,1819512527667970077),(1848,1080990367828877417),(1849,207265525932105),(1850,515044718533180521813973803150),(1855,139103254085660),(1856,66528037576777),(1857,92368641335345),(1858,62870046294216368882516103),(1859,1116972980930379829),(1860,1139547060133159032),(1861,3800421122591070298132),(1862,950363987329343654),(1864,9150485859658302169097),(1866,238710573406298120),(1867,3800421132487614603286),(1869,10330568534579856269337),(1870,1153054009650962591),(1871,1139533865658466400),(1873,31435871731111196889522201),(1875,6641530511650326749316),(1877,1080990367829262441),(1878,3800421132487614603289),(1879,262470492037476332793191866409),(1882,53332152868895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26226dc4db16c5 0x36425d88fb130a 0xedc2ad81e1017a 0x34c4366873b0db2) (w 0x634034892f05ee 0x24c420e812f03d6 0x2f61b5889906de 0x36a41c8821b0669)) (q (w 0x33bc0f683b707b2 0xc5451886b1034a 0x2f43f2879d09d2 0x24bc17b8d310e76) (w 0xdac20e889910fe 0xdbc49881eb031a 0x17d414d40bd825e 0x357448f86d9076e))) (q (q (w 0x5d4449807d05ea 0x1ebc38587411132 0x24c420e88fb0c96 0x1f9214dc36b06de) (w 0x2d8a14dc29b09b6 0x208214dc29b09ae 0x1ebc3d6870b14ba 0x24c4698864b0f32)) (q (w 0x372404043d9925e 0xfec4b5863b043a 0x2f40c38d67025e 0x40c2f644db8536) (w 0xec18780b109f2 0x156406480e90d42 0x14cc29482331926 0x23ec1ec87e50a5e)))) (q (q (q (w 0x2f46b3818709b6 0x226443f81eb0536 0x24c4097836b083a 0x26d40f8403b86de) (w 0x7c616a830c817b 0x155c2fd895d13f5 0x7c4318429b8d2e 0x17ec2bd868907a6)) (q (w 0x7c626286970aae 0x4bc438829b0179 0xdac294852f0466 0xec4248cc31262) (w 0x2f648a85331052 0x24e214dc2290f0d 0xa6c20285110a9a 0x13945098553123e))) (q (q (w 0x21241df80bd1212 0xdac01d8899083a 0x24c409781751126 0x14a429782331986) (w 0x4e4608403b922a 0xbdc48483dd0586 0xefc0f8892f10e2 0x14a429782330672)) (q (w 0x73c66189311132 0x21c44d78afc817b 0x1b0c0af81c515be 0x22cc3b183111212) (w 0x24c443f80bd118e 0x14bc11985571986 0x14cc097887d0a52 0x63a05ec03b122a))))) (q (q (q (q (w 0x4bc0f58bad10de 0x21220afc03b122a 0x252205ec15f017a 0x15e44e7838312d2) (w 0x1f1c484855310fe 0x7c65d5819482bf 0x154c32d8c9702be 0x1f1c4848af309ca)) (q (w 0x8cc299803b017a 0x4bc48a85290a5e 0x4bc1b581f08077 0x24c420e88b4817b) (w 0x1b0c6b388490ca6 0x6540e582b10722 0x57e05e812f031e 0x26cc286813916ed))) (q (q (w 0x124c258853f0a86 0x13941f785750ade 0x242417782e715e6 0xefc45a826907ba) (w 0x224c20e88e91252 0x1ebc396874102ea 0x133c3d6899314ba 0x24c401d80bd1132)) (q (w 0x359a0e5c15f06de 0x18fc65641f18806 0x359c09781f109f2 0x7c647d81cb1092) (w 0x139c0e680b30a79 0x1f9420184f90092 0x7c41c883291512 0x15b409781871ace)))) (q (q (q (w 0x226426787af0e82 0xdbc498803b017a 0x23ec0e5884902be 0x6940ce8ba88093) (w 0x15d20d2c4e90d62 0x6340d2879d1a32 0x264c0e588490092 0x4bc47d84cf0f5a)) (q (w 0x24c401d88990ada 0x12605e815f06de 0x4bc0c681a50131 0x696024803b0ada) (w 0x1a7c119849912b9 0x14fc22785d70902 0x252c2818501080a 0x242432584e70f4a))) (q (q (w 0x359c0ae83fb12d6 0x15b40d28139030e 0x24c405e841d0076 0x696024815f06de) (w 0x21241348ced1211 0xdbc4988049034a 0x5d405e815f1126 0x4bc6764049825e)) (q (w 0x6441a98098817b 0x2f44844099825e 0xdac1b7893104d2 0x2f60ba80991126) (w 0x13944c989ef0add 0x9a426789090f5a 0x23ec01d836f1262 0x57e44c8849017a)))))) (q (q (q (q (q (w 0x26dc3a0879d13f9 0x22d432583910f5e 0x6961df889916c2 0x6940e5c6531261) (w 0x57c0c88849017a 0x37740c840bd825e 0x57e097836b119e 0x2f446388930ec5)) (q (w 0x2f6097817502be 0x2f44638d490d85 0x2bcc201893882bf 0x69475a8908834b) (w 0x57c424803b017a 0x1240c28652817b 0x1074095864a82bf 0x24243e3815f1262))) (q (q (w 0x4bc0c28d6702ba 0x57e02480bd03ca 0x2264267812b0701 0x12405e81e50f8e) (w 0x26447d812f0322 0x34e204cc03b02be 0x4ae09785190072 0x26ca04cc0990395)) (q (w 0x35ec25a84af1cc6 0x1d044c986d9077a 0xe7c1ca87af0f5a 0x24c420e89d50c96) (w 0x23a4494809906de 0x226417a88290076 0x1f940f2812f0f8e 0x26602480bd03d2)))) (q (q (q (w 0x2f404c8b1f118d 0x13944d58ba88133 0x7940af80991212 0x15b40978049017a) (w 0x7a416b403b8076 0x26618883588093 0x2f64c4813b173d 0x24620afc07f1279)) (q (w 0x68c4568a4905ee 0x41c0af849b17de 0x27fc29f884f198e 0x34e09c84e501a6) (w 0x6160bd8be10301 0x15bc2a08b3b0ae9 0x72e3218b66834b 0x13ec57f41cd915a))) (q (q (w 0x17bc112859683e3 0x9a61cb80fc844b 0xac64c987c50349 0xf7419e873f045a) (w 0x1cfa116c14905da 0x13a158c1490562 0x1cb45328c45004e 0x1c5c1d181a50efe)) (q (w 0x9a46c783db0e22 0x27c444d822d0292 0xac2027c8a9113a 0x13c39b873b1cb6) (w 0x226c0a4889d1152 0xb560a48e5c809f 0x8144fa8be515b5 0x28cc1328d6d0442))))) (q (q (q (q (w 0xad216bc07f0cb2 0x1c3de42b58612 0x214457487d30a5a 0xbbe4278ccf109e) (w 0xc36285863b0ced 0x115c13b848b0b15 0x194c17783f5000e 0xc3e324808305df)) (q (w 0x14416580f119fd 0x74c6c7817b004e 0x5045d38b9303ae 0x159c4568831077e) (w 0x1cb453286f117de 0x14fc2b7877f0e82 0x194c1b887f1061e 0x22844f8889d1152))) (q (q (w 0x226c66188a505de 0xbdc5b740f1964a 0x15bc3bf874107ba 0x330c45280f11102) (w 0x14fc2b38831077e 0x13945638cc683a7 0x3c444087f101a6 0x213c2b7877f14ca)) (q (w 0x27c429f8cc3114a 0x18fc33f827283af 0x75c0b183690a1e 0x5e20e9c1d31136) (w 0x289422b873b00d2 0xbdc0d18811000e 0x22840e6849b07e6 0x34c663810702be)))) (q (q (q (w 0x229442781370fe2 0x3c444089f11986 0x34e0e985070a7e 0xff41b98d3b0f65) (w 0x34c078841f0ca6 0xff43b74179826e 0x5e4288865306e6 0x4dc06980f110a2)) (q (w 0x73628f80d482f3 0x1c22b80370d69 0xdcc20f8d3b0f66 0x27c43318653061a) (w 0x5e4078813701a6 0x20a078c9f10396 0x20e07880d30c92 0x22945f78a971159))) (q (q (w 0x22b2069c07f1986 0x320c63c802f0c36 0x15d43bf8a650e16 0x34c46e8409086a) (w 0x228c1f7889d0c9a 0x10cc66188a50106 0x34e4e58d46805f 0x3c6034800708ad)) (q (w 0x18ec5ab80391429 0x1b9439f8a24826f 0x41c0d181811022 0x115c02e813709f2) (w 0x94c17b80070716 0x2dbc003c0f113e2 0xbe1f7802f1142 0x228c0a480f102fd))))))) (q (q (q (q (q (q (w 0xbcc61c41798106 0x1dfc0d281a38e2e 0x5e43728a650e7e 0x22b402783b9077a) (w 0x22a4592889b17de 0x20c45189f1113a 0x22041f78cc3114a 0xf544bb41cb805e)) (q (w 0x25540bf86650872 0x293c3bf877514ca 0xee41de8d5b096e 0x32345f788ad009e) (w 0x227444d8149137a 0x228c66188a513e2 0x2c940e588a10106 0x277a017c02f1102))) (q (q (w 0x293c3bb8659088a 0x330c45284b7005e 0xe8405541cb915a 0x235433286c90e9a) (w 0x1de43a0834b12aa 0x12dc527877f0eea 0x1fdc1de83b91ab6 0x2b040bf806f004e)) (q (w 0x32344de889d1152 0x330c45289f10292 0x2ac3bb8a4e8157 0x22940e5889b009e) (w 0xbc04188a31986 0xfe40bc402f915a 0x2b0401788a11136 0x22b41fc80068157)))) (q (q (q (w 0x2aa003c02f1142 0xbe0038881164a 0x13c1dc83bd0345 0x1ddc0d28b251136) (w 0x1c440802f0e76 0x27c444e88a9115a 0x330c45280831146 0xfe4078400797de)) (q (w 0x1c3dd87f0805f 0x20444d38be2809f 0x15d45c1877e8157 0x1a44f880ab0746) (w 0x1f3c66188a5096e 0x13c01788a100fa 0x1c3f88bef115a 0x3c61d18dfa8157))) (q (q (w 0x4e436b8e97114d 0x20444d381ef031a 0x1f3c0558a0501e2 0x12dc027807d05ee) (w 0xbc4508bef115a 0x330c45289f100d2 0x1c3f880831146 0x229c46e8e48805f)) (q (w 0x20c4518cc3114a 0x19243f88979005e 0x13e2198007140a 0x19641338a8b1665) (w 0x1b4c3d087990e16 0x13c2be8c830bd6 0xbc66188a50b7a 0x1fc4324897905ee))))) (q (q (q (q (w 0x120c4e3404f800e 0x2b6c63c8a2b056e 0x198c2be83f90107 0x1fc4304837113e2) (w 0x29ec13240ab800e 0xbc17b8a050452 0x228405588a70b62 0x25e466188a5009e)) (q (w 0xbe32480070fe2 0x12a425e809f08ad 0x13c45083f9005e 0x1c3f88cc3114a) (w 0x1e62003c65316de 0x320c2f58cf905ae 0xbe2de82f7096e 0x13e25584071419))) (q (q (w 0x1dca04fc5411439 0x2a7a01ec753007a 0x390c34540ab816a 0x1c0e888ae82f3) (w 0x22c41a48a36831b 0x228c74088ad0c86 0x229400388af031a 0x138400388af03e2)) (q (w 0x5e2003c007115e 0x16542cc85eb0442 0x1414013840e82f3 0x68e1de86aa831b) (w 0x37d20e5c2bd15e9 0x11ac2e441d1828a 0x5dc5bb871083a7 0x2fc20ebcb4b165e)))) (q (q (q (w 0x125c1c341f18942 0x3a4070848509ba 0x24fa132c0c3010a 0x2efa139cd490e5e) (w 0x191c00342b7892a 0xb2e0328452857b 0x219a177c1231739 0x15f4638430d8292)) (q (w 0xcf632e8686861f 0x23b21a5ca4b149d 0x158c5a84353806a 0xe0e43e80068703) (w 0x24ba1c3ccd7000d 0x54c3b843958c8e 0xf662ae81d287ab 0xfee09881210ee1))) (q (q (w 0x2a0a1fec64711f5 0x1e443144078bea 0x10e62ae87d2886b 0x1ad2222c41b0899) (w 0x34b40034485992e 0x19402d844e8927 0x5c40b487708937 0x12be20b8cd28957)) (q (w 0xd6a25ac6430465 0x23ea262c05b00b2 0x31417144db8c86 0xec40440c5848a) (w 0xb8e01a88fe848b 0x1a270c03511f9 0x84c50045079402 0x194c1b680070afa)))))) (q (q (q (q (q (w 0x15f46ef8ada8427 0x194c1b682bc8a17 0x1aa46cd4519918e 0x22e46a281f501f2) (w 0x169424f85190226 0x21542be826b13ea 0x230c329836d06e2 0x19ac285411398da)) (q (w 0x19342be81130b0a 0x1a6450041138426 0x19341b680070226 0x87c28541138ca6) (w 0xcac1e58c788427 0x15f466483f91c22 0x14cc409426b8ca6 0xb5c39d8a250797))) (q (q (w 0xc7c502802f1176 0x220c2de865305ee 0x230c13588b70226 0x1a4c28388c710aa) (w 0x279460541138c9a 0x25ec08945078852 0x16f463d8b328227 0x15f402285eb096e)) (q (w 0x20a429688228a17 0x8142fb807f1d2a 0x186c2c288eb11f6 0x1c2be80450c9a) (w 0x2024592889901f6 0x3ec15e45198dce 0x13be277801e8a3f 0x146607d82bd0a31)))) (q (q (q (w 0x23b4482802f1115 0xa362be897f051a 0x2694201848b18f1 0x15663b885578afa) (w 0xa3447d840500a9 0x1c2be897f18fa 0x226428c892f01f6 0x15f450f8558851b)) (q (w 0x2c9428f828d0ab3 0x19342be80450cea 0x19d42ac428d8a32 0x19342be80450a3f) (w 0x196421e45598a32 0x1b4c190879907de 0x101412484b70b7a 0x3c4bf8c7d0ff2))) (q (q (w 0x1fbc17b8559002e 0x1b9c72a828d100a 0x1142f580fb164a 0x23ea022c5190afa) (w 0x112124c899005e 0x1932022c11312f6 0xa362be897f0a3e 0x142e3aa879b0a15)) (q (w 0x16f416b873b07bd 0xbdc1ce828d11de 0x245444689110ffa 0x1c373897b0d2a) (w 0x15f42cf864d01f6 0xb5e6618914851b 0xa3608980450519 0x1c1468c330d8d))))) (q (q (q (q (w 0x2c94022811301f6 0x286428240458226 0xbe451a80d48227 0x14661d08716851b) (w 0x147e25b807f1549 0x7d22acc6471211 0x65463281550122 0x7d609481ef1502)) (q (w 0x15e617b84b701e1 0x21222cbc63b1331 0xc5456745998c8e 0x17b62a085008b93) (w 0x71e1d1807f038d 0x14b472a85370465 0x37408686471052 0x45a119c175063e))) (q (q (w 0x24a438686fb0732 0xc7c06e82530b1a 0xef41a1894b02ea 0x1b744a88d0d0772) (w 0x191c022814902f6 0x1b944e4873f0542 0x524119817b0dbe 0xef41164117808a)) (q (w 0xce400181a50e2e 0x199415383de834b 0x1b7c37289550e7e 0xee40d242338742) (w 0x1cfc16a82b11326 0x9a2158c3390006 0x75c35f42698772 0x8b406b83db188a)))) (q (q (q (w 0x9c15883390006 0x1cb4532817f1b2e 0x52413481a50efe 0xef40028d9481af) (w 0x5fc0138d9701ae 0x6943bf872d14ca 0x52413483390006 0x35e1d1834a800b)) (q (w 0x45c0d2c971000d 0x75e1ea818e822f 0x8b60a7840b0a09 0x20da158c5670fa9) (w 0xdb4003897b0c8e 0x1dc216ac65304a6 0xefc3f4434b82c2 0xe8666187fc8733))) (q (q (w 0x1c1c1eac71f000d 0xaf21d0c3a10c9a 0xd2c615440b8e3e 0x121624280068697) (w 0xfe42be871f0105 0x1416147831c8107 0x10ac38f85e71c5d 0x395463c8adb1456)) (q (w 0x10ae02283390afa 0x155c1a581571855 0x119c3ee434b8cf6 0x4e40d544678532) (w 0xce418f8c3e8bdf 0x341232dc2d5008a 0x86c2c285e70a5a 0x1fa43008603071e)))))))) (q (q (q (q (q (q (q (w 0x12dc07880df0fce 0x1fec02284a50ff2 0x15f416a87ef05ee 0x196c00383a11906) (w 0x129432d800704d6 0x271468245e78cc6 0x179c20388048cb7 0x188407545e78816)) (q (w 0x6ee0cb81ba8c43 0x2e22282c5050531 0x2c1233bc6031bde 0x1d6c2cf467f95ba) (w 0x75a344c0450672 0x64e0f4819316fe 0x37a097c12f000d 0x155c15840df896e))) (q (q (w 0x1fa42f38663094a 0xbdc45f41d78816 0xefc16a840b0fde 0x11fa355c1d7008a) (w 0x11fe02283390b2e 0x1fe464185eb12b5 0x4e423f840b0fde 0xefc2f382d50d56)) (q (w 0x75e1d081d7008a 0x75e0eb840b1009 0xa741898a730cb5 0x217c0038c710bf2) (w 0x102c323857d1906 0x75c2f383a1094a 0x19344bd834a83af 0x12941d08bef1906)))) (q (q (q (w 0xffc00b85048697 0x155c21586890426 0xce438f897b0106 0x320c2be82d5008a) (w 0x20e1a584070742 0x2fd418986611a09 0xdcc6a18a2f053a 0x320c72a89d10c06)) (q (w 0xce404188090afa 0x12941d082d5008a 0x14e440d408383ae 0xb560a48c3483af) (w 0x2b521a5c3a31b09 0xe8612384e90c76 0x102e2108add08a5 0xe82215c01508e1))) (q (q (w 0x18ec278840b0d26 0x7fc4dc43a18c9a 0x7fc1f4440b89f2 0x10841fc840a88e3) (w 0x367444c43a18742 0x2d0c4908bb88817 0x7dc44a442187be 0x137a210c4211122)) (q (w 0x113422984810112 0x1934346826a88ff 0x9ae00383a11082 0x222c44a80051131) (w 0xbdc51240059122 0x12961d1881a8743 0x167a26fc01b16bd 0x141c3d883151712))))) (q (q (q (q (w 0x25c4022833909ca 0xb5c1028e468a0b 0x23f40a481c71002 0x1fc2de82f70a0a) (w 0x23bc488881d16fa 0x15f402280831986 0xc9464a45058c9a 0x19ac63c858509e2)) (q (w 0x1aa2278c57d0cce 0xc9433b829909ce 0x206214cc57d0436 0x20c01782490f96) (w 0x5fc52d8664805f 0x241403f83a30292 0xbc47b892f104a 0x16142e78083008a))) (q (q (w 0x11419c875b0532 0x320c278857d048e 0x139447a8770805f 0x19ec33a802f19b6) (w 0x268c4b885051906 0x193427885571986 0x146ea888a805f 0x20bc53282f30562)) (q (w 0x12dc1df877f01e2 0x225440780d7149e 0xbc44688891132 0x91c32684f10aae) (w 0x25c40418cc30b1a 0x9ac3298bef008a 0x39546774005800e 0x14dc5f7857d1456)))) (q (q (q (w 0x1600285390a5a 0x1a42017c01f09bd 0xc39c86df186e 0x4cc00342498672) (w 0xa6600d842a84d7 0xce400187331129 0x1dfc372873f1122 0x1d0440142b194ca)) (q (w 0x2fd428b802e8857 0x14ac29a802e89bf 0x13942be842309e3 0x25ec1fc8a2a8847) (w 0x214c63c45058afa 0xdcc138850507ea 0x20c0ba80450672 0xfd63298005063e))) (q (q (w 0x9c43268a6b18f1 0xc7c022833906e6 0x194c0418175000a 0x111c30f8b148a0b) (w 0x37cc18d84ee888f 0x19fc22a8471003a 0x387c6d18505088e 0x148465a837304e2)) (q (w 0x15f4329864d07ea 0x1418f81750672 0x12138c083008a 0x1218dc97b0d8e) (w 0x132c01743f58c8e 0x27fc07f8020888f 0x19345c4867b19b6 0x25ec2be85571906)))))) (q (q (q (q (q (w 0x208a010c60909ca 0x9743b2861b01f2 0x15f46368c8310be 0xdcc326897b10fe) (w 0x1418f80450672 0x3e604181750ca6 0x25ec07c8021125d 0x7e2010c0050c8e)) (q (w 0x33d207ccc1b0ad6 0x8418d40ff8442 0x86002897b0ab2 0x119a12ec3bf04d9) (w 0xa3c18e89f5093e 0xc7c4bd800f0426 0x9c43ad8017000a 0xce42be802109f6))) (q (q (w 0x142c3944005808a 0x1fc00282210686 0x1824022814904a6 0x8413888fb0106) (w 0x25ec1fa82d71906 0x1408b8898800b 0x25ec1fa80830042 0x14203892e800b)) (q (w 0x27da002c3f512f6 0xdb4003401792d2 0x13b40b3850c8043 0x20e114898e808b) (w 0x68a08bccc31119 0x3c48b41a38772 0x13e417f871f1bee 0x84e4c283f9000a)))) (q (q (q (w 0x84c136c6471351 0x3102109c4fb109a 0x17042184271856a 0x142a781d28637) (w 0x252424f8a2683a7 0x37543f7431d8ac6 0x1a1a1c1071352 0x15a41c9436d9662)) (q (w 0x101e31b84f887eb 0x2954070805d1015 0x10c2070c1f1016a 0x2c041c58a1b08c6) (w 0x191c44b8007000a 0x13ec02586630c86 0x12dc44484a90c12 0x34fc4b9876088ab))) (q (q (w 0x34f2233c4e5198e 0x2acc1f9846700b2 0x311c2728b5b1b4e 0x116e298845a88cf) (w 0x9aa265c26d0fdd 0x13b6331840b073a 0xefc083814117a5 0x369a265c4cb09da)) (q (w 0x225a21cc4390356 0x1c3f786430e3e 0x17f4293868489df 0x141e2b38bea8a0b) (w 0x1c6c44189331901 0x119a285c3db076e 0x264c5278889083e 0x2c04251850b0e7e))))) (q (q (q (q (w 0x13b43238007026a 0x2fbc44a84e5198e 0x2672285c899109a 0x20bc441813906c6) (w 0x2b047048dd502f6 0x15ba293c88b0e76 0x8cc4d9877f0a8a 0xee41a18c8d14ca)) (q (w 0xb1438d88830292 0x149c1ed83df076e 0x13b44d48b010fde 0x222c4488885020e) (w 0x2e8c441454f800e 0x6322abc1390292 0x1dcc532894b161e 0x3234448856f0efe))) (q (q (w 0x1c239854f0aae 0x6364458005111e 0x7dc4e789c31105 0x1a1c34988950c0e) (w 0x21f41ed83b70d16 0x14dc00288910816 0x22142a2874d08c6 0x14fc2ab8c8d1122)) (q (w 0x2264239854f031a 0x165e285888b000e 0x3654349829f1631 0x102c1ed8421076e) (w 0xd8c44182690a6e 0x14fc2a2874d0b2e 0x22142ab8c8d031a 0x1c445884d1122)))) (q (q (q (w 0x2264239850b0a9e 0x20bc0c98e82831b 0x220c3498933112a 0x7144e78c7f07be) (w 0x1bbc571882b0a6e 0x6343f7897919ae 0x153c00380050c92 0x63644c84730a16)) (q (w 0x140a0e2c4ef1131 0x22444078109081e 0x144478c8d08e6 0x9c29b850b1116) (w 0x2b040e2855702f6 0x63439b873b1296 0x11cc44c80070a9e 0x2264323850b1116))) (q (q (w 0x7161368898831b 0x336c136cb010579 0x5c413642bd8ace 0xaf441784cb1106) (w 0x63427284391132 0x41c42d888a84db 0x1a4c1588342857b 0xedc557869b1106)) (q (w 0x153c293845907b6 0x1454276888b000e 0xaf4417852d101e 0xe32210c647020e) (w 0x6b41a182b10d26 0xedc55781e31106 0x203c067852707b6 0x4cc580812308ba))))))) (q (q (q (q (q (q (w 0x15a432380070a9e 0x20bc2108da70922 0x41c276888b057a 0x15d423c854e819f) (w 0x41c2768647037a 0x29943bf86df0dd2 0x191c0038133101e 0x5ec09c80ce8267)) (q (w 0x1fbc13681070266 0x33e0c68899038a 0x2c1a099c1e904ad 0x1a4c1b183111542) (w 0x11ac2ae8b26838b 0x293c25b8a9884af 0x222400288951d56 0x1a4c66b426d97de))) (q (q (w 0x2524202826c8563 0x1467682571b4e 0x1ad41f784e5031a 0xc54003426d819e) (w 0x125c24e838a857b 0xc560c685171b4e 0x22241a1c4091439 0xc541c6c005111e)) (q (w 0xc5629f826d1116 0x84e2a382130719 0x20bc10989e30fdd 0xe362968da68427) (w 0x6540c7812b0175 0x32fa05dc00712f2 0x191c05d412b8d26 0x6c432481cf1382)))) (q (q (q (w 0x286c4c588888177 0x155c002888f0c12 0x2ec3f786c1000e 0x33c44c8213031a) (w 0x36a205dc26d1116 0x1a4c095868315ce 0x2254095c84d0bf6 0xe3436080070176)) (q (w 0x222c18a8213031a 0x3f205dc89904da 0x7143438883076e 0x369c426865d0d26) (w 0x222c10985570256 0x4ac15887ee8257 0x4ae3238895000e 0x1f3474184bd01e1))) (q (q (w 0x19244bc86090326 0x183433241c5800e 0x1b7c53289550efe 0x1a9a158c70502f6) (w 0x22142ba8d8308aa 0xe36084810b1122 0x255433285d10d89 0x4241c687750ee6)) (q (w 0x155c64682b10216 0x1b0400381c50fde 0x2ec407840b0256 0x9b444583150426) (w 0x2264448818d019e 0x1a6a05dc005111e 0xd449440cf879e 0x10242d98ae48257))))) (q (q (q (q (w 0x71608682a0831b 0x84e13e832b0501 0x1a136c3ad000d 0xdbc003420f841e) (w 0xc5619980068563 0x1a198c331000d 0xcd4003433386c6 0xcde19b8006866b)) (q (w 0x1a08dc11b000d 0x4d400341238246 0xcae1958006826b 0x1a1b1c36b000d) (w 0xd7c0034215842a 0xd861b0800686bf 0xeca188c311000d 0xc94003436b863e))) (q (q (w 0xc9e1938006864b 0x1a189c313000d 0xeac003436f8752 0x85e10b8006871b) (w 0x1a10dc21b000d 0xc7c1b9421d843a 0x87e18f821e86e7 0x1a194c329000d)) (q (w 0x29e400343a9875e 0xeb654a80068757 0x1a1d7c941000d 0x2bcc00343b395da) (w 0x108655080068817 0x1a21cca2f000d 0x2bc40034455961a 0x47e08f800688b3)))) (q (q (q (w 0x1a22ecbcd000d 0x376c0034479977a 0x132e4b58006892f 0x1a276cb75000d) (w 0x21e4003400b8016 0x140e56f800689df 0x1a285c31f16ad 0x32f400345159826)) (q (w 0x153e51d80068a4f 0x1a271c4e3000d 0x337c00345579a02 0x167e4dc80068b2f) (w 0x1a2e0c5c7000d 0xe3c00345c798ce 0x179e6a08006871f 0x1a093c127000d))) (q (q (w 0x221c00345f99a86 0x196e72780068c1b 0x372330ce11000d 0x2ac400340dd863e) (w 0x20604080068ccf 0x3a9a33ac31f14e9 0x28c40034677863e 0x19fe4db80068cf7)) (q (w 0x1a07dc0fb000d 0x2b5400346858ec6 0x169e2d380068d0f 0x1a344cc71000d) (w 0xc7c19045a18b42 0x15c618f85708643 0x1a354ca17000d 0x26400346698cd2)))))) (q (q (q (q (q (w 0xee01d80068133 0x4da355cc03000d 0x34e40034137863e 0x9ce13980068d63) (w 0x1a092c125000d 0x91400346bf8dc2 0x17262e48006848b 0x245a177c2ef000d)) (q (w 0xc3c003431f863e 0x64e0c98006861f 0xba003c213000d 0x299a109c52d0a6e) (w 0xc4c32046c180fe 0x12fc22346418cbe 0xc4c1b78334888f 0x1a1c31d89f286df))) (q (q (w 0x113422b805d0b3e 0x14a422384bf8cf6 0x21ec32383f90c12 0x87409a8dca8d87) (w 0x2d52362c67b11ce 0xe5c28c46c98f02 0x241c67688f8872f 0x1b3602c8ab28a33)) (q (w 0x239c20f86d7889e 0x24c432381230a2a 0x241c47c85350902 0x1b86483838109ee) (w 0x120442c45198a32 0x13945ad46ef8a2e 0x1bee300898c8de3 0xedc37d8b111239)))) (q (q (q (w 0x1cc42b4894b17aa 0x24b425b85750ee6 0x190c17746fb9226 0x1c3632287a28e0f) (w 0x14a4272874f005d 0x12d410047178a5e 0x14bc38b8ccd095e 0x1a0a257c5310a52)) (q (w 0x192a25ac65d0aba 0x14e448447178b66 0x1c7e1cd80fc8e37 0xe741cd81d71211) (w 0x136467482ac83af 0x2d0c54489050fb2 0x87c19189c90e72 0x15621cec88b040a))) (q (q (w 0xfe42c5872f8cd6 0x1d3c021839c8e9f 0x75c3268005020e 0xe46fb41d787f2) (w 0x75c18f8a77001e 0xe2a0ebc3f9000a 0x6c50d84c10836 0x160c3be866b0916)) (q (w 0x18ec273821d0c9a 0xfe433d89f314ee 0x12943d389f88717 0x19342e7866b1212) (w 0x9ac329832b0b16 0x19321c5c3f90716 0xe761fc858b0e5e 0x114c1908481056d))))) (q (q (q (q (w 0x276c13b8df708ae 0xfe40eb8653000a 0xe2c44541d7873a 0x8632981d70042) (w 0x1c6a0ebc2170b15 0x150c3a642b78c86 0xe2e2ba856f0962 0xe1a1cec5d708ad)) (q (w 0x193448345d78d32 0x19ae2ac89070d1a 0x19ae33583d5120d 0x23b238dc2bd14d9) (w 0x22e44f983bf1b5e 0x19ac09781250d62 0xade15b866a824b 0x7ec45c83b704e5))) (q (q (w 0x9ce2df866b116a 0x16fc17a807d1741 0x27cc02488ed0fb2 0x81410e863f0efa) (w 0x4bc19b83310cfe 0x1484175472f8cd6 0x23b447f83f912b2 0x16ec2df85b5120a)) (q (w 0xbd439d8a3304ce 0x7a403487d91512 0x63c0c881eb03ca 0x1cbc1c8866b025e) (w 0x20ec102821d12ce 0x7ac2f988fc85d7 0x1df402487d9031e 0x23b42df883b12ce)))) (q (q (q (w 0x19c45f340498cd6 0x27cc15e80490102 0xbac22c86b1062a 0x20ec097866b0e5e) (w 0xbae20185c68093 0x1e4417589670321 0x4bc024888b09c6 0x23fc2d981fa8093)) (q (w 0x28543be88ed1b8a 0xe441758791077e 0x2c27188b908b2 0x19ac0978527042e) (w 0x494024400b8092 0x19aa092c00b1116 0x2c445804904e6 0x2bac6a788b884e7))) (q (q (w 0x1df2175c1910272 0x27cc17f82eb043a 0xc9c13988ed130a 0x4bc4328391024a) (w 0x312c1c541258092 0x23f46778491099e 0x399c48485310a56 0x2334480881b094a)) (q (w 0x27cc476866b0766 0xb0413982b7025e 0xc4c4f9829d11da 0xcdc198821b0c7e) (w 0x124005888b024a 0x2422005c865025e 0x1261c884a512de 0x115a092c12913e5))))))))) (q (q (q (q (q (q (q (q (w 0xfe44c2847d05fe 0xade240853c84e7 0x114c24184950531 0x139c31d83f90b06) (w 0x9cc4c2847d05fe 0x341c5ac802e84e7 0x2341fc85290a5e 0x9cc52f89850ee2)) (q (w 0xbae2618b588583 0xfe413986450765 0xc9e32687a285ff 0x76c19384770f45) (w 0x1a7c193438b8312 0x145c28e838b0ca6 0x18c02f84f1005e 0xb044f983b3092a))) (q (q (w 0x49452f89850ee2 0x9cc24082ff07f2 0x26143b8808d08a6 0x115c1fc827314be) (w 0xfe44c28771011a 0xfa202fc27314be 0xb0622b844d011a 0xfb422980a30ce9)) (q (w 0xecc4c2847d07d2 0x28e1398a5f07f2 0x194c0c4831b08ed 0x244f981250c9a) (w 0x6c295851d0a2e 0x297c16084c10902 0x107c139847d130a 0xfe402f808d08a6)))) (q (q (q (w 0x28c00d852b0f46 0xb0426084810766 0xfe44c2827314be 0xecc322805f08fa) (w 0x14f202fc3f904e6 0x188c193408d8c1e 0x9dc32987a28147 0x241a051c0a3036e)) (q (w 0x191405140218042 0x14ac4f98037014a 0x1364260808d09ce 0x114c226848109ae) (w 0x232051c05f07f2 0x4961f085350a56 0x27ca0c4c53109c1 0xfe404d8037026e))) (q (q (w 0x87e13a821e826f 0x12bc0928bef0f45 0x87c31641258c8a 0x10c24f8df7055a) (w 0x176439880dd17be 0xfe4386852b12b2 0x241c02f88070146 0x1e8a021c1250c8a)) (q (w 0x19141fc804311ae 0x176434c86288087 0x112c24f8ccd1346 0x10c0028df70862) (w 0x10e1fc80a3024a 0x23c58988170a79 0x27cc4ac831f0c76 0x10c00785710642))))) (q (q (q (q (w 0x1232007c05f07f2 0xa6428583eb0982 0x10e1fc847d09d2 0x28e00d84c10889) (w 0x29413b86551d0d 0x28542c184d90c46 0xfa41f68453089a 0x11f402189f30242)) (q (w 0x14dc29680a300be 0xe72021c3f9001e 0x3c2968043026e 0x1984234400f87f2) (w 0x14b431d82990146 0x11f4135853713e6 0x10e1fc800f0cf6 0x11a422684d70119))) (q (q (w 0x19ec23e83e908ca 0x10e02183f9001e 0x23605184cd052d 0x28e330863b0995) (w 0x28c1fc808d0085 0x190c20e4043801e 0x2965e8808d9af6 0x247444b8e8b1189)) (q (w 0x17c0528021100e 0x12a4083852b0a52 0xcac6fe857d052e 0x334431e89f30b16) (w 0x19ec23e80a308de 0x139c1fc800f0a2e 0x397c21a40a58086 0x83404687db111a)))) (q (q (q (w 0x1874341408d8952 0x11bc14b851b014a 0x145c33d847d0146 0x29602183f9001e) (w 0x4862ba856b1ba9 0x844038913118a 0xb5445c402180be 0x2340104125959a)) (q (w 0x188c2c5832b1bfa 0x14ac294805f014a 0x136425489f3020e 0x33442be863d052e) (w 0x19ec23e80a308de 0x139c1fc800f0a2e 0xcac2c540218086 0x23632686530c46))) (q (q (w 0x840eb8627000d 0xa5c046805d00ca 0x19ec23e80a308de 0x3c02184e713e6) (w 0x305c72f402187f2 0x8340c0886314ca 0x2aac60d40a58952 0x201c48987e3026f)) (q (w 0x1a404780a512c6 0x15f4046802108a6 0x41c295852900be 0x136425484e713e6) (w 0x28c021846f052e 0xfe4007867b08fa 0x225c09b88068043 0x2262046c9130fc6)))))) (q (q (q (q (q (w 0x9143f2841d15ae 0x195404682050c86 0x160c10b832b0c46 0x12a426c8021142a) (w 0x11bc4f98107052e 0x10c29484e70a56 0x11f4007867b0146 0x2f42007c05f07f2)) (q (w 0x1641ae402189c2 0xa72021c45100b6 0x15a42538a0301a2 0x18c387408d8bf6) (w 0x177410d858a8147 0x34630d868a814b 0x239a021c0a30085 0x4de29384930246))) (q (q (w 0x1e8a106c5331225 0x14e44ca421f8a72 0x87c13589f30a6e 0x2172139c00f07f2) (w 0x1cfc1cd8b430406 0x1a408681810dca 0x17c4038273104e 0x1ae213ac00f125a)) (q (w 0x172446283910292 0x85c09b82fb12c6 0x225c42e808f0136 0x17c403800f125a) (w 0x60c39f413780d2 0x6cc06d81f88307 0x60c10180f9097a 0x360c35340db85ee)))) (q (q (q (w 0x1c240a389930307 0x21b413388010216 0x81407d891d0b62 0x239433f85c906ea) (w 0xbdc1298807124a 0x38ec0c1410b81da 0x1cfc5608993167a 0x42c1c88b430e76)) (q (w 0x25404488e701da 0x239409b80db0fc6 0x9cc4138069124a 0x3c496805f100e) (w 0x1cc43d1408984ea 0xfe433d80f50356 0x2244838ced09ca 0x1dc428c8c8e81b7))) (q (q (w 0x241c676803701b6 0xde00784330112 0x24b429886c31261 0xdc044c913001e) (w 0x36e29887a2806f 0x33b428a81230ee1 0x106c36240f5801e 0x111c22785310402)) (q (w 0xdc1fc800f0a52 0x1cfc3bf8732826f 0x23141108e8c8307 0x28cc04182611b52) (w 0x278c5a188470e76 0x225c48e82f70b62 0x81410b83910012 0xcc421088e7120e))))) (q (q (q (q (w 0x139427986b10cd2 0xfe423e863f09d2 0x244c01b805f100e 0x6ce007892d026e) (w 0x151c4238dc71305 0x19a419883911232 0x12cc20741f98622 0x25444c98b4d0aea)) (q (w 0x246439b873f0a82 0x9d611482f71686 0xcdc10287eb0105 0x2fdc03982750722) (w 0xbdc2d88ea30452 0x13c423a42758292 0x24742be8cb70b06 0xfe40fc88c504ea))) (q (q (w 0x3c49682f7124a 0x17c40381371226 0x4f456080d283f3 0x2464382873b0ba2) (w 0x24c41d18a250f96 0x239c3f182eb09e2 0x4d409180f9104e 0xfe40fc810704d6)) (q (w 0x244c01b892511ca 0xbdc02f8807026e 0x211a069c00f125a 0x14444cf81391852) (w 0x247446286e10452 0x3d420f80091796 0xbdc069890719da 0x24b401b83f90866)))) (q (q (q (w 0x28b2004c1b3001e 0x225c0eb86670916 0xdc00783f90012 0x4d416588e68013) (w 0xacc19a85c9000e 0x1e24585e919e6 0x172409a830311cd 0x34e3388731066a)) (q (w 0x75c50a863d000e 0xdc00783f9042e 0x9ac3e58826800f 0x34c4988cf3066a) (w 0xdc007892d07f2 0x122c2e78007112e 0xb4437f823681a7 0x2624538825f0c2a))) (q (q (w 0x1b443cd80d90b62 0xa3407c8a650e16 0x1dfc3bc807905f2 0x12a426185750fc6) (w 0x2394025841b08a2 0x1f8c03c810a8367 0x201c00388970986 0x24b409b891300be)) (q (w 0x1cc5bc4079801e 0xb94085897700da 0x16c459587e301ca 0x1064250809f123a) (w 0x3b403c8451080a 0x209c0e581b30d0e 0x33b43988539120e 0xcac194857f0bd2))))))) (q (q (q (q (q (q (w 0x34c102821d0436 0x3c49683f908fa 0x249402f880711ca 0x4dc4898009006e) (w 0x122c2e78007112e 0x18f41928a1480db 0x3a8c6a588c480f3 0x16c4202849d093e)) (q (w 0x7343f140d3925a 0x114425484c30aea 0x244c2d8873101a6 0x1a7c4fb40d3925a) (w 0x3543f184c30dde 0x12a42ba877f0e16 0x24b4489891d0b62 0x10c41e6804281ab))) (q (q (w 0x10c20d89dc8087 0x101475188c50d3e 0x241c06980d508a2 0xcac48e8ced0b62) (w 0x18d42be82050436 0x1e403685830b16 0x3c49683f908fa 0x2401b805f100e)) (q (w 0x1e0038897026e 0x264e581090309 0x1a021c0db1225 0x12a420a406d8f46) (w 0x29944a5877f0ae6 0x1e604480370dba 0xc8c39186eb0379 0x60401480250736)))) (q (q (q (w 0x9cc413810f00f2 0x1e602f8007100e 0x37543728a650305 0x6d4016832281a7) (w 0x275a016c6e91392 0x1b7c0c08029004a 0xb840f18197005a 0x23146e389eb079e)) (q (w 0x2494472839b01a6 0x3c496810f0046 0x17c403800701ba 0x211c2a085450a7e) (w 0x22403c86570a8e 0x96036893b00da 0x14e420b86770a45 0x944838ced0e62))) (q (q (w 0xdc02f83f90046 0x114a011c06d000e 0xdc1fc8731082e 0x34c462402580da) (w 0x151c423865713d6 0x2394202849f0226 0x2e12014c10d124a 0x209c6468029006e)) (q (w 0x24746f287310a72 0x1b4012890701ba 0x17c40380070112 0x1e7a014c00f125a) (w 0x209c08680290952 0x1b400380890a72 0x2e12014c05f100e 0x27ac3988499093e))))) (q (q (q (q (w 0x231403680370cae 0xa40a188470292 0x17c4038025120e 0x11cc49b84608053) (w 0x1abc0a188471bb2 0x24743398023161e 0x2394036800701ba 0x241c02f8807124a)) (q (w 0xa429f8089004a 0x241c014853f0a02 0x3a244234023804a 0x1b44a580230a96) (w 0x201c01289070052 0xa429f8a0f00be 0x1a5c22f40238112 0xa610d8334804b))) (q (q (w 0xb62cb80af175d 0x225201bc349121d 0x13d444580371d02 0x223444486431132) (w 0x105c233403788b6 0x226427a888b121e 0x13c201bc0370c86 0x15b408b406d863a)) (q (w 0x1c7a03cc037112e 0x2ea044c3bf029a 0x225c03c888d12f6 0x163c0fd4037806e) (w 0x136002804c80f3 0x370a038c5bf00e1 0x7a413240bb8932 0x35634789e081a7)))) (q (q (q (w 0xfc699842f0119 0x132413886a1051e 0x10cc39886fb0192 0x7a429884fb10f6) (w 0x23140ac8dcf0272 0x351401b403f82b6 0x57401f8906811b 0x36e3218806807f)) (q (w 0x15da072c5e7006d 0x1a8a085c56f0a92 0x1ee2089c13b028a 0x1b8a087c10f00e6) (w 0x1d5c0c085931c1a 0xbdc2d8807f154e 0xbc29d836a822f 0x1a6c145829509be))) (q (q (w 0x1446f8e0b195e 0x15a45df41378d1a 0xe4a0aecaa90d16 0xa0c01b418383d2) (w 0x65e10b8036830b 0xc520d9c63f0661 0x239a08dc11b057a 0x143a0dac15702c2)) (q (w 0x5840c8805d0366 0x165c635838e8367 0xe43b841cb93ce 0xda01ccc65032a) (w 0x8a4530408b8116 0x140ab88ca832b 0x73613f803682af 0x1692056c5350159)))))) (q (q (q (q (q (w 0x3fa0ebc1491bfe 0xedc6608345080a 0x17d40a481d7178a 0x115207fc7af0e5a) (w 0x2efa0ebc16306c2 0x24720fcc5170916 0x348210bc5af0b72 0x190c12242378a6e)) (q (w 0x99601a881a84bf 0xda139c0fb1215 0x382c0fc41a5834a 0x7f4347845d1336) (w 0x7e601a84790e86 0x9d60fe868f10d5 0x1d0c0fc83a90872 0x10e4284870083f3))) (q (q (w 0x2b2c13a829109da 0x195c0fe868f16e6 0x25bc0fc83a90692 0x26cc2f58db483f3) (w 0x15bc29f85430d16 0x12b425989930f36 0x192c6bd87ad0f56 0x9de01a88b884eb)) (q (w 0x9fe2ae8563005d 0x21fa141cbef0ee1 0xa0c473864319ce 0xfb43b88b9107ce) (w 0xfb44c38770851b 0x111a146c765051a 0x5d406e429189ae 0x74e34a81d281bb)))) (q (q (q (w 0x2da14ac56519a9 0x118c4e240b783ce 0xab60078a1a8533 0x7d2112c5b10449) (w 0x4c13841f586d2 0xb062e18d7284e3 0x2ed2165c2470d0d 0x151402742d18b86)) (q (w 0xb56002898c809f 0xb20d0c5610341 0x824000402d8026 0xb861b880368003) (w 0xda175c305006d 0x84401b42f9860e 0x83e10780368423 0xda17fc367006d))) (q (q (w 0xc0401b43038616 0x27604e80368603 0xda050c0a1006d 0x24c01b4097812e) (w 0x21e04380368127 0xda047c08f006d 0xd9401b4215842a 0xc1e1af8036860b)) (q (w 0xda11cc239006d 0x8f401b423b8476 0x90e1218036847b 0xda120c241006d) (w 0x26c01b42198432 0x8fe11f80368137 0xda185c363006d 0x9e401b427b84f6))))) (q (q (q (q (w 0xa06140803684f3 0x93201bc27d006d 0x94c125424d84a6 0x93e129824e8497) (w 0x29a13ec25306e9 0x94c1b940a784a6 0xc6e2b38bce84a7 0x161a18fc6430519)) (q (w 0x191c1464321832e 0xb861708652851b 0x168a125c2d90495 0x1dc42fa81ff07d2) (w 0xa0c47341ff87da 0x5fa16cc31f0507 0xf8c71d8a4319fa 0x180c16a431f80fe))) (q (q (w 0xc0414e432587a2 0x268466c432785f2 0xca61df82f71aae 0xcc62ed83ff0b15) (w 0x23e43f18e910f81 0xd8e061824e86bf 0x99c115803315ed 0x1da45198a7d0ef6)) (q (w 0x1964029807f0812 0x156c71089428067 0x33dc10142678a7e 0x1e8a101c7e306be) (w 0x39a06ec80701ba 0xb6202bc0eb00ae 0x8da073c15902a6 0x566002825710ea)))) (q (q (q (w 0x128a11bc563046d 0x97445d41318262 0x20f45f784030956 0x194212ec6b50272) (w 0x1ad412e81670806 0x21a411b8cd10262 0x564272800504ae 0x1fc17b8c228263)) (q (w 0xefc0d282378b5e 0x24441418167107a 0x1ff44858bef0806 0x9ac35a815911de) (w 0x14dc6908949084a 0x244c00282570262 0x2e442ab416789ca 0x59c45d425d82d2))) (q (q (w 0x34844a4842504ba 0x4c413585370d6a 0x564272800504ae 0x14e416b41319226) (w 0x61dc800082b3 0x8a41df8d1d1591 0x1934352865282cf 0x205436a425d92f6)) (q (w 0x4041435f89ca 0x2ad419f8b4d187a 0x8a438e872112a2 0xedc68e8d568003) (w 0x23f41eb883d026e 0x242c1cd891105ee 0x13940364137800a 0xcfe1af8bd080db)))))))) (q (q (q (q (q (q (w 0x4e417b8c1f1175 0x158c0d589111166 0x242c5e886d50692 0x139405f883d067e) (w 0x1db212ec25d1226 0x1b3219fc57d0432 0x25ec48a435f883e 0x100c20543658c8e)) (q (w 0xdae17b8a8486cf 0xdc62728bcb01e9 0xc521b9c2ff0ca5 0xdd618582bd032e) (w 0xd6c1ac884b0501 0xd6c11c829c86b3 0xd6e46983cd062e 0x260418c823f0505))) (q (q (w 0x334141438b9306 0x7740f0819d033e 0x67e3238a92819b 0x24540ac81371039) (w 0x13ec5f783d50c8e 0x67c35f413785c2 0x4de09b88bb06d2 0x820cfc1970a9d)) (q (w 0x8609b891309f6 0xb62140c2410501 0xd640e642838246 0xd541e2827a86b3) (w 0x13841a48e9e86d3 0x17ac3c188ba8727 0xe4c2ae84b5160e 0xe7623c84e110d2)))) (q (q (q (w 0x242c2fa84b50725 0x22ea1c9c4e1073a 0x20f41c9814103f2 0x24542708869092e) (w 0x10e4240850483f3 0xe4e32b85df1bae 0x238c59b837f0a49 0x75c1c98d210aba)) (q (w 0x125c23c81f90ffa 0x2454270834910d2 0x83c0c241d78c8a 0x16e11d805b053a) (w 0x7e62fd88610c61 0x374211dc00f09fd 0xa2c303437f847a 0x6c00f82d88517))) (q (q (w 0x65c2c54015802a 0x1554224859c8037 0x33bc2ed801a803f 0x2adc5288b34873b) (w 0x3ab446343d78bea 0x16c13d43e1923e 0xf8e297801480b7 0xa321b1c0c706c5)) (q (w 0xeaa1f3c08b012e 0x85418a43ab841e 0xfa617488f2842b 0xc1c11f81710131) (w 0xc1c1d483aa8133 0x8601088fc8757 0x159c1e7816f0469 0xa8e15182f0846b))))) (q (q (q (q (w 0x52178c0e11b51 0x36a406843eb8f0a 0x6c05286350a0e 0xb62068c5670642) (w 0xc0402d8185012e 0x46c581812706de 0x2a02dc1970616 0x1a6c00a43018616)) (q (w 0x521f6c697004a 0x6416c440f8192 0x10e2009c01d0026 0x12ac1aa836d0472) (w 0xc1c1d588d303fa 0xef41a040198622 0x760a48d6b0d22 0x24ac15f848309b9))) (q (q (w 0x1ff215fc0b501d6 0xbac15f436d8042 0xf9c1938280857f 0x345c1aa8155078e) (w 0x17d41208957060a 0x1d9c268801482ab 0x155408a863507ae 0x5208acafb0d2e)) (q (w 0xd243478393096a 0x17403183588503 0x9042be89f50f2a 0x1c4459c869080c7) (w 0xd562448cf285d7 0x93a038c22b00e1 0x1014364422b818e 0xb7412743598a22)))) (q (q (q (w 0xb76051868b06ba 0x184a1acc13906b1 0x17ac3c48cf91b12 0x385c1db81a30d16) (w 0x1e0a1c9c2f707ba 0x1ebc39683451612 0xa721d5c2290c96 0x4641d343c78c82)) (q (w 0x1a2c2f586130556 0x2d0c1ee83b706f6 0x9d208cc2f70b76 0xf741db837b0782) (w 0x9d632587af0e82 0x29ca014c26d0051 0xd641d5426d8626 0x35d408542ab8b6a))) (q (q (w 0x1a0c31c80288217 0x5dc37985cc86b3 0x762089c8430226 0xc640ce8c9d0456) (w 0x2dc21883f7051a 0x2de0d083f5005e 0x38cc017843107ed 0x5943b88095015e)) (q (w 0x2560d080b702d6 0x12cc59d87471afd 0x16d413940b7895a 0x6760d18b5c82cb) (w 0x92a0d0cb8b118d 0x24520eccb870c56 0x10e20ebc1d70d1e 0x8ae4b782810bfa)))))) (q (q (q (q (q (w 0x92e016809107d5 0x4bc33781b30909 0x1a7c322830b0367 0xc7412f42738c92) (w 0x19142058487005e 0x9cc12b817509ca 0x14d413f8aee84e7 0x17c1394281848e)) (q (w 0xa360b68ca884e7 0x230c45d8e81116d 0xeae5db8804863b 0x2f3a1ebce711af5) (w 0xf9e202843714d2 0x1a2c2f583d70b2a 0x1e045328657076e 0x192c3d7891b0f4a))) (q (q (w 0x1ec6be43d79ce2 0x11042c88c8487d7 0x144c20283eb10c6 0xb1c1a08139028a) (w 0x2d2c0fd83dd00f2 0xeac5db891b07ae 0xc74322800309ca 0x1cb43a086490d3e)) (q (w 0x29743d287810f5e 0x1eac3cd83e90f5a 0x1e673882730c96 0x1d2c6bd84ad0825) (w 0x17ac29c88190b96 0x13ec1db83bd0d16 0x23dc32b87a50f02 0x1d043d5879b07d2)))) (q (q (q (w 0x16521ebc64b0f5e 0x10146bd83eb8c16 0xf741a081390a26 0x1e447b88f107ae) (w 0x192434f831d09ca 0x1e043d7872d0e82 0x1e6738864b0f4a 0xd064028c3b1089)) (q (w 0x12dc5f68c3b0ff1 0x14fc2b385730682 0x1ebc396831d00f2 0x9cc32587ad1326) (w 0xbac40e40799ce2 0x1a2c2f585391b22 0x195c1db83b9077a 0xfde2b38911121a))) (q (q (w 0x1ab417685cb1cfd 0x1d41fb8b4b07ba 0x1d04272862500de 0x1e6c3d78a650e5a) (w 0x159c488890d0f56 0x207419d869085db 0x17ac29c87ed0b36 0x195c1db83bd0d16)) (q (w 0xcee2b38911121a 0xf9c19d83eb07b9 0x1e943c08a6505da 0x30ec41e85671222) (w 0x192c3d787410e5a 0x242c47787fd05db 0x39c4139800300f2 0x1e6324869f063a))))) (q (q (q (w 0x9cc4028e71176d 0x21c0498770863b 0x11b41638e66810f 0x2d2c0fd83dd0fda) (w 0x14e41db85eb104a 0x1cb43a08b37144e 0x1e943c087af14ca 0xd042b383890c96)) (q (w 0xc74740891b1186 0x1ebc39680790006 0x192c3d5879b07d2 0x2f3a049ce7104e6) (w 0x289c1eb849f0ed6 0x30ec5f688f1184e 0x192c3d7872d116e 0x24c3fc84db1ce2))) (w 0x3cc27300f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,765081100343942785382335553577),(1,1491011),(2,2040039),(3,136352931708980),(4,1012754948353606347544638758937),(5,963871485595402292),(6,19949194611137382822494212),(7,1974473),(9,163),(10,14631420108),(11,9445858997602965242055),(12,626470203360503496344917671976),(13,129755525840936),(14,3813863041891659549596842699998469736712347673),(15,8486515702034146640072),(16,123159664861280),(17,16644644984),(18,132506252337342),(19,153933305790469),(20,801735851965055028),(21,446468079780826202061856857903898064109634),(22,596749666750392611810372001844),(23,131956026753228),(25,8539151965798574524923558423240729),(26,16979533911),(27,792724804889280552),(28,72542338321878785312587922),(29,138548733771828),(30,480495984145638690157464497096575884378137),(31,626472619145972275313273405513),(32,1033125766064871882756),(33,136347495694389),(34,122060220391571),(35,14429757573),(36,1085485168410148925),(38,1121520016971981000),(39,3837359664329499680776),(40,1261048030455603207),(41,99135717629532080812924953),(42,279803768539683866969412804633),(43,7674638256168252833927),(45,8892060312989568761896),(47,1646745),(49,8523359642337582440488),(51,59847953106111429574983815),(53,29233155003409967067571155160699942528771351003140),(54,140754468864215),(56,89464975227459293654884359),(60,4868347825002251075864711949721640),(64,129757539770420),(65,10920981455022487576612),(67,1080944184649654312),(68,391843407708020765),(69,84121834545192),(70,1040455773166034984),(71,110510113611816),(74,2676402519162168162420035271654828863092334633),(75,84121834528808),(76,968374534258720808),(77,110510113595432),(78,84122371432488),(79,53332421566534),(80,110510650499112),(81,896320791733747847),(82,132504305901620),(83,7379382251952721133609),(84,1153045213624918161),(85,72845455256526777952116878),(86,16980230279),(91,31240857634348440055852013311651984294608388538372),(93,127008761323727),(94,8214675502402940111637174663929862),(95,14429708441),(98,71938096854073946101915783),(102,36889930966756450204000665196936855672),(103,140752186695839),(104,72845713614527700960444456),(105,4868332962466785702914012541493383),(106,1139547061341372536),(107,4612194978516494172189),(109,136349643415576),(110,9150625475644797673525),(111,4169401057655868809247),(112,569512871704852527901645709457),(114,103366374359080),(115,87421443301508),(120,563003285104361501),(122,118210989965364),(123,207264452108319),(124,4169401032363879858193),(125,15503646772),(126,34088887443478),(127,113950150869775893272125465),(128,139104395583647),(129,116010960257179),(130,968374535534575763),(133,7139670653092861137406694479200287),(135,2213848002167801323525),(137,49183545378065376905500901325257498645),(138,1085494518890553506),(139,34155954870281757134102548),(140,33618529927604276636898575614782148357937592344604),(141,828752501658509364),(142,1116976830227726456),(143,968361341596360756),(144,3579060207451390550036),(145,10000425012),(146,963870386418819095),(147,55617007907890002828402740),(149,68177841971287),(151,10268876852),(152,554662124742059427669539225696),(153,5866753748655930482821),(154,10000310324),(155,1121519462786007127),(168,212945636025492529259076435972),(170,72846303851791264107634728),(171,1121514518138265747),(172,136899734765664),(174,75566645339975892361011286),(175,3579091728799551922196),(178,67706597951743497194602537),(179,34155954825238614974472223),(188,886432170521907877958759800902),(190,549710363957796167558068674705),(193,67103020796429785594249361),(194,828759099466383400),(196,139102583201888),(198,4464575984432985858073),(201,72542338294853338922098740),(202,2109625638609076444636702149255176),(203,11073388584),(206,32038858757267530294009860),(207,828762946682650664),(208,1135012117779759134),(209,1751958533391704108),(210,16710533160),(212,176477455179807),(213,118211594543254),(215,55616233072508736563707913),(217,9482765982802283536436),(218,9150553418602596302968),(219,15839338660),(221,1279107510351142924),(224,467994533489602041545992814728),(226,11807303344999421419545),(227,37783101155903134801010710),(229,4888575746503794659020376374313012),(230,828753601908244520),(232,10330505474288394600455),(233,136905305628891),(234,66527433597022),(235,72846045331639310882701353),(236,1085494516608581673),(246,8301967182756440096913),(248,126457260597391),(250,9187302793761097130097),(251,14906410425567597264951),(252,1153054010188095664),(254,105015642783865),(255,127003392000132),(256,136354543026296),(257,5030532801247085650917155746054169),(261,1315075283132653581),(262,136349978919008),(263,95118829191208),(264,95118829854760),(265,16107815069),(266,6789203541231573303336),(267,1117019159009239113),(268,11074052136),(269,11611185204),(270,11074052148),(271,136349978918965),(274,1612350795918204969),(277,1139543211305615412),(278,12617996332615961337863),(280,463910897484767239),(281,18858614829),(282,1153053460432085151),(283,34155954762189319702913049),(284,100617059360808),(285,9298244507111969988713),(286,127005338427432),(287,100616522227752),(288,127005875298344),(289,127004801294376),(290,138546787024920),(291,1966243),(292,8437762201607201084449888680484886),(293,40047415374117443463389814826711687220),(294,1035927981531652137),(295,1035923583015108649),(296,1035927981531652230),(297,833265996822650921),(299,126458535796936),(300,4464440867097980248089),(302,8265109704713939189801),(303,138546585698328),(306,1139528363938881564),(307,614086269790690275904240951304),(308,68723436609558),(309,10537312308),(310,1017933926738911284),(311,13909308950172276285465),(312,72845455315073572302602373),(313,72544035688076181175738408),(314,41540829319647152130440650834917589023),(315,1139528365683712054),(316,6789194543930004275240),(317,828759099600830504),(318,1116994424628510761),(319,131956362371276),(320,139104328802505),(321,81922609938484),(322,10330568524685056909337),(323,7181353014),(324,32038858770779428822024222),(325,1080995317645164717),(326,8191322758109539328135),(328,123709689569481),(329,8301967165713808564359),(330,118211392823431),(331,114362699776135),(332,132506655080653),(333,3837386676580274069545),(334,102266259734690),(336,1441321209106374676),(337,13577312602188096708653),(341,1022614038504772730564387463209),(342,138552156954772),(344,136901614051380),(346,1085469776657268881),(347,1135030266031120540),(350,12013690932),(351,326708294684930341046479268556147973488680),(352,4132561606655657492524),(353,15101255830),(357,1080988165181849652),(358,1648378493358686247),(359,1085494518152282312),(360,33853944744784538091667500),(362,8855509139100526166206),(363,138555176222816),(364,9798992004),(366,5071171920433714529451068477325353),(367,140754266349631),(368,16711360552),(369,1139537163924217958),(372,13577884560991651110985),(373,29233155004771096109304498785639799589104949182468),(374,2821370975909112827984548130394570343995334681),(375,1134989028707237940),(376,38219361853494930017520775443258777745),(380,132503030833192),(382,89464975092337560468619289),(383,136901614297128),(384,963854438668599336),(385,132503030603816),(386,101717107744808),(387,101717106917416),(389,101715093651496),(390,36573843357963167568568345),(391,132506654711860),(392,12282388532),(393,12550823988),(394,828760198978109492),(397,118210788843670),(399,46525434239458636523518809937241514009),(400,124257967702056),(402,8855477610054709272735),(403,1085469776657268776),(404,508963386433019935),(405,101715899752500),(406,193520556646417),(407,7933032301282316247190),(408,16174915748),(409,136901614297140),(410,846774597487591476),(411,846777896022474804),(414,140752388317374),(415,15503237160),(417,463924094242054217),(419,3579060207451390656543),(420,139104395911375),(421,11806479219254102401053),(422,16912310325),(424,1135039062661013700),(425,1139528366891671624),(426,1135039063399112893),(428,77380034105409588497121332),(429,6789226072425796649000),(431,118210989990023),(432,101717107744820),(433,8486254462465070981161),(434,136904230830133),(435,118207768731700),(436,467996952189886079835745566760),(437,4169428065508529610774),(438,123159664394264),(439,842263300809064500),(440,118210990366772),(441,16711606312),(442,689132116713570344),(443,14906410425567597281333),(447,1085494518957334568),(448,1117015317564457080),(449,1130504672009945140),(450,21542740048),(451,140754199715892),(452,138554572218480),(453,55617339926758732715720744),(454,139100906020916),(455,6420241645857945133108),(457,500948818298604898624233738903743625502749),(458,138554572144693),(459,1842040974185308206),(460,711652308236558360),(462,8892312541510226051112),(464,1441220607818932253),(466,1711436585461194781),(467,307041168527758110209454997532),(468,139100905906228),(469,72541157532068894212694040),(470,851275997957562420),(471,140754199961652),(472,7010587004609718640775),(473,115461875507252),(481,7140200496266596183359265542955037),(482,105016045478050),(483,8338874172907520802868),(484,14430118095),(485,123707272380444),(486,105015642783906),(489,105015575683230),(490,16711360564),(492,1153053461439013079),(496,623991299749632836744430034969),(497,15101280462),(499,84632998695711224275460121),(502,1085491218946179231),(504,178125984538628),(506,7637807818416556523665),(509,131951932645510),(510,138551887462453),(512,7563903741933061734533),(515,16845930644),(517,118210654576692),(519,981896879624298639),(520,3837386685925652897799),(528,828760199582089268),(529,139104328933591),(531,1121506268646277172),(533,29059702844),(534,1035941177416278150),(535,1035945575462789254),(540,1139514621251829812),(543,1697914241036107814),(545,99143871166973854233985028),(548,123709488251015),(556,1022418281489924148),(558,9335137990865302339636),(560,15053020595190753755202),(564,932334193106534532),(566,1002816059322052934992117514246),(568,1040440925128540292),(572,139104395567156),(575,72543814246074809807569031),(583,138554573168781),(589,936859236566360199),(593,999917325649092740),(597,1080982120351064196),(599,15101255881),(607,8855374014617151094836),(610,855785096552194183),(613,115462210887732),(615,206716306792489),(621,138551887863880),(631,139104395436084),(632,16980508878),(638,11990775497364351410180),(641,828760198978150452),(650,118210989957172),(655,532377689667675874589113917465),(676,1585320400450560031),(678,14429618309),(679,828762947757178932),(680,9150598493085333971064),(684,138552827101237),(700,4612194978516494000157),(701,9445818456959444263057),(708,136904298405940),(715,72844311508854062303027252),(716,138549068734494),(719,896305396288897076),(720,1139508573870653492),(723,1017926228882333748),(725,4169401049957139685398),(736,76168451630362227028426782),(738,235852828254281),(740,103365100068916),(742,732948758678933967724783665156),(745,6490633536406168386434417777876998),(746,1639371844329504812),(747,1139547611096883252),(752,9335137982619367956642),(756,1135039063399170220),(758,1540284404982276118),(759,118211594543127),(760,968389374981496855),(764,139103388934196),(767,99135754459968181027012613),(770,66528037273641),(774,9150409303414319022132),(779,139104395690157),(784,636374026791797746632246788232),(786,7647018130941633363885791708913672),(789,16175128711),(791,3468235600881009205267),(807,6490680590218210865775342847918111),(812,3449161),(813,5192910948732926490505913306120244),(820,101167016222772),(821,117658012811350),(829,13154541620),(832,136354542321692),(834,828762946817654836),(836,132506319167540),(840,435607954930828453738943761955108021256198),(846,1589827299619561545),(848,62870046267194771252543621),(849,1751936540138848260),(851,7139670653093377691281150787502084),(852,6936804515419081547828),(853,1130504672546816052),(854,1823994134176776196),(855,1842008532686258180),(856,950360687451996212),(857,247718872306884616),(858,14430011540),(859,2892105),(861,11843318661460032880688),(862,3579091736498750930966),(863,16711606324),(864,4169401049957139685396),(867,138555175993397),(868,15237479035874883067945),(869,3318031),(871,3481873),(873,111225344864155832655675433),(875,7933036810931808010375),(876,175926021529617),(877,37480722203628425615786028),(882,3514649),(883,16711606425),(884,3416349),(886,3547421),(888,14430101705),(890,3252517),(892,3350821),(894,34155733401252737667211269),(898,270242367599198228),(899,1134989028707213364),(901,3547433),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,206716307038281),(908,2150098843603495085129571208699910),(909,5866771763054439981108),(911,279253417023741974),(914,3547445),(915,31435023117833409453539336),(918,3547447),(920,139104865599608),(921,58492522465415955934092620724577951773),(922,262474118076966323544475885574),(928,3547457),(937,3837359660480806305800),(939,34154847844943360432480276),(942,99136086636478846428848196),(943,14610298737421724516418),(947,127008761372879),(950,15167946885),(952,131951194325124),(957,89464347903039054343880729),(960,3383655),(962,72845344589573134576918664),(966,4612154417530397818888),(971,69517404073944176476626992),(973,3481969),(975,436893145997950996),(977,138555109081141),(980,16710893621),(987,563012083076530217),(996,1135011021490192539),(997,563012083076374557),(1003,2693494877130267500566),(1007,3568500366793346710363912726053465708610904070),(1018,548888),(1024,31433842382078812268707848),(1029,1035942826683719814),(1030,138548934582325),(1046,3800421132487614472212),(1050,31133049917337438513209366),(1051,9298280511169976664088),(1068,1117012568181407864),(1071,132506655056079),(1073,544992731194359816),(1081,10920940892388331790341),(1082,14430101654),(1083,1441220602986995729),(1103,9224335917139552092294),(1109,1387137825308483604),(1113,122060220588185),(1114,544992733543456799),(1120,16175128774),(1132,738676660283441285),(1133,32040297639329678275895302),(1136,11807073769175866900521),(1139,1116972980930379896),(1153,34155954870293305093595158),(1164,53332622671920),(1169,9297870650066969813079),(1171,8276134276314787336632057165553712),(1173,7637744768020833730696),(1177,175925887426591),(1178,1540287703718486089),(1181,139104864895004),(1186,3579060201952221798408),(1187,12618009843414641926169),(1188,118211594543302),(1189,3383639),(1190,31435871731111196889497625),(1191,31133308234815862091358230),(1192,3383607),(1193,2287643984011888607240),(1194,3416445),(1199,1265559328744988697),(1200,3468379729265103708185),(1202,13208904641869636984870),(1206,132506319429828),(1207,16980517052),(1210,8486470657789723353222),(1211,4169450606599229538352),(1213,2072825),(1214,14429905055),(1216,828762947891486870),(1217,828762948696793238),(1220,14942159953224739758086),(1224,62128917020689),(1225,3514721),(1227,4169401061504629309481),(1233,138553499181212),(1238,436889300056219665),(1240,34155954870289455863029782),(1241,262470492037476332793191841836),(1245,7933005284632488460420),(1246,436896997912944662),(1247,1261048030589820950),(1252,3416373),(1254,89464311009554755215458329),(1255,138551150108828),(1256,16980582584),(1257,7647018130941633363885791709044761),(1260,1153045213624918169),(1268,391847256468676633),(1269,1126030763625996447),(1270,227052842434582),(1273,14094508180),(1279,14899929238),(1280,138550679355445),(1281,130856783405215),(1283,138548666081304),(1284,13825712261),(1285,34088887443494),(1286,31435650401713008532832264),(1288,69823804902881143901438114),(1289,1040455223410835663),(1290,15168250020),(1294,53332622893126),(1296,154487222747158),(1297,89464348038143194538647559),(1298,175930249445405),(1300,2150190453584585897409895756611588),(1305,3449129),(1310,139104864895072),(1311,139103389196452),(1312,122609976516767),(1313,544975689837912084),(1314,139104194666718),(1315,3800421130838347161622),(1318,53332622688316),(1319,193521630584905),(1321,436896997308620825),(1323,120410952876103),(1324,138000387637410),(1326,3514697),(1329,34155733401264832295256072),(1330,3547417),(1335,549700692145365843257385468049),(1342,12618036865012607426579),(1343,77380107892385333780930710),(1344,9187302795410364612756),(1347,3837359660480806289416),(1350,99136086640987943144570948),(1351,31434764813864688064708633),(1352,123705259655192),(1357,141303955292272),(1358,391851652166107144),(1361,900819991636017215),(1366,436893145997934600),(1370,3481897),(1372,100615985537171),(1373,9150553435095270719608),(1374,130856582103199),(1375,1261038134985170951),(1376,3449113),(1377,279256163923689480),(1378,69521425950597087591841926),(1384,1153058958661312671),(1385,562984041973194790),(1390,127008760733831),(1392,9298240003512342618217),(1404,8855256897381701705751),(1411,9445818455307559731362),(1413,122060220710935),(1419,9187302795410767290516),(1421,29059702832),(1422,1080973869852729385),(1424,138004548583588),(1425,9445732860525622345887),(1428,8191322758108935544991),(1430,9150296695275450998807),(1434,9261337508718981775522),(1435,140754468716734),(1437,123314603042287727034376258),(1438,1261030437598470149),(1439,193520556793887),(1440,1072087508416986776079123554312),(1441,175929444237353),(1442,1657386792460812336),(1443,326710787595978910934708934924408722735250),(1444,23624147041),(1447,1315079681783144452),(1457,1085491219214360729),(1458,279808000370424893023302664236),(1460,9150553421901131186296),(1461,138553900974133),(1462,124258304163973),(1464,14899929111),(1467,1396149423549374486),(1469,1135029716073283614),(1472,2150116177182228783602249391816713),(1475,16175128742),(1478,99139259480959275338375193),(1479,19949194611138482535448580),(1481,175930249535519),(1482,99135754568056224505602065),(1487,544992731194376212),(1491,1396146123605008409),(1492,9298167939327006572692),(1504,11843278096073809510408),(1505,2535563670948496279326199804018734),(1507,1116978477884440637),(1511,122060220711062),(1512,138553498476640),(1527,2040049),(1531,31433842382079911780335624),(1532,2292169806060729590862042806558728),(1534,8855446076609772716231),(1539,1126021964915531887),(1558,1153058959734988959),(1561,16980582641),(1565,170427993546777),(1574,1747458235386396716),(1575,828762947890700311),(1576,16711950520),(1578,544997683829129289),(1581,13577312604388730871825),(1588,905331286368460871),(1594,1585320400987488287),(1595,15839584420),(1604,77379443638467942919012514),(1605,227054990180374),(1606,53332421566486),(1610,137454457340082),(1614,824256599485046934),(1615,1153054010657595551),(1616,9445732861074572828822),(1619,963860487056572488),(1623,139104932839614),(1629,1153054011597381808),(1631,1153054009651085471),(1633,2040033),(1635,14094540948),(1636,15503794340),(1639,14899929286),(1640,122060220809351),(1645,14899929223),(1646,711652309847171095),(1649,8523395679382683246727),(1651,139104396001444),(1654,14430052500),(1655,14631420101),(1656,122060489285767),(1657,1135039063399170237),(1660,13577312605488242360361),(1661,15680241429891399680048),(1665,206716307120201),(1669,9445872507299181199522),(1670,1396163717401862169),(1679,1441220607818833937),(1681,31133418915280303409061913),(1682,4169432588350818664456),(1685,14906410421715883859997),(1689,139104396042404),(1702,170978085101599),(1703,32989040074774),(1709,309519165997544756919495245870),(1714,1540282755446136851),(1718,89464347903039054343864345),(1719,1035941177416278183),(1722,193520556679241),(1729,193521630584909),(1731,15089828501747556081668),(1738,1819512527802261548),(1744,188029843726358),(1748,105014904504479),(1759,13504412838869617721399),(1765,76171181955672715442585733),(1767,9150301217023463555192),(1769,9150598490336890331256),(1772,1117015316825890936),(1778,4169428084752130891798),(1781,137452846440607),(1782,1117016417612955768),(1792,9297983259302731743356),(1793,74962293160180313788874872),(1799,423386198627786759),(1803,175924880678941),(1811,9445818447060484243615),(1814,77380587624842434270453880),(1816,549700692145365843807275499662),(1823,391843406231576596),(1824,1080990367828746281),(1830,8855473044871222468647),(1832,4169401061504159547433),(1833,139104396042415),(1848,1080990367828877417),(1849,207265525932105),(1850,515044718533180521813973803150),(1856,66528037576777),(1858,62870046294216368882516103),(1864,9150485859658302169097),(1867,3800421132487614603286),(1869,10330568534579856269337),(1870,1153054009650962591),(1873,31435871731111196889522201),(1878,3800421132487614603289),(1879,262470492037476332793191866409),(1882,53332152868895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543380 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c00182ed17a1 0x9cc3fe88bb11de 0xafa03cc0791ce2 0xf446d483ad041e) (w 0x23c2274093848e 0x84c15b89bb0ee2 0xfcc12385150cf6 0x1a7c1ec8645005e)) (q (w 0x1e43788281005f 0x191400c40798c92 0x7ee03c8019848e 0x26464487070841) (w 0x1a7c3228311060e 0x1e4123864903f6 0x192c3d689931692 0x645e841fb9ce2))) (q (q (w 0xba00cc1fb00f2 0x6414086f10c92 0xbe29580148033 0x97c03cc5350692) (w 0x3420fdc0190c8a 0x47c1da420f8806 0x18b416c85dd0b92 0x17ec14684c91406)) (q (w 0x1f941818257002a 0x100c19883ef172a 0x30ec424819701a2 0x1ebc3d6872d14ba) (w 0x8ec46388fb0c96 0x6403c864509ca 0x18428941fb83f6 0x65c01b42479ade)))) (q (q (q (w 0x144c030805904e7 0xf9c2ff4059884a 0x5fc4318625171e 0x29743d78a6509ca) (w 0x190c0fd428d8f5a 0x7ec03c8bd083f7 0xc1c10a41fb8032 0x97a15fc4ab0622)) (q (w 0x333c24f8a450c8a 0xb1e2728019003e 0x20a421f822f0d21 0xc463891f1252) (w 0x190c3d78a650e82 0x14cc09c844100de 0x1eb452e86b507de 0x136c73882bf0c96))) (q (q (w 0x2914322859f0712 0x11246678405093e 0x139400c82c3003e 0x236200cc013058e) (w 0x191407a42bf8432 0x66272801919a2 0x7fa163c7df0d21 0x197464a82bd011a)) (q (w 0x15f43b3858719de 0x64322833f032e 0x3c0fd401989ca 0x11b2046c0130032) (w 0x8f41e340bd817a 0x4c5c3857d061e 0x1394046864503f7 0x167c289408d8032))))) (q (q (q (q (w 0x7fe00984e50d0a 0x5a416c81350429 0xc44183809903fe 0x7e2046c08d0c8a) (w 0x17ec341865f064e 0x1a5c25784e5003e 0x4c08a41f98026 0x6600c808d03f2)) (q (w 0x1fcc046c4b713a5 0x45627288c3116e 0x246a070c0e11651 0xfbc54688c30556) (w 0x16fc667840b080a 0x133c3d68a5d0f4a 0x91432b83ab0032 0x7e600c85bf0c8a))) (q (q (w 0x274c08984b71c99 0x16fc27289bf1486 0x133c3d7870b14ca 0x7e40ba81150032) (w 0x133c2df80030c8a 0x108c12241138032 0x174c14641f98c8a 0x1d042df8a43157e)) (q (w 0x1fc26787af14ca 0x5d408a81ff8032 0x1914174811303f2 0x1eac3cd85bf0006) (w 0x231a089c019099e 0x1e4122892903fe 0x44e00186450226 0x20643a0879b0725)))) (q (q (q (w 0x192c29c87af0f56 0x195c03c8b1d11ee 0x44c47988b711f6 0x39cc26741138032) (w 0x5e20fcc805022b 0xf9c09c85a103fa 0x290c4e9817f020e 0x29943c0892f1236)) (q (w 0x133c3d787a5011a 0x13940fc807f01f6 0x642df83111166 0x1c45a78a22811b) (w 0x1d143a486a30df2 0x3bc12c803107e2 0x2994385817f07ce 0x290c4e987af0962))) (q (q (w 0x1fc07d84cf123e 0x23403c824511d2 0x1c600c84e50b7e 0xdec70b82750511) (w 0x1e6c1ee82250232 0x1e943d587410f02 0x192c30282f70f5e 0x3ec58e88f711e2)) (q (w 0x232447d865708ba 0x44c19c828700e2 0x4c322801909f6 0x1c466880f480e3) (w 0xf1a038c64509ca 0x33bc00a857d0b4e 0x78419781f1018e 0x23600984e50a26)))))) (q (q (q (q (q (w 0xb60f3802d1411 0x5b428982f10119 0x79c01682d919c6 0x14b408f84e50b2e) (w 0x190c038402d8026 0x23629c825c80e3 0x89c40e80bd1a55 0x243417b877b0a72)) (q (w 0x1c2c532874111a2 0x1ff445d8d030f5e 0x24444778b1d011a 0x1c400c80790502) (w 0x2f60a0817e811b 0x236038808d17a1 0x28a402888db02a1 0x21cc077837b0552))) (q (q (w 0x5fc3bd82fd07ba 0x244417b8a431686 0xce4468890d08ba 0x1ebc3858a650e82) (w 0x4c03f81650c96 0x23445987fd17a2 0x1c427d80190c8a 0x1441b888ee80a3)) (q (w 0x1463228071011a 0x97a038c6471051 0x101435a83ef04b2 0x1124322859f0a62) (w 0x6402884e5199e 0x14c425784db0026 0x14d400a401980a2 0x14600c85630aba)))) (q (q (q (w 0x245462a839d125d 0x542aa853f00a2 0x191400c85630aba 0x44e0f78784811b) (w 0x331a046c6430119 0x75208cc4e5025e 0x2342df80190a7e 0x54322811882a3)) (q (w 0x1ff400c85630aba 0x59600c855502a2 0xaa41648a290e69 0xbf41ee887306f6) (w 0x16fc17b8b430ef6 0x190c0eb416d9486 0x50409f816d1222 0x2434521817f01de))) (q (q (w 0x1fc2b3883d11a2 0x1ebc3858a650e82 0x2342df81650c96 0x23600c855502a2) (w 0x146046805109b5 0xadc4dd86d705b1 0xfcc663867b04d6 0x191402885150a6a)) (q (w 0x157400a855509ca 0x6600980190ac6 0x79c3c2840f01d1 0x236264801480a3) (w 0x146181878500a2 0x32405585651c61 0x4c0f3816f0992 0x2d46d480cc8157))))) (q (q (q (q (w 0xa82057c013015e 0x14205ac7410e4a 0xa6442c405183ce 0x85c01188f8819b) (w 0x3be0a08d4e81d3 0x3320a8c8370ca5 0x159c19240cd90be 0x5b6169824c82cb)) (q (w 0x13ac2af80e102f9 0x52070c01303ce 0x2db20bcc4c709a6 0x6d40d5417d8432) (w 0x75e65d873083ab 0x7be29b852d0029 0xdda0fcc5370029 0x4ec03a86ad1b2a))) (q (q (w 0x1e7c05a818103a2 0x1dfc5328741096e 0x87c41340b5949e 0xdf40798b8083a3) (w 0xf7c3cf8181058a 0x4341ed81c50372 0x1bb40e880f38736 0x1dfc3a08a650e4a)) (q (w 0x23e449684b7149e 0x8c49288e51226 0x1e43d141c5900e 0x7f61a4873080f3) (w 0xa7203cc0790389 0x4c52c41c58026 0x85600983ac83ff 0x10e210cc0130799)))) (q (q (q (w 0x4c591421f8026 0x9160098468847b 0x165a12ec0131a15 0x4c508425f8026) (w 0xa1e009859e8503 0x49a146c013071d 0x4c53741278026 0xa7600985e08533)) (q (w 0x36a2150c0130945 0x4c1e242a98026 0xade0098b068557 0xad2162c0131669) (w 0x4c25f42b58026 0x72e00981ca8593 0x16a169c0131c4d 0x4c0aa405b8026))) (q (q (w 0xba6009832682ab 0xda2068c01301a1 0x4c1ad42ed8026 0x8ae009822a85e3) (w 0x1e2009c013041d 0x13c203cc7a30a62 0x353a107c4e50356 0x2fc42384f10bde)) (q (w 0xbf61cd807909ca 0x13944ba81ab0159 0xbf4462807902c6 0x1e8a056c8270f46) (w 0x1e402f80ad0846 0x2b66a7884680f3 0x191c49881fd00f1 0x2b4a03cc7a30a72))))))) (q (q (q (q (q (q (w 0x3ca0b1c229077e 0x2daa079c7250dda 0x25ec03c41fd800a 0xc05a8a0085fb) (w 0x2a342028948816b 0x41c27c83ef19de 0x1ddc32c834d016a 0x2dac2d784e5149e)) (q (w 0x95c002865305fe 0xe5417e8079000a 0xbf450340b585fa 0xa5412240b5816a) (w 0x3904272851e852b 0x1a3403642fd800a 0x1b417e839480db 0xbf40368a0685fb))) (q (q (w 0x1e205ac079016a 0x2d605a83fd00da 0xf8a17ec6c700f1 0x1b417e42ff8aa6) (w 0x1e205ac079016a 0x6aa17ec0b505c2 0x16620b0c24502c2 0x1b40fe80bf0652)) (q (w 0x1b43738a008357 0x2fc42241ab8356 0x1b4497891b02c6 0x6ac37388c3000a) (w 0x2d617e8079016a 0x120c345828b0bd1 0x162c22b8635076e 0x11c04d817d0e3e)))) (q (q (q (w 0x2dec4ff82a10272 0x33b4002882901de 0x1bc4109880d07f2 0x25ec503864712f6) (w 0x231a023c079016a 0x11c323897b06e6 0xf2414b404780f2 0xfe4676821307f6)) (q (w 0x184c2598b648137 0x81c2c585cf0c32 0x6640cd85b1040a 0x27243cd81b90646) (w 0xbdc39c873d0dd2 0x23a4414884911c2 0x2034002891f125e 0x26c4be81070c8e))) (q (q (w 0x19343468ced07f2 0x11c3d4865304a6 0x2d402f8079016a 0x3841848298808f) (w 0x2fbc023409b8abe 0xd8c0f0404780f2 0x3744834079869e 0x2fe48e80b5808e)) (q (w 0x247447c88351275 0x241c40388c50292 0x8c05a80471262 0x1a742b940b58c8e) (w 0x239401e8a4e81c3 0x12dc2c680e90672 0x11c483892d0812 0x2d405f802311f2))))) (q (q (q (q (w 0xf7a01ec043100e 0x3c01e40b58d76 0x1a3c29a8e2c817f 0x20d40a488c5007a) (w 0x11c483880711f2 0x144748403d8f46 0xf40e8405180d2 0x294c423403d923a)) (q (w 0x241c48e8409007a 0x201c489804711f2 0xf6023890701ba 0xf206ec403080d) (w 0x2fc32389310a62 0x34c08e818a807b 0x16dc506409d813a 0x2fe03e84b90812))) (q (q (w 0xcb465f842b0efd 0x24b2069c68f0e62 0x23e41cd80d31322 0x60c39840e98f46) (w 0xedc1c283da81df 0xe6c49684b701de 0x1f8c01e803f0a7e 0x185a01fc8f901d2)) (q (w 0x132406480ef9cea 0x1a3c29a873105a6 0x7a40d8803f0606 0xfe01e80e90fc6) (w 0x216406381a70389 0x7a40c181e103ba 0xfe01f87a281d3 0x1bd4191820b0379)))) (q (q (q (w 0xbcc35687110222 0x359411683bd0772 0x252c0fb83db07be 0x1dcc3a087250dda) (w 0xe6c25b85730efe 0x29341db8cbe8223 0x24b43d1868f0e62 0x239401f8111023b)) (q (w 0x23e4462839b124a 0x36fa01fc047120e 0x1b6c3c782070106 0x264c3698d750e26) (w 0x2d44a88a330f36 0x1cec39e873f01e2 0x2d0c17b85bd0e6e 0x3ba05ac39b096e))) (q (q (w 0xb4c26480c90612 0x34c3f1873103d2 0x24b43d1868f0a6a 0x23942a08545016a) (w 0xe6c0d8803d124a 0x11c48388f9118a 0x394408e40d3807e 0x23e401f80d301df)) (q (w 0xbe40c2403f8736 0x18e417889eb168e 0xf3c1ab8319062e 0xc144c082390482) (w 0x4b420040d382b6 0x8440698dd90172 0xc141c582f1012e 0x195c603409782b6)))))) (q (q (q (q (q (w 0x3c43cd89310da6 0x12dc5a182f70e7a 0x135431089ea8173 0xadc07481ff0166) (w 0x56c0f481e1018e 0x2af2059c091079e 0x6b407580cf0c3e 0x2cc14783090162)) (q (w 0x7a40ee80110122 0x1e2008c3cf02b6 0xc644c18c9d059e 0x784061801105b2) (w 0x26b43f181e907ea 0xf3c0d880b9125a 0xe6c01f809702b6 0x4602388f9007a))) (q (q (w 0x25c008853f01dd 0xe6c47c803d007e 0x241c2a389348023 0x247201fc94b11f2) (w 0x31d43b9803f00c6 0xc1447c892d096e 0x444238089118a 0xfe01e8047120e)) (q (w 0xa742fd861704b9 0x2472031c68f0e62 0xf401f81550686 0x224462854711f2) (w 0x11c4838011108e 0x3541db8a4c807b 0x394449686471262 0x444238547007a)))) (q (q (q (w 0x11c48388f90736 0x10c01187a31276 0x14bc2948e028023 0x10240ca402396c6) (w 0x37b42bd403d8b6e 0x3ca01fc6970a5e 0x293c3bf874114ca 0x1e64af82848087)) (q (w 0x1562044c97b0021 0x1e45034091808e 0x1e60028b6b0812 0x2d204bc2e10021) (w 0x39443cb85410a8a 0x16bc1cd809705ee 0x44002807903fa 0xe5404480910006))) (q (q (w 0x1e60448a010112 0x12dc47489290085 0x2241ca8a070c8e 0x1c400880790dce) (w 0x2241fe40438112 0x22436340438086 0x1562021c0430022 0x1e6008804712f6)) (q (w 0x1cca044c209021d 0x1cfc3bf8caf069a 0x27a43728a65076e 0x150429f839b050a) (w 0x25ec46340918a8a 0x25c0488960812f 0x1932048c0030022 0x4404880979536))))) (q (q (q (q (w 0x2c64bd81508123 0x25ec059c05f1011 0x10c0488011016b 0x4f4353409180f2) (w 0x1ffa05ccd83028e 0xf944b240c780be 0x95412d8b450172 0x1e6c4c983230302)) (q (w 0x1cfc3c089c91582 0x1cdc39c873b0e7a 0x43417b8b430e0a 0x1404b839b0112) (w 0x4405a801106e6 0x191c03c80430122 0x444bd80708087 0xd9400840438086))) (q (q (w 0x10e0088cc30086 0x1fea038c1790151 0x25ec48440798cd6 0x1429c891e8113) (w 0x25e29c80428123 0x24aa054c539125d 0xedc17281df0386 0x249c2b480c903ce)) (q (w 0x1ab4357884906ee 0x1f9453e8947151a 0x1d044a586590f36 0x1a4037807500f6) (w 0x1dfc3b987770ef2 0x293c692809f0922 0x23ec20485af0426 0x25c474892905ae)))) (q (q (q (w 0x4404480430122 0x12a414b407b808e 0xab408383fb0f3e 0x524048c53707f2) (w 0xdcc29c82d7118e 0x10c023808900f6 0x12dc070407b8022 0x4403d80b0816b)) (q (w 0x156204805480f7 0x21240d081e70129 0x10c0088005008e 0x2440214095918e) (w 0x1448f805511f6 0x24600880470112 0x14dc07c81070559 0x5240a180950fca))) (q (q (w 0x247c02a88fb0122 0x2240218005012e 0x56403d80470022 0x2c5a02ac0110086) (w 0x365414d409183ca 0x1dc02086ad1156 0x53c01e814b0002 0x10242d887f505ee)) (q (w 0x2444244001896e 0x4a452388c71362 0x106002891f0812 0x1f940f28923017d) (w 0x446381f51502 0x247c0d880410272 0x20240948929000a 0x405988fa8003)))))))) (q (q (q (q (q (q (q (w 0x1ec02a836d012e 0x11c00880890086 0x4466180430152 0xe2c0b582d88003) (w 0x10e25887528083 0x1cea000c6470001 0x33bc4b640478066 0x2fbc0004055802a)) (q (w 0xb8c48f40018022 0x1ee13288288023 0x110a048c5311211 0xb6204ac17709fa) (w 0x64484409799c6 0x2c613b88c68153 0x12c421e847b0cc9 0xbe29a802e8167))) (q (q (w 0x2402048c09111f9 0xd404840bf8256 0x34e11d8ae0819f 0x339a000c6450001) (w 0x40cb830b08b2 0x4bc1ba816081ab 0x386000836709ca 0x6ca074c0010bad)) (q (w 0x75400083870562 0x13941b3802f0032 0x20ea075c0010076 0x22d410f802f1d3a) (w 0x13bc347804912de 0xc0402f83530b7e 0xd400583610162 0x2e00080eb0076)))) (q (q (q (w 0xd4482811506a5 0xd4180800b0312 0x4075805f0076 0xc2c32988f88017) (w 0x19b42c240498002 0x65c1548dd9166e 0x2472077c0010752 0x240c11084050502)) (q (w 0x5342a383470d7a 0xc4c25b80ef108e 0x231451e80010752 0x28fc02482e1125a) (w 0x153c18a833708b2 0x4bc0cb830b01aa 0x211a024c00100be 0x87c0178eb51d3a))) (q (q (w 0x1834347896f118a 0x356000812f01d2 0xf7470b819d0105 0x15d43bf87410e16) (w 0xf403b8539104e 0x12425b82f7124a 0x354496805f11f2 0x4097860d118a)) (q (w 0x1dfc58d82d480ef 0xbc2ba8dd90c02 0x211c03b891d0a6a 0x12dc30688c501be) (w 0x4bc47c892d05ee 0x3542b6804900be 0x2742024c0010cd6 0x12600080490562))))) (q (q (q (q (w 0x2c02485310041 0x2e000803b01d6 0x33bc0e2800104d9 0xc3c42f837f0642) (w 0x7e201dc0010afa 0x5bc07d80ab0136 0x13a423840498002 0x18ac460833f03f6)) (q (w 0x3fc26740778002 0xb3c460849d00ee 0x2c404818d0022 0x3c47d80a909f6) (w 0x260c3348e008137 0xc7a055c0010622 0x2ac18382591aea 0x3dc53289931092))) (q (q (w 0x102438b87af0f5a 0x26c05880fb0022 0x2024474800f11f6 0x405484fb0016) (w 0x15bc31a82de81ab 0x264c47d8a151a1a 0x1ebc3d6826f0e5a 0x1a7c49785ad0c96)) (q (w 0x2a42b6864901aa 0x40cb800b1012 0x332474088fa81d3 0x13ec0cb80e90022) (w 0x405480d5125e 0x20c05b82a281d3 0xf0c10283bd074e 0x2ddc0138abf0bda)))) (q (q (q (w 0x264c3cd833707ba 0x1cb4532870b1296 0x1eb43d581070e82 0xc345cf87af0f4a) (w 0xbdc13e83910c96 0x52407486050b76 0x24a447486490672 0x24bc054800b1012)) (q (w 0x1702041c00101aa 0x8741308e010442 0x2de0008849040a 0x2e7c43180730171) (w 0xe4405b8335020e 0x2ac183860505ee 0x3dc38589931092 0x34c32587af0f5a))) (q (q (w 0x20c05880fb0622 0x2a427d80d5125e 0x2c49488e91012 0x14cc03d40738002) (w 0x1cb4532894b003a 0x192c3d787a50e82 0x245449488e90b5a 0x2b7401b401d89f6)) (q (w 0x1724165807b8486 0x12242f48cf30566 0x442be8c770642 0x65c04d892f003a) (w 0x13ec039800b1012 0xb22041c0010152 0x42be83f906a2 0x2e44df88fa8173)))))) (q (q (q (q (q (w 0x1ebc532801d0022 0x26c49785bb0c96 0x13ec03981490106 0x7600588090152) (w 0xf6c5cf823f189d 0x67c1c8810705de 0x1ebc3a0830701ca 0x2c407d80d30c96)) (q (w 0x202405484fb003a 0x252041c0010016 0x290c204817f0062 0x1ebc532807f00a6) (w 0x14e32587ad14ba 0x2dc24d82ef0669 0x202409c81430b82 0x41fc83110016))) (q (q (w 0x1a46d0844e812b 0x2d0c1c8809502fe 0x14a4497829105ee 0x14c47d800f07f2) (w 0x2994385894b0106 0x192c3d787a50e82 0x2c407d801101a6 0x245405484fb003a)) (q (w 0x23a4005880900e6 0x23c229401d8002 0x41fc80f5083e 0xd400c87fa80a7) (w 0xcd2039c00b003a 0xa0a041c00109ee 0xc1c04c819f0cd2 0x1842047c0010622)))) (q (q (q (w 0x5742f5859518d2 0x20ec3ec82a90142 0x1ebc3968c3b18b6 0x1eac3cd87a50f02) (w 0xd448285ad0c96 0x178c31a853111fa 0x329c50a85cf0bca 0xd4c00783f9036e)) (q (w 0xd400c8073032e 0x20ea04ac001003a 0x87c3968c3b0202 0x18f438b80830f5e) (w 0x34cc673801b0022 0xd400c81970bb2 0x40398095003a 0x264c52780ce8037))) (q (q (w 0x6c4828d030f5a 0x6400e8035012a 0xc440cb82ec8037 0x8e400080e5060e) (w 0x6c05880e5043e 0x6e000801d0032 0x13942018a41012d 0x13945208cd080e7)) (q (w 0x4091813505b2 0xa7416981248107 0x25bc23c802f137e 0x133c3d78a650d1e) (w 0x1fec00d800f06a6 0x2c00e80350032 0x2cf4175402f8002 0x206c1bd839f077a))))) (q (q (q (q (w 0x14e43028abf07ba 0x29943a088cd05ee 0x1fec2dd864b0f5e 0xbc48280bf006a) (w 0x7401a800b0036 0x89414440958032 0x14e440d8e1704ea 0xbdc30283dd06f6)) (q (w 0x1e043d78741119a 0x195c2dd864b0f4a 0x2c407d8011006a 0x6c0178905012a) (w 0x6405f801d006a 0xd400c80910002 0x40d24011803a 0x107c1af84528033))) (q (q (w 0x6e00083f901ea 0x13945f7851f125d 0x16dc16b800b1012 0x1448f801b11f6) (w 0x7600889310032 0x440058019100d 0x64115892c805f 0x4d42a640358002)) (q (w 0x41078b690123 0x30ec2e2872a812b 0x25c04a8846812f 0x23e404788c50c12) (w 0xbc00c8053006a 0x6451e8011003a 0x1b2017c01d0022 0x2c40380359866)))) (q (q (q (w 0x72029c01d0022 0x2fda036c0010456 0x8a45fc8a630be2 0x12dc2de82f700fe) (w 0x35b42e28708811f 0x2562de82f7040a 0x14fc09c82dd0a25 0xcd41c88e510fae)) (q (w 0xc442d08219012a 0x45c083808f118a 0x1c47c84e5123a 0x256000865705ee) (w 0x8142148b0b1001 0x26600083370d52 0x26e3eb81651659 0x41c04c8391043e))) (q (q (w 0x9f45fc853f0d82 0x12dc04a80fb118a 0x1b449682f70b7a 0x1fc00e800b0ada) (w 0xbc008800711f2 0x4451e800100a6 0x7600e8035003a 0x25bc0eb838d05d1)) (q (w 0xbe00085d90d1e 0xfbc52786b70eb9 0x87a01ac4b709f2 0xcd451f88591bd6) (w 0xd431f863b09ce 0x432b800711f2 0x23141838040806b 0x41c09181350242))))))) (q (q (q (q (q (q (w 0x2d42a38847006a 0xbc49684b7032e 0xd6000800711f2 0x87c0e283130669) (w 0x4846ec8107064a 0x23142fc80df108e 0x24742be80fb147e 0xbc49684b7006a)) (q (w 0x201c00388f90ada 0x24c400e89070016 0x28f40008011032e 0x2472017c0111262) (w 0x231410f8ead1ca6 0x1c47c806312de 0x102469240358002 0x16aa020c07f0b7a))) (q (q (w 0x3ec46280538292 0xd44968041123a 0x2c403800711f2 0x44498801d120e) (w 0x24c451e8001005e 0xbe00c80118022 0x1a4c47d83af07c1 0x440448005001e)) (q (w 0xbc0058809003a 0x268c23f40358002 0x13e4202826b05de 0xd44463863b1d46) (w 0x23ec1fc82c90d7e 0x22400588091986 0x247c49785b1003a 0x40178011000a)))) (q (q (q (w 0xccc055884880c7 0xd403183e11a46 0x2c404801d0112 0x44002891f05ae) (w 0x42005c001005e 0x33c2005c00b12f6 0x46c00a82d90a2e 0x65c18580e106ce)) (q (w 0x4600081190002 0x402d86890769 0x9e40308190803b 0x100c15782d90116) (w 0x46c1d98313076a 0xcdc35883150a66 0x2c331812f0616 0x2a017c001032e))) (q (q (w 0x438d40358c86 0x410e88d880b7 0x31dc1aa858680c3 0x40cb800b0cc6) (w 0x49c6f581ee80c7 0x1b6000812f0d56 0x1f8c6e781e90139 0xabc15d82fb0102)) (q (w 0x1b441383b501e2 0x24b406f84b7108e 0xc4c00e803511f2 0x116419b83010042) (w 0x44017830b0a06 0x4bc0058663032e 0x232008c00100be 0xb6404281cb0226))))) (q (q (q (q (w 0x97c12580e700b6 0x429681e5025e 0xbe2018dca803b 0x19e408182bd1929) (w 0x4cc1fa81db05b2 0x180450180c9025e 0x6d428640858002 0x139408c83670702)) (q (w 0x82044c00100f2 0x209a045c4fb1d6a 0xfc299892d0696 0xefc0d486d90fc6) (w 0xf201fc00b0116 0x22e25c807d05ea 0x1b22046c2291415 0x26ca04ac4090b6e))) (q (q (w 0x1ed43a88e170166 0xef41dc80950e6e 0x287404f8545011a 0x1f8c00e88270746) (w 0xc2db84090116 0x1db200ec9250672 0x2ea2046c001043a 0x2346e788e700b6)) (q (w 0xb3c44f846b0c6e 0x15f4460862b03b2 0x2c331801d123a 0x211c47c812f0672) (w 0x17c27d8021007e 0x2ff4033401d8002 0x934742853700cf 0x84a04acca1015e)))) (q (q (q (w 0x16c16c80950ad2 0x1f8c03480611b9e 0xce42c6808b007a 0x794331869f025e) (w 0x23e425b80f1104e 0x2c27d802100be 0xf6000892d05ee 0x15a430083590cb5)) (q (w 0xf448e81ef08c6 0xbdc25b80f1104e 0x8400e869f125a 0x23e4097800b0cc6) (w 0xfc42384fb00be 0x1f45e0401d8002 0x8617b85bd1a3e 0x373c0c3821d005d))) (q (q (w 0x2764253867d03da 0x1f8c6e981930192 0x1634114842f0042 0x17c47c800b0cc6) (w 0x209c011892d0aa2 0x14bc42c85330526 0xbe0008529025e 0x30416686cb0f25)) (q (w 0x1b3c3cd80d919f2 0x8439e82270446 0x16f468f84bb00fa 0x123c350403d85ee) (w 0x27640428dcf0102 0xf43f18dd30192 0xa4c017891d0afa 0x24b42488533104e)))))) (q (q (q (q (q (w 0x8c0f5855110b2 0x211c00e85290a5e 0x23e404484fb007e 0x198c02f8011006a) (w 0x2c06d80010016 0xaf409183148023 0x8e31e8688803b 0x2dc2017c0010121)) (q (w 0x40cb83310702 0x239c02c8246807b 0x3415f827301da 0x9c034806f1d22) (w 0xce4001817f02f6 0x139400388f90022 0x9ac1b782e90076 0x40cb8035104e))) (q (q (w 0x15241178bc2807f 0xc5d38933167e 0x216203ecd750672 0x4c29688e700b2) (w 0x1dfc03e8847023e 0x1b9453289510e7e 0xf4134803f0dba 0x209c135836f05d2)) (q (w 0x1c27288f9124a 0xcc41c0803b123a 0x440058035032e 0xa940dd403d8002) (w 0x28941db8d9503c6 0xe8c3a086ed07b6 0xcd43e481e2807f 0x161414f863d0552)))) (q (q (q (w 0x35d433285cf0baa 0x20c01f877f0f7e 0x11b40f880d10f16 0x5040a28513108e) (w 0xc33181390276 0x139447c89250672 0xcc41c0803b000e 0xe8c0d88011032e)) (q (w 0x2c01a892d007a 0x35345d3403f8002 0x9444e785c880b3 0x2da4289806511ce) (w 0x88402c88470026 0x139400883390cc6 0x65c19883810076 0x2c1d181b1006a))) (q (q (w 0xc0c13940138002 0xee00080691d22 0x4c01d803f02fd 0xd4003892d007a) (w 0xb02009c0010022 0xf6c6ba83b9077a 0x255439f877f0cca 0x1b7c3728a650466)) (q (w 0x2c01e83a30026 0xd4496800711f2 0x4e01a89130002 0xe4453f81e70405) (w 0x5c31c83350052 0x211c2b3831b080a 0x440cb81390282 0x182400586630d3e))))) (q (q (q (q (w 0x23e4009821704d6 0x5e0008035000e 0x2da4061809303c1 0x25c423856703ce) (w 0x3415f80ed11ce 0x9c034806f1d22 0xce4001817f02f6 0x5c00388f90c12)) (q (w 0x244c0098011104e 0x293a00bc001006a 0x23e400b8a650efe 0xd40098913000e) (w 0xf4c19e40178002 0x33bc13f85e900e6 0x18c19084890b92 0x198c2be8c770ece))) (q (q (w 0xf600081970016 0x1d045328231058d 0x35c2ba83bd0efe 0x1a7c01e891d002e) (w 0x249419c80030cc6 0x12dc00586090022 0x244c00388f90026 0x802009c001006a)) (q (w 0x2b200bc91d1426 0xe8c161813916d2 0x14cc413802f0016 0x4e01a89070026) (w 0x18bc70780750019 0xc2a389451c7e 0x2a72006c0010672 0x14b4006884700a2)))) (q (q (q (w 0x244c47c8149104e 0x10c11989b2801b 0x884117803b02fe 0x249419c8003129a) (w 0x5244de8c8d04d2 0x199201dc8f90812 0x1d044aa806b054e 0x15d4078877f0eea)) (q (w 0x9c0bd843b0212 0x9a419c800302fe 0xb42013c3a30292 0x25543bf86651aea) (w 0x9c36f8a650466 0x102400683a30076 0xc4968077123a 0x26f464689250672))) (q (q (w 0x4400981490016 0xd4489800711f2 0x35d4015400d8002 0x240c64587510ee6) (w 0xc10b891d0812 0x9e25b89250672 0x1724159807b11cd 0x18c19084890bd2)) (q (w 0x9c2be8c77067e 0x2c331800d0c12 0x4c0a488f9032e 0xd44898011000e) (w 0x400e400d8002 0xefc1f68846803b 0x2f1c07e4027876e 0xcc401381490a66))))))))) (q (q (q (q (q (q (q (w 0xd400981970016 0x9e000800d0022 0x3601a86810019 0x20b44c483a50e29) (w 0x8bc006824912aa 0x24742088409129a 0x249419c8003042e 0x9a4496800711f2)) (q (w 0x5240058035004e 0x3600080110026 0x12ec17d85eb19f5 0x5fc3f185a90dc6) (w 0xdc034808700ba 0x172415982cb0486 0xc842e784890bd2 0x342be8c7700c6))) (q (q (w 0x23e40cb800b0cc6 0x4c00880070292 0x401a8027125a 0x247442f81ee801b) (w 0x1d645c685128027 0x2fdc5478b410272 0xb43f184b905ea 0x16dc35988470ace)) (q (w 0x3447c807f0452 0x14cc489800709ca 0x4c00080350022 0x4e01a8827006a) (w 0x2641c8809b0429 0x9f429f808f123a 0x5d419c82f717f2 0x4413584e500fe)))) (q (q (q (w 0x24b425b800d0b7a 0x244c00388f90026 0x401a88270a66 0x1b742368d2a8027) (w 0x4ec19c80030e6e 0xc6c20286c9028a 0x3132013c5b70272 0x1dfc0d186651aea)) (q (w 0x1b7c532823312aa 0x211c013817f12a6 0x1fc49283a30d66 0x4c005822911f2) (w 0x3401a80070022 0x1bdc2e640278002 0x103401889890e16 0x34945568a870efe))) (q (q (w 0x16dc01384b7149e 0x1fc19c80030452 0xd4003800d11f2 0x4e00080130022) (w 0x76432e855d0d15 0x211a013c0cd0bea 0x5fc05e81390636 0x34943bf840514ca)) (q (w 0x9c49685bd149e 0x1fc19c8013123a 0x44006800711f2 0x4e0008035120e) (w 0x2734102827d0039 0xedc1a28729156a 0x8a40ba8339004a 0x24b41df8236804b))))) (q (q (q (q (w 0x2da40b98847004a 0xb0c224801f0272 0x440ba83390b1a 0x139400388f9001a) (w 0x241c0098913005e 0x244c00b8001006a 0xd448384e50026 0xb142c0862c8027)) (q (w 0x11c444f801d0cf6 0x23040ec827d0176 0xc3c2fb808d0c56 0x3ab448e857d0672) (w 0x14b400a88f9001a 0x5d400984fb0a6e 0x401a80070022 0x5c029892c802f))) (q (q (w 0x23e400680110026 0x8340008035000e 0xe0c44f4017806a 0x23040ec827d050e) (w 0x13ec0ba83390c56 0x440098ead123a 0xd400388f9001a 0x24b200fc001002e)) (q (w 0x5c413801f038e 0x1c47c80130292 0x44005800d006a 0xaac262400d8002) (w 0x8fc183827b039a 0x5c416c40118002 0x4e161802f02d2 0x5e00083110761)))) (q (q (q (w 0x34462812f0c19 0x7e0008035100e 0x74334801111cd 0xc440cb830701ca) (w 0x401a800d118a 0x132406582708023 0x70200ec1ef0392 0xd7408282db037e)) (q (w 0x7455d88e7014e 0x26b43f182b5018a 0xcd40e283910bfa 0x440ba88f906de) (w 0x1c00f80131226 0x9ac18880290432 0x40068035118a 0x2e4c757864e803b))) (q (q (w 0x1cf46ba8b3f0a92 0x98c3848ab51326 0x87455d835d0442 0x2394492801d040a) (w 0x23e400885b700fe 0x1c00f80fb123a 0x86400580131226 0x231413583110052)) (q (w 0x76000800d006a 0x1f8c20284b90ea5 0x211c0b780490636 0x442db807f003a) (w 0x7c07d891d11f2 0x23140098913000e 0x760008035001a 0x14fc0af87191231)))))) (q (q (q (q (q (w 0xed40518379179e 0x5c402583110432 0x295c42c40258002 0x12a426484d50ea6) (w 0x9418482b900ae 0x1fc472892502e2 0x964d687e3104e 0xb9c013c77f0215)) (q (w 0x26fc3eb8a650466 0xed41ae83790272 0x418886630432 0x202c2318e748057) (w 0x14fc2898ac503e2 0xc441ae83b7149a 0xbc55d402d8002 0x93c0158309005a))) (q (q (w 0x249433189cf004a 0x3ec48e85b711ca 0xe8c4d687e309ca 0x4447c800b104e) (w 0x73c0f980071226 0xd44628013003a 0x400f8175001a 0xf041dd8026804b)) (q (w 0x6045618a650466 0x9419a40278746 0x209c01381070622 0x23140098913003a) (w 0x7c008807f001a 0x2494472800711f2 0x96000800b006a 0x35d459f854905a1)))) (q (q (q (w 0x1c244aa89930cca 0xd7411082630e06 0x8743c682191576 0x239401282050436) (w 0x442db807f0622 0x7c07d891d11f2 0x7441383a3000e 0x4c489800b125a)) (q (w 0x401a800d118a 0x28c4d1842c804b 0x198c0b783cf0636 0xc4407d80070016) (w 0x3401a88c50026 0x9442340278002 0x241c496801d004e 0x4fc5c7401d806a))) (q (q (w 0x8d442385ab0002 0x12dc34f86fd01e2 0x7430482f7022e 0x44472800b0cc6) (w 0x244c07d891d11f2 0x3446289070026 0x401a8007003e 0x37ac06e88e68027)) (q (w 0x2ae41468859002e 0x9ac01485370a5a 0xd446283cf0622 0x199200bc001001a) (w 0x1b7c119895505a2 0x5c41383a30012 0x1d7c4a288470c12 0x1024021809f08c2))))) (q (q (q (q (w 0x2c027892511ca 0x1fc07d891d0b6e 0x23e4009801f0022 0x3401a88c5000e) (w 0x361c39340098002 0xbdc08b84b70dfa 0x10c2308009125a 0x2394492809f009e)) (q (w 0x7c00885b700fe 0x1c47c80130812 0xd446280fb123a 0x834004c001001a) (w 0x11c43b4017806a 0xa200ec5b705ea 0x3a6a012c00104d6 0x9e20481431442))) (q (q (w 0xf3c59083ff07d9 0x1774013884715a2 0x99c34b82b70436 0x102400f801100fe) (w 0x247400388f90026 0x244c00688c501f6 0x2600080350012 0x1cec1d08017104d)) (q (w 0x2449682f70066 0x442db88e50016 0x231407d891d11f2 0xd40038013001a) (w 0x1fe2003c001003e 0x4003800987aa 0x9fc66d400d8036 0x40ab811905b2)))) (q (q (q (w 0xdac08f83988023 0x21d466d813905b2 0x6429b81ef04fe 0xbc00d8011100a) (w 0x265a009c001000e 0x1f9c15083a30a7e 0x4c27286631752 0x1ffc3fe8805096e)) (q (w 0x2c12b80110fe6 0x6400d802f000a 0x360038bef001a 0x20143f483bf06d5) (w 0x55c02287f30ffe 0xbfc09c8cdb05b2 0x2fbc006804d0586 0x1e4017801b0032))) (q (q (w 0x360038649000a 0x408f829503dd 0x4e5f780068023 0x2a8c41c814106d5) (w 0x441508ba8802f 0x95c00b80118ace 0x1394002866311ee 0x95c0088844802f)) (q (w 0x1394002808f0d66 0x1d5a008c07f0452 0xbdc12b8ba9020e 0x5c00889110262) (w 0x192400286630452 0x242a008c4e502ea 0x3904478891b0a3e 0x22ec28f88c2802f))))))) (q (q (q (q (q (w 0x139400b8011116e 0x4c66180051c82 0x2c00d8019005e 0x640034011800e) (w 0x162c2e787ca802f 0x9ac195881b0033 0xb241a8863b13e6 0x2c33183f90ca6)) (q (w 0x6e0008905000e 0x2fdc37e840d171d 0x12dc08b8a6301e2 0x2c00d88ed00fe) (w 0x23fc48285b105ee 0x6e0008007000a 0x4c00d8cc311f9 0x22e400180170452))) (q (q (w 0x14006801111fe 0x8c012400d800e 0x18d402a40118002 0x4414682d3185a) (w 0x400386930a5a 0x18cc2548a868023 0x1774052830907de 0x14a4148401b8002)) (q (w 0x7e00083f90592 0x23c40e38533103d 0x1f9a011c90b003e 0x27cc135832b0032) (w 0xb2440283510c76 0x198c02f83f90ca6 0x6600080070016 0x253a004c0010011)))) (q (q (q (w 0x64c57c88450a8e 0x298a012c0010fc2 0xac401280df035e 0x404584090452) (w 0x38c0b68066804f 0x192400280af1256 0xb6406481e70ad2 0x298c02d806900c2)) (q (w 0x5440287c319ba 0x9ac29b852d004e 0x10242b682290362 0x2474b81390116) (w 0x1c00b80130032 0x298a00ac001001a 0xac40c8802500d2 0x22c2048229025e))) (q (q (w 0x15e43f340258002 0x4e400a8025100a 0x2c00c80091d2e 0x4c00b8007001a) (w 0x19242138a908013 0x162400340158002 0x1c43f440198002 0xe8c01081670f86)) (q (w 0x1a540e985330fce 0x7c00a8019100a 0x2c114800906da 0x5c00684fb000e) (w 0x54c01c40098026 0x207c0f2806d031e 0x37c25b883f01e2 0xac417b8c51026e))))) (q (q (q (q (w 0x1ffc48d88f1025e 0x2c0098009018e 0x5c0068007000a 0x41c3cf40098002) (w 0x12a41a8863b13e6 0x2c33183f90592 0xe5c59d40158002 0xef46ad87b712ee)) (q (w 0x23cc17b8de506d6 0x9a400a8e4111ee 0x14001800b191a 0x3ab40098149000e) (w 0x6600680170012 0xb644d1840508fd 0x27cc2658ea304d6 0xd44488863b0b62))) (q (q (w 0xfe4164801f0cf6 0x86000800b0cc6 0x20641d089ed0e6d 0x8447b88ef0a66) (w 0x4c0a4800b0032 0x8a400680091d5a 0x16ac4784019802e 0x340048149002a)) (q (w 0x1400c891b002e 0x5240118013000e 0x246c00b800d0012 0x4c00380050032) (w 0xf543f940098016 0x4e0048001000e 0x1f4464f801b0479 0x204c50e801d0a7e)))) (q (q (q (w 0x22ec69188330022 0x10242db8cc30d26 0x2c00788b700fe 0x22f400b800d0006) (w 0x4c00380050012 0x204c13589f2801f 0x12a41a880f10c76 0x198c45b83f90592)) (q (w 0x3c46182f70016 0x10400080170012 0x1445e8017001a 0x3c4618013000e) (w 0xe841e540118012 0x7c45b80330e76 0xbdc2d880111176 0x22f4009800f1186))) (q (w 0x1400580170012 0xe0068003000e 0x400186bf000d 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h96 h106 h108 h110 h114 h116 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543380 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3934,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z873 65) 85),(R u106 Z1756 106),(R u127 Z2849 127)⟩,⟨⟨Z163,Z4017,Z163,Z163⟩,(R Z1040 u116 116),(R u110 (R u101 Z1933 101) 110),(R u127 Z3252 127)⟩,⟨⟨(R u65 Z449 65),Z4127,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3508⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u85 Z1481 85),(R u114 Z2586 114),Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1801,Z2894⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z3317⟩,⟨⟨(R u106 Z492 106),Z4154,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1305,(R u101 Z2316 101),Z3568⟩,⟨Z648,(R u32 Z1515 32),Z2639,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R Z1842 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z326 u5 5),Z4060,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,Z2043,Z3352⟩,⟨Z518,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2383,Z3619⟩,⟨Z705,(R u32 Z1561 32),Z2700,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3994,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121)⟩,⟨⟨Z400,Z4095,Z400,Z400⟩,(R u85 Z1171 85),Z2062,Z3434⟩,⟨Z547,Z1423,(R u127 Z2424 127),Z3668⟩,⟨Z775,Z1659,Z2794,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3938,(R u1 Z11 1),(R u1 Z11 1)⟩,Z897,Z1773,Z2859⟩,⟨⟨Z174,Z4022,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z460,Z4131,Z460,Z460⟩,Z1224,Z2209,Z3514⟩,⟨Z603,(R u85 Z1488 85),(R (R u114 Z2592 114) u122 122),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,Z1811,(R Z2906 u116 116)⟩,⟨⟨Z247,Z4044,Z247,Z247⟩,(R u21 Z1081 21),Z2011,Z3322⟩,⟨⟨(R u106 Z498 106),Z4158,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1325,(R u110 (R u106 Z2356 106) 110),Z3577⟩,⟨(R Z666 u69 69),Z1532,(R (R Z2645 u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,Z982,Z1848,Z3052⟩,⟨⟨Z335,Z4079,Z335,Z335⟩,(R u21 Z1140 21),Z2047,Z3378⟩,⟨Z522,Z1369,Z2391,Z3641⟩,⟨(R u110 Z713 110),(R u127 Z1595 127),(R u101 (R u85 Z2742 85) 101),Z3898⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z1016,(R u101 Z1894 101),Z3188⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,Z1189,(R u121 (R u106 Z2100 106) 121),Z3452⟩,⟨Z554,Z1430,(R u127 Z2428 127),Z3719⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),Z2803,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1785,(R Z2880 u64 64)⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,(R u85 Z1064 85),Z1958,(R u127 Z3293 127)⟩,⟨⟨Z476,Z4137,Z476,Z476⟩,(R u121 Z1265 121),(R (R Z2221 u108 108) u123 123),Z3521⟩,⟨(R Z615 u108 108),Z1500,Z2604,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z1817,(R Z2910 u116 116)⟩,⟨⟨Z285,Z4048,Z285,Z285⟩,(R u85 Z1105 85),Z2022,Z3328⟩,⟨⟨(R u106 Z503 106),Z4165,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1337 u122 122),(R u110 (R u106 Z2367 106) 110),Z3610⟩,⟨Z671,Z1545,Z2654,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,(R Z1867 u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z346,Z4085,Z346,Z346⟩,(R u21 Z1145 21),Z2051,Z3399⟩,⟨Z538,Z1381,Z2412,Z3652⟩,⟨Z740,(R u127 Z1599 127),Z2767,Z3902⟩⟩,⟨⟨⟨Z151,Z4007,Z151,Z151⟩,Z1023,(R u101 (R Z1904 u69 69) 101),(R u110 Z3204 110)⟩,⟨⟨(R u1 Z411 1),Z4107,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1196 32),(R u110 (R u106 Z2148 106) 110),Z3467⟩,⟨Z558,Z1440,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3756⟩,⟨Z821,(R (R Z1737 u42 42) u50 50),(R Z2830 u63 63),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z925 114),Z1797,(R Z2885 u64 64)⟩,⟨⟨Z182,Z4032,Z182,Z182⟩,(R u85 Z1069 85),(R u101 Z1987 101),Z3301⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,(R u121 Z1277 121),(R u110 (R u101 Z2307 101) 110),Z3546⟩,⟨Z621,(R u32 Z1511 32),(R (R Z2618 u49 49) u59 59),Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z967,Z1834,(R u121 Z2941 121)⟩,⟨⟨Z292,Z4055,Z292,Z292⟩,(R u85 Z1110 85),Z2029,Z3337⟩,⟨Z512,Z1341,(R u110 (R u106 Z2374 106) 110),Z3615⟩,⟨(R (R Z694 u16 16) u46 46),(R u32 Z1554 32),Z2664,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,Z999,(R u37 Z1873 37),(R u121 Z3137 121)⟩,⟨⟨(R Z378 u16 16),Z4091,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1166 85),Z2056,Z3418⟩,⟨Z543,(R Z1391 u123 123),Z2417,Z3660⟩,⟨Z771,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2790 114),Z3908⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,Z1036,(R u37 Z1909 37),(R u127 Z3241 127)⟩,⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1201,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3496⟩,⟨(R (R Z586 u16 16) u28 28),Z1447,(R u110 Z2477 110),Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 (R u106 Z1752 106) 114),Z2839,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z875 65) 85),(R u114 (R u106 Z1758 106) 114),(R u127 Z2850 127)⟩,⟨⟨Z164,Z4018,Z164,Z164⟩,(R Z1041 u116 116),(R u101 Z1934 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3509⟩,⟨Z594,(R u85 Z1482 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3789⟩⟩,⟨⟨⟨Z35,Z3956,Z35,Z35⟩,Z941,Z1808,Z2899⟩,⟨⟨Z187,Z4040,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z3318⟩,⟨⟨(R u106 Z495 106),Z4155,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2317 101),Z3569⟩,⟨Z656,(R u32 Z1516 32),(R (R Z2641 u116 116) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R Z1843 u44 44),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z331,Z4061,Z331,Z331⟩,(R u21 Z1130 21),Z2044,Z3353⟩,⟨Z519,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2386,Z3620⟩,⟨(R u110 Z706 110),(R Z1579 u63 63),(R u37 (R u21 Z2710 21) 37),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1013 u28 28),(R u101 Z1889 101),Z3158⟩,⟨⟨Z401,Z4096,Z401,Z401⟩,Z1180,Z2063,Z3436⟩,⟨Z548,Z1424,(R u127 Z2425 127),Z3670⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3940,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z906 u50 50),Z1774,Z2869⟩,⟨⟨Z175,Z4024,Z175,Z175⟩,(R u85 Z1060 85),(R u110 (R u101 Z1939 101) 110),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z470,Z4134,Z470,Z470⟩,Z1227,(R (R Z2217 u108 108) u123 123),Z3515⟩,⟨Z612,(R u85 Z1490 85),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3961,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,Z1813,(R Z2907 u116 116)⟩,⟨⟨(R Z268 u5 5),Z4045,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1085 21),Z2016,Z3323⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,Z1328,(R u110 (R u106 Z2361 106) 110),Z3578⟩,⟨(R Z668 u69 69),Z1533,(R Z2646 u123 123),Z3862⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z983,Z1851,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z336,Z4080,Z336,Z336⟩,(R u21 Z1141 21),Z2048,Z3388⟩,⟨Z528,Z1370,Z2395,Z3645⟩,⟨(R u110 Z715 110),Z1596,(R u101 (R u85 Z2745 85) 101),Z3899⟩⟩,⟨⟨⟨Z146,Z4003,Z146,Z146⟩,Z1017,(R u101 Z1895 101),(R u110 Z3198 110)⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R u32 Z1190 32),(R u121 Z2102 121),Z3456⟩,⟨Z555,Z1434,Z2430,Z3721⟩,⟨Z810,(R u101 (R u65 Z1703 65) 101),Z2806,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z922 114),Z1787,(R Z2881 u64 64)⟩,⟨⟨Z179,Z4029,Z179,Z179⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R u127 Z3295 127)⟩,⟨⟨(R Z481 u42 42),Z4138,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1268 121),(R Z2222 u123 123),Z3522⟩,⟨(R Z616 u108 108),(R u32 Z1501 32),Z2613,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z957,Z1818,(R Z2911 u116 116)⟩,⟨⟨Z286,Z4051,Z286,Z286⟩,(R u85 Z1106 85),Z2025,Z3331⟩,⟨(R u106 Z504 106),(R Z1338 u122 122),(R u110 (R u106 Z2368 106) 110),Z3612⟩,⟨Z688,(R Z1547 u96 96),Z2655,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R (R Z1868 u108 108) u116 116),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,(R u85 Z1156 85),Z2052,Z3412⟩,⟨Z539,Z1384,Z2413,Z3654⟩,⟨(R Z747 u16 16),(R Z1600 u96 96),Z2768,Z3904⟩⟩,⟨⟨⟨Z155,Z4008,Z155,Z155⟩,Z1026,Z1905,(R Z3206 u122 122)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1197 32),(R u110 (R u106 Z2150 106) 110),Z3488⟩,⟨Z559,(R Z1441 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3758⟩,⟨(R Z826 u96 96),(R u106 Z1749 106),(R Z2832 u63 63),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z927 114),Z1798,Z2887⟩,⟨⟨Z183,Z4034,Z183,Z183⟩,(R u85 Z1073 85),(R u101 Z1988 101),Z3302⟩,⟨⟨Z488,Z4150,Z488,Z488⟩,(R u121 Z1280 121),(R u110 (R u101 Z2310 101) 110),Z3550⟩,⟨Z622,(R u32 Z1512 32),(R Z2619 u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,Z1837,(R u121 Z2942 121)⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),Z2030,Z3339⟩,⟨Z515,Z1358,(R u110 Z2375 110),Z3616⟩,⟨(R (R Z695 u16 16) u46 46),(R u32 Z1556 32),Z2665,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1005,(R u37 Z1874 37),(R u121 Z3138 121)⟩,⟨⟨(R Z379 u16 16),Z4092,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1167 85),Z2057,Z3427⟩,⟨Z544,(R Z1392 u123 123),(R u127 Z2418 127),Z3661⟩,⟨Z772,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u114 Z2791 114),Z3909⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,(R Z1037 u116 116),(R u37 Z1911 37),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1202 32),Z2170,Z3500⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u21 Z1449 21),(R Z2486 u108 108),Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1753 106),(R u127 Z2840 127),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3936,(R u1 Z9 1),(R u1 Z9 1)⟩,Z883,Z1765,(R u127 Z2852 127)⟩,⟨⟨Z172,Z4020,Z172,Z172⟩,(R u21 Z1044 21),(R u101 Z1935 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1220,(R (R Z2195 u44 44) u59 59),Z3510⟩,⟨Z597,(R u85 Z1484 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3791⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3957,(R u1 Z36 1),(R u1 Z36 1)⟩,Z943,Z1809,Z2900⟩,⟨⟨Z188,Z4041,Z188,Z188⟩,(R u21 Z1079 21),(R u101 Z2000 101),Z3319⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1316,(R u101 Z2320 101),Z3570⟩,⟨Z657,Z1520,(R (R Z2642 u116 116) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3977,(R u65 Z70 65),(R u65 Z70 65)⟩,Z979,(R Z1844 u44 44),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,(R u21 Z1131 21),Z2045,Z3359⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),Z2387,Z3632⟩,⟨(R u110 Z707 110),Z1591,(R u37 (R u21 Z2716 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1014 u28 28),(R u101 Z1890 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z402,Z4097,Z402,Z402⟩,Z1182,(R u121 (R u106 Z2093 106) 121),Z3437⟩,⟨Z550,Z1428,Z2426,Z3675⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z908 u50 50),Z1775,Z2875⟩,⟨⟨Z176,Z4025,Z176,Z176⟩,(R u85 Z1061 85),(R u110 (R u101 Z1940 101) 110),(R u127 Z3291 127)⟩,⟨⟨Z471,Z4135,Z471,Z471⟩,(R Z1229 u96 96),(R (R Z2219 u108 108) u123 123),Z3517⟩,⟨(R Z613 u108 108),(R u85 Z1493 85),Z2594,Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3962,(R u1 Z41 1),(R u1 Z41 1)⟩,Z953,Z1814,(R Z2908 u116 116)⟩,⟨⟨(R Z270 u5 5),Z4046,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),Z2019,Z3325⟩,⟨⟨(R u106 Z500 106),Z4162,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1331,(R u110 (R u106 Z2362 106) 110),Z3579⟩,⟨(R Z669 u69 69),Z1543,Z2652,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3982,(R u1 Z89 1),(R u1 Z89 1)⟩,Z984,(R (R Z1865 u108 108) u116 116),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,(R u21 Z1142 21),Z2049,Z3394⟩,⟨Z531,Z1372,Z2409,Z3649⟩,⟨(R u110 Z717 110),(R u127 Z1597 127),(R u101 (R u85 Z2746 85) 101),Z3900⟩⟩,⟨⟨⟨Z149,Z4004,Z149,Z149⟩,Z1018,(R u101 Z1896 101),Z3199⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,(R u32 Z1191 32),(R u121 Z2106 121),Z3458⟩,⟨Z556,Z1435,Z2435,Z3722⟩,⟨Z812,(R u101 (R u65 Z1704 65) 101),Z2812,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,Z1788,(R Z2883 u64 64)⟩,⟨⟨Z180,Z4030,Z180,Z180⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u127 Z3296 127)⟩,⟨⟨(R Z483 u42 42),Z4139,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u121 Z1271 121),Z2276,Z3524⟩,⟨(R Z617 u108 108),(R u32 Z1503 32),(R (R Z2615 u49 49) u59 59),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3967,(R u65 Z62 65),(R u65 Z62 65)⟩,Z959,Z1819,(R u121 Z2939 121)⟩,⟨⟨Z287,Z4052,Z287,Z287⟩,(R u85 Z1107 85),Z2026,Z3333⟩,⟨(R u106 Z505 106),(R Z1339 u122 122),(R u110 (R u106 Z2372 106) 110),Z3613⟩,⟨(R Z692 u16 16),(R Z1550 u96 96),Z2656,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,(R (R Z1869 u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z363,Z4089,Z363,Z363⟩,(R u85 Z1157 85),Z2053,Z3415⟩,⟨Z541,(R Z1389 u123 123),(R u127 Z2414 127),Z3656⟩,⟨(R Z748 u16 16),(R u32 Z1608 32),(R Z2776 u50 50),Z3905⟩⟩,⟨⟨⟨Z156,Z4009,Z156,Z156⟩,Z1027,(R u37 Z1906 37),(R u127 Z3239 127)⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1199 32),(R u106 Z2152 106),Z3491⟩,⟨Z565,(R Z1445 u96 96),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3759⟩,⟨(R Z829 u96 96),(R u114 Z1750 114),(R u127 Z2837 127),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z929 114),Z1799,Z2888⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3307⟩,⟨⟨(R u106 Z489 106),Z4151,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1282,(R u110 (R u101 Z2311 101) 110),Z3563⟩,⟨Z645,(R u32 Z1513 32),(R (R Z2620 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R Z1839 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z300,Z4058,Z300,Z300⟩,(R u85 Z1112 85),Z2031,Z3341⟩,⟨Z516,(R (R Z1362 u25 25) u28 28),(R u110 Z2379 110),Z3617⟩,⟨(R (R Z697 u16 16) u46 46),(R u32 Z1558 32),Z2666,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1008,(R u37 Z1875 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z381,Z4093,Z381,Z381⟩,(R u85 Z1168 85),Z2058,Z3432⟩,⟨Z545,(R Z1393 u123 123),(R u127 Z2420 127),Z3663⟩,⟨Z773,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u114 Z2792 114),Z3912⟩⟩,⟨⟨⟨Z160,Z4013,Z160,Z160⟩,(R Z1038 u116 116),(R Z1931 u46 46),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,Z2188,Z3501⟩,⟨(R (R Z589 u28 28) u44 44),(R u21 Z1461 21),(R u121 (R u114 Z2516 114) 121),Z3763⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 Z1754 114),(R u127 Z2841 127),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3937,(R u1 Z10 1),(R u1 Z10 1)⟩,Z894,Z1770,Z2855⟩,⟨⟨Z173,Z4021,Z173,Z173⟩,(R u21 Z1049 21),(R u110 (R u101 Z1936 101) 110),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,Z1221,Z2207,Z3512⟩,⟨Z599,(R u85 Z1487 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3792⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3958,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,Z1810,Z2901⟩,⟨⟨Z191,Z4043,Z191,Z191⟩,(R u21 Z1080 21),Z2009,Z3321⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1319,(R u101 Z2322 101),Z3572⟩,⟨Z660,Z1525,(R (R Z2644 u116 116) u123 123),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,Z1845,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u21 Z1133 21),Z2046,Z3372⟩,⟨Z521,(R (R Z1367 u25 25) u59 59),Z2389,Z3635⟩,⟨(R u110 Z712 110),(R u127 Z1592 127),(R u101 (R u85 Z2736 85) 101),Z3897⟩⟩,⟨⟨⟨Z139,Z3999,Z139,Z139⟩,(R Z1015 u28 28),(R u101 Z1891 101),(R u110 Z3187 110)⟩,⟨⟨Z403,Z4098,Z403,Z403⟩,(R u32 Z1187 32),(R u121 (R u106 Z2096 106) 121),Z3439⟩,⟨Z551,Z1429,(R u127 Z2427 127),Z3716⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),(R u114 Z2798 114),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1782,Z2878⟩,⟨⟨Z177,Z4027,Z177,Z177⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u127 Z3292 127)⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,(R Z1230 u96 96),(R (R Z2220 u108 108) u123 123),Z3519⟩,⟨(R Z614 u108 108),Z1496,Z2601,Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,Z1815,Z2909⟩,⟨⟨Z284,Z4047,Z284,Z284⟩,(R u85 Z1104 85),Z2020,Z3327⟩,⟨⟨(R u106 Z501 106),Z4163,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1336 u122 122),(R u110 (R u106 Z2366 106) 110),Z3602⟩,⟨(R Z670 u69 69),Z1544,Z2653,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,Z985,(R Z1866 u108 108),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z344,Z4084,Z344,Z344⟩,(R u21 Z1144 21),Z2050,Z3395⟩,⟨Z532,Z1375,(R u127 Z2411 127),Z3651⟩,⟨Z724,(R u127 Z1598 127),Z2753,Z3901⟩⟩,⟨⟨⟨Z150,Z4006,Z150,Z150⟩,Z1020,(R u101 Z1898 101),(R u110 Z3200 110)⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),(R u121 Z2109 121),Z3465⟩,⟨Z557,Z1436,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3724⟩,⟨Z814,Z1712,Z2813,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z924 114),Z1796,(R Z2884 u64 64)⟩,⟨⟨Z181,Z4031,Z181,Z181⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u127 Z3298 127)⟩,⟨⟨(R Z484 u42 42),Z4148,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1274 121),(R u110 (R u101 Z2304 101) 110),Z3525⟩,⟨Z618,(R u32 Z1504 32),(R (R Z2616 u49 49) u59 59),Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z962,Z1825,(R u121 Z2940 121)⟩,⟨⟨Z288,Z4053,Z288,Z288⟩,(R u85 Z1109 85),Z2028,Z3335⟩,⟨Z506,(R Z1340 u122 122),(R u110 (R u106 Z2373 106) 110),Z3614⟩,⟨(R (R Z693 u16 16) u46 46),Z1553,Z2657,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,Z996,(R (R Z1870 u108 108) u116 116),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z372,Z4090,Z372,Z372⟩,(R u85 Z1159 85),Z2054,Z3417⟩,⟨Z542,(R Z1390 u123 123),(R u127 Z2416 127),Z3658⟩,⟨(R Z749 u16 16),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2778 u50 50),Z3906⟩⟩,⟨⟨⟨Z157,Z4010,Z157,Z157⟩,Z1029,(R u37 Z1908 37),(R u127 Z3240 127)⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1200 32),(R u110 (R u106 Z2161 106) 110),Z3495⟩,⟨Z567,(R Z1446 u96 96),(R u110 Z2475 110),Z3760⟩,⟨Z830,Z1751,Z2838,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,Z1800,Z2893⟩,⟨⟨Z185,Z4037,Z185,Z185⟩,Z1076,(R u101 Z1996 101),(R Z3316 u96 96)⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,Z1288,(R u101 Z2313 101),Z3564⟩,⟨Z647,(R u32 Z1514 32),Z2636,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R Z1840 u44 44),(R u121 Z2944 121)⟩,⟨⟨(R Z323 u5 5),Z4059,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,Z2042,Z3351⟩,⟨Z517,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2382,Z3618⟩,⟨Z700,(R u32 Z1559 32),Z2667,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3993,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),(R u37 Z1878 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z387,Z4094,Z387,Z387⟩,(R u85 Z1170 85),Z2061,Z3433⟩,⟨Z546,Z1422,Z2421,Z3665⟩,⟨Z774,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2793,Z3913⟩⟩,⟨⟨⟨Z161,Z4014,Z161,Z161⟩,(R Z1039 u116 116),(R u101 Z1932 101),(R u127 Z3247 127)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3505⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1475 85),(R u114 Z2574 114),Z3764⟩,⟨(R u85 (R u65 Z868 65) 85),(R u114 (R u106 Z1755 106) 114),Z2842,Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
