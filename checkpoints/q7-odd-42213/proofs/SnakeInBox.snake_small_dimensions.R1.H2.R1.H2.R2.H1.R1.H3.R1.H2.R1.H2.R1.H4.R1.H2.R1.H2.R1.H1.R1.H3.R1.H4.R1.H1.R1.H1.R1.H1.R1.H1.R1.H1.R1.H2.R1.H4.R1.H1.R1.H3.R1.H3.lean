import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2516781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 5839052807) (lf 1941739)) (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 6510223437) (lf 69827176546398)) (node (lf 1237139) (lf 29140413874196) (lf 51133398294557) (lf 3211559)) (node (lf 999903581619568790) (lf 69823216672815) (lf 8302034753247350751392) (lf 3309947))) (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 57179302821896) (lf 13503516619794991923246)) (node (node (lf 2951695242168969052172) (lf 136353804124246) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702695) (lf 6107619411) (lf 141304358772929)) (node (lf 10134659209) (lf 12282282134) (lf 139103322218701) (lf 3244349)) (node (lf 15100813469) (lf 17114325175) (lf 1892455) (lf 16912613392))) (node (node (node (lf 2617319431) (lf 16912924726) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957412) (lf 1794243) (lf 1153052362061512880)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 51682885648406) (lf 3260675)) (node (lf 12550643867) (lf 35738222026781) (lf 69825364418639) (lf 3342667)) (node (lf 319523) (lf 141300197744817) (lf 130857454854310) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 6376005711) (lf 1876181)) (node (lf 99516339626131) (lf 106114751733905) (lf 1117015867454570708) (lf 3277079)) (node (lf 103914386186389) (lf 139101174472885) (lf 14967038159) (lf 3309923)) (node (lf 99517413531813) (lf 6778626117) (lf 15638257893) (lf 15436374118)))) (node (node (node (node (lf 548883) (lf 136350717116456) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 98531217821735768159698950) (lf 16980484325)) (node (node (lf 112711552966797) (lf 125358553464916) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 12396644407632502292496) (lf 572024230268092478)) (node (lf 1499287) (lf 1499191) (lf 51132995575837) (lf 3326247)) (node (lf 1318945) (lf 140200686117051) (lf 9445746396616225063072) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 745549) (lf 16040911023)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 51132995624981) (lf 141304224555201)) (node (lf 87970997764232) (lf 4094124083) (lf 121510330736797) (lf 3211583)) (node (lf 12953329809) (lf 35738356260913) (lf 61029808365607) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 116561118134336) (lf 4764917767) (lf 4764917767)) (lf 1044931881915941000) (lf 5436448837) (lf 1007667)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 11215908654132681342992) (lf 122060287959238) (lf 3350935)) (node (lf 12550627475) (lf 35738221912093) (lf 140202833862875) (lf 3178845)) (node (lf 1351717) (lf 9445602264933595480224) (lf 130857387475110) (lf 12080930868))) (node (node (node (lf 2751537157) (lf 15301640259) (lf 2751537157) (lf 2751537157)) (lf 4094042157) (lf 7449862223) (lf 17249018073)) (node (lf 14295474325) (lf 7084346957107568115856) (lf 8255152219) (lf 3244315)) (node (lf 103914386137229) (lf 103915996946589) (lf 1843297) (lf 3309933)) (node (lf 125905424130181) (lf 6778560517) (lf 15638257833) (lf 16644333688)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 963883583311200390) (lf 16980484269)) (node (node (lf 11745239183) (lf 136353669906516) (lf 11745239183) (lf 11745239183)) (lf 4228259887) (lf 15101206733) (lf 1153061708313116862)) (node (lf 14429905047) (lf 34088551858214) (lf 139103322218715) (lf 3260715)) (node (lf 53330676293649) (lf 12953575599) (lf 59930162520101) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 116560447045686) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 12175328519692063703106) (lf 140203773452463)) (node (node (lf 1204243) (lf 16913268832) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 50583239802900) (lf 17248821441)) (node (lf 118757994446984) (lf 8254873627) (lf 9298154428528259072156) (lf 3211591)) (node (lf 12953329821) (lf 292768064666468384) (lf 495453140528414758) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 126456722931776) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 7315497029) (lf 67076786634802)) (node (node (lf 46731190509573) (lf 2064619) (lf 46731190509573) (lf 46731190509573)) (lf 12953460911) (lf 122060220711062) (lf 3244303)) (node (lf 33537319477269) (lf 11658630518499183001628) (lf 15101321431) (lf 3342685)) (node (lf 55528894308389) (lf 565315) (lf 57731273498665) (lf 1335363))) (node (node (node (lf 11342520455) (lf 876611) (lf 11342520455) (lf 11342520455)) (lf 3020201997) (lf 16040714439) (lf 8255135803)) (node (lf 117108525670533) (lf 3959873587) (lf 8255135771) (lf 3178785)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 53332555735073) (lf 3260783)) (node (lf 1368103) (lf 117111747289221) (lf 136904835899561) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 4765294601) (lf 69826438291535)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 1008921229322190992) (lf 141304359002305)) (node (lf 12282159239) (lf 105015642742935) (lf 139103053766813) (lf 3211569)) (node (lf 1297089473536073744) (lf 140200551866551) (lf 486445941139456036) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1925325) (lf 17248886961)) (node (node (lf 3422740499) (lf 15772450916) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 1761367) (lf 3195139)) (node (lf 1270064574820999186) (lf 12819325083) (lf 53332690001999) (lf 3195211)) (node (lf 12953329809) (lf 35738289045536) (lf 131407277777095) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 16913006656) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 15906513101) (lf 2039989)) (node (node (lf 10182981046450943836164) (lf 139654620758136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879686313) (lf 16711885015) (lf 3326229)) (node (lf 2213753419977885646860) (lf 103916399665309) (lf 140202699612375) (lf 3318163)) (node (lf 55528894275589) (lf 1614019) (lf 8121032805) (lf 14362632278))) (node (node (node (lf 756683911430455428) (lf 16643981379) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 1712209) (lf 2089087)) (node (lf 47832446984199) (lf 29140480991253) (lf 122060556427418) (lf 3227941)) (node (lf 12819062927) (lf 35738356211759) (lf 53332488618016) (lf 3252619)) (node (lf 30239321546759) (lf 5839118407) (lf 893035) (lf 13087604776))))) (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 6912794631) (lf 1958123)) (node (node (lf 112710479126669) (lf 17047249022) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 5436448785) (lf 69827176546366)) (node (lf 12282159251) (lf 32988905898004) (lf 53332555767885) (lf 3227943)) (node (lf 999903581619568782) (lf 11732417495893935570990) (lf 9445746397716005191840) (lf 3342715))) (node (node (node (lf 2483101701) (lf 15772057652) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 57179973926920) (lf 13503584176538449985582)) (node (node (lf 2951695242168969052168) (lf 16913186902) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12819243183) (lf 5839151123) (lf 17249050873)) (node (lf 14563942551) (lf 104465886920854) (lf 123709890863261) (lf 3277117)) (node (lf 1319057) (lf 17114325167) (lf 61029942616135) (lf 139647641436176))) (node (node (node (lf 4764803079) (lf 139650191573046) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 1925339) (lf 1153051262549885104)) (node (node (lf 10403111059) (lf 15772467302) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 47834259308566) (lf 3293443)) (node (lf 14698127515) (lf 33539064504349) (lf 12913288357932669026382) (lf 3178833)) (node (lf 811043) (lf 141300197728433) (lf 1071984270166769830) (lf 16912711708))) (node (node (node (lf 22541129293831) (lf 14362894422) (lf 22541129293831) (lf 22541129293831)) (lf 1053944579064430754) (lf 7449747535) (lf 1876149)) (node (lf 117108525670547) (lf 12953460905) (lf 1794139) (lf 3293463)) (node (lf 121506572230805) (lf 106115557073053) (lf 17114587351) (lf 3342691)) (node (lf 125905692598437) (lf 5167947781) (lf 136904835916005) (lf 1335403)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912810024) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 127008023109831) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 126458065109076) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 15101206735) (lf 140754603065566)) (node (lf 1761431) (lf 34638307680279) (lf 12839366271999406604316) (lf 3162411)) (node (lf 35736342732817) (lf 106115691372719) (lf 6913040483) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 647235) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 46734814781461) (lf 17249018081)) (node (lf 972865490509791368) (lf 8254890043) (lf 139103053717661) (lf 3350935)) (node (lf 15100813457) (lf 35738356260897) (lf 56631493189671) (lf 100066027552796))) (node (node (node (lf 4765048839) (lf 117660629778496) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 6241787981) (lf 811091)) (node (node (lf 46731190509587) (lf 16643981419) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 999917878962077846) (lf 3178761)) (node (lf 981886983818403986) (lf 33538661785629) (lf 15101321435) (lf 3244381)) (node (lf 29140078370853) (lf 1153027620231053472) (lf 1908841) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 15302418532) (lf 2751602697) (lf 2751602697)) (lf 3288702989) (lf 14027448519) (lf 140754200363224)) (node (lf 12147925125) (lf 3691421747) (lf 6241869851) (lf 3277083)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 53332690051153) (lf 3342701)) (node (lf 125906229502117) (lf 55531042086981) (lf 136904835915945) (lf 2064419)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1035941177349128326) (lf 15906480301)) (node (node (lf 13892722831) (lf 16913170516) (lf 13892722831) (lf 13892722831)) (lf 7449485359) (lf 123709085556881) (lf 140203706269886)) (node (lf 12282159251) (lf 34088551858198) (lf 123709890977949) (lf 3309867)) (node (lf 1297071879269613584) (lf 140200686117039) (lf 55531981545509) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 117659958689846) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 1695949) (lf 16040960209)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 46734747664404) (lf 9482770506747171569856)) (node (lf 118757994430600) (lf 4501284810151336230938) (lf 1826911) (lf 3227975)) (node (lf 15100813469) (lf 35738289143856) (lf 468430992672604198) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 12885778496) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 7315628109) (lf 2072825)) (node (node (lf 46732801187861) (lf 17046683755) (lf 46732801187861) (lf 46732801187861)) (lf 11879702673) (lf 123709622509781) (lf 3178773)) (node (lf 51129505521685) (lf 106115557187765) (lf 140202833862863) (lf 3211615)) (node (lf 55528088969221) (lf 581699) (lf 8121032807) (lf 1597603))) (node (node (node (lf 9731907717) (lf 1925187) (lf 9731907717) (lf 9731907717)) (lf 7315234853) (lf 13893165199) (lf 13946306040904549089338)) (node (lf 7822230220957683957892) (lf 3691405331) (lf 4501428942933745877018) (lf 3211553)) (node (lf 8117414157133615890572) (lf 1564735) (lf 53332622934096) (lf 3285391)) (node (lf 30239724216359) (lf 125907840311429) (lf 16712016041) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 5436383241) (lf 69826438291503)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 4228243471) (lf 5839167571) (lf 17249067257)) (node (lf 14429642887) (lf 104465886920854) (lf 123709890928845) (lf 3244337)) (node (lf 1319069) (lf 17114325179) (lf 468429893160960036) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 1695939) (lf 1153052362330144976)) (node (node (lf 5570224147) (lf 136354743648356) (lf 5570224147) (lf 5570224147)) (lf 26941189333009) (lf 52232641470487) (lf 3219847)) (node (lf 1270064576834273307) (lf 104466222637210) (lf 69825498701911) (lf 3244363)) (node (lf 15100813457) (lf 35738154827808) (lf 128108608413863) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 139650862661696) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 13758931085) (lf 2072805)) (node (node (lf 10537312403) (lf 17047715966) (lf 10537312403) (lf 10537312403)) (lf 106114751766673) (lf 15101272277) (lf 3162391)) (node (lf 3394471143134332141580) (lf 139100906021021) (lf 14967070935) (lf 3342687)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 66527500738601) (lf 15033720928))) (node (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 6510223439) (lf 69827243663455)) (node (lf 1252030384766599174) (lf 33538661720085) (lf 1810525) (lf 3309861)) (node (lf 14966841499) (lf 69823350956087) (lf 123710025212113) (lf 3187075)) (node (lf 56628540153895) (lf 6912860231) (lf 909419) (lf 116559507521576))))) (node (node (node (node (node (lf 155655) (lf 11275165736) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 1941613)) (node (node (lf 95118293049477) (lf 117661971955796) (lf 95118293049477) (lf 95118293049477)) (lf 12684992653) (lf 53331750395921) (lf 69827176415294)) (node (lf 14429642899) (lf 103915996881045) (lf 53332555767837) (lf 3260711)) (node (lf 999903581619536014) (lf 106115691405495) (lf 9445746397716005126304) (lf 85771570872336))) (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 57179973910536) (lf 17114718439)) (node (node (lf 79724190736521) (lf 139652339056726) (lf 79724190736521) (lf 79724190736521)) (lf 11879702671) (lf 1744981) (lf 17249050849)) (node (lf 14563942549) (lf 1531963) (lf 139103322218653) (lf 3309885)) (node (lf 1581217) (lf 9371810785588751548590) (lf 61029942616103) (lf 10940022812))) (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 84672462880915) (lf 136354877866086) (lf 84672462880915) (lf 84672462880915)) (lf 35737416572945) (lf 51682885550102) (lf 3318163)) (node (lf 120407060603027) (lf 35738221977645) (lf 12913288357382577635406) (lf 3211601)) (node (lf 1351843) (lf 869299194305052832) (lf 127558852591782) (lf 139648446742556))) (node (node (node (lf 1140924423) (lf 15033172035) (lf 1140924423) (lf 1140924423)) (lf 1417261) (lf 6375989319) (lf 1745077)) (node (lf 10537312389) (lf 11879653521) (lf 6376104027) (lf 3326231)) (node (lf 103914386186381) (lf 139101174472877) (lf 17114587343) (lf 3178861)) (node (lf 99517145063557) (lf 6778691653) (lf 128108608659625) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 118211393151111) (lf 15906676909)) (node (node (lf 1216014783430647814) (lf 14227955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1433647) (lf 123709085573265) (lf 140754603065534)) (node (lf 12282159239) (lf 30239992635415) (lf 12839352759550854397980) (lf 3195179)) (node (lf 53328528777233) (lf 12953575607) (lf 106993846205060452603936802) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 12214362166) (lf 9463472261) (lf 9463472261)) (lf 468396903785332744) (lf 745551) (lf 17114718383)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 51132995510293) (lf 17249018049)) (node (lf 118757994446996) (lf 4228341787) (lf 139103053652125) (lf 3227973)) (node (lf 15101075617) (lf 35738356162593) (lf 61029808136231) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 123158187999296) (lf 9597689991) (lf 9597689991)) (lf 876589) (lf 7315529805) (lf 811059)) (node (node (lf 46732801122323) (lf 16644923512) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 122060287959190) (lf 3211529)) (node (lf 1286173) (lf 11658630518499585654812) (lf 123710025162959) (lf 3277149)) (node (lf 55528357437477) (lf 1153027620096835744) (lf 66527500755045) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 15435874371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 14966989007) (lf 8523833435)) (node (lf 14295408773) (lf 3959857203) (lf 6376087635) (lf 3293467)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 53332690051105) (lf 3211631)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 16712016101) (lf 2064547)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 5436399685) (lf 139104127393965)) (node (node (lf 13892968591) (lf 139652204838996) (lf 13892968591) (lf 13892968591)) (lf 4228243495) (lf 14027432081) (lf 17249067261)) (node (lf 14429642899) (lf 30239925518358) (lf 139103053766869) (lf 3326251)) (node (lf 1297089471455658000) (lf 17114341567) (lf 57731139018789) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 123157516910646) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 1679555) (lf 17248936113)) (node (node (lf 3422724115) (lf 126459138850916) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715618958) (lf 50583239688212) (lf 3162371)) (node (lf 1269787) (lf 12819341499) (lf 53332690034775) (lf 3342663)) (node (lf 106113677893777) (lf 35738289143840) (lf 495453140528185382) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 15772155968) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 6241755149) (lf 2040037)) (node (node (lf 46732801122309) (lf 17047576702) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 14564384981) (lf 3195157)) (node (lf 51131384602653) (lf 106115557187741) (lf 15101321423) (lf 3277151)) (node (lf 29140078338053) (lf 680003) (lf 66527500754985) (lf 14227767331))) (node (node (node (lf 11342520453) (lf 1597547) (lf 11342520453) (lf 11342520453)) (lf 7315365933) (lf 14966972559) (lf 17249050845)) (node (lf 1237015) (lf 1482805) (lf 14967087323) (lf 3244321)) (node (lf 14966595739) (lf 35738356244535) (lf 53332622934048) (lf 3309935)) (node (lf 25841275035655) (lf 954875284410613892) (lf 1117020816129425576) (lf 105564391079976)))) (node (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707362447522) (lf 57179973926980) (lf 69826438094895)) (node (node (lf 2951623176328392572936) (lf 14362173526) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 7449600047) (lf 6107603027) (lf 17249067233)) (node (lf 14429905047) (lf 12752183462) (lf 139103322218709) (lf 3326257)) (node (lf 10805813393) (lf 12819292335) (lf 486445941139210276) (lf 15771762704))) (node (node (node (lf 1105927) (lf 15772074038) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 1794255) (lf 1153052362330144944)) (node (node (lf 3025491222364862709779) (lf 16913301604) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622097) (lf 52232641372183) (lf 3227907)) (node (lf 1270064576834265106) (lf 1548349) (lf 69825498701903) (lf 3260747)) (node (lf 15101075617) (lf 106115691421873) (lf 131407143297191) (lf 10469859356))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 1695823) (lf 2072789)) (node (lf 12147925139) (lf 12953460909) (lf 16711885013) (lf 3211543)) (node (lf 3394471141484863324172) (lf 106115557138605) (lf 17114587355) (lf 3162467)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 7047258153) (lf 15301640227))) (node (node (node (lf 9887797121271134789636) (lf 2064451) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 5436465169) (lf 69827243532351)) (node (lf 1252047976952643590) (lf 32988906012708) (lf 53332555817045) (lf 3326245)) (node (lf 855771900466610318) (lf 69823350956079) (lf 123709890896033) (lf 3219847)) (node (lf 56627600613383) (lf 5302181895) (lf 876643) (lf 117659019165736))))) (node (node (node (node (node (lf 548871) (lf 15771959336) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 1639370194860736556)) (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 6510223377) (lf 69826371108926)) (node (lf 1237127) (lf 103366241058964) (lf 53332555702301) (lf 3309863)) (node (lf 999903581216882830) (lf 12953575611) (lf 9445746397715736690848) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 16912908340) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 647245) (lf 16040911055)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 51132995625029) (lf 17249050817)) (node (lf 14563844233) (lf 4228358203) (lf 139103053717709) (lf 3326269)) (node (lf 1843361) (lf 1581121) (lf 57731273252903) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 1679437) (lf 1007699)) (node (node (lf 1220629) (lf 16913317990) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 122610110881991) (lf 3326211)) (node (lf 120409073885339) (lf 35738221977629) (lf 123710025195735) (lf 3293521)) (node (lf 1368227) (lf 1153027620231151776) (lf 1071984270166769830) (lf 11275624488))) (node (node (node (lf 2751537159) (lf 15033983072) (lf 2751537159) (lf 2751537159)) (lf 3288703013) (lf 7449731143) (lf 2039929)) (node (lf 12147990677) (lf 12953460881) (lf 6241869907) (lf 3162395)) (node (lf 121506572230797) (lf 139101174472861) (lf 9371954918371161194702) (lf 3244397)) (node (lf 125906229469349) (lf 5704818693) (lf 16712016103) (lf 16643981347)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 127008023044231) (lf 16980484301)) (node (node (lf 9731956871) (lf 15772319828) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 14027448465) (lf 140754602934462)) (node (lf 14429642887) (lf 34638307581975) (lf 123709890978005) (lf 3244331)) (node (lf 53330676293661) (lf 140200686117047) (lf 1876069) (lf 9664225296))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 745539) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 50583239802948) (lf 141303956119745)) (node (lf 118757323341960) (lf 8254906427) (lf 9298167940976811344076) (lf 3342661)) (node (lf 10805813393) (lf 35738221944865) (lf 495453140528414790) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 125357211287616) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 6241755205) (lf 679987)) (node (node (lf 29139004465157) (lf 2064491) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783057) (lf 118761685827734) (lf 3326221)) (node (lf 51131384569883) (lf 11658617006051033448476) (lf 140202833862871) (lf 3293533)) (node (lf 29139809902597) (lf 1597507) (lf 7047274597) (lf 548899))) (node (node (node (lf 9731907719) (lf 15436636262) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 14966972615) (lf 8523833403)) (node (lf 99516339626117) (lf 3557187603) (lf 8255168603) (lf 3326235)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 53332689952801) (lf 3244399)) (node (lf 8412526040113556504708) (lf 97926681115943859833552900) (lf 15638241449) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 116560312827956) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 7047012421) (lf 1957999)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 15101206673) (lf 141304359002337)) (node (lf 118209782145171) (lf 34088551759894) (lf 121510733455517) (lf 3178801)) (node (lf 1297089473536073756) (lf 12819325111) (lf 486445941139456068) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 1794253) (lf 15906513073)) (node (node (lf 1812127763) (lf 15301697636) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 990910679573102740) (lf 3187075)) (node (lf 1270046982634954770) (lf 12685107355) (lf 69825498701915) (lf 3162443)) (node (lf 123705863938193) (lf 292768064666468384) (lf 495452590436827174) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 14832771277) (lf 2040021)) (node (node (lf 10182836931262867980292) (lf 16913465464) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 97318390276241) (lf 15101272279) (lf 3227925)) (node (lf 51131384569877) (lf 139101174472891) (lf 17114603743) (lf 3293535)) (node (lf 55528894341157) (lf 811075) (lf 7047274537) (lf 14228414548))) (node (node (node (lf 11342585993) (lf 1925315) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 16040714383) (lf 1153060608667254972)) (node (lf 47832446984211) (lf 33538661834789) (lf 14967070875) (lf 3178789)) (node (lf 14966841505) (lf 69823350956091) (lf 53332622835744) (lf 3342703)) (node (lf 56628003282983) (lf 1630279) (lf 1925227) (lf 11274838056)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 43985163288584) (lf 13503584176538450182222)) (node (node (lf 2951695233922430500872) (lf 15772336214) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4058562945784431820814) (lf 5704933395) (lf 17249067201)) (node (lf 118209782145159) (lf 12752183446) (lf 123709890928797) (lf 3178813)) (node (lf 12953329821) (lf 140200551833775) (lf 1062977070777794724) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 136351656640566) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 1925327) (lf 1153052362329948336)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 51682885648454) (lf 3252619)) (node (lf 10537361555) (lf 35738222026805) (lf 69825364451415) (lf 3293515)) (node (lf 303139) (lf 141300197744829) (lf 130857454854342) (lf 15771861020))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 5436465223) (lf 2072757)) (node (lf 14295408787) (lf 11879686289) (lf 16711950553) (lf 3227927)) (node (lf 86322065875085) (lf 106115557138589) (lf 140202699579599) (lf 3228003)) (node (lf 88255274414894044026257412) (lf 5704884293) (lf 8121032745) (lf 15302156388))) (node (node (node (lf 86321394720901) (lf 2064579) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 53331750412305) (lf 69826438225983)) (node (lf 1252047979033059334) (lf 32988906012692) (lf 53332555816989) (lf 3162407)) (node (lf 999887088542466190) (lf 69823216705591) (lf 9445746397716005191888) (lf 3277179)) (node (lf 30239724199943) (lf 6912925767) (lf 1007723) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa339c5ff0ce5 0x14e425f48dd87fe 0x79418348df880a 0x126c26048e181de) (w 0xe241c9826291c7 0x239632386848713 0x239e2d9864d0629 0xc8a474c3ff0989)) (q (w 0x98c1cf868d055a 0xab633b835b06da 0x9441c081f30621 0x1afc37b870f03ba) (w 0x2c35a86bd0d6e 0x23b611b83c491d7 0x1302477c6490625 0xbac18948f18c9e))) (q (q (w 0x23d624d84b091e7 0x7247bc10b0999 0x1c1247cc101020e 0x194c41347058ee6) (w 0x222247ec82511f7 0x235a47fc8930c12 0x2162480c6590cbe 0x4c2481c8b1035a)) (q (w 0xe441314905834e 0x6940984387870e 0x241e2c585ae8723 0x2162484c49b097d) (w 0x2436424890b8cba 0x1ffa487c77d0e71 0x98a488c7fb09b6 0xe4442649138746)))) (q (q (q (w 0xc6a48ac131034e 0x192c2cd49178742 0x246e1d0831e9233 0xcc627883310279) (w 0x1a02278c5510999 0x22e4131491d8c8e 0x247e0e281e103ce 0x3ea490c37b0d09)) (q (w 0x66c0be49238dba 0x249e36e80fc924b 0x98a494c19b0251 0xa5c188492b85aa) (w 0xb8c1e642978536 0x24be0cd817e925b 0x23ea498c2eb0601 0x182433b49338cb2))) (q (q (w 0x1b1636286e2926b 0x1b8e329865d1121 0x24de32f865d102d 0x10c438987590e7d) (w 0x844190493984a2 0x24f60f083069277 0xf2a49fc373063d 0x1c524a0c1a5072a)) (q (w 0xc6a38ac2510d92 0x25161c689438422 0x166a4a3c3950309 0xdcc1dc49498c9a) (w 0x25362b188f69297 0x1b7a4a7c19b0255 0x1b2437246df8ef2 0x98a4a8c0fb0dcb))))) (q (q (q (q (w 0x21ec00e495384ee 0x183c33b487b8fd2 0x98a4abc52d12ab 0x6f440843998732) (w 0x6f442449599036 0x6f4425495b910e 0x6c4426495d912e 0x71c122495f8366)) (q (w 0x181433b4961838a 0x259624d84b292c7 0x4a24b3c66d0d09 0x14842bf4969834a) (w 0x25b632784b292d7 0xf2a389c71304a1 0x155c4a3496f85c6 0x218c47c4947835a))) (q (q (w 0x1f2a47cc10b0fb2 0xf324b8c1c70642 0xbfa4b9c1b106ce 0x25de1758975868e) (w 0xbfa4bcc1d10605 0x42c0c2497b85d6 0x25fe1bd83b892fb 0x4ca4c0c37b0621)) (q (w 0x13dc2b3498381ca 0x6140be846f09ef 0x261e32782fe930b 0x12fa4c4c3730621) (w 0x243c3b6498b8a76 0x263e310898d8862 0x26044c8c6491241 0xeea4cac53b1327)))) (q (q (q (w 0x6442bb4997868e 0x266e3bc86bc9333 0x1cea4cec00b0e1e 0x266e218800b1336) (w 0x2c35c86bb1245 0x267e17582fc8d77 0x262a4d0c3e5095d 0x146427c49a38936)) (q (w 0xbac18849a58286 0xd6c1b68262934f 0x166a4d4c17306b7 0xce41d249ab83a2) (w 0x1b1a4d6c18502fe 0x18420f46c78d92 0x12bc32585968d93 0x26c60e8822a935f))) (q (q (w 0x12c24d9c37b134d 0x18ea4dac50501a6 0x192418849b78c0a 0x26ee0f889809373) (w 0x166a4dec1c90601 0xf1a4dfc1d10bba 0x158c34549c1870a 0x27161f2884e9387)) (q (w 0x18f423586130889 0x18ea309c3db0c82 0x1a3213ec64104fa 0x131c34549c78742) (w 0x11ac32049c98cd6 0x27362ad84cc9397 0xf341e58363070d 0x177411649cf833e)))))) (q (q (q (q (q (w 0x1afc35e800a93a3 0x1afe32784b08d7b 0xc024e9c3e50969 0xe3418f46bf8d7e) (w 0x275e0a0818093ab 0x20724ecc3e50841 0x1c543bb49db87ca 0x277e1f2883693bb)) (q (w 0x98a4f0c2b70771 0xdcc34149e3841e 0x26764ce825093cb 0xbfa4f3c4870af1) (w 0x1c3c12849e98c92 0x27ae32683108e1f 0x98a39dc73b0861 0xd6413149ed86a6))) (q (q (w 0x1a8c46d435986d2 0x50c27c43698d36 0x25b418049ef8aba 0x27ce03f817293e3) (w 0x12ba4fac6490d09 0x1ad400549f78a06 0x74445e46b58d6e 0x12c235bc6551266)) (q (w 0x27ee3e189f98a0a 0x13124fec5050ae9 0xe8434949ff81ea 0x280e24d84c29403) (w 0x2772502c5050f55 0x1a1414e862106ee 0xbac18a49dd8d02 0x27460e889d0940f)))) (q (q (q (w 0x2aa504c64f0985 0x1dec3734a0b8102 0x283616f80aa8dcf 0x1e844ccc4871331) (w 0x284607a8184941f 0x38c509c13f0189 0x28561cd869281c7 0x224c45189a311b5)) (q (w 0x19a633486530d16 0x285e2ee83e50839 0x34c09681af0f85 0x121c3d089f1018e) (w 0x22f435b83e5142e 0x194c32a88931016 0x24cc1fb84d90222 0x42409449f18426))) (q (q (w 0xfdc4d18368942f 0x27c635189f11146 0x224a50cc0f50251 0x19a24f8c9f10d46) (w 0x19ac26c841108de 0x1741ed83f713e2 0x19a632b85bd0b76 0x21624f8c14302dd)) (q (w 0x21040f886ad1366 0x287609f817c9437 0x287e345846f0821 0xfdc45189a311b6) (w 0x224c2de805d07b6 0x19aa510c6530cae 0x16ec5108a2389b2 0xda43298a1a9443))))) (q (q (q (q (w 0x19a651089330cd2 0xbfa50dc1a30261 0x3040bf4a2181a6 0x289e16283ba944b) (w 0x1d4a514c9b50f89 0x15162a28431121e 0x25a19bc33706e1 0x3d4261490f8556)) (q (w 0x28b6084891a9457 0x27b2517c1a30159 0x137c33549ed86ba 0x272450f4a319166) (w 0x272602e8a3107b6 0x272250fc5570d15 0x272633485bd0b76 0x1602518c3dd096d))) (q (q (w 0x1aac4594a3388d6 0x272434d89c90cd2 0xc0432685989393 0x190422c863c946b) (w 0x16bc3228688946f 0x130c32585ae9473 0xf1c16789ec9477 0x7ac1c34a3d8796)) (q (w 0x290616883ca947f 0xf2a521c0950305 0x2440564a4585ce 0x29263188262948f) (w 0x12ca525c117099d 0x1a3a526c3e51232 0x29461c78a4f8a9e 0x294e1b088d113d9)))) (q (q (q (w 0xd561aa836304c5 0x98a52ac5570d1d 0xb741e64a5785ba 0x296e4e284b294b3) (w 0x297602d805d0641 0x297e30c861b1271 0x19aa530c64b0b65 0xaa410f4a638bce)) (q (w 0x299e028813094cb 0xc8418f8a5d14c9 0x19aa532c111099e 0xe2c1aa4a698d56) (w 0x2702535c3cb079a 0xb74168826306aa 0xd7452c49c194d6 0xf3416e838694b3))) (q (q (w 0x276c2594a6b878e 0x161a537c49b14db 0x15442c34a718916 0x29d6088897094e7) (w 0x15342c34a6594ca 0x144c2c14a778916 0x43410f4a798a8e 0xc7418f81c70542)) (q (w 0x133c2dd832094f7 0xbc0964a7d8222 0x13ec25b4a7f8262 0x137c3558a629503) (w 0x2a1615083ca9507 0x2a1e1ae89ed070e 0xf1c1e682db070d 0xad604882b49513))))))) (q (q (q (q (q (q (w 0x27b45438387059e 0x295a543ca8906ba 0xf1c1e683850716 0x2a2e53084c294af) (w 0xc7219dc1410675 0x1a845284a8d871e 0x2a3e0a0816e94a3 0x254a548c3ff0985)) (q (w 0x14c2e249538546 0x29061c48a409527 0x162254ac6250d15 0x1b1c005445988b2) (w 0x2a5e2a384ca8d8f 0x109254cc5e10b89 0x2440c24a9b80d6 0x2a7e04780ac953b))) (q (q (w 0x16c21ccc39f0731 0x153c2664aa18b16 0x2a961b9831a9547 0x612553c6a510b1) (w 0xaae1ce831b0556 0xc7a150c2a10635 0x162c2d94aa98732 0xc7a556c3ff1557)) (q (w 0xe1c1e54aaf871e 0xc2453a4ab1835a 0xd941ab826294eb 0x2acc153868c9567) (w 0xe2c15083ca854f 0x2ad630b85c88543 0x189450a89130d1d 0x98c1cd868e956f)))) (q (q (q (w 0x2aee1f288bc9573 0x7b601a828103d9 0x7b2140c055121d 0x71c10e41ed838a) (w 0x104e1ed8412843b 0xfd2208c3db0821 0x71c10d43f587b2 0x8860e382208437)) (q (w 0x7ba10fc1c7043d 0x194c35b41ef838a 0x243e0e289528d6f 0x812303c5f90c0d) (w 0x70410442058382 0x7060e082068413 0x1022103c3d107dd 0x6fc0ed43ef87a6))) (q (q (w 0x10262fd862283b7 0x188230fc5fb0c3d 0x17f42c646218bf6 0x7760df81dc8b1b) (w 0x25120efc1bf03bd 0x173c55641198232 0x184e12b86128c47 0xa9a4a2c1a91511)) (q (w 0x17ec52f42a78786 0x254e0d48a868787 0x23aa52fc30914c9 0x1b0c00548eb837e) (w 0x1ae635c800a8d87 0x942005c6c10015 0x1c3412846c18e16 0x94638882508e17))))) (q (q (q (q (w 0x10c2386c7370861 0x1cf421847118e72 0x1ce639f84308e6f 0x1632218c7410861) (w 0x1d8c2c6473d8ebe 0x1d063b0858c8e7f 0x19ca2c6c75d0b19 0x1e0c339475d8efe)) (q (w 0x19ce3c086728ebf 0x1bfa36dc77b0db5 0x1dec36046ff8ef6 0x1c363bd870c8d83) (w 0x1b522c6c77b0b19 0x1df435c46d58efa 0x1c2e3be870a8d73 0x1b5a388c77d0e21))) (q (q (w 0x1de437c46d78ef2 0x1c0e3bc87028df3 0x1cca396c7790e59 0x1de439e47338ef2) (w 0x1d863b987708e7b 0x942005c7730015 0x1dcc39b42518ee6 0x1bb63ac86ec8e6f)) (q (w 0x1d3a3a3c7590e8d 0x1d643ab474f8eb2 0x1b0e3ac86c28eaf 0x1bf239cc7590e71) (w 0x1cac37746fd8e56 0x1c2639587088ddf 0x1c9a36cc72b0db1 0x1cac36747278e56)))) (q (q (q (w 0x1c76395871c8d9f 0x72395c8770039 0xf6400e443b8876 0x1d6643a801c87b3) (w 0x721e7c3cf0039 0x10d400e43db87b6 0x1106220801c886b 0x723b1c7f90039)) (q (w 0x217c00e477190d6 0x1de6423801c8ee7 0x723bdc87f0039 0x218c00e477d9106) (w 0x1e06417801c8eff 0x723c1c86f0039 0x205400e47f990ce 0x1e463c8801c902b))) (q (q (w 0x111200ec7b10039 0x1f4c222401b8036 0x4600884448f63 0x1ec200bc0170889) (w 0x1f9439544458fca 0x1d663f187588e57 0x1cfa1e7c7d1079d 0x70c3a0473f8386)) (q (w 0x16360e1858c8e83 0x1d8a39ec1c30e79 0x1f7c3b847638f8e 0x1dce3eb87728ee3) (w 0x1dea3bcc7cd0ef1 0x1fbc3be477b8fda 0x1dfe3ec877e8efb 0x1e0a3c0c7cb0f01)))))) (q (q (q (q (q (w 0x1f6c3fc47838fc2 0x1f4e3e488148f63 0x723c3c7870f21 0xef4153401d8f4a) (w 0xef63268300854f 0x16723c8c1d11469 0x252417e47f983a2 0x1f0a417c1d1102b)) (q (w 0xbb44ce4847868e 0xbfc0e7885f85de 0x6c43d48638606 0x219e4668011002e) (w 0xf66086810307b1 0x18ea435c2130b89 0x7ba437c60b0922 0x12ca43ac24504ee))) (q (q (w 0xffc40f487781a6 0x17a4312863c90ff 0x128c20086bc9107 0x22fa51ac4c1098a) (w 0x176445f4a6587ca 0x2a262ec8836950f 0x15fa556c5d91111 0x2afe2a98abd8916)) (q (w 0x1a32560c5d91179 0x84c2e04ac38c4a 0xa9c1c983ca958b 0xe2c1e542a79566) (w 0xa9e15383c68727 0x7b618381ed02e5 0x266e24f849d1335 0x192c18381c90b35)))) (q (q (q (w 0x2b1e25a84af018e 0xbfa564c53309a1 0x7f44ce4acb92da 0xb3c1314acd83ee) (w 0xdcc1e242cf85b6 0x259e29b896685b7 0x2a8205bc0b70271 0x14cc3454acf83f6)) (q (w 0x156c4d24ad18c2e 0x2b4e08a80c4934b 0x10c2070c0e1027e 0xbcc1894ad589fa) (w 0x2b6606384b295af 0x15d256dc4fd095d 0x2b7e27e8add8a6e 0x258a570c5630d1d))) (q (q (w 0xe544214ae389f6 0x193c1894ae5871a 0xd3c128872295cf 0x2bae1ca868e95d3) (w 0x2b72576c6990ac6 0x7ec2d94add89fe 0x5c00d877895df 0x7e418a4af18022)) (q (w 0x4400b877c95e7 0xe541e44af591aa 0x2be6178865095ef 0x45608a811b10f5) (w 0x2bee14882930d05 0x2bf61ea83d1095d 0x2bfe14882930d0d 0x4742674b018592))))) (q (q (q (q (w 0x1c343b286069607 0x17e4136844d160b 0x2c162fc8b04960f 0x26e457d4b0984da) (w 0x2bda4dcc291051e 0x1b0438b4af78d3e 0x1672164c2c91617 0x1c343a14b0d8052)) (q (w 0x2c3e13686068e87 0x1a2a15ac39d0569 0xe843474b118d2a 0x166258ac6951627) (w 0x1a543474b178bfa 0x2c6e32685b29633 0x2c7608f81170ef5 0x16ca58fc2910621))) (q (q (w 0x162c2cc4b218092 0x12d41f5899a9647 0x16ba592cafd0962 0x1f0a593c46508d2) (w 0x2c82594c36106be 0xe845704b21808e 0x2cb642d882b1657 0x236a597c44d161d)) (q (w 0x162c2cb4b318ac6 0x2c360e98b0c9667 0x2cd642086a71055 0x2cde22784530b39) (w 0x2ce643e86a71089 0x1daa59dc11d0645 0x2cf62fc8b0f0e2a 0x2cfe2ff85fb0d01)))) (q (q (q (w 0xddc5a0c66f0d09 0x1a54353885a9687 0x216434f88da968b 0x114c2cb4b45968a) (w 0x2d263328892968f 0x2b825a5c58b1641 0x118c3404b4d8d2a 0x2c5a5a7c53d0aee)) (q (w 0x11ec2114b178bf2 0x2d4e013822c96a3 0x4400d80170ee1 0x2d5e312869296ab) (w 0x8ba5a4c65f1691 0x1fb45294b5983e2 0x31c0b74a5386c2 0x2bc642a8af096b7))) (q (q (w 0x2d76224844d135d 0x165a5afc76f0c41 0x1a0a5b0c5f90bfa 0x4f40ad4b638cde) (w 0x2d9e0b380aa96cb 0x2baa5b4c1f10645 0x1ddc3104aeb8d3e 0xfbc399873a96d7)) (q (w 0x1a4c18c84d096db 0xae415f87128633 0x2dc61be83b896df 0x2dce31482170b81) (w 0x6c00880170efd 0x12042bc4b75913e 0x2de61bc83b896ef 0x24e25bdc3410769)))))))) (q (q (q (q (q (q (q (w 0x26441894b7d9686 0x1a7c1c4868e9323 0xb741c4868c96ff 0x162c2cd4b818d3e) (w 0xb9c0d483c89707 0x2b3c23385b2970b 0x2e1e0fd858b0ba2 0x2a525c4c37311c9)) (q (w 0xe8c3474b8b8d36 0x14f429b8738971b 0x2de615c8b78971f 0x2e4629e85370e75) (w 0x1a1a5c9c47b0aed 0x13ec2bc4b958c2e 0x127456d4b97890e 0x2dde2818b7695b7))) (q (q (w 0x2bd646a801b15e9 0x22025ccc5631129 0x15845784b9b8ac6 0x47448d4b9d8ab6) (w 0x28f415889ec973f 0x254e0d4894512a6 0x121628184850af1 0x28f616e82d104c5)) (q (w 0x2e86301868b11a9 0x26425d1c2e70f39 0x20c0b9499186f6 0xb4c04880aa974b) (w 0x2e9e1d1868c8157 0x11942bb4ba98c5a 0x15125d5c47b083a 0x2bf442e4bad88c2)))) (q (q (q (w 0x2ec62b18692975f 0x15da5d9c3fb0839 0x2c2c1634b27964e 0xde410083109617) (w 0x2ede1018314976b 0x2ee6231845f0b5d 0x1fc3bc4b27964e 0x2eee05680af011e)) (q (w 0x10725dec76d0811 0x13225dfc3d307a2 0x27242e04bc18ab2 0x104a4e4c6790b7e) (w 0x27f22dcc5b908e2 0xabc04b4bc3831e 0x12da5e2c18102fe 0x2acc1e34bc78a3a))) (q (q (w 0x2f26084838d0542 0x4b2153c38f054d 0x18945c04bcb8222 0x2f3602984129703) (w 0x2f3e26684cf0a9a 0x13c626b810b09e1 0x167a549c0511525 0x1440974bd18c16)) (q (w 0x4442664bd38642 0x2f5e308867697ab 0x1a32153c699054d 0x1a9c5e44bd98d32) (w 0x2f6e34d866a9793 0x104a5eec5330ae5 0x2f7e26784cd08de 0x1bc0d181070261))))) (q (q (q (q (w 0x17b62f6866a97c3 0x2f8e52c8389078d 0x4ca5f2c5d31005 0x25025f3c12d009e) (w 0x25c0c24be98d3e 0x2fb653088dc97d7 0xdcc07a831b03e2 0x19a42e04bef91d2)) (q (w 0xffc4d14bf18b7e 0x2fd624d88dc97e7 0x2fde07280730251 0x2c122f1c5e317e1) (w 0xf942cd4bf984e6 0x6a416783c497f7 0x2ffe08f84ce97fb 0x12c2600c5350ae9))) (q (q (w 0x243a276c4e509da 0x243e1e683c70672 0x300e1e883d50965 0x260a602c1fb0629) (w 0x136447b4c0780ea 0x302e06083ce9813 0x160a606c65310f9 0x262c4404c0f834e)) (q (w 0x304e29d8bc29823 0xace34882b30309 0x1d72605c0ed1815 0xdd41338c1584a2) (w 0xbf41dd837906f6 0x1f3c1a3818f076a 0x305e175842f10e2 0x21a460cc5d90b2d)))) (q (q (q (w 0xf5c1e886050c12 0x307624b85849837 0x21dc3d74c1f8d4a 0x204c1e883d50286) (w 0x21f432e865f10ba 0x308e2ec8bbe9843 0x10242db8b5710d9 0x22041eb842b07a6)) (q (w 0x1fc04889a88b6f 0x28aa4d4c8730fa2 0x21f2612c3d507a6 0x30a642e8c278cba) (w 0x19443ae87610b6d 0x130c299830b061e 0xdec1ba8c291212 0xf541e9837306f2))) (q (q (w 0x6122dbc42f07ae 0x98c00883a3012a 0xf3c0b98085010e 0x5040cd813f067a) (w 0x14cc07a87af076a 0x13ec282856d1102 0x2ebc4c589090986 0xf4c42e8965018e)) (q (w 0xf441ea88730fa2 0x176c2cd40878b6e 0x211432e8086812b 0x21e43e882d1842) (w 0xcfc328828f1829 0x197c40982eb134e 0x21c43e783d50cf2 0xed4134842f07ae)))))) (q (q (q (q (q (w 0x1c3a2dbc87d0772 0x23cc19f80fd0dbe 0x2400388710f9e 0x308632f8812982b) (w 0xee413489b9182a 0x2be2614c87d076a 0xf5c1ea8af98656 0x30b626a894c9857)) (q (w 0x16de61485b71101 0x26a41ad82d3014d 0x21f45d784fb02e6 0x1fc039812b09aa) (w 0x1e3c09f83cf01ca 0x6240c781910f5e 0x26a608588730fa2 0x22045cd8b1910f9))) (q (q (w 0x26a42db837306f6 0x16de430884510ca 0xf544d4c2eb0ca1 0x21c2db4b9b87ae) (w 0x28ca043c82d10ca 0xf4c26145b78a9a 0x1b240954a3387aa 0xf441e98965018e)) (q (w 0x12dc019812a8d93 0x11e4364885d1816 0x177c3fb46c98b02 0xf4c03080750842) (w 0x31c0948c2987a2 0x1b2426d885d12ca 0xf541e984bf0a66 0x69c51980f507a2)))) (q (q (q (w 0x1b2604384f110c2 0x150c32887570ce5 0xed41bd83750616 0x25945d7815702a6) (w 0xf5c1e883d50856 0x10be25f885d085e 0x30be2b483d507a6 0x1ebc61784db0259)) (q (w 0x1b241e780c1027e 0x13c44308a3301ea 0x20b44228087034e 0x30be28e887c8d93) (w 0x25d2043c0870d92 0x30ce1758c3181a6 0x30d642e84fb15f9 0x1e3a043c6c9010e))) (q (q (w 0x177c24387f700ee 0x136c4328421083e 0x694094812d00c2 0x1b2606183d107a6) (w 0xf3c6128c2912d1 0x21c61a8c0b0d92 0x13540858a7e92d3 0xf3c0d2896910c2)) (q (w 0x21c61a8c0b0d92 0xf440e880948d93 0x16bc436409587ae 0x1a7c34886170c4a) (w 0x262c2998881072a 0x219443085df097e 0xf541e984db09aa 0x2864261496987ae))))) (q (q (q (q (w 0x12cc06383d310c2 0x28661ea83d110ba 0x306c612c3670ced 0x141443e8b390f5e) (w 0x6e450c84d710ca 0x1084030806b0f1e 0xe9c1e883d30bbe 0x25a64b48baf10ba)) (q (w 0x107c23c86b10b09 0x3d4299812900c2 0x138426184bf037a 0xf441ea83d310c2) (w 0xb8c4b9441f8cce 0x141443e8b390f5e 0x31c20f84d710ca 0xf5442e8baf0966))) (q (q (w 0x25a43fb83a707a2 0x28661718940883f 0x262c4408c358d3e 0x136c26a886510c2) (w 0xf4c4b487f7083e 0x694096441f87aa 0x1840d2813292d3 0x198443485d90842)) (q (w 0x107c60583d107a6 0x1ebc2828bae9817 0x21740de81b110ca 0x30c61483ce986f) (w 0x2182061c12d0266 0xf4c07a810b0986 0x107c0614c3987aa 0x21c3648c0b186e)))) (q (q (q (w 0xf54605885d15b2 0x21e364808707a2 0x21b2061c90f060d 0x155c348441f9556) (w 0x18ac2b286908d93 0x5cc016812a921f 0xdec1d94c0b81ca 0x12362468586986f)) (q (w 0x21e261dc1a5078d 0x133a043c0870ca6 0x4b261ec4cd08de 0x1dc0944c3f837a) (w 0xed2621c1a31883 0xb941234c4586f6 0x21e043887c988f 0x1a3a624c2c50771))) (q (q (w 0x1abc3354c4b8672 0x16c2664c4d89be 0x1642674c4f8992 0x314e248858898a3) (w 0x178a4e4c6251391 0x179c4e44c558c4a 0xb940478a2e9393 0x1c423c84870f1e)) (q (w 0x9ec19c8912945f 0x23c0548185015a 0x121c030878f0346 0xf4c5df842108f2) (w 0x244e1e888730fa2 0x21b431282150b81 0x172c2ef85d30fee 0x12fc07a85331226))))))) (q (q (q (q (q (q (w 0x30441ea83d31466 0x21f2436c3d507a6 0x21b404349138d2a 0x2ba2436cc0d10f2) (w 0x30ac1348505182a 0xee41da8afd1372 0x2ba61bd88710f9e 0x2ba4608c65d10b9)) (q (w 0xa642d2862095d3 0x1b841888bbf0ec2 0x1a1434380fd0c92 0x2bf42b685711322) (w 0x1acc574865d10ba 0x1c21583a706f6 0x1e44085690012 0x2ce2004c3870789))) (q (q (w 0x30344368913000e 0x28bc5df4007905a 0x21a404a85d90fee 0x19dc1b588130cb6) (w 0x13ec28287af1836 0x309c42e887d15fa 0x1c6068879010e 0x10ae23c8572800f)) (q (w 0x34c40983610185 0x1aa40de8c03018e 0x28ca061c7af10e6 0x21141ea83d3085e) (w 0x219442e87af0186 0x30e003882d0cba 0x14cc2c284791845 0xf4c32d8869097e)))) (q (q (q (w 0x30c0d9852507aa 0x303443c800710ca 0x30e00388650d4a 0x313a217c4590ced) (w 0x30c43084d70aa2 0x1e0038865010e 0x21f2043c1a70251 0x41c0944007800e)) (q (w 0x11662ab85848187 0x21a2d2c3611259 0x108406380f500c2 0xf541e984b31466) (w 0x217426b886107a2 0x1a9443e408789b6 0x244e32d887c90db 0x21c517c5d910d2))) (q (q (w 0x21b64368588810f 0x69c4368479177d 0x914166822095d3 0x153c2bf4c038492) (w 0x21a42ec8ae8982b 0x2eba574c0870cc6 0x2ba657484fb185e 0x108260dc54709f1)) (q (w 0x2b62611c3d107a6 0x30ae42e83d107aa 0x30be248852310d9 0x125c0458c290265) (w 0x30bc436816f050a 0x34c3d781b302da 0xf545d784b309f6 0x2174409800707a2))))) (q (q (q (q (w 0x309c0438ae91856 0x21b60de8586810f 0xc4a574c5f30cd5 0x303443c4baf86f6) (w 0x2ba043c0871853 0x2ea2615c4950106 0x1f3c5854ba98d2a 0x31c4bd47cf90e2)) (q (w 0x2c2e11185f490e3 0x4aa617c18f0769 0x12bc42e4c578216 0xf441ea84fb184e) (w 0x316e10d85c098b3 0x3176409865f10f9 0x21e41eb83d11831 0xd6a60cc605181a))) (q (q (w 0xcf451087af1752 0x1a5432e867710ba 0x21f462c88730fa2 0x2d6a62fc82d05d6) (w 0x305c3d784b30336 0x1c1e883d51736 0x20b462c808710ca 0x1f3a003cc2710ba)) (q (w 0xbf404a819104ce 0xd6c14683b50766 0x28845cd87af0cde 0x21c43288730fa2) (w 0x22041bd82eb10fa 0x303443c8c1918be 0x3044003833d105a 0x26d4608400790fa)))) (q (q (q (w 0x2ce433b83670f5e 0x21941ea8007108a 0x306443e8c59010e 0x196c43e88691842) (w 0x84c190400790fa 0x1f3e06389bc810f 0x4b2416c10d17a5 0x18342cf49bd95b2)) (q (w 0x2ce635289349443 0x107a5adc2990811 0x28b4440441f8426 0xf4c25f80070a76) (w 0xbe43284b9b87aa 0x30461c7831a97a7 0x1fda04ac09518b9 0x1c1e98095083e))) (q (q (w 0x1c19081f10bb2 0x2e6c43080070222 0x256614891310d2 0x107e6068a2f10f1) (w 0x2efa430cc390261 0x1ebc4cb8c230136 0x6ec0d988450f1e 0x2544328189037a)) (q (w 0x308c03088608137 0x4a220fc41f0136 0x26c61c806115b2 0x136c42e85d91846) (w 0x25443283d107aa 0x244c4348c0d10f2 0x6cc2c24095883e 0x25604a8c5c8137)))))) (q (q (q (q (q (w 0x241220fc1a70259 0x14c581478f8222 0x218638182088f5f 0x244e24487470e0d) (w 0x1dca517c8f10629 0x223c00b80110036 0x36c072877295b3 0xdd4059899c9737)) (q (w 0x2efe1888bb5062a 0x18f2495c2cb1255 0x19dc1ad8629059a 0x114c2728430981b) (w 0x171e31285c6982f 0x30661bf83811271 0x16bc2d982990409 0xd9c35386769843))) (q (q (w 0x33406a86c69847 0x2fe05f8a24984f 0x2952512c5111835 0xe643464c1b8d2e) (w 0x30e619a82629853 0xa0462cc1090635 0xd4016823e98bb 0xe4017823e805b)) (q (w 0xd642f82fe805f 0x4b242fc107129d 0x10542b9494f89c2 0x1aea630c4bf18bf) (w 0xc0c17582ef0056 0x132a35dc4ad05fe 0x21aa631c11109ae 0x2bcc0ee4c658bca)))) (q (q (q (w 0x1c3c36186f901f2 0x12c2614c678e26 0x4a2634c0f9062a 0x1ce43394c6b8346) (w 0x31be29d88e298db 0x297a638c109063d 0x47c49d4a5f94fa 0x70c0df8bfa9277)) (q (w 0x70e08e8320837f 0x2b253ec39d0635 0x1302639c4970376 0x1ebc098491d923a) (w 0x31de1b98ae098eb 0x31e630b85330d21 0x27b2004c1a50011 0x27b65f18a591482))) (q (q (w 0x1042520c98d0811 0x4a25f1c5c108e2 0x21a63dc10d00e2 0x2f8c4354c7d8212) (w 0x32061fb8a2a98ff 0x6fa641c2e30789 0x6fe32d87dd0bb2 0x1faa3eec33d12c5)) (q (w 0x1faa0dfc7e7037e 0x28c20dfc1bf0ca6 0x19743ea47e7818e 0x2aca0dfc7eb037e) (w 0x11b42c447d58c5a 0x258e33686508fd7 0x2d3c22f86471315 0x321623c85769463))))) (q (q (q (q (w 0x2b8a643c0750265 0x18946144ae3867a 0x12443214c898c22 0xadc4b94c8b8c1e) (w 0x10be290842e991b 0x161a647c3730d1d 0x255a648c1bb092e 0x185c4db4c9386ce)) (q (w 0x325619e83cc936f 0x1d0264bc0610849 0xf5c39e474187ae 0x1cfe1eb873e8e7b) (w 0x2b0a1ebc3d70b19 0x1a9c649458d8d2a 0x2afe34e8abe9927 0x2a82555c5cd1555))) (q (q (w 0x17345a54c998b9a 0x305e2fc8c169697 0x2f7a64dc5cd1645 0x1a7c4f64c9d8026) (w 0x2b3e2e88ace93db 0x2eea64fc5d11705 0x17a46064bbb833a 0x2d762258b5c981b)) (q (w 0x12ba650c1d11261 0x19c4cd8c2715aa 0x1074210848108f6 0x10c256ac1bf01aa) (w 0x26aa651c4fd0a06 0x177c5f249ab8b16 0x329608e882a97cb 0x266c3368bd30965)))) (q (q (q (w 0x9cc0118041160a 0x2aac20e8421089a 0x17342c585970b36 0x2b8c3fc444d837e) (w 0x1764571c82f1342 0x18bc2a9868a97a7 0x2cc590899c994f 0xc0417e8291064e)) (q (w 0xbac4d383150456 0xbf24cec1bf03f6 0xbac4ce822b04d2 0x84180499d83f6) (w 0xc2400382eb133a 0x7ec2e8899d845a 0x17ec654c1d10b16 0x1cfc3284cab959e))) (q (q (w 0x32be0ec8300995b 0x1a2a658c49b1341 0x1a7460e4cb38d2e 0x32d60d08172983b) (w 0x1eb265bc1a70265 0x7ec3114cb98a4a 0x12cc6138ca29977 0x90265ec1bf1342)) (q (w 0xca41884cbf8be2 0x27ac2d84329864e 0x3306149829113d7 0x162c661c3ff0b5d) (w 0x331e34c868e998b 0x32425aac8b916a9 0x12c2648c54f09ae 0x28b446d4cc98c96))))))))) (q (q (q (q (q (q (q (q (w 0x912666c8411997 0x3ca667c0710422 0x150a668c013001a 0x234c669c7110ea6) (w 0x66c0a54cd59102 0xc520c3c185030e 0x35a66bc0f705e6 0x33660df86b50da6)) (q (w 0xfe448484610845 0x337613381de99b7 0x4b266fc6f703bd 0x4ca670c10501ba) (w 0x15e2671c4db037a 0xb8c11f4ce5831a 0x33a6318869299cf 0x2922675c6a711a1))) (q (q (w 0x181a524c5c90c06 0x192c2cd859704e6 0x4400d878699db 0x160a677c79d002e) (w 0x3e466c47eb8fd6 0x153c2684cf181ee 0x1244291858499e7 0x29561ca8a5499eb)) (q (w 0x30e2521c3a31485 0x5b40b782af050a 0x3f2142c181125e 0x30e61898311008e) (w 0x33de02c805d0995 0x33e602780530995 0x33ee336853f0d01 0x24e2477c8ef0d05)))) (q (q (q (w 0x33f60df853f0a82 0x2c4a67fc5d90839 0x112c2ba4d018d2e 0x6fc4ee4d038aee) (w 0xf0e0df83c293bb 0x2b32431c1bf10c5 0x6fc35a4acd837e 0x2e0df800a8d6b)) (q (w 0x266a35cc1bf0d71 0x6fc363499b837e 0x1af60df86bc8d8f 0x1c4a361c1bf0d85) (w 0x6fc38a4713837e 0x1c3e0df870e8e2b 0x1c2a360c1bf0d81 0x6fc128470b837e))) (q (q (w 0x28d60df8a3484a3 0x2df2592c1bf1649 0x6fc49c4b7d837e 0x2dbe0df8b6e9273) (w 0x2cf2164c1bf0591 0x6fc5df4b3d837e 0x30660df8c18977f 0xd235dc1bf0d75)) (q (w 0x6fc6134035837e 0x6fe0df8c66984f 0x137626e84d51141 0x91a633c0db10f5) (w 0x702682c0710422 0x1d32683c6c30e0e 0x1b0c3894d098e6e 0x188435e876e9a17))))) (q (q (q (q (w 0x23744c584670802 0x84c2f285c09a1b 0x22640e887fc9a1f 0x344e03b823e9a23) (w 0x1bea68ac4870f41 0x81268bc1dd0d86 0x31b268cc70f0e06 0x31b63288b2509d2)) (q (w 0x4c268dc53b0d0d 0x5c3d84d1d80e2 0x347e456801b0022 0x2dba690c6c70861) (w 0x348e1da83bb06ea 0x349623d83f90839 0x349e18a864d0b61 0xc02694c1170999))) (q (q (w 0x1f545ec4d2b83a2 0x91c01882408fab 0x6f426b858897b3 0xa2414381729a5b) (w 0xa260e389e2850f 0x9c68b49e38b86 0x1672697c2fd05fe 0xf942ec84b305f6)) (q (w 0x15041fc84be9a63 0x1004613873e9a67 0x1ae44914d3587fe 0x34de0eb82fc9247) (w 0x34e610a840f0b89 0x266a69dc0b319b1 0xf9c2bc84b108f6 0x14d439d4d3d87be)))) (q (q (q (w 0xa4c3104d3f8a72 0x350e1ef8d209a83 0x2fc26a2c38d1079 0x22b26a3c6030bce) (w 0xf045318d4709be 0xc0432689be8783 0x2e8e0358ba294c7 0x7442ec82b70462)) (q (w 0x352610985c89a8f 0x351c6a5c2e3100d 0x4b26a3c3c1119a 0x23d447180c701ea) (w 0x2d665ac85c09a9b 0x201c2ef806b0c06 0xadc67785e105c6 0x2334221843f0872))) (q (q (w 0xb9c6a388b90782 0x351e2ef8d4a8783 0x180427d867711a1 0x354602984109a9f) (w 0x223c6a9c65d11a1 0x355e2cf88b89aab 0x89c09480c71261 0xbac18989a701ea)) (q (w 0x17842e04d5980c2 0x35760e882309ab7 0x180c2e0805d0b7d 0x35861f284b29abf) (w 0x208c6b1c65f11a1 0xc421e0c3c11acb 0x7ec1174d6783f6 0x359e1758d669ad3)))))) (q (q (q (q (q (w 0x230c6a583731a8a 0xf066b188230782 0x3516081810d0e55 0x34826b5c8f31079) (w 0x17546a54d6d81f2 0x35be28285789a97 0x20f26b8c52f02e5 0x7c40fd8d73863a)) (q (w 0x23346a5806b045e 0xadc1738cef0caa 0xf04221843f0872 0x35a26a5c8b9100e) (w 0x42c18f883d1746 0x201c2e883c1056e 0x10fc2218b751a96 0x7ec4d84ba38872))) (q (q (w 0x32ec53d883c9aeb 0x201c6a585a10782 0x3b467143c19746 0xf0617183c09747) (w 0x27fa671c71516d5 0x347a4ffc32307ee 0x3572626cc4d17e2 0x172c2f08b5500d6)) (q (w 0x352e221843f0872 0x2d626aec1f10b81 0x33bc15b8d4700d6 0x2334171880705ce) (w 0x110c1e088c3189a 0x2d663018439087e 0x33ba39ec73d0ca1 0x10e415b82e71a96)))) (q (q (q (w 0xf044618443087e 0x313607281288783 0x201a6a2cd45063d 0x13021e0cb590782) (w 0xb8c1e04b5981ee 0x374075872a8783 0x16402a81869a8f 0x37c0964d778026)) (q (w 0x14c629885829af3 0x35926bdc3e51171 0x16453343c18782 0x1aac24b863a80b3) (w 0x18043018bf1115a 0x35f6332888e94cf 0x23426bfc1110261 0x125c31d8d818d4a))) (q (q (w 0xba46c1c6030c02 0x361612e82570782 0x361e02d80571359 0x362621f84b90821) (w 0x18041ee83e51aad 0x33432f88229aaf 0x10c44cd86c70966 0x10742408adb08f6)) (q (w 0x72426a888f1aae 0x8bc115806700d2 0xfdc43985f70bbe 0x363621f84109b17) (w 0x107444781c91aad 0x18ec23c84d50456 0x36346c586b30bbe 0x22b440382b70c02))))) (q (q (q (q (w 0xba453388cd1b0a 0x7c41fb83c104ae 0x180c2e0825d1abe 0x10442638a009aaf) (w 0x86c6ab843f0c06 0x97430185c11abe 0x355e30185be9403 0x22b43018d5d1329)) (q (w 0x20f446a88551b0a 0x103c62d49958782 0x9743018995113e 0x44450d49959aae) (w 0xadc2ef822f00c2 0xba453388cd100e 0x28041e0825d04ae 0x26542e081f11aae))) (q (q (w 0x10fc6af84110c06 0x357c6c449959aae 0x39406d83da9437 0x234262dc1af0256) (w 0x63c1dc83730b1a 0x1840888c5b0f7e 0x286c44f85df045e 0x17046af81f10436)) (q (w 0x22b46ab8a01132a 0x180c53388cd1b0a 0x201c42a82b70fca 0x9741e0825705d2) (w 0x2342500ca5f132b 0x353c41187bf06d6 0x12cc2578cbd0196 0x11ec218899b0d8e)))) (q (q (q (w 0x2b6c03380690902 0x223c1f28421083a 0x280426b88ad09aa 0x201c43985f707ee) (w 0x178445c86390b96 0x353c563436b932a 0x223c1d983e5067a 0x208c18f866506e6)) (q (w 0xadc088822b03a2 0x7c445c83c110aa 0x1784301836b0b92 0x201c4ca85cb0c72) (w 0xf946be882286d7 0x201c118842103a2 0x11846904a019172 0x1074059844b09ca))) (q (q (w 0x12cc25784bf0986 0x21cc2fb849b07ca 0x28040348d551437 0x10fc1fb8411007a) (w 0x227c45c8807056e 0x8ac0e88d649403 0x280452fc5c903e2 0x201c15b860306d6)) (q (w 0x26542f088b90b96 0x28065e988d086d7 0x172c15b860314bd 0x201c4ca85e11172) (w 0x299e0f885c894bf 0x22b44c08c9111a9 0x266c2cd847b044e 0x21cc2fb864f0c96))))))) (q (q (q (q (q (q (w 0x2b1e034806707ca 0x227c5638a011ac9 0x19c0348b5d1436 0x297c1fb8421083a) (w 0x18e42e582e907ca 0x23341b5883d10aa 0x26542f088b90bce 0x201c12e83c104ae)) (q (w 0x26562f4836b9aaa 0x1704109897f1079 0x2154301836b056e 0x252c349497f8782) (w 0x180c15b897f11aa 0x1e724bfc3c110aa 0x25fc500c19105ca 0x17a41b583c110aa))) (q (q (w 0x2b124bfc8ad06d6 0x26542e04a1b8c06 0x2b164fa831094bf 0x2342563c0e70f7d) (w 0x25fe4bf86031966 0x3041ed80ef0295 0x3d418381810b7e 0xee418b833d0312)) (q (w 0x23541d2837b186e 0x7c410a823312fe 0x98412e87e50c06 0xc241b582b70886) (w 0x180c2e083c110aa 0x8ce6ae89a681df 0x1a4c46a497f8c06 0x316e301837306f6)))) (q (q (q (w 0x316c077897f1045 0xdac2f483c110aa 0x20f42f48a1a81df 0x3be1b580ef12ff) (w 0x286e301805d14bd 0x297e380826f0e15 0x235262dc56301dd 0xf0442a8c5b1326)) (q (w 0x17040f880ef0a66 0x10444bf89950c06 0x3be1b5843f1436 0x170a4bfc6031a91) (w 0x16fa4c9c603132a 0xdac30189930472 0x13bc3ae40ef81de 0x1af425184c10ca2))) (q (q (w 0x162c43983150406 0xdae2fb82510e1e 0xdac07c830f177d 0xbfc1ba81d703b2) (w 0x21cc2fb83b305fa 0x230c1758bb5056e 0xdae1e0885501de 0x2c124c9c65b11a1)) (q (w 0x2ee467f499590e6 0x162c2e6899507f6 0x127422980ef1186 0x165c17d84b3096a) (w 0x230c2c585cd0b36 0x354c447834501de 0x19da4cac3c110aa 0x265250dc5250d4a))))) (q (q (q (q (w 0x22e46a9888f07ca 0x2ec446a4c5b9326 0x20f46abc37b1a93 0xecc1b9860318b2) (w 0xf0442a82b718b6 0x21541bd8d729abb 0x1a326bec3730782 0x35f446a8d858d3a)) (q (w 0x23426c4c60306e6 0xcf41a387bf1436 0xadc3008d890766 0x32ba50dc3c110aa) (w 0x28041dc4d8981aa 0xf0442a82b71b17 0x35ca50dca1b115a 0xdcc6be8c5b06d6))) (q (q (w 0x22e46ae889f1436 0x12f418b436b9326 0xdae1b58d649437 0x316e30183731aad) (w 0x39c6abc10b0251 0x1e740c587bf1abb 0x316c1dc818905ca 0x208c1e08855056e)) (q (w 0x35f632988d09ae7 0xdae1b58d8d919a 0x1c526c7c3a118b1 0x23726c8c33f068a) (w 0x4241904d9391ca 0x35d62e88d749b2b 0x22e46ba86591045 0x201c07788c3056e)))) (q (q (q (w 0xbbc5664d978caa 0x365441e4acd85da 0x10aa6cbc36b1b2e 0xc6c41e442b89f6) (w 0x360c4564d9986e6 0x97412b83c105d2 0x2c6c4c042e986d6 0xf944d54d8383f6)) (q (w 0x367635c89269b37 0x2604033806905e6 0x7ec1bd8d69062e 0x21cc25c81c3107a) (w 0x3bc46188070baa 0x21546cb88cd06d6 0x36626cfc2b70782 0x13146c188e501ea))) (q (q (w 0x227c29d83ff11ba 0x23342ea82e91b3e 0x230c1e088551b2e 0xba61b5880701de) (w 0x363e1748d8f11a9 0x16cc35c83ff124d 0xc5c188864d05e6 0x3bc461887306e6)) (q (w 0xffc5f64927907a 0x2fb42b1889e97db 0x1a449386930a66 0x20f40fd822f00ce) (w 0x175415b86031b1e 0x235407788c3100e 0x2a2a174c36b05d2 0x3632545c40701f2)))))) (q (q (q (q (q (w 0x1a449342e985d2 0x20f40fd8d6900ce 0x3bc46182b70742 0x363e0fd8bec924f) (w 0x249c6cbc6030d19 0x2b1a493c2e90b96 0xdcc6c54ac7831e 0xf0442a82b71b2e)) (q (w 0x1caa493c927100e 0x4046214d8b81b6 0x18e44934d9781b6 0x1be4387492785d2) (w 0x18e631c82e89b33 0x2c6e0fd8b1b0621 0x287a6cfc661111d 0x180c49388ad0c72))) (q (q (w 0x249e0c483b88c73 0x10fc12e84131b0e 0xdec18480ef056e 0xf0442a863911aa) (w 0xdec4f04a1f89a2 0xf0442a863911aa 0x21542a888ad1402 0x2b124f0ca1f0782)) (q (w 0x201c0fd8a1f0a66 0xdec07788c313c2 0xf0442a863911aa 0x2f3409549e18216) (w 0x70c41e4a01899e 0x33449149e193c2 0x360c50d8ac4943f 0x201c50dc1fb06f6)))) (q (q (q (w 0x172c6ca883d06d6 0x215407788c305d2 0x227c31c88d50782 0x8dc10f42e993c2) (w 0x1745ff423780a2 0x31421b5c21f043a 0x158c18c463980ba 0x180c31c82210826)) (q (w 0x3bc174843f04ba 0x198445c431989aa 0x230c17481f10c46 0xc6444f89e181de) (w 0x2f362a884c88633 0xdac21f82110826 0x97407782e909a6 0x314431c822098a3))) (q (q (w 0x3bc174825d09a6 0x35ca269c9e1113e 0x7c441e821d1366 0x97407782e9046e) (w 0x1aca10ec3c110aa 0xb9424c863b0cba 0x10fc21c86030472 0x134c33382e90c02)) (q (w 0xdaa11cc3190782 0x278444f823909aa 0x8e617480ef04ba 0x104a18cc7150eed) (w 0x264c45c436b80ba 0xba411b878e8933 0x227c10e825d01de 0x3bc46184990c46))))) (q (q (q (q (w 0x227a10ec2e903e2 0x2aac11bc4d707fe 0xba40f88499043a 0x88210ec0ef1186) (w 0x227c2a78cf718c6 0x2aac1fb823707fe 0xba40f8825d0932 0x87446a80ef1186)) (q (w 0x265445c421d915a 0x64403642219326 0x1ae41dd84250d9a 0x266c24f82210902) (w 0x100c2cd8cbd03b2 0x21cc2fb822307ca 0x162c11c888f056e 0x17345558aa108ce))) (q (q (w 0x22e41e08855043a 0x7c407788c31326 0xadc4d8880705d2 0x22e42e682e903e2) (w 0x359407788c31326 0xdec34340ef9b1a 0x74417e421d8a76 0x8de1af87be8443)) (q (w 0x8e646e864b1985 0xba60e983e90b35 0x2a021e0c0e90259 0x15c20944d387ba) (w 0x1e3e1c683ca8c73 0x265629e86190d01 0xffc250853f097d 0x2a06360876493c3)))) (q (q (q (w 0x8c2550c6c316dd 0x1222628c1cd057e 0x118434047438e86 0x44c0714c6388c6) (w 0x74c1f6859a81c7 0x7f42038aaa99ef 0x109422785789ae7 0x2d1c2bc4d838902)) (q (w 0x1af26c3c48107c2 0x36126c6c70f03f2 0xfdc4bf4d858742 0xcf433b4d959186) (w 0x368625882ff09f6 0xc6c6d1c05b0821 0x25fe21f821312fe 0x271e46a8603138d))) (q (q (w 0x5fa6d2c3e10839 0x4ea0b3c0a702ce 0x1c2c3804da7865a 0xddc3894da98382) (w 0x26346a04dab86fa 0x36b65a58a02931b 0x8bc07c80230d79 0xa6418b8cd70456)) (q (w 0x1c443b686211a82 0x36be43985f70e76 0x36c62f08d7b0841 0x196c1a389791171) (w 0x25e606380e50f7e 0x352c21183ff1185 0x125c3ce82c500d6 0x1a9431e863f08f2)))))))) (q (q (q (q (q (q (q (w 0x36ce07786010c06 0x330c31185ad0899 0x230c2c58d3307ca 0x223c2f488b90936) (w 0x18f432e88070bde 0x17dc30186a51b66 0x208c07788730c02 0x23446be88cd1ac6)) (q (w 0x17d2226c8ad10aa 0x201c1628d4b0cb6 0x2f3c0984d4b9afa 0x19da6d9c11109ae) (w 0x36cc0d9857d06de 0x125c3ce8d4b0bd2 0x95c352863d0c7e 0x3bc30082610c06))) (q (q (w 0xdbe6b1882310aa 0x19dc500833d10e1 0x352c0d985250bd2 0x223c3ce8c310f7e) (w 0x18f431f865d092e 0xdec18980f50d4a 0x135c1b7883d05d6 0x180c468844d113e)) (q (w 0x21540778601087e 0xdbe4568d631046 0xecc11881cb1b55 0x10c2226c2c500d6) (w 0x3bc3c7457d88ce 0x3092438c6a9037a 0x3682612c6a90a4a 0x352e17586010936)))) (q (q (q (w 0x34c6a584f1113d 0x21c441e8c250f7e 0x1804354865d111e 0xdbc4688d631046) (w 0x1c46a3436f915a 0x2502438c12d0262 0x155c6594d4b8d42 0x235446886031b43)) (q (w 0xbf21b7c8ad06de 0x360431e4db384ce 0x22b407786010c06 0x1e721b7c36f0b96) (w 0x36062bb88ad890e 0x253a6dac3731b25 0x19742704db781ce 0x1cac4bc80730256))) (q (q (w 0x1efc3ce813f011e 0x15a46be818f0322 0x25e6403882306de 0xd144478adf1271) (w 0xdbc43985f71aa6 0x128446e89dc9b73 0xeec15f89390cda 0x15dc681847b1b72)) (q (w 0xdf40c2818112f2 0x159c43985f706e6 0x12e4221843f0ad2 0x201c1b7853b1686) (w 0x159e46a8d631046 0x27440e884190b35 0x17242f081f11172 0x19141fb88c30b7e))))) (q (q (q (q (w 0x2394342898b11ba 0x25e61b7853b0c06 0x25e26dcc3e5105d 0x358c41188d50ace) (w 0x159e4688109100e 0x1e744bcc2c5132d 0x6240cd81a30f7e 0x12041f184249b77)) (q (w 0x262c2338daf1a1a 0x239434389671ab2 0x26cc1bd80f703e6 0x159c41e8a1b1322) (w 0x14ec43988071b76 0x358c411836f11aa 0x159e32285b087c7 0x25fc0f88bed1185))) (q (q (w 0x36524bfc4b918b2 0xdcc472898b11ba 0x25fe1b7853b12fe 0x1ae41a281d505f9) (w 0x16b40e087010e16 0x2394343898b0532 0x26cc1bd80f701f2 0x21cc2fb82eb1322)) (q (w 0x26461b7853b1686 0x88c4c8897f1079 0x358c41188d507c6 0x25fe1c68c7087c7) (w 0x6fc38780f71469 0x9c0e881cb1323 0x21cc2fb897b05fa 0xdfc175836f0a76)))) (q (q (q (w 0x1ac2114c718702 0xcf467583c89ab3 0x2354077837318e2 0x21540d28d631046) (w 0x2cdc2b94c7187c6 0x178424081cf1172 0x119c2e18daf1a1a 0x262c46180f707ee)) (q (w 0x359c18981f103e6 0x269c472868712ce 0x25fc41e82eb18e2 0x235429d88730c06) (w 0x21546b1882306de 0xf2a638c80707c6 0x3436077837319d6 0x1a9c46185e90c79))) (q (q (w 0x343447288d111ba 0x3bc3008603034a 0x31c41b788d50a76 0x10421f1c3e310aa) (w 0x2342638c5bf1abe 0x19e44e38d0d8d2a 0x1d462649c787c6 0x2fa60778be8989b)) (q (w 0x72c1ba83791321 0xbf41d981cf03a2 0x20f417588730bee 0x1af24c8cd65138e) (w 0x335c5178d5f81f2 0x36561ba870e945f 0xae41128a2f134e 0xbf44c881cf0396)))))) (q (q (q (q (q (w 0x20f417588730bee 0x35324c8cd65138e 0x223c34a8d4f09c2 0x264419e8d5311a2) (w 0x12e42b488551b76 0x35f41b78d65100e 0x2fa41f1499187c6 0xecc11289a6945f)) (q (w 0x353e58888d09a9b 0x180c51789910a66 0x17a4638499187c6 0xb1a517c43f0c06) (w 0xed438c82670322 0x3dc18786b90766 0x2ed45f6820311d2 0xbf40138a2f1186))) (q (q (w 0xbac25c887305fe 0x88c6b289c7107a 0x12c238cc36f1322 0x1c4c65186c301aa) (w 0x17dc5da88df0e2a 0x126c175836f10e6 0x31c62708130945f 0x230c52485bf0476)) (q (w 0xfdc07a80f7145e 0x2424471819b18d2 0xcfc44787bf0936 0x1c646a98345068e) (w 0x9843f2860304ae 0xbac1f184b90ad2 0xdbc6b289c7107a 0x215211dc9911afa)))) (q (q (q (w 0x8ee1f1823b17d2 0x353a38cc2031515 0x8ec29983e30c06 0xa5414e85b08477) (w 0x1cc070872a87c7 0x4a43df879d00a2 0x6240c78191158e 0xc841b983b506de)) (q (w 0x8ec44f8111063e 0x26465b4822a8fcb 0x227c4e3c111063d 0x29261b98a2f8476) (w 0x1262545c6031761 0x27d417e8ac783a2 0x227c5458b6991aa 0x1f944118a490476))) (q (q (w 0x2da25f4c855100e 0x1f944118be90742 0x1f964038a4910aa 0x365c072893b0e55) (w 0x6443df879d1886 0x4441b783b5031e 0x1f945b4c23b113e 0x35023f2c8551492)) (q (w 0x17243bb83f716a2 0x1a1c0f882290e2a 0x2a2c46a8ac51686 0x316c2fb86030b42) (w 0xafc1b7823b113e 0x2b146a44be98572 0x180c5f488c303f6 0x2fa611d889f18b6))))) (q (q (q (q (w 0x19e42b18d0d1741 0x9741d98be9074a 0x8ec44f8c5b04c2 0x2e8642a87e5107a) (w 0xecc4d3822505f9 0x2c3704be985d6 0x2cc0138d0d9872 0x23cc4d382fd008e)) (q (w 0x208c6a4c2eb12f6 0x1efc3ce80771aba 0xed40c4818f0322 0x227c62d836f10e6) (w 0x2e844038d4f8476 0x1f9642a87e5107a 0x6240c682370789 0x18fa11bc36f01de))) (q (q (w 0x15dc23c8ba199d6 0x3bc3008603046e 0x294c1e2423786de 0x97411b879d0372) (w 0x28743df423781de 0xdfc1c0870a9abb 0x2a2c0c988d50de6 0x367c06983730bee)) (q (w 0x2a2e411823b113e 0x15cc21284ad1b3d 0xdbc545848700d6 0x180c5d04a8b900e) (w 0x15dc23c80ef0c02 0x8dc1d3836f1516 0x7440e588b906e6 0x208c175897b05fa)))) (q (q (q (w 0xdcc517883d046e 0x8da517c8070fca 0x271a11bc7e506e6 0x34c6ae4a8b86e6) (w 0x1c444780970e56 0x4a426a807500ee 0x10fc12e8189025a 0x6e46204ba1818e)) (q (w 0x2e842bb84870f3a 0x8fa5d0c0c706de 0xc5439581f100ea 0x3bc07a810f020a) (w 0x25ec17e81c91742 0xdcc524883d05d6 0x1f94517823b113e 0x36c211bc2371046))) (q (q (w 0x230c2e485c107ee 0x28be30181f103f6 0x8fc28289d3123d 0x31c07381270f7e) (w 0xdbc077826104ba 0x6c44fe87be923f 0x1092524c36f0312 0x1e7424386631af6)) (q (w 0x2e861b7806100ee 0x744620c65b1171 0x27546a4883c9abb 0x208c11b823b10e6) (w 0x35aa3f2c7e51ac6 0x227c3f280f50222 0x358c41182370476 0x5cc21580ae846f))))))) (q (q (q (q (q (q (w 0x298a215c72b00fe 0x2cf23f2c1d107ca 0x17240f8822b0572 0x12bc56a850307ee) (w 0x1674461864b077a 0x7441f28d9b137e 0xdbc43985f70c06 0xcfc1a2865b1172)) (q (w 0x8dc6a9888f11a2 0x298e42a88071aca 0x165c35e87670c0d 0x12cc281864b093e) (w 0x22e41f289d3195e 0x24ec41e82eb0cb6 0x39406d872b007a 0x8ec44f8873018e))) (q (q (w 0xd1c3df88d1068a 0x21541b78d53111e 0x35ae509872a9a93 0x8fc6cfc5ef03dd) (w 0x35ac03882111a0a 0x35ae17a80ef04ae 0xdbc0c481af1b01 0x35ac03a81289b03)) (q (w 0xf9c25a4d6b9b02 0x5bc35c84fb01aa 0x21cc07e813f0dba 0x2c444d64daf8162) (w 0x23c02f84c71b63 0x97430181910f3a 0x24e2263c85506de 0xee427e847b051e)))) (q (q (q (w 0x17dc2ba85771a06 0x10aa681c36f10e6 0x1e7403b812b098e 0x11c68181911b5e) (w 0x316c4d388f303e2 0x35246c08d6b107a 0xcf411d889f01de 0x1efc468833f068a)) (q (w 0x8dc6a9888f068e 0x298c42a8d6506de 0x20f462d88f28857 0x359421580f50222) (w 0x10ae11d889f10aa 0x3bc5248ceb0799 0x8de2158237067a 0x10ae0e8858b1339))) (q (q (w 0xf0211bc2371aa9 0xf9448c43c18362 0x4a24cec9a11233 0x28bc0308229124e) (w 0x8a611d889f18b6 0x15e41d68d5d1321 0x13ec29784791323 0x39403f8173015e)) (q (w 0x974395809700e6 0x3bc221843f0872 0x60409f84a50ad2 0x14cc1b98dbb030a) (w 0xc8a524c36f046e 0x14cc22182611aee 0xafc49c4a63846e 0x17dc2b685030776))))) (q (q (q (q (w 0x26441b7823710e6 0xcf41b880af08f2 0x25c524807300fe 0x61409f8a630e56) (w 0xddc1be8dbb0302 0x1a4c46a85370a7a 0x974301825706e6 0x14cc077843f04c2)) (q (w 0xbd41b78855046e 0x26460728d8a91ab 0xc8c31e85bb0825 0x10fc301867509a2) (w 0x8dc29980ef0c02 0x5ac0bc823b113e 0x1fc0398173014e 0x284c395819b01de))) (q (q (w 0x64462446019322 0x1fc3008d708ceb 0x10e44c88a130e56 0x66c1b785690886) (w 0x29c0af81288c03 0x1804037808f02fe 0x129411b853301de 0x235433a879d0336)) (q (w 0xdbc40388551aca 0x235620984d08c03 0xcf41b88db91881 0x201c13082570c02) (w 0x26d21b8cd6505ea 0x1722300cc310c9e 0x8a44618991081e 0x316c4d38d6703e2)))) (q (q (q (w 0x18043df8371107a 0x227c30188551aca 0x8a61b788070476 0x6240dc88ad0af1) (w 0x3bc1e2437186de 0x3432456c2290362 0x1a41138301019a 0xdcc4d381f9145e)) (q (w 0x1a6175823b10e6 0x1a4456836711a1 0x20f46b18823100e 0x24c2034c22912fe) (w 0x1a43df80d3158e 0x358c411897f107a 0x1332034c8070452 0x201e447822989aa))) (q (q (w 0x14cc11d889f00d2 0x2e844944069846e 0x2642447c06901ce 0x6445cb48ad9276) (w 0x1dc045879d02e6 0x10e412b812900ea 0xdcc6a2425786de 0x95c03a833d16d2)) (q (w 0x227c456819b0252 0x166a12bc0690476 0x26844e9864b05f6 0x196c45c83e50873) (w 0xcf403f817309f6 0x22b404b8db0915b 0x10fc12e86030e56 0x36bc46882370a66)))))) (q (q (q (q (q (w 0x66c4d38047067a 0x352444f8c5b11e6 0x215412b883d1a9e 0x8ec447882300d2) (w 0x24c41f281dc84bb 0xc05d80cd0966 0x1b0436e86f71872 0x131c1dc828f0e16)) (q (w 0x66c12e807110be 0x23cc4d388d103e2 0xbac1a2833f1a92 0x95c41e8d4f18b6) (w 0x227c2fb888f1046 0x215403482230476 0x12d401e8d3c8177 0x21cc2fb80c71a8e))) (q (q (w 0x310c3ce425786de 0x1a42bc8257090e 0x1efc2828855031e 0x208a12bc36f0176) (w 0x2ec3df82570c02 0x269a05dc36f10aa 0xf1411f837303e2 0xbfc498833d0392)) (q (w 0x1c408c883d05d6 0x6c407780c71322 0x4661fb84d081df 0x1dc3ce84870846) (w 0x208c077812900c2 0x8ec44f81b1111e 0x2ec1b782370a66 0x1540bf40ef80d2)))) (q (q (q (w 0x8dc2998871123e 0x3740a58d4700d2 0x694077844304c2 0x2e8409442578176) (w 0x1a405d825706e2 0xdbc07787bf0a0a 0x12d44c98d7a80d3 0x208c069836f0a0a)) (q (w 0x201c07787bf00d2 0x8dc299823b113e 0x1a611d889f0216 0x24c205dc0d50d79) (w 0x176424c40ef8392 0x1a66be88cd00d2 0x8de1dd83491b55 0x238c25f80491a75))) (q (q (w 0x8c211dc0950936 0x340212bc02103a6 0x5441d9425d8aae 0x1a5c34741518772) (w 0xdbe20384c284c3 0xdc61f58b47095d 0x36b221fc4e90ca1 0x1d342854407880e)) (q (w 0x10b428544438e6e 0x131e2ab8c1c8933 0x210446d86251b09 0x180e1d0858c8bef) (w 0x36ac2a08d4116c5 0x1914341472b8e1e 0x1efe1f584ae8f3b 0x1b1c403cca30862))))) (q (q (q (q (w 0x335c2fd8d209047 0x82241ec1fb159e 0x21561168231051e 0x331a42fc04b0459) (w 0x196c41b4871872a 0x8bc125820890e7 0x223e42a8cdd03be 0x194244fc37b0d05)) (q (w 0x1bec44748ad8ce6 0x22e635c86c30e02 0x17ec461c3df0861 0x28cc29f837b11de) (w 0x233624d84c308ca 0x7ec6b48cdd0459 0x247e32f884091a3 0x24a61168cdd045d))) (q (q (w 0xee249dc2e70791 0x9744144237846e 0x264640788271036 0x7444c9c3470605) (w 0xd341288722945f 0x181a519c2690e47 0x298e1818a4984ea 0xc0a563cc1f0f11)) (q (w 0x15f25a3c34503ae 0x36ac342868709d2 0x18c45d3457d8d86 0x2e5e32f8aba96d3) (w 0x2e86073835f03d9 0x223a5d3c49b1ac1 0x1c3439d86f70e06 0x194418689289883)))) (q (q (q (w 0x1bdc384888e9893 0x170a1ebc3d70e7e 0x13a4620488f972a 0x22e405c83d70ca2) (w 0x1bec2748c488173 0x1b1c36184310e7e 0x10641ff80b901ee 0x113c04a849b07f2)) (q (w 0x196c40e40b98092 0x3ea5cac82707af 0xf9c05c4c418d8a 0x2e624d84bf11c6) (w 0x31261f383f91a41 0x126c25880b90965 0xc8448f40b9974e 0x20a4608880e98b7))) (q (q (w 0x1aa41e64c1198b6 0x352c46d4cc786c2 0x22c2675c1bd198e 0x340e6758d018cbe) (w 0x22dc69ec65b119d 0x2e65d380b91a8b 0x21622bec6c70af9 0x7dc49c4d478cbe)) (q (w 0x21843874d49880a 0x352e195865090c3 0x2e826a7cd471021 0x354e3e18ba18362) (w 0x2e846aac65f0f85 0x17126b1cd471abb 0x71c1314d658432 0xc7c19083850716)))))))))) (q (w 0x14246904d6b80d2 0xfe46b8c0d10a02 0x2d4e0108b529aef 0x8c26bdc0d11245) (w 0x6bec021004e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,8633945524590058242210),(5,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,792726454290980997),(23,792726454291046533),(26,2150098844208105591415719610859524),(44,118758464290951),(52,235),(67,127005875314838),(74,67),(77,9445746397716005126301),(85,936844940499099788),(91,1270064574820999191),(92,31435539689726116253474836),(93,119989023840511190087385094),(95,999887088206897294),(97,87970863448199),(112,118209647976595),(113,117110270566547),(119,90713400713236),(138,1117010915222388856),(140,122060220317767),(168,292768063861006357),(179,4503242154706674700492680543191176),(195,67103426624814250410000526),(223,1182075622925584638699248678375628351238979588),(224,10847144907794660253702),(225,14429905062),(237,10773132750418941878276),(238,10773348923201055662084),(239,10773348927599370608644),(246,564567155771003225575670390932),(247,1026919682631049348),(258,10846928735012546469894),(259,11953940565911115702276),(260,10847144912193109417990),(269,819750800968704134),(270,4685968444013389815863),(271,1035923583082487942),(272,454896551270432809),(276,122060220833942),(281,8781695141197050732597),(283,122106193731489566722097181),(284,495453140528382039),(285,28412966877247168575610884),(296,1806001728584532012),(299,3837377657284981858309),(302,140204712927415),(304,1148557008301703358),(318,1153052362061512877),(320,113260906021007),(322,4746633559128831132592460893700244),(323,8744747577974843482260),(324,8634116660276118233255),(331,30239925592079),(336,9445602261084432236694),(339,77078356106882334879662240),(341,999899734335553686),(342,42540468506035234244706733728592011414),(345,77380661294717441678770326),(346,8781474434586324025489),(356,32038895664264827462058000),(359,8633945523490613641361),(365,869298093987987519),(372,468429893160738821),(396,1652879341253935148),(404,33539064520742),(408,155039394127890),(411,9298023808193998979227),(413,104466222637213),(426,8633945525139679756445),(428,8633927506343123763357),(429,9335106447525364908189),(436,17249017982),(437,126457663250599),(439,463918595878076423),(440,3837377684775725842509),(451,1053948428495978658),(452,9408893426020367302818),(456,118760209039496),(457,9445602261084499468448),(460,9408893424920318804130),(478,54429382639636),(480,972894630453682326),(481,314470321470415540720478142508),(487,80273342496835),(491,139100301328436),(492,887309742778802308),(493,896305396087570564),(497,468430992672546863),(503,12027736550504854511622),(506,116561924366468),(515,4464575992130507022343),(516,1648386740299874350),(520,117661570228358),(521,126457663250566),(527,123709554868372),(533,262474724200294771623815618598),(535,77380587521266241387331744),(536,15053020595190753755202),(538,923326993851793540),(540,31435797966661147397955637),(541,932334193106534532),(543,441403896880578610),(544,986377388634980484),(545,262472305979671133941301526556),(546,119860593524899),(550,8194407948685624773186483298574353),(556,9445881507354093682848),(578,436895898266763281),(582,77379554490087314904318097),(588,12839366271998668406812),(611,1148541614802862225),(617,972894627433259077),(622,119311306784854),(630,52232909922324),(632,1843415),(635,9371954918370892693659),(664,42540407589477549259031706478897791132),(674,311992929939422362203222278210),(691,554003234286264358),(702,1416241615450584450150274533054819426436694020),(710,140204712976574),(722,9445872482560035332256),(731,68010194893611054185111712),(732,131407277514886),(739,1148545463832068262),(753,1121527164602982497),(758,140754200338648),(763,1135034114790899766),(768,436895897461628957),(769,140204712976567),(771,200118431744044),(777,77380034150470326601253037),(783,1648386740300070990),(784,1648378493358686254),(785,56631627538470),(796,126457663250575),(820,1121523314164293729),(825,1819523526945357882),(826,436884902143926289),(858,1751936540138848260),(859,16710443045),(860,1769950938648330244),(861,230282539526695494737429979142),(862,1787965337157812228),(863,414377898519330836),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,1153061708313141438),(871,3350797),(874,3219733),(875,3252501),(876,3350805),(877,3186967),(879,3252503),(881,16979525716),(882,3350807),(883,3186971),(886,3318043),(887,3350811),(892,3252517),(894,3350821),(895,3186983),(897,3252519),(898,3285287),(900,3350823),(901,1769972931565568044),(902,14352044320389790793794),(903,1783483730447679532),(904,14499618272979467206722),(905,1819512527466643500),(906,1842030525603495980),(908,468430991934283783),(910,3350833),(913,32038895677780574146494492),(915,3350845),(917,4505289598187145576770025466120169486176075820),(918,3252549),(921,3252551),(923,14794766178158820032578),(924,14942340130748496445506),(925,14610298737421724516418),(926,14647264289761727758386),(927,224307217989731),(928,222108194734179),(929,262472305868950137102397882384),(931,3318097),(935,3318109),(939,3318111),(940,80273342496875),(942,1801509128435875898),(943,1837537925454839866),(944,3285359),(945,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(956,864771401797632064),(957,138548264091780),(958,1143994578694602878),(959,963850593599782998),(960,819735405523927094),(961,1035908187637710950),(963,657604719426961424),(967,1153027619761291424),(968,3984965149811403989012),(974,69826371149886),(983,972895729294057607),(984,1008886589873487968),(991,454914145604223053),(999,90719708946482),(1001,810728206269186100),(1002,77078356106882335349645474),(1006,1153060607592603709),(1010,454910295165706260),(1011,990910679572062229),(1013,9445746396616225054880),(1020,3984965149812410720297),(1027,8275485592107166052579144664465474),(1034,3837377668281373466660),(1041,144296507045541279525348927843585333706756),(1046,118759537934471),(1047,3837377668281373466665),(1054,140213118500505720982149428001397092171780),(1059,1134992872366907445),(1066,727940178934492589958258294790),(1071,3837242545447534395399),(1072,262474118076966323544475885574),(1073,2150098844208105591415721020260358),(1075,1117012568181407864),(1077,1044962120432017577),(1078,9445746397715736690881),(1079,9445804950009323200717),(1080,140204712902849),(1081,139100435546166),(1082,574473093641759578005508784260),(1083,382851052867067933),(1085,1116972980930379896),(1087,1035926876180766772),(1089,9445881513402145570985),(1095,70126220825214540153864254),(1103,572024230267854903),(1110,122106156801986368461291570),(1116,141574414324461043250913283661286479020036),(1121,123314344715806503187554370),(1126,8275537583775058351720477103677462),(1128,5922721126927988574507789111590916),(1130,8486502191234995634310),(1134,56631157776466),(1135,463924093772251215),(1136,846776247090651269),(1137,51682885672982),(1138,69825297276990),(1139,3837386676579804168214),(1140,56631157776406),(1141,1416241616446957777358985134688689933623803908),(1142,58337681405923517195878537),(1143,572017629976780822),(1144,51682885394454),(1145,34088551882774),(1146,50583374045204),(1147,14899937495),(1148,10134519894),(1149,16711581748),(1150,12080578612),(1151,130306355789908),(1152,1482872),(1153,138549270413376),(1154,123709554868360),(1155,495453140528439366),(1156,51682885673030),(1157,14295760960),(1158,12885590080),(1159,140754602811582),(1160,977373484559269928),(1161,10884011393588319059984),(1162,972859992011702336),(1163,140200014823574),(1164,468429892288667684),(1165,17114259606),(1166,572017632124526614),(1167,12215296054),(1168,572024229194113079),(1169,2435213424755130548228),(1170,855770251199168654),(1171,88515048620080),(1172,722988418703555085364703068164),(1173,8633945523490613698722),(1174,1153027620096778400),(1175,999885439275024526),(1176,30240126828564),(1177,2039860),(1178,1153060608197492924),(1179,16979230772),(1180,262470492037476332793191841836),(1181,9445602264933595349137),(1182,846776247359185044),(1183,12282150975),(1184,140754602696880),(1185,855784545856962695),(1186,9445786914167584997521),(1187,1148541612990840974),(1188,468429891147554852),(1189,105007722922016),(1190,17114530007),(1191,74961665921338909939384468),(1192,1842001935952134150),(1193,9445786914167115235473),(1194,1153060607593390268),(1195,1153060606586618013),(1196,810736450055700532),(1197,954851638131720256),(1198,963858837386477632),(1199,88521222914112),(1200,127554691555464),(1201,572011034853392434),(1202,47834460618772),(1203,69825498669118),(1204,118760209039508),(1205,77380587521269540660576461),(1206,46733808001044),(1207,1153027620230996128),(1208,10939973686),(1209,1153060605781213341),(1210,292763116192899092),(1211,292764215905853460),(1212,2398315442904628437009),(1213,32989040254996),(1214,999917327528231054),(1215,1581239),(1216,571992890495352870),(1217,972865490979455109),(1218,628941247698974383220416757902),(1219,45633759518740),(1220,105007051849766),(1221,572010484829143110),(1222,274854729019115366590001463345),(1223,274854729019115366590001463342),(1224,810717208602132532),(1225,292763115253374996),(1226,572024229798355023),(1227,292763116058705949),(1228,53332622712849),(1229,262468981064678267941168398340),(1230,468429892758446116),(1231,32989040255012),(1232,55531511914578),(1233,572010484829167686),(1234,139102919516317),(1235,34088551882790),(1236,549493036112338997),(1237,3837386693623106936873),(1238,628940642424331266672850813070),(1239,3984965149814021595204),(1240,3837377660034230853670),(1241,571992890495377446),(1242,436895898602479645),(1243,1153049061915222125),(1244,69822679752751),(1245,752170961121763378),(1246,7969714098251982585924),(1247,454917442998018089),(1248,77379886400858107520745629),(1249,140754603065559),(1250,1026926273861558336),(1251,14429962423),(1252,17114800359),(1253,9445804950007846592688),(1254,120411020517526),(1255,9445786914166779691165),(1256,454892702174330888),(1257,55531511914516),(1258,12953510038),(1259,8191210155471317213334),(1260,468429892288561160),(1261,1026919676791791668),(1262,314473646127153998484904353836),(1263,1026920776303419446),(1264,69825901322327),(1265,589330189420618157237992784041),(1266,105011884277870),(1267,53332488224785),(1268,67623992074260),(1269,4058752127206357917734),(1270,9408893426019696132256),(1271,140202498285725),(1272,8117553784115428565140),(1273,66497856775238581375606917),(1274,69825297104947),(1275,436895898602676292),(1276,436895898602283028),(1277,9297861628023502684180),(1278,436900846605959197),(1279,7342659925882056720471),(1280,69521204589668200392867988),(1281,47834460635158),(1282,6715317457704702353462),(1283,30240126844950),(1284,47833453846550),(1285,62870636653085369849487502),(1286,7674624745369370738828),(1287,1134986277444894785),(1288,999903581619470359),(1289,86321730322579),(1290,140203706269883),(1291,100616052572296),(1292,140754602696873),(1293,38387232159450402621153321),(1294,7010483410271739207822),(1295,210469755947025351500909035524),(1296,1044961020786090148),(1297,140754200363223),(1298,1139534415481462938),(1299,292766963879641105),(1300,76772545497186835041501237),(1301,83018967040070),(1302,2089143),(1303,3726535066004918345748),(1304,4685909891720273322016),(1305,32038895677780574347837468),(1306,14647138180723541983236),(1307,1153052362061488304),(1308,38387453524891684802445374),(1309,4058752127208035762198),(1310,1053948428160475298),(1311,70730609925541309285965986),(1312,311994441502525245713119985710),(1313,9408839390520346411162),(1314,1153027620230922385),(1315,7674638264415596716168),(1316,200118431744061),(1317,972895730301067411),(1318,468429892288282644),(1319,1153061707440644286),(1320,1148541614467588279),(1321,106115557138606),(1322,140754602959041),(1323,77379886400860857709117600),(1324,1153027619627049120),(1325,8412580035474758303764),(1326,13356163207),(1327,10884056418588134064165),(1328,468430991665971238),(1329,13429720619804935880724),(1330,1144039658134085701),(1331,130857387474983),(1332,136904768757976),(1333,9445786914167584997536),(1334,8412525992279229759508),(1335,8412525993378942713876),(1336,9445746397715736682656),(1337,9445746394417134698656),(1338,14429905059),(1339,9445746394417134690464),(1340,77379554476576516559077533),(1341,1035932380182225064),(1342,100617059352726),(1343,118757994446981),(1344,1643872141999194156),(1345,16711999713),(1346,9445602264932722991264),(1347,1144039658134380649),(1348,1026920778719633462),(1349,14429904959),(1350,140200686051494),(1351,8117414171977224265876),(1352,56630687973398),(1353,127558852092039),(1354,140754603008222),(1355,8302021240249378193558),(1356,127008962560166),(1357,468418346275381265),(1358,8191210148874247389329),(1359,7674638256168252801159),(1360,2150098845719447346883892655210500),(1361,1148541614534877334),(1362,100616455241791),(1363,141302345236544),(1364,9408893420521534013590),(1365,544992186539229222),(1366,1026937271394050132),(1367,140200686051478),(1368,77379886544978794094362786),(1369,9335106449725394895010),(1370,127006881923183),(1371,77380661348783180349800610),(1372,77380661348778229326250146),(1373,138553766617157),(1374,9445746397716005191887),(1375,1148541614803321039),(1376,138553766912105),(1377,140754603008190),(1378,572008833883758630),(1379,626465670147101001601880850448),(1380,118210788769887),(1381,382843355748802580),(1382,2150190453584401461496005454520324),(1383,495452590638030889),(1384,140754602025055),(1385,118207835963539),(1386,17614380554934974967580569644680159253),(1387,34088551628819),(1388,981901280825409620),(1389,53332421550148),(1390,572010485097168925),(1391,572010485097603104),(1392,140754602877118),(1393,5192923287630503966083896024932393),(1394,106115690905654),(1395,45633893752854),(1396,140754200232105),(1397,17114579137),(1398,140204712845505),(1399,3837386691973973729321),(1400,981897982156210240),(1401,247725470047715335),(1402,1144034165945630846),(1403,1148524020469465248),(1404,441397847553171511),(1405,69827176046639),(1406,6174711875),(1407,69825296998447),(1408,91883048187080092137390096),(1409,118761685827767),(1410,4021795574921199894572),(1411,4021795576570601553969),(1412,4021795574921199894577),(1413,1117020816129425449),(1414,3984965149810598518789),(1415,200118431744049),(1416,140204713033950),(1417,140754602934455),(1418,140204712902839),(1419,58830852235300),(1420,140204712902846),(1421,3837386676580274069545),(1422,1135025315879510148),(1423,247725470584791078),(1424,468430992672219143),(1425,486445941273698340),(1426,262473817100029646078455365636),(1427,3837386691975785865248),(1428,106115557138460),(1429,140754602877111),(1430,9445701345220747591734),(1431,200118431785009),(1432,138553432137854),(1433,486445941273698372),(1434,141299458506806),(1435,468429892825489444),(1436,1139536614907412668),(1437,118210252169382),(1438,4021732513529488326700),(1439,8523702366),(1440,69825297104955),(1441,69825297129531),(1442,17248010304),(1443,454899300049461268),(1444,1482836),(1445,544992186538844167),(1446,140204712845502),(1447,572024229395554336),(1448,468427692862652424),(1449,468396903785209861),(1450,1026940575633997924),(1451,140203236507838),(1452,423386199232012307),(1453,1648386740299874343),(1454,468429892288651341),(1455,1783486482179801134),(1456,58830852235332),(1457,69826370846779),(1458,5719867316400044381368080398434316),(1459,547232368000732618430704918670),(1460,140754603008175),(1461,1837529677708247086),(1462,2150187984959095415146879673450502),(1463,14905446628855839596585),(1464,571992890025566240),(1465,127558852468911),(1466,981902380337037398),(1467,53332018831392),(1468,292764215503298592),(1469,292768064599228445),(1470,21103644601263457654040081686669410348),(1471,9408893441963420123298),(1472,9408893446911222489250),(1473,468430992873914404),(1474,1153027620231151761),(1475,463926292258414633),(1476,105011884048467),(1477,140204444541150),(1478,140754602934447),(1479,122408425186410819356295234),(1480,119688342092277903713206338),(1481,53332622827552),(1482,12080414772),(1483,125356472967237),(1484,1004420928631717972),(1485,954849442665644116),(1486,1004420928095387712),(1487,17114521783),(1488,8412706195644597207197),(1489,1013427027099844741),(1490,66498484090639526938181777),(1491,55531176370196),(1492,17114833071),(1493,468427692862636064),(1494,311992929939422362203423604802),(1495,571992890495352854),(1496,140203706212542),(1497,468430991464718404),(1498,463906499438460975),(1499,463901001544548359),(1500,468430992672694351),(1501,515041091276020755919761637440),(1502,1765480330611507246),(1503,144296838723723621971026709771024144056324),(1504,1148538315999994054),(1505,436900846606229533),(1506,67102983767830900373586054),(1507,9335065929974743072916),(1508,9335106449724992143520),(1509,972895729294246036),(1510,123709555400902),(1511,8486515702584237539465),(1512,1044961021390258340),(1513,5192923292768438699446070017433641),(1514,122060287959223),(1515,1153060607593250989),(1516,1044931881915957381),(1517,140204444549336),(1518,122602056810576),(1519,1035946675980648582),(1520,14496702599),(1521,8560329699376254730374),(1522,126455112474729),(1523,118757994430599),(1524,2398355985748178935849),(1525,549707644132965457773498335366),(1526,468430992404308006),(1527,55312193634059060834254911),(1528,1121527164670107745),(1529,572013784035156053),(1530,56631157776469),(1531,720662262109577349),(1532,4021795574921199894565),(1533,468429893161099300),(1534,70729281746455554384216209),(1535,972895730301067399),(1536,436899747497435168),(1537,70126183859670450447646854),(1538,463901001544704022),(1539,972870438983278725),(1540,16711925975),(1541,66498889919009148548333701),(1542,5192923327529963504891684208263325),(1543,1153045214564942040),(1544,7121190892461858668596),(1545,4685909891720541642781),(1546,77380661308244735987212496),(1547,15053034108739421585474),(1548,2576128490155799620174094440783916),(1549,140204712927422),(1550,9408852909568585629841),(1551,9335065933273747423377),(1552,727940178971584252433408524294),(1553,1139540462862344349),(1554,1139540463197888669),(1555,15089819494550180372486),(1556,77380661366799225509478562),(1557,7563957791726800871560),(1558,17114521813),(1559,436884902144081949),(1560,382841706011574301),(1561,382841706145816605),(1562,17114341545),(1563,571992890830938160),(1564,10256777048639016419346),(1565,140750441922748),(1566,118761685901462),(1567,1013428676367401108),(1568,1823987537442652166),(1569,92918800089233),(1570,571992890830938144),(1571,1044928033423761544),(1572,17614096576441723279861470218716069894),(1573,1153061707239088283),(1574,761196308493156485),(1575,122060287959175),(1576,3837377666631099293704),(1577,9445746396616225038496),(1578,1148554809681158241),(1579,972895727750643848),(1580,12752183462),(1581,99516943614006),(1582,927845989125062799),(1583,436900847076040773),(1584,3579091739247999860805),(1585,69827176308815),(1586,1040457421293019305),(1587,9150292207624044707960),(1588,391858251249369095),(1589,82473305383048),(1590,94294077202159563629329497809289752055072775804600324),(1591,572010484829167638),(1592,74961665921338909939384456),(1593,1013406682913554568),(1594,7969961814378463543431),(1595,140754602876991),(1596,1153061705090981983),(1597,824251651279978631),(1598,15503646889),(1599,70126220897281482859790470),(1600,109411541114962),(1601,869299194304995488),(1602,114905475432480),(1603,972870438983204997),(1604,633902378470235116425323143330),(1605,9445872504003465158832),(1606,1153060605781057585),(1607,140754602934335),(1608,1153061707440644241),(1609,139101979811997),(1610,1153027619291398205),(1611,75323526479940),(1612,544996034964398118),(1613,544994935452770340),(1614,1035946675980648595),(1615,463926291520102436),(1616,454893802491289620),(1617,123314344747336099095494722),(1618,968379483134885942),(1619,1153061707843379407),(1620,3911173669917072728105),(1621,463926290647785513),(1622,15053092659383337893938),(1623,454892702778163205),(1624,55531511930965),(1625,1148557009174143198),(1626,8302025728451950051468),(1627,123709554851976),(1628,9335065932722111774748),(1629,463926292795285545),(1630,17614319707706164455336192668613386246),(1631,9187509969790390550692),(1632,3837386668333064380454),(1633,495453140528414807),(1634,495453140528439383),(1635,9335065917328211706016),(1636,54432000286740),(1637,16912932990),(1638,16912465974),(1639,1044935730206638215),(1640,954862087519248519),(1641,311992929976338370547801489474),(1642,76771438557433324471173196),(1643,47832447107091),(1644,19949194611137382822494212),(1645,468422195707240456),(1646,10773348927599706152964),(1647,14315123789751604518916),(1648,972895729160028307),(1649,33551602663459632861003820),(1650,436899746758762513),(1651,869287647956467848),(1652,1148544913472209071),(1653,1013416031178588286),(1654,13429698115552707969092),(1655,981897982155816976),(1656,215421516141055859897210675204),(1657,1148541614467629206),(1658,9445746397714998100125),(1659,3837377684775725506565),(1660,999917878961578119),(1661,69826371084375),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1664,15033868384),(1665,869294245697011808),(1666,1044935730676441223),(1667,252559716987521837668862312452),(1668,12876304794493026664514),(1669,262463237744553761983627837444),(1670,212945636320753039272520499204),(1671,1071983720276615337),(1672,8412679160296561352741),(1673,792726454291169425),(1674,138548129570897),(1675,247607956756593339174915981316),(1676,262460819745340580137078677510),(1677,572017632325853246),(1678,972870438983221383),(1679,1008926177124515936),(1680,262470492037476332790507159556),(1681,122105418783588137889505312),(1682,468427693399597124),(1683,4058752127205888016406),(1684,999917878961954963),(1685,454892702778335252),(1686,9445746396616157954241),(1687,2028404386586195586886435954900998),(1688,36573990994972750910038069),(1689,69824827506767),(1690,247617931981227830882779701269),(1691,454896551270432813),(1692,1044962121572753543),(1693,19949194611138482535448580),(1694,1876075),(1695,119687567288493311217205314),(1696,1648378493358686257),(1697,2150158272886700103058918511525892),(1698,876644),(1699,12886384704),(1700,144296839210555928168030771995941166981159),(1701,441397847553171506),(1702,19647332235249081842475045),(1703,12885426228),(1704,117661570228361),(1705,76170739341917282603696156),(1706,12147982364),(1707,118208238616712),(1708,468418346409598993),(1709,130857387729062),(1710,8412706195644597207068),(1711,119989097627488584571437060),(1712,55531042127892),(1713,8412706189046654173212),(1714,1044962120432017543),(1715,463904850171043881),(1716,3837386668332997222408),(1717,106115154411670),(1718,17614096576439607659654618920056406020),(1719,436895898468089885),(1720,2150165700526935801809428260470790),(1721,4464575992130506661895),(1722,3800484172986658979881),(1723,17614157423670534050382761331985104902),(1724,972894628239032467),(1725,210469755946917265109852241926),(1726,468400752277233669),(1727,972895729294246024),(1729,468427692728123400),(1731,3837377684776531107872),(1732,454910295165779973),(1734,17613609726801645310645872814238875652),(1735,3837386689776091324457),(1736,15089914069593136472110),(1737,572013783833829438),(1738,119687567144360528807575596),(1739,92919269843089),(1740,1319612968828518444),(1741,3837386693624247787561),(1742,3173137230899041058820),(1743,8596993480850920480900),(1744,140204713033953),(1745,117661570228375),(1746,468429891953074246),(1747,1270064577169817627),(1748,262474118076930293647676858374),(1749,14905541226988472623148),(1753,270245118056210477),(1754,860257354729111639),(1755,614085967227608361768980816022),(1756,3837377677627222302761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516781,get4 s2516781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35f415f83191a81 0x119c14c8d710476 0x286c1bd8687158a 0x12fc02480b3012a) (w 0x2d0c59f88e30936 0x31066208b6e8633 0x248c02480b31afa 0x2cfc5a183191a83)) (q (w 0x2e405980951a8e 0x238c24d84bf0092 0x23c037805e9b03 0x362e19088409b0b) (w 0x9c11681f118b5 0x238c07a823b0042 0x12405980951af6 0x36b6471849b097e))) (q (q (w 0x22c43d081a7098d 0x17fc2fe8650898f 0x131e26388da9b5f 0x8ec6be82c50cbe) (w 0x2d8445b4db189f6 0x12b432d83f91ae2 0x1cfa6ddc0490166 0x35c438781cd080a)) (q (w 0x19cc6d7822b0ca2 0xdd41bc830b061e 0x55c0a9849b0762 0x1b0c35e86c70a02) (w 0xc2e02480b301a2 0x238c24d8dbb097d 0xc2c16284c7012a 0x36046a38dad1b62)))) (q (q (q (w 0x238c27d80b9012a 0x316a185c49b097e 0x1c0442a43b181ea 0xf140e28a3e880b) (w 0x1f0c48183071742 0x35f415b865f1652 0x2e427d80c70476 0x1a417a830b074e)) (q (w 0x197c4678d76898f 0x2cc25f8049098e 0x2e404a849b11c6 0x12449144c785ea) (w 0x25462dc4bf147f 0x12fc20c84ae9b03 0x19b46244db18936 0xc3439f83df0ca2))) (q (q (w 0xf9466e822d03f6 0x1b0c37d86c7095e 0x238c24d84bf0092 0x1a2266ecdb110a6) (w 0x36ee216866d0c42 0x131c25780b31891 0x126c25f8049012a 0x214c17a80b911c6)) (q (w 0x7cc1878dbb07be 0x36c466e822f1ad2 0x1246c086c70eee 0x12bc0148095097e) (w 0x2e447180b3098e 0x54266ec49b05ea 0x2cfc5a1837b16de 0x2cc3618d8119ba))))) (q (q (q (q (w 0x131c25780291a76 0x126c25f8049012a 0x337617a80b911c6 0x254471849b18b5) (w 0x360615d870e98b7 0x253a663c1bd198d 0x331e6638db1834a 0x31240f9830f1b75)) (q (w 0xf941ef83ff1252 0x1b0c37d86c70eee 0x238c24d84bf0092 0x36fe09480611b7b) (w 0x12bc47180f5037a 0x316c45888cf0936 0x12bc0148cdd0cbe 0x25424d88e30166))) (q (q (w 0x131c17a80b9018e 0x72c1a28302898f 0x8c41d489f499bb 0x9401583010606) (w 0x287e06a8a1e9b83 0x37042be4dc3812a 0x15f62598cdd089e 0x1c3c5b78345186d)) (q (w 0x35026e0c6bd0d86 0x2d0c0598049012a 0x69c0148dbe9a83 0x2cc6a08319095e) (w 0x208440d8811018e 0x3d426380950172 0xc66471849b097e 0x35060e582690605)))) (q (q (q (w 0x119c6dfc66d0861 0x248a6e2c6870d0a 0x37260248dc7812a 0x37126e5cb39109d) (w 0x373615c83a90e2a 0x1a1c33684670885 0x8241174dcf8d0a 0x1c3c381841907fe)) (q (w 0x30c46e68dcf06fa 0x372c6e8cb431b9b 0xbfc0e881cb067a 0x25462d82ef0602) (w 0x2cfc47184bf0092 0x12c4259844f09f6 0xdfc6dd4dcb8936 0xffc4758c49049e))) (q (q (w 0x1b1c0e881cb0eee 0x12417580f71262 0x12cc22788e3097e 0xbfa6ddc49b0962) (w 0x33742be82ef1b9a 0x36ec6e5884d1686 0x238c25f8049012a 0x12c4259844f167e)) (q (w 0xcf459c4dcb8936 0x15f4181884d109e 0x372c00181cf07da 0x25425884b309f6) (w 0x238c24d84bf0092 0x34d44b14dcb967e 0x126c1f283df1892 0x2cbc1184dcd819a)))))) (q (q (q (q (q (w 0x194469a81d10b3a 0x1094225850b09d2 0x4a40308dcd095e 0x31c24d87ad12be) (w 0x309c3b5875101a6 0x26cc0f98dc0965f 0x2541758b2f1686 0x126c25f804901ea)) (q (w 0x33406a8b3f11c6 0x372c6e18b2f8632 0x126c25f80490632 0xf9445c431991c6) (w 0x32346be48b98052 0x12bc6b8823b0f52 0x1841fc83ff1172 0x12407a80950252))) (q (q (w 0x31c410849b097e 0x323635488e30166 0x7ec6e0c4670c41 0xbc433783110d12) (w 0x36f2344c24f06fe 0x36f624d84bf0832 0x2cc41080950052 0xe9c4ac8c8d11c6)) (q (w 0x131c18c80b91036 0x2546bb8d3a991b 0x208424d84bf0092 0x1f4a6bbc8e30166) (w 0x5bc1c3813f002a 0x30941b383c9050e 0x3446be87a9056e 0x12bc27d8d77003e)))) (q (q (q (w 0x256406386a9191a 0x131c24d80b91036 0x32360348319074e 0x298e0e88a630f21) (w 0x24c46bbc1cf1b75 0x20dc3ef8a569b77 0x1aa40de8b3900d2 0x372e1c683c694af)) (q (w 0x74452bc33d14ad 0x316c177830105fe 0x374e24d84b109f6 0x73c1f68a570605) (w 0x12c427d84b31ba6 0x36bc6bb4a578936 0x126c52b82eb1262 0x6f40944a57812a))) (q (q (w 0x8c45878c9a9aef 0xfac6bb806110aa 0x126c0e88ae30ed6 0x1f7c5e44d778d52) (w 0x196c6e9c069106e 0x1ae43808d77037a 0x31c61380cd01aa 0x3d424d84bf0092)) (q (w 0xffc42a4d7791c6 0x375635c87010832 0x35de04a8d7714ad 0x23aa5e9c3e517a5) (w 0x24ea475c2eb0396 0x196c3ef8799070e 0x994134823100d6 0x23ac17e833d069a))))) (q (q (q (q (w 0xbac6d78bd30d12 0x1af43bb87211aee 0x34c06a80cd184e 0x25435481bd14ae) (w 0x238c24d84bf0092 0x1a46468319074e 0x1f6c0d28bc89277 0x36ec52bc069106a)) (q (w 0x20d26bbc8ab012a 0x1edc4af87db1792 0x1a41d38d7701a6 0x23ae0e888ea9baf) (w 0x1846ecc4e10255 0xd3413482311bb7 0xbac34488eb05fa 0x1ddc4af87211bae))) (q (q (w 0x33461387b70d7a 0x35dc06380d301aa 0xe9c646893b1156 0x12e425286670632) (w 0x12fc02480f5012a 0x209a18cc8e30936 0x2162263c319098e 0x238c25f80491ba2)) (q (w 0x126c25884b3089e 0x316c17782ff167e 0x24ee04a81cf0396 0xc04177857d10b1) (w 0x12404a8b3f1276 0x126c25888e3097e 0x7c420c822e9277 0xe341e2831b056e)))) (q (q (q (w 0xcf41d388411206 0x238c07a82ef05fe 0x24ec24d84b3097e 0x3524280834c991b) (w 0x1b04381871f10aa 0x35061478d410e1e 0xc0c116823105da 0x1240e780250602)) (q (w 0x12cc22788e3097e 0x316a6a4c49b0962 0x24ec1d38d49191a 0x25450f88cf012a) (w 0x238c24d84bf0092 0x24ec5978dba9277 0x2542638319119e 0x17e047805e965f))) (q (q (w 0x5cc09f807f0ef6 0x12bc3d084fb02de 0x1840f8841900d6 0xd3413482310456) (w 0x1f0c59781bd074e 0x23ac17e833d1162 0x1af43bb87210d12 0x31c06980d5184e)) (q (w 0x24ec17580f71b76 0x12418c84c7119e 0x238c07a84bf07ee 0x35ea18cc0950936) (w 0x2152263c0b3012a 0x1b84388870511be 0x2b6c28180fb0dba 0x840148027095e))))))) (q (q (q (q (q (q (w 0x2cfc04a84c70476 0x2cc24d84bf0092 0x36f425744c791c6 0x2cfc04a8d3b0a0a) (w 0x2cc24d84bf0092 0x263246fc4c711c6 0x7ec281868708ce 0x8b42578adb061e)) (q (w 0x8401480271afa 0x25405c84c711be 0x2cfc24d84bf11c6 0xc9c34244c78632) (w 0xa6434348df8cde 0x2bfc1a6822f1b56 0x1ce449c87270832 0x140c27e8b3f1946))) (q (q (w 0xbbc17f83f911be 0x2540e781cb18b6 0x12c425989b5097e 0x352462d48df8936) (w 0x237c18082ef0afa 0x12459f80950962 0x287c471849b097e 0x126c25f8049012a)) (q (w 0x9a4115457d91c6 0x237e1bd830f069a 0x269c34381f31b81 0x23ac17e88df1ace) (w 0x1af43bb87210d12 0x3dc6dd80d5184e 0x131c4da857d05d6 0x12fc0248b3f012a)))) (q (q (q (w 0xc6618c88e30936 0xab2263c65b13bd 0x1f7c3dc88b51912 0x131c32d8069117e) (w 0x178431285be8afb 0x229c12e88be8d13 0x73c49148df906e 0x8c249dc049012a)) (q (w 0xbb46e480251882 0x24ee024893b0602 0x236c4208aaf10b1 0x31242808b450afa) (w 0x13ec04a81d107fe 0x3754259457d889e 0x238c24d84bf0092 0x8b46a08230931b))) (q (q (w 0xc0c176898d004a 0x25449d857d0602 0x12c4259844f01ea 0x238c24d84bf0092) (w 0x237e32d88de8afb 0x22c41ff85f7118d 0x1c322fbc1d111be 0x113c285874907f2)) (q (w 0x263639c87409277 0x22b250fc3f907fe 0x2cbe1fc8a1f0e72 0x15f417785f70601) (w 0x35122bec49b097e 0x2e42be85f90f22 0x2924417457d8632 0x1eac1b3882a8bef))))) (q (q (q (q (w 0x316e1608d809883 0x322645385250f71 0x2e52646ccb91099 0x106445c430b8616) (w 0x30446a748b987fe 0x126621384989823 0x12fc0248dc30af9 0x244a65cc8e30936)) (q (w 0x109442a82c50896 0x8ec01080271afa 0x12bc6d688211ae2 0x126c1fc83ff1172) (w 0x2cc6e34855812a 0x244e25f80491173 0x21526a0c8e30936 0x12fc024857d0166))) (q (q (w 0x215665c88e30936 0xffc21887090411 0x7c46084d4987f2 0x35040108027045a) (w 0x238c07a857d0632 0x10fa2bec8551972 0x7442278c490e82 0x36bc49884b10966)) (q (w 0x21561ff849b05d6 0x269c608c2270849 0x142c1ba844b1973 0x34d432884e90ebe) (w 0x1d44175849b03a2 0x7cc3874d41895a 0xa5c14f4d778456 0x6fc5b7837903e6)))) (q (q (q (w 0x19441ef8c490ce2 0x21546a08d35095e 0x36bc1fc83ff0c3e 0x1b1c3bb86c30936) (w 0x72c0e882eb1862 0x3506195875e8c3f 0xd9c1e44d7b89d2 0x3540e789309b03)) (q (w 0x36b436188549b5b 0x3e46d6861e9b77 0x2dbc6bb461f81ee 0xbac17e8345067e) (w 0x126c1758daf0c3e 0x3e46d686c30d7a 0xcbc65c461f81ee 0x13a4285875f0896))) (q (q (w 0x32e60698751095a 0x7cc4d38291045d 0xf7c2188671037e 0x72c65c84af0832) (w 0x32e61fc82eb0936 0x12bc13484190461 0xbf41958d7b069a 0x34c175849b1972)) (q (w 0x35de46184ae9973 0x36bc69a8cb90ca1 0x1c86390849b05d6 0x36e43fc8b371491) (w 0x1c840e883e51342 0x1b1c3b5849b0c3e 0x3e46dd8dad0d7a 0xa6c046461f81ee)))))) (q (q (q (q (q (w 0x187e04a861e8e43 0xc342578daf1ae1 0x2926118822b0832 0x22ac4108ceb10a5) (w 0x26845b08d709973 0xe9c1854ceb87ca 0x36f6680881a9b77 0x3706188832f0ca1)) (q (w 0x213440d8cc71161 0x664198815a998f 0xc3c18683b30ca2 0x106420a8929013e) (w 0x9340468d71095e 0x77c13782710496 0x1bd437486d11492 0x25436186fb0d7a))) (q (q (w 0x2dbc3388c48811b 0x24a41868daf0ca2 0xc2c257841907be 0x1d0404686fb074e) (w 0xfe404a86c307fe 0xc6430f80b90476 0x238c07b80f9097e 0x56a04fc49b0afa)) (q (w 0x316c134826b0332 0x194419886710e1e 0x312449481f3061a 0x35c4257841907be) (w 0x23415b809f1972 0x8ec1fc83ff0e82 0x126c25f861f0172 0x1af437a86e90632)))) (q (q (q (w 0x25407b86c30df6 0x2362be88e301f2 0x23424d83f919d5 0x3e407b80950476) (w 0x126c25f861f0172 0x23618c857d11c6 0x2340148dbb095d 0x238c25f861f0172)) (q (w 0x27e24d857d0632 0x340c41486a108b1 0x27c6a78cc7034a 0x3d425c84a50cce) (w 0x13ec6be82b7018e 0x2e40468029095e 0xc6447184bf0c3e 0x109423c849b0afa))) (q (q (w 0x2e404680210052 0x238c18c84bf0c3e 0xd4204fc49b0afa 0x1d1c1998489058a) (w 0x1dac3b484eb0e4e 0x9b43038b3d160e 0x126c25783f9084a 0x33dc5868b370c8a)) (q (w 0x7cc187830d013e 0x35f4068822d095e 0x2340108029004e 0x238c25f861f0172) (w 0xc6404a849b0afa 0xcfc6d78b2e811b 0x15cc27e86bb05ee 0x106420a83df0462))))) (q (q (q (q (w 0x126c25f8049012a 0x309c6a28ca2813f 0x666257815b8966 0x238c0248095013e) (w 0x27e24d84bf07f2 0x3524177824f165d 0x77e1ef849b1892 0x214c125caaf1075)) (q (w 0x77e04a81df11a6 0xbac07b8daf1891 0x3d404a849b03be 0x213a0efc3df0092) (w 0x13f42b9424d8cb6 0x106420a822f03be 0x27c24d88e3097e 0x238c02480950332))) (q (q (w 0x27e24d84bf07f2 0x10542bb83af0d75 0x126c0ad8049012a 0x56e1fc8049012a) (w 0x56c0cccc5f095d 0x352c17f415b8936 0x287c62482ef165e 0xbac12541df8936)) (q (w 0x92e4698daf10a6 0x328c61381df0965 0xfe424d84fd0a06 0x56c125819905ef) (w 0x12407a8095013e 0x27e24d88e3097e 0x27a0adcdd3109d 0x209a04fc08d0632)))) (q (q (q (w 0xcac69141998cb6 0x287c39c85710ca2 0x36bc1fc8425165e 0x7c45ca83b1061a) (w 0x84013822d097e 0x25424d88e30476 0x141428184fd0632 0x27c05c84ad011a)) (q (w 0x197c0d887c28497 0x2e546a38b29079a 0x9c11882b7168a 0x27c05c823b0042) (w 0xc6404685050496 0x92e32f8b94813f 0xc2e24d8c61095d 0x298a04fc09f011a))) (q (q (w 0xfb417786c70ed6 0x12cc18085030633 0xcae0e880950962 0x140c25685f70ff1) (w 0xcac04a8c270ed6 0x126c25f88e30092 0x210c0d889c08657 0xcc603487ef0f8a)) (q (w 0x26821d8c3950b19 0x27c24d808d0656 0xd441d785768657 0x82418780b70666) (w 0x1dac37386ff0e4e 0x2c3c59e845f0eca 0x9b414780491612 0x8b432686450b16)))))))) (q (q (q (q (q (q (q (w 0x9c12b8cf7161a 0x140c282823b0042 0x27c046809509fa 0x12fc471832b0172) (w 0x126c04f89a10936 0x1e8423c8d58811b 0x27e34e8c1d0b0a 0x12f446f88b1034e)) (q (w 0x2dba05bc4fb0a66 0x10040ef40b985da 0x237c104c8cf03bf 0x13b404a80b70986) (w 0x126c25984b1089e 0x196c58a8836816f 0x23c6ac87a08477 0x3946ed84228657))) (q (q (w 0x61409f832b0ef6 0x1f0c1d0819b0302 0x3d425e823b1082 0x15a429984b9094a) (w 0x8ec104432b8ad6 0x2dc4da832b0986 0x13b429980950cce 0x126c25984b1089e)) (q (w 0x82632d88be816f 0x2de05b832b91b6 0x31221a8c5330475 0x1a4a275c3df0802) (w 0x17de0c2857d88ee 0x187e299869d1625 0x108c3bd80731a29 0x13840958061009a)))) (q (q (q (w 0x233c25c84a509d6 0x2b52338c0c71162 0x12bc6518c270802 0x6040c2813f0ce2) (w 0x14d408483a10336 0x1f0c30f88b10a72 0x199c1a888cf1082 0x34c29980950936)) (q (w 0xcac04680b7019a 0x14e43a78498816f 0x181c58283470ed2 0x13b466e8303166e) (w 0x74424d84b10f22 0x19c6589883486a3 0x2b8a349c04310bd 0x1bfe24d869507ca))) (q (q (w 0x2aea3a3c03f0459 0xd1458247658b1e 0x12bc3fc882f166e 0x22c429c85350eca) (w 0x126c37f88410c3e 0x187e04a808d03a2 0x163c3528a6515c5 0x130c02387468ecb)) (q (w 0x14d441186938d26 0x236c3b288b30a72 0xd4406a80cd0c3e 0x126c05b81d1162e) (w 0xeca05bc08d012a 0x142c1a38c310172 0x1ce439b8dab0e9a 0x12cc66e844f1a8a))))) (q (q (q (q (w 0x113424440b98962 0x19c349842305f6 0x1c44613874509d6 0x33424d84310e72) (w 0xed41628194889b 0x72c17d8dab0766 0x1d1e32d88b68c3f 0x254226c3df0899)) (q (w 0x1d9632d87988e9b 0x14cc54d81a7183e 0x126c25784fb011a 0x66c6ed84249047) (w 0x208c41a87b70212 0x112c25c84a50cce 0x1d1c3a684af0886 0x150405c80d3018e))) (q (q (w 0x2dc046853b0a7e 0x11323a3c49b012a 0xafc395444d919e 0x187c0f8822b0572) (w 0x1bc43bb85e10b8a 0x1b1c35e86c3118e 0x19c1fb83ff0d6a 0x14ec04a8425083a)) (q (w 0x12bc221844b119e 0x1d1c46788bd089a 0x2e406980d5019a 0x14fc29d80950936) (w 0x2e605b808d0a82 0x11362188b370f7d 0x1a4c06a80cd0d8e 0x2e40e88351162e)))) (q (q (q (w 0x126c05b853f0a82 0x213a05bc08d012a 0x196c0ad88a7037a 0x196c11d88be8173) (w 0x187e589884086a3 0x2d14299835111b6 0x1bc6198885a86a3 0x1cae35286a71099)) (q (w 0x125c2458c5d0309 0x1ac42c2838d0212 0x216442088b11206 0x2e625884fb0172) (w 0x1d1e0d3865b02b5 0x1edc3a6c6091845 0x1d1e3a388a7109a 0x34c3a3865b1911))) (q (q (w 0x27040e3831a8e8f 0x1f0c3588109071a 0x216442088b11206 0x14ec05c80d30e8e) (w 0x1a4299849b06a2 0xc0459b83188173 0xc660e884b10966 0x2d1437886ff0c3d)) (q (w 0x1a4c18c80d30a66 0x23405b80b903a2 0x11321a8c49b012a 0x309c1a8853f0a82) (w 0x74458b86930632 0x25424d80b70172 0x19c445940b7811a 0xc6635488b28173)))))) (q (q (q (q (q (w 0xd4634c86971099 0xc661a8831910b5 0xc0a1a8c061045d 0x1ad2226c1cb0696) (w 0x24ec3a484c301ee 0x2f230fc44f0a16 0x16d43a0467181ee 0x10c40f9865108d2)) (q (w 0x23ac0df875d10aa 0x19c400586c30d8e 0x36bc6d68343029e 0xbac17f84ed18d2) (w 0x126c25884b3089e 0x130a378c9310396 0x1af40ef86ff81ee 0x1bc430f853b1a7e))) (q (q (w 0x12c425984ed089e 0xbac6348daf1b5a 0xa7420441df8936 0x1d040fd8d670b6a) (w 0x10b427786511a6a 0x187e3bb849b05d6 0x1cfc328832f0ebd 0xcbe17589a70b6a)) (q (w 0x1cfc17e8d410ca1 0x108c19781fb044e 0x150c232846108d2 0x187c378c75b05d6) (w 0x126c06686c3184e 0x359c33f85b48c3f 0x1504461474783f6 0xbac6d7861f0a7e)))) (q (q (q (w 0x187e04a8c270936 0x1bc6613849b0de1 0xc4c0fd867d1959 0x12f420e4749862a) (w 0x142c22586f10e92 0x34c30f84af09ca 0x2340ef8c270ea2 0x126c1758c691b5a)) (q (w 0x12ba30fc095016e 0x14e469f8ca307be 0x33461386bd0c3e 0x36b4046809503be) (w 0x126c1758c691b5e 0x139428541df816e 0x74424d89a1166e 0x254613875101a6))) (q (q (w 0x34fc65187be8a17 0x309c35e850b0a72 0x77c0e88931019a 0xbac6d68daf18d2) (w 0x23404a849b016e 0x77e3128d5a816f 0x130a285c38f0d1d 0x10c4370846501f6)) (q (w 0x25424d8c270016 0x108230fc0cd01aa 0x16d2378c40100ce 0x118420e474983f6) (w 0x197c40d47bf88ca 0x1a5435288b29047 0x217e352881a90ab 0x8de162818b046d))))) (q (q (q (q (w 0x22f2125c0b70495 0x92c50fc8270cc6 0x25fc42c424b816e 0x3332524c84112ff) (w 0x26464c88a638cbe 0x204256ac10d0ef5 0x142e414880f0a16 0x22da571ca9b0f11)) (q (w 0x1a9441a4b098cc6 0x316e0658d70965f 0x203a62ec65b114d 0x142a62fc829162a) (w 0x142e41488110d32 0x8de39c8237158d 0x2b5a563c6311965 0x119404f4ad781ee))) (q (q (w 0x233c29988db19a6 0x109204fc8b1034e 0x77c4634c618042 0x1a42656c1f103f6) (w 0x16cc30b864d1312 0x1b1a4c4c1fb0e92 0x2b5c466831703f2 0xafc38548cd86f6)) (q (w 0x188466c876d1afa 0x7e40f985fb18b6 0xc4c18b88ef05e2 0xed265cc37b012a) (w 0x20a20abc15702a6 0x18946594cc78cbe 0xe26034838899d7 0xab2131c06904c5)))) (q (q (q (w 0x1a41c342ad80d2 0x273e03489ce870f 0xd621adc06906b5 0x1a41aa435980d2) (w 0x29ae0348a6a86ab 0xe6255bc069156d 0x1a44a2439980d2 0x2ac60348ab0928b)) (q (w 0x2ae2559c0691565 0x1a45544ab980d2 0x4603480109553 0x5a167c069059d) (w 0x1a400d401780d2 0x2dfe0348b7e8037 0x28f24a9c06912a5 0x1a44f64a3d80d2))) (q (q (w 0x2e060348b8093db 0xa9a5e4c0691791 0x1a44e042a780d2 0x2ff60348bfc9383) (w 0x24aa614c0691851 0x1a4606492b80d2 0xa160348284981b 0x278a004c0690011)) (q (w 0x1a414449e380d2 0x1a603487d48513 0x3182125c2230495 0x112c20e47d58896) (w 0x110c3ea8cd89a07 0x1f5604a86f118b6 0x20a269ac2f11b81 0x35a438c81110e2))))))) (q (q (q (q (q (q (w 0x210a6a0ccd716a6 0x77c3f04d45942e 0x35260e387df0fde 0x130a60ecc1d0f11) (w 0x1dea6a5c0f90802 0x2cc06b4d598202 0x25421886d91522 0x443e94d5b8052)) (q (w 0x36ee5a283c69ae3 0x1c4a39ec73d0e1d 0x32b445e4dc186f2 0x2a3654687809b93) (w 0x374624d89a10495 0xf1a60ec9591839 0xf941254dd386be 0x375e1f28b609bab))) (q (q (w 0x33f2438c871104d 0xbc418b81cd0702 0x3e463481f90d26 0x33346b1850a99fb) (w 0x13ec299853b0a0a 0x292632f8a488a17 0xf1c18d81c71565 0x376e084838d0542)) (q (w 0x206c413880f0d52 0x142c6a781a51492 0x163c111808d016e 0x21c2285cdd10496) (w 0x2dc29d85051ac6 0x374427d858f0a66 0x21c61258223011a 0x27a524cc5b0965)))) (q (q (q (w 0x2546ae85090cbe 0x92c04684e50b1e 0x88c6e884fb10e2 0x276c54d8c1c9abb) (w 0x20a418c858508f2 0x14cc0de8d5d104e 0x36f4125858f011a 0x2dc6e884fb10e2)) (q (w 0x33dc41e4c1d8446 0x162c5c38d7306e2 0x20f612580950936 0x88c05b8c1d1a9d) (w 0x12cc67e8c5a983b 0x2e843e18509172e 0x13ec2c780950936 0x1504125850b1ba2))) (q (q (w 0x197c111808d183a 0x110c1138b36972f 0x29bc3ea8c5b19ae 0x11e44ed86f1084a) (w 0x206c41386a90b0a 0x25405b81a5172e 0x139427d858f0a66 0x21c4125850b1ba2)) (q (w 0x88c0468c1d0a82 0x142e11180b71a9e 0x2dc666865f18bd 0x88c046853b0a66) (w 0x95c5878b0c8fab 0x167413a834e84af 0x109456b822706ea 0x12cc6a0825701ae))))) (q (q (q (q (w 0x1c9c3b48d231baa 0x140c65187390db2 0x3744282856b0ada 0x126c29c85350faa) (w 0x92c04a80b7011a 0x1e0212bc2230a16 0xad21a7c0110036 0xad610b82d30c52)) (q (w 0x88c12b80b71321 0x21c664b81288fab 0x1f0c1f58b5d01ce 0x209c27280950886) (w 0x22c40d388410212 0x2aec3788a489323 0x25405b849b1322 0x374412b824b0b1e))) (q (q (w 0x1f54111808d0a82 0x29be0d58c1e9323 0x2b8a586c65f1321 0x110c1f58b5d183e) (w 0x8da571c81b09f6 0x206c0d38ae30a12 0x1f542a08991161a 0x2dc6e884fb09ca)) (q (w 0x92c0468533012a 0x8de12b82230a16 0x1d523eac01b0ef5 0x150c1bc837504a2) (w 0x12cc3268cf10626 0xfac1b881d3039a 0x2dc24d8443166e 0x95c285824b012a)))) (q (q (q (w 0x88c04684e5046e 0x2646213809e83a7 0x26440e98509013d 0x2346e884fb09ca) (w 0x27e12b8223012a 0x27a0e9c62f1621 0x33ac40f49918cbe 0x20f441189911052)) (q (w 0x2dc04f8dd109ca 0x95c111808d0a66 0x35b4466409f846e 0x92c04a83ed07d6) (w 0x2b5c04685410a7e 0x88c285809f06f6 0x9c59b4823846e 0x32e40ab844319e2))) (q (q (w 0x2b5c41184af0966 0x14fc2a0837b1436 0x142c12b8237013e 0x25405b808d0936) (w 0x92c6eb824b0446 0x1a841ca8dd2811b 0x216445887c30342 0x2de1758c68813f)) (q (w 0x29645584237984e 0xe22125c6b105c6 0xb8c1e583cd06c6 0x6c00b8d7084af) (w 0xf3416a83888a17 0x14cc5754823878e 0x30d4046880d107b 0x17bc0f18a20919b)))))) (q (q (q (q (q (w 0x233646688da9323 0x3c00a81c71519 0x309c4614a1b8032 0x233442c48c3816e) (w 0xfd403a8248919b 0x109c21485429443 0x208c1ab892a951b 0x1f240d28ae39282)) (q (w 0x6c3b14aeb8d32 0x24ac1e54b0d8022 0x2b8e34c8ae2961f 0x741b383951875) (w 0x2b8c00c800f002a 0x200234cc699034a 0x196c3ef4b978cb6 0x35144768c589743))) (q (q (w 0x23b60d2884315ca 0x307600481e30491 0xd9c25788c311d9 0x126c06380d30f8a) (w 0x14e4046880d012a 0x12c432f88290a6a 0xce449548c38936 0x14944b983c702de)) (q (w 0x331c06987c506ce 0x6f418c87ef018e 0xe1449548ed9166 0xe4a60fc3cd078e) (w 0x307c1ab8ab31256 0x230c47684b08727 0x23424d883d101a 0x309c6bb483d919a)))) (q (q (q (w 0x2044516882b016e 0x216c422849b0cbe 0xe8c13148c391ea 0x14e429a88c2986b) (w 0x32ca461c83d119a 0x317e2c286770c66 0x257c62f8b8d06b5 0x204406987ad191a)) (q (w 0x21343e685330cbe 0xc6442d849b0962 0x20f641e88c3119a 0x2aea11bc49b046d) (w 0x2c8461048c38cc6 0x126c46184ae919b 0xde46ad81c092bf 0x35c0028ad719ae))) (q (q (w 0x14e469f86d70e06 0x30860c780290a6a 0x2bf44208237104d 0x11242188a2d11ea) (w 0x12bc57e85350a72 0x13840994c698936 0x31c252878b00ee 0x325c11b8c20992f)) (q (w 0x15a433384b90862 0x12bc57e85350a72 0xf7c0c881890936 0x28b424d84af1016) (w 0x2344af8c690af2 0x2bf646d883d11ea 0x3086094806119b5 0x119426180f5034e))))) (q (q (q (q (w 0x5c3ea4c698936 0x99c1d947d58022 0x1d0264bc2fd1a5e 0x19cc38786510402) (w 0xc3c64b833f068a 0x130c55d858f065e 0x126c669846508d2 0x2a3436186bd011a)) (q (w 0x702197c75b05d6 0xc541bc86738b56 0x16d2546c4bd0626 0xbac64b830f0812) (w 0xcfc1a287129973 0x1d045da8cb9199b 0x2a342618abb0b1e 0xcbc21684ef0ca2))) (q (q (w 0xbac3bb86c30e0e 0x209c0668237016e 0x1c57e808d1082 0x257c25884af0052) (w 0xcbe665849b107a 0x10b64838b5b1555 0x167a277c6a50b09 0x22b23a0c5ef0c12)) (q (w 0x2b5c2618a8d06ea 0x35c6788005016a 0x196c19740b5812a 0x257e32f832e915b) (w 0x22d2159c3a30565 0xe8c6744a8d9522 0x6400787809557 0x98c042878095fb)))) (q (q (q (w 0x5cc0b78141027e 0x74c1a7408595fa 0xd6c042852d0a32 0x101c41c8aab15fa) (w 0x14cc1f5861f007a 0x1eac0cd8535018e 0x13ac51541d38c02 0x203c0e988729457)) (q (w 0x74e24d84af0962 0x1b5c38182370169 0x126c69f87390862 0xf7c36bc5350a72) (w 0x1c046814d15fb 0x126c25884af0052 0x20f4197895f03a6 0x10c411b89da96b7))) (q (q (w 0x12c4257800707d6 0x14d429c849b12be 0x207430087b89973 0x257c0e98b5b1972) (w 0x2a425adc83d065e 0x180457e4cb981f2 0x74c5ad858f07ae 0xa4003832f011a)) (q (w 0x20f44af84b1095e 0x3d454641d38936 0x317c1ad82b31556 0x229c3ef8c890d2e) (w 0x14cc0a6819b1962 0x74e0e9832f0936 0x276c06989a10f71 0x257c25884af03a6))))))))) (q (q (q (q (q (q (q (q (w 0x1eda0e9c8ad0936 0x82241ec19b034e 0xcbc24d81d31342 0x66c0d1878483a7) (w 0x12e4252894e915b 0x15a408480c7151b 0x19dc28c8d1e9557 0x18ac1ad861112ae)) (q (w 0x1a543ed87b70732 0x2c540e94afd873e 0x253a5adc533065e 0x15a40848cdb8336) (w 0x1d409f877c99d3 0x31ec0848129050a 0x33a445981b30a4a 0x12c406380d30f8a))) (q (q (w 0x2d6c40687ef1052 0x1294197895f03a6 0x234333849b0972 0x2d442c41d38a66) (w 0x1dec00f88e106be 0x66c4a78101020e 0x12e440587c31082 0x129432f80c70cce)) (q (w 0x14142b4808d0936 0x1c2428184e50e72 0x74c0038ca30db2 0xa04016432f8a72) (w 0xe8c5218183054a 0xec1ac816500fe 0x3c03a81e511c2 0x253c08081070ef6)))) (q (q (q (w 0x202c3e180e70336 0xee1ba8c6c805b 0x12cc1ee865f0059 0x199c29985690936) (w 0x74c28284a50972 0x298a016c32f011a 0xb601681e58612 0x2d204fc65f013d)) (q (w 0x1c1404f84b318c2 0x1d4c3aa87570daa 0x334c2a1844b089e 0x74c272808d0936) (w 0x27e016891f000e 0x2d600b80110ec5 0x3d441e80e71841 0x167a152c4651406))) (q (q (w 0x17bc2c282490c6e 0x1ee40f3c1e70d3a 0x741ee807107ca 0x31c06e80eb12ca) (w 0xa943d387b71842 0x14cc0468a0301ea 0xa96232883d09f6 0x27a197c65f1015)) (q (w 0x27e01681d3054a 0x1dec03881e71575 0x3740468533065e 0x31c25983dd01d6) (w 0x69c32f849b18d2 0x27c2848cd31a02 0xb40e984e509f6 0xd6449e402d800e))))) (q (q (q (q (w 0xb204fc39f0732 0x1a8412b402d83ca 0xbcc01d8ad683cb 0xfb440f86bd0b16) (w 0x204c5ca8695152a 0xee24d84b3104e 0x36c07287d3007a 0x140c39d8533018e)) (q (w 0x1ea4409853909ca 0x1fc457588110a0a 0x74c0168827011a 0x2a54203881e83cf) (w 0x1b5c5ca803b0d2a 0x40408387d3003e 0x1394281873b0a66 0x204428288130a72))) (q (q (w 0x209c04687f115d6 0x95e016881b03a6 0x12e425280751bb1 0x14143d4819b0cce) (w 0x79c0e9808d0fe2 0xa9612b802d1036 0x1b5c0138b83103d 0xec34a8a95095a)) (q (w 0x204c29c873b172a 0x2bac40884e50a06 0xf4413808d0fe2 0xa1409f82a50fa6) (w 0x66c27d853304ae 0x14143d487c903ce 0xee016881b03a6 0x207c54880f50565)))) (q (q (q (w 0x79e34b849b158e 0x95e34b835b18bd 0xa9628484e519a5 0xa943df83e507ad) (w 0x209c2b488130f52 0x95c016803b03a6 0x209c01d81a703ce 0x1f240e984fb0a66)) (q (w 0x2c54413403b805a 0xb401d880f0a66 0xfdc632887e805b 0x79e08689428077) (w 0xa9606d80e50f61 0xd7e16682d904c5 0x1af456b8da70ce1 0x8dc18084b30056))) (q (q (w 0x1bbc24d80b705d6 0x14cc34a80b8873f 0x2a5441c40b99162 0xe8e11d84070d2a) (w 0x2163e5835b0109 0xa9a1d1c3a31081 0x66c55542a79436 0xe7c61383a30cce)) (q (w 0x14e465185030e76 0xb428284e5012a 0x1f0a203c53303a6 0x309c1d18407162a) (w 0x140c39d839f0a66 0x141404a85391946 0x101e0e984e5005a 0xbfc2c5833f18d9)))))) (q (q (q (q (q (w 0x1af454a82ef1072 0x25411d83ed0d2a 0x98a11dc8410966 0x5cc0b780810282) (w 0x126c11d450986b6 0x1a6441584070a66 0xe7c420808d0fe6 0x14e465185030e76)) (q (w 0x74c2728505012a 0xe7c29983a3005a 0x14e465185030e76 0x13940168505012a) (w 0x1a643d6423b83a6 0x28b411d43a38f86 0x12ca05cc0b90477 0x150c227875b184e))) (q (q (w 0x1d2a203c4e519a6 0x101c24c8751073e 0x150e24d80b709ca 0x69457146d5812a) (w 0x1b54618884d0daf 0x1f6c45880b905d6 0x74c046823b0ffe 0x1bdc0ee40b9805a)) (q (w 0x6f40d987ac8477 0x1b6663288508dab 0x109420e8043080d 0x131c42047058f7e) (w 0x95c5638838898f 0x11e4263841d07fe 0x1f2c42086970b0a 0x2e40d384fb0a66)))) (q (q (q (w 0x1eea3a5ca2d03a6 0x1ee46628753952a 0x1a5c65986170cb6 0x2e4299874b0f86) (w 0x202c12e87f28e97 0x20ac57188408eab 0x2343aa47578f96 0x21dc51684c68eab)) (q (w 0x131e016849b0e96 0x74a339c6730ca1 0x1c05c85690a86 0x2e601684c70612) (w 0x1bdc328859303b9 0x19c436386b50ebe 0xac1a1814f0696 0x34c49882ff0966))) (q (q (w 0x2dc17580070172 0x126c01684c70612 0xb60e984e5011a 0x2e61ce839704c5) (w 0x31c20a7c1bd0725 0x36c3be839380e2 0x1f14674819b01ca 0x12942b485050212)) (q (w 0x203442186670972 0x131e0e9802d011a 0x236a338c1a71165 0x1d6e016874b8cbe) (w 0x3354225844f0e09 0x131c24d888109ca 0x74c016875b1052 0x1efe32d8a648ebf))))) (q (q (q (q (w 0x118426388810e0a 0x236c3ad88290ebe 0x131e24d81d3005a 0x328c69f839f198d) (w 0x139429c85050a06 0xb446d888103a6 0xb43388705898e 0xc6419e8a6a8ce3)) (q (w 0x34c61882ff10b6 0x1d6c41482eb0a86 0x236c26387050ce2 0x74c01688810fde) (w 0x74e07a88e2805b 0x1a2a263c3e505ed 0x6244a7454388e2 0x23d406385750ce3))) (q (q (w 0x15a433384b9094a 0xab2382c8e301ea 0x1942156c6950c22 0x164e36385931af6) (w 0xbdc1fc84c71979 0x1d6e0cd8db6898f 0x164a263c49b098d 0x12cc18082ff195e)) (q (w 0x39c04f831e8b27 0x1fb442087c3104e 0x197c3f8409f9016 0x1f4c10889168ebf) (w 0x66c4a780e501b6 0x12e4252865f101e 0x21de07a85690cce 0x21dc470c65f0f51)))) (q (q (q (w 0x27e07a809f0ebe 0x12e43e1875b104d 0x303440f475b81ea 0x166c2ce858b0c0a) (w 0x2542568cd9004e 0x196c53687c909f6 0x12fc0248b950d2a 0x1d7c32f80f70936)) (q (w 0x27c33385690eb6 0x238c185808d0a0a 0x1d6c47084a5005a 0x238c2b48667094a) (w 0x27e016830b0a0a 0x1d6e25f80491b85 0x131c04f475f8936 0x238c25f80490616))) (q (q (w 0x27e016849b012a 0x21de40d8663114d 0x1162470c13f0509 0x18434e842508f2) (w 0x252a22cc0f50252 0x4fc3e94917856e 0x4a4142807500e2 0x197c461493d8f92)) (q (w 0x126c4a5c4af1287 0x126c4d08b9492bf 0x234197495f92be 0x298e56a88409487) (w 0x7c41098623118d 0x197c4208a1f1b16 0xb447180f51486 0x13ec4618458943f))))))) (q (q (q (q (q (q (w 0x14046244459834e 0x39c25987c3089e 0x25424d8459018e 0x3dc07c84bf0cbe) (w 0x126c6808a1f11c6 0x11664af802d013e 0x126c1fc84eb1491 0x188c40f48c38a02)) (q (w 0x2e54441832103e2 0x203c554861105b2 0x1a5c3e4808d0fe2 0x238c07a881b104e) (w 0x220e016809f08b2 0x12fc46182570f51 0x3e42ab81a70566 0x238c07a888301ee))) (q (q (w 0x1f2440d88270d2e 0x2544af84fb08b2 0x116604f802d0936 0xf944548c65114d) (w 0x2b8c458488387fe 0x2343ff884d034a 0x13ec4d0495f8fb6 0x1edc32d82ad114e)) (q (w 0x1f6c554849b01a6 0x12ca156c83501ea 0x1ffc41a82ad1106 0x12fc45883f7011a) (w 0x116401688e30936 0xe4c15242ad813e 0x199c25c84a5129e 0x220e1a28d368727)))) (q (q (q (w 0x30c43db883d0725 0x238c07a82ad05d6 0xb404687ff12be 0x231a156c459013e) (w 0x95a1c9cabb18ca 0x5a4afc5250566 0x9ec04b81730a46 0x50c1e48263059e)) (q (w 0x1a4423b83550282 0xe544a382b30302 0x1fd43d386a10aae 0x1fb40f2427b8f8e) (w 0x2b1c12b41e58d32 0x21644288557191a 0xe8c36a81e50f9a 0x3d413d84bf07fe))) (q (q (w 0x31c06986d511c6 0x27c016808d0936 0xf2a0f2c2ad08b2 0x95e350838f05aa) (w 0x1fcc40581bd054d 0x196c52d427b8fea 0x126c0de82a790b2 0x2aa412b82a6859f)) (q (w 0x1d5c47180f512e2 0x23424d827b059e 0x9bc2c98d1684af 0xbfc25884b30056) (w 0x2dc47180f71262 0x126c0f2825705d6 0xab422c802d011a 0x155c4af41e5812a))))) (q (q (q (q (w 0x202c3d382578d2e 0xb6431e427b8f8e 0x2ae414385e90c4a 0xa1e2ab87ed0566) (w 0x144c2918ca70fa9 0xffc463869d050e 0xdd44d3428781ea 0x2a52153c1c10e26)) (q (w 0x95c3f082b38aae 0x9ec143869707fe 0x20f406380f5011a 0x238c156849b097e) (w 0x27c22c80d3005a 0x155c1ff875284f7 0x34c13d87c30d2e 0xab4016849b097e))) (q (q (w 0xd1c35d427b88b2 0xb3e00b8b0c850f 0xd3a156c7550559 0xe4c420434f802e) (w 0xffc1f288df0727 0xab424d84b307ee 0x9ec04f802d097e 0xd1468b409f8936)) (q (w 0x24c417f85930056 0x12cc04f82eb01ee 0x12fc024827b0962 0x116404a81e511c6) (w 0x27e016808d0936 0x1f120f2c38504c5 0x1d2c414427b8a0a 0x6f412542ad813e)))) (q (q (q (w 0x126c0d88a28870b 0x1fbc5e443a390b6 0xab445983a311b6 0xbda22cc09f10b6) (w 0x3dc25884bf0b26 0x116442182eb016e 0x3d41d1894f018e 0x12e425288b311c6)) (q (w 0x220401686670936 0x2aca17bc2ad013e 0x345a150cc1f0542 0x12cc015826f07ca) (w 0x2dc07b893105fe 0x23b4150884305d6 0x238c07a88db0632 0xab417b8569037a))) (q (q (w 0x2034016849b10b6 0x27c3f78881011a 0xbde04f874a855b 0x12444084c70615) (w 0x20a4471849b097e 0xc66016809f05ee 0xe8e1ad8a8f04c5 0x22fc44182a7051a)) (q (w 0x1a9460686110c12 0x232417587ef101a 0xc6445988db0a4a 0x31c046819b07fe) (w 0x1c0436180d30f8a 0x12fc02480d50d72 0xb415688e30936 0xbdc41480cd1102)))))) (q (q (q (q (q (w 0x20a4471875f013e 0xb6016809f05ee 0x2994153c65b11b5 0x126c04f802d0966) (w 0x27e14a81c0805b 0x1fc2156ccd715ae 0x278a17bc08d065e 0x1aa42d243198c52)) (q (w 0x116632f87ec865f 0x19ca060c0c10301 0xc4c18a867d0702 0x53e354814e88ef) (w 0x131e62d86c71aed 0xd8445887ed0495 0x164e3958a6a8497 0xb429d81a51162))) (q (q (w 0x14ec1c288b106c2 0xe1617b8459005a 0x2382061c0710185 0x32c26345a58202) (w 0xe146a340cb81a2 0xf3416a8386870b 0x24ac55842d59876 0x1aa416a836506ae)) (q (w 0x25644088827098f 0x14ec1c287c91036 0x7921c2c2f7005a 0x36dc6aa41e58716) (w 0x1c14471850501ea 0x199c25c84a50ad2 0xc1c11e83c48717 0x71407a8129070e)))) (q (q (q (w 0x92c471830703c2 0xbdc1c281a50716 0xe2c3ed859283c3 0xe4a11ec38b1162) (w 0x140427583ff01ee 0x12fc1fb80950f86 0x126c47188f50966 0x8fa11ec23d065e)) (q (w 0x1dec495820d00e2 0xd4c52983050fda 0x374075823d06c2 0x6940f080c701ce) (w 0x1c120f0c38505ee 0x7846a3423d8a0a 0x6c411e87a883c3 0x91a125c81112b2))) (q (q (w 0xb52182c23f1b3e 0x8f43d483670d4e 0x92c40887c91036 0x7841c2882705ee) (w 0x20441258827098e 0xbdc1c281e10f92 0x8f614c81c083c3 0x92e0e0870916d5)) (q (w 0xc5c2d682990096 0x150424d84c311de 0xbde046802d06f6 0xf9c25980210841) (w 0xe161f38d4286c3 0x119c2d682990495 0x2341bd8687158a 0x238c24d84bf0092))))) (q (q (q (q (w 0x99c1dd424b805a 0x164e00c85a48717 0x1840948109123d 0x20f4221844b084a) (w 0xfc21045ad812a 0x316c200c4010986 0x14ec24d84ad0b5a 0x25401685410a7e)) (q (w 0x3162339c49b1296 0x250c25946998172 0x19ce24d86730dab 0x1b5624d80c70da9) (w 0x32c67846738ce6 0x126c1c283610966 0x784016837b15ae 0xbde17b84bd01f2))) (q (q (w 0x14fc2a080950ce6 0x1882339c02d03c2 0x33ec6e28705853a 0x12bc2d687610852) (w 0xf9c06886e10dca 0x1241e9892301f6 0x238c05984bf07fe 0x19cc016849b1a66)) (q (w 0xc2c4a88ca281f7 0x1241e980b301f6 0x34cc33988e3097e 0x1dc207dc02d0936) (w 0x4a406180750cc6 0x3d449180b1034e 0xc2e02483d310ee 0xc2c2b486710aed)))) (q (q (q (w 0x12cc1f383e5082a 0x199c25c84a501f6 0x238c07a849b097e 0x3ee36a8a430ce6) (w 0xdc2185c73f12c5 0x92c07d44298b16 0x24f207dc1e10ce6 0x68440787f10212)) (q (w 0x204c20080cb0f52 0x150429f8533011a 0x31c07d853b1036 0xb425784fb0966) (w 0x6644ed40cb8936 0x32e06580fb0333 0x166c1b986450d09 0x84c40e80270636))) (q (q (w 0x230c43f803b1a76 0x3ec40787f11026 0x12bc25f804901ea 0x238c24d84b30166) (w 0x16b6046802d0196 0x126c25f803b13b5 0x16b404687f1101e 0xbda01dc0fb0196)) (q (w 0xec125853f0a82 0xb40f080fb1026 0x10940308a168077 0x34c30f883d0896) (w 0x126c20084b3018e 0xb429f853b0076 0x3ee0d28bc88197 0x53a0adc15b1179)))))))) (q (q (q (q (q (w 0x53e42888c70fc2 0x21610782150109 0x30340f0c6330b85 0x1f2c59785850bd2) (w 0x131c41542f7906a 0x20e404282f68b5b 0x130c548884107ee 0x31c0698dc30f56)) (q (w 0xec24d84010966 0x20d40d384fb0a66 0x21601680cb0a76 0x32e1ff8087029d) (w 0x12ba17bc1a7098d 0x4a2042c49b010a 0x131e06380d3107a 0x19c6352848b0b09))) (q (q (w 0x187c223880b016a 0x169414281430802 0x31c06984fb0f4e 0x4240d384b3095e) (w 0x2143e387f30ffe 0x14cc01d808d0936 0x216016853f0a76 0x2d605c89d704c5)) (q (w 0x10061c686b112dd 0xfc0c584890845 0x4f413884c302b2 0xbb40ee838509d6) (w 0xd1c618830305de 0x14ec01d808d0936 0x1bac3888745095a 0x113c21886fd0e6e)))) (q (q (q (w 0xf4401685410a7e 0x2a9a0acc3e507ce 0x2e45f542718d62 0x184094896119a2) (w 0x11e424584970846 0x17bc4c882710b0a 0x56c0d381090556 0x32e08481a70196)) (q (w 0xfdc1ff8c65029d 0x12264c88262829f 0x5340ac85330195 0xbd425283e50886) (w 0x13ec1ee853b0076 0xb42a0853f089e 0x1dea065c08507a2 0x69c2d285850d4a))) (q (q (w 0x4fc05c81808c3f 0x149455d877b1322 0x31ec08483dd0c3e 0x1d043ef461f834e) (w 0xf7430f81c50fda 0x1d0411a86988c3f 0x1e943e187b91322 0x11e403a83dd0c3e)) (q (w 0x131c27580610846 0x23d406380cd01a6 0xf9408483d10076 0x214065853b0a66) (w 0x13ba065c02d0a7e 0x3ca11ac42308f2 0x6941c680750182 0x1384426891512d2))))) (q (q (q (q (w 0x199c25c84a502b2 0x424299803b05ea 0x110c0a6802d0a76 0xf442a0853f089e) (w 0x253a060c02d0a76 0x23d406380d3107a 0x129406581090182 0x14ec01d86670972)) (q (w 0x273a060c085005a 0x131e35880cb85c6 0x4a42d280750f01 0x110a30fc7cb0186) (w 0x113c2a0815982b2 0x14ec04283d10a7e 0x1f2c2d64673805a 0x28ac30f45ad834e))) (q (q (w 0x20d40d383d10936 0x33406987ab0a4a 0x16b433988f5018e 0xec06088351082) (w 0xb429f853b0a66 0x2acc1e340c1810a 0x1fd4155838d0d52 0x1fcc08481a70f8e)) (q (w 0x14ec22781588c3f 0xf4401685410a7e 0x130c01f823482b3 0x1e9c292838509d6) (w 0x56425880cd01a6 0x1ffc0d3880b0c3e 0x150404283d10182 0x126c299853b0a7e)))) (q (q (w 0x21601d802d011a 0xa82060c0870fc1 0x35451f4159837a 0x238c25984bf019a) (w 0x21401d849b012a 0xd14177873c846b 0xdf433686bb1246 0xf4424d8dcf1276)) (q (w 0xf9c5a18049089e 0xa1a150c3ff07ca 0x15a4150828787a2 0x187e24d84bf0092) (w 0x53e24d814f14b5 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1491011),(4,869298093988085922),(5,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,4649124500410815144021),(23,792726454291046533),(26,2150098844208105591415719610859524),(29,4464589504578656575540),(44,118758464290951),(47,7305658333200229924999),(52,9408978994413220372642),(66,36573917221512752847822902),(67,127005875314838),(70,544992735355641897),(74,67),(77,9445746397716005126301),(79,10847144917140509089798),(85,936844940499099788),(90,549700692219197857197966205078),(91,391858251249393671),(92,105015642783906),(93,119989023840511190087385094),(95,999887088206897294),(96,824251651481321574),(97,92919471177863),(101,1153027618821652637),(112,118209647976595),(113,117110270566547),(119,90713400713236),(125,139101174423714),(138,1117010915222388856),(140,122060220317767),(167,4564017585111303070139792964976660),(168,292768063861006357),(171,418870503634346005),(172,633901772974109454557689168022),(173,1026908682682105910),(179,4503242154706674700492680543191176),(195,67103426624814250410000526),(204,98961751318580),(223,1182075622925584638699248678375628351238979588),(224,10847144907794660253702),(225,14429905062),(233,83019436843093),(237,10773132750418941878276),(238,10773348923201055662084),(239,140203236565158),(240,8744801653059497803942),(242,869299743725289634),(243,104465886945415),(246,564567155771003225575670390932),(247,1026919682631049348),(258,10846928735012546469894),(259,11953940565911115702276),(260,139654956302436),(269,819750800968704134),(270,4685968444013389815863),(271,1035923583082487942),(272,454896551270432809),(276,122060220833942),(281,8781695141197050732597),(282,36573917221508354666954806),(283,123615875171906914477318165),(284,495453140528382039),(285,14315123785353289572356),(286,10847185470977632165894),(293,299613529878627967729737932855),(294,139101106634816),(296,1806001728584532012),(299,77078356066332894259552406),(302,140204712927415),(304,1148557008301703358),(305,102266259734690),(312,17248821312),(317,9371648620262064889941),(318,1153052362061512877),(320,113260906021007),(322,549711874340253388804092772500),(323,230282539526690987287901298694),(324,1040433780048076967),(331,30239925592079),(336,95042365984715679738581916736969413974521000753332247),(338,1008892638194090080),(339,17047527550),(341,999899734335553686),(342,88859811269309687924940806),(345,140754603008225),(346,127005875363985),(356,32038895664264827462058000),(359,981897982156013608),(362,9445602263832808669344),(365,869298093987987519),(372,468429893160738821),(379,1139534413736255650),(386,54408155911284314405404804),(389,123315119533109041726898226),(396,70126220825225538492006569),(404,33539064520742),(405,17046683748),(407,9335065917328211648672),(408,9445876986155970773020),(411,9298023808193998979227),(413,104466222637213),(423,981897982156128310),(424,617050326775963686),(426,869298643609600157),(428,851279847053607069),(429,1139514621251829917),(431,102266461036706),(432,468421095994212357),(436,17249017982),(437,126457663250599),(439,463918595878076423),(440,3837377684775725842509),(450,262470492295739758674184388614),(451,106115691282594),(452,1148524020670759074),(453,292766964148117536),(456,118760209039496),(457,76169632307539244812378166),(460,1148522920622260386),(463,8296488479488766852972933475115036),(465,626464157218722869561577939092),(472,140204712976577),(478,54429382639636),(480,972894630453682326),(481,314470321470415540720478142508),(487,80273342496835),(491,139100301328436),(492,887309742778802308),(493,896305396087570564),(497,468430992672546863),(503,12027736550504854511622),(506,116561924366468),(512,1013416031312748704),(514,970576426634427123838486642694),(515,171519927146443694389542982411040613376006),(516,1648386740299874350),(520,117661570228358),(521,126457663250566),(527,123709554868372),(532,3837386693624248025165),(533,262474724200294771623815618598),(534,906210194384796718875747663942),(535,77380587521266241387331744),(536,15053020595190753755202),(538,923326993851793540),(540,31435797966661147397955637),(541,932334193106534532),(543,441403896880578610),(544,986377388634980484),(545,262472305979671133941301526556),(546,119860593524899),(550,238715522013962260),(556,1482915),(571,48851704946348715154568486831868002310),(578,436895898266763281),(580,8449491593552198967458),(582,77379554490087314904318097),(588,1567305453124837404),(611,1013416030373167261),(617,972894627433259077),(622,119311306784854),(629,262470492369558261266127536146),(630,52232909922324),(631,9335065933273747816608),(632,1843415),(635,9371954918370892693659),(644,626464157218677832465591206033),(645,981897982156111924),(664,42540407589477549259031706478897791132),(673,1153061707239252167),(674,311992929939422362203222278210),(691,554003234286264358),(702,1148539964663251087),(710,140204712976574),(713,8191345248616529952915),(722,67103500285675462500450451),(726,9335065911280091529270),(731,68010194893611054185111712),(732,131407277514886),(739,1148545463832068262),(753,1121527164602982497),(758,140754200338648),(763,9408839390521353044118),(768,436895897461628957),(769,140204712976567),(771,200118431744044),(777,77380034150470326601253037),(783,2509006715891268661098230852883436556461187095),(784,1648378493358686254),(785,56631627538470),(796,126457663250575),(820,1121523314164293729),(824,9335065933273747808416),(826,436884902143926289),(836,140203236565190),(841,3837314625581896466439),(858,1751936540138848260),(859,16710443045),(860,1769950938648330244),(861,230282539526695494737429979142),(862,1787965337157812228),(863,414377898519330836),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,1153061708313141438),(871,3350797),(875,1148557006153785506),(876,69218308948382454345678912),(877,3186967),(879,3252503),(881,16979525716),(882,3350807),(883,3186971),(886,3318043),(887,3350811),(888,468422194566078471),(892,3252517),(894,3350821),(895,391858252256043027),(897,3252519),(898,1648378493358686271),(900,3350823),(901,1769972931565568044),(902,14352044320389790793794),(903,1783483730447679532),(904,14499618272979467206722),(905,1819512527466643500),(906,1842030525603495980),(908,468430991934283783),(910,3350833),(912,1216014784571498502),(913,32038895677780574146494492),(915,3350845),(918,3252549),(921,3252551),(923,14794766178158820032578),(924,14942340130748496445506),(925,14610298737421724516418),(927,224307217989731),(929,262472305868950137102397882384),(931,314468205850253729818286137385),(932,4058752127206894788649),(934,1139536614571647133),(935,3318109),(940,80273342496875),(941,232759024658543927256024277013),(942,1801509128435875898),(945,756685010740740136),(946,139097885409296),(952,1026900988382969956),(953,954843394345042004),(956,864771401797632064),(957,138548264091780),(958,1143994578694602878),(959,963850593599782998),(960,819735405523927094),(961,1035908187637710950),(963,657604719426961424),(967,1153027619761291424),(968,3984965149811403989012),(974,69826371149886),(983,972895729294057607),(984,1008886589873487968),(991,1144053402029432901),(999,90719708946482),(1001,810728206269186100),(1002,138553096519884),(1006,1153060607592603709),(1010,454910295165706260),(1011,990910679572062229),(1013,9445746396616225054880),(1020,3984965149812410720297),(1027,8275485592107166052579144664465474),(1034,3837377668281373466660),(1041,77380661164111952570761376),(1046,118759537934471),(1047,3837377668281373466665),(1054,10805313564),(1059,1134992872366907445),(1066,141304223744096),(1071,1157564204535513140),(1072,262474118076966323544475885574),(1073,2150098844208105591415721020260358),(1075,1117012568181407864),(1077,1044962120432017577),(1078,9445746397715736690881),(1079,9445804950009323200717),(1080,5903633724902002524228),(1081,139100435546166),(1082,574473093641759578005508784260),(1085,1116972980930379896),(1089,454899300049502253),(1095,70126220825214540153864254),(1103,572024230267854903),(1110,10804756496),(1116,243207025671061508),(1121,2150165701131656988572114420383750),(1126,727940178971584252433408524311),(1128,5922721126927988574507789111590916),(1130,8486502191234995634310),(1134,56631157776466),(1137,51682885672982),(1138,69825297276990),(1139,3837386676579804168214),(1140,56631157776406),(1141,172881056005563541084963187352185109266436),(1144,51682885394454),(1145,34088551882774),(1147,14899937495),(1148,10134519894),(1149,16711581748),(1150,12080578612),(1151,130306355789908),(1152,1482872),(1153,138549270413376),(1154,123709554868360),(1155,495453140528439366),(1156,51682885673030),(1157,14295760960),(1158,12885590080),(1159,140754602811582),(1160,977373484559269928),(1161,28412966863737468869582852),(1162,972859992011702336),(1163,105015239254048),(1164,468429892288667684),(1165,17114259606),(1166,572017632124526614),(1168,572024229194113079),(1169,2435213424755130548228),(1170,855770251199168654),(1171,88515048620080),(1172,722988418703555085364703068164),(1174,1153027620096778400),(1175,999885439275024526),(1176,30240126828564),(1177,2039860),(1178,1153060608197492924),(1179,16979230772),(1180,262470492037476332793191841836),(1183,12282150975),(1184,140754602696880),(1186,1153027620096721041),(1188,468429891147554852),(1190,17114530007),(1191,74961665921338909939384468),(1193,1153027619626958993),(1194,1153060607593390268),(1195,1153060606586618013),(1196,810736450055700532),(1197,954851638131720256),(1198,963858837386477632),(1200,127554691555464),(1202,47834460618772),(1203,69825498669118),(1204,118760209039508),(1205,77380587521269540660576461),(1206,46733808001044),(1207,1153027620230996128),(1208,10939973686),(1209,1153060605781213341),(1210,292763116192899092),(1211,292764215905853460),(1212,2398315442904628437009),(1213,32989040254996),(1214,999917327528231054),(1215,16912932928),(1216,571992890495352870),(1217,972865490979455109),(1218,628941247698974383220416757902),(1219,45633759518740),(1220,633902377325937933076073472041),(1221,572010484829143110),(1222,262474119626695511910847709250),(1223,274854729019115366590001463342),(1224,125907236135081),(1225,292763115253374996),(1226,572024229798355023),(1227,292763116058705949),(1228,53332622712849),(1229,262468981064678267941168398340),(1230,468429892758446116),(1231,32989040255012),(1232,55531511914578),(1233,572010484829167686),(1234,139102919516317),(1235,34088551882790),(1236,549493036112338997),(1237,3837386693623106936873),(1238,628940642424331266672850813070),(1239,3984965149814021595204),(1240,3837377660034230853670),(1241,571992890495377446),(1242,436895898602479645),(1243,1153049061915222125),(1244,69822679752751),(1245,752170961121763378),(1246,7969714098251982585924),(1247,454917442998018089),(1248,9445602261083559821469),(1249,140754603065559),(1250,1026926273861558336),(1251,14429962423),(1252,17114800359),(1253,9445804950007846592688),(1254,120411020517526),(1255,1153027619291414685),(1256,454892702174330888),(1257,55531511914516),(1258,12953510038),(1259,8191210155471317213334),(1260,468429892288561160),(1261,1026919676791791668),(1262,314473646127153998484904353836),(1263,1026920776303419446),(1264,69825901322327),(1266,105011884277870),(1267,53332488224785),(1268,67623992074260),(1269,4058752127206357917734),(1270,1148524019999588512),(1271,140202498285725),(1272,8117553784115428565140),(1273,66497856775238581375606917),(1274,69825297104947),(1275,436895898602676292),(1276,436895898602283028),(1277,9297861628023502684180),(1278,436900846605959197),(1279,7342659925882056720471),(1280,69521204589668200392867988),(1281,47834460635158),(1282,6715317457704702353462),(1283,30240126844950),(1284,47833453846550),(1285,62870636653085369849487502),(1286,7674624745369370738828),(1287,1134986277444894785),(1288,999903581619470359),(1289,86321730322579),(1290,140203706269883),(1292,140754602696873),(1293,140200685887542),(1294,7010483410271739207822),(1296,70125519875978382674305188),(1297,140754200363223),(1298,1139534415481462938),(1299,292766963879641105),(1302,2089143),(1303,3726535066004918345748),(1304,4685909891720273322016),(1305,32038895677780574347837468),(1306,14647138180723541983236),(1307,1153052362061488304),(1308,38387453524891684802445374),(1309,4058752127208035762198),(1310,106115355779234),(1312,311994441502525245713119985710),(1314,1153027620230922385),(1315,7674638264415596716168),(1317,972895730301067411),(1318,468429892288282644),(1319,1153061707440644286),(1320,1148541614467588279),(1321,106115557138606),(1322,140754602959041),(1323,1139533863979843638),(1324,1153027619627049120),(1325,8412580035474758303764),(1326,13356163207),(1327,10884056418588134064165),(1328,468430991665971238),(1329,1134990129024237622),(1331,130857387474983),(1332,136904768757976),(1333,1153027620096721056),(1335,1139534415682830481),(1336,9445746397715736682656),(1337,9445746394417134698656),(1338,14429905059),(1339,9445746394417134690464),(1340,77379554476576516559077533),(1341,1035932380182225064),(1342,100617059352726),(1343,118757994446981),(1344,1643872141999194156),(1345,16711999713),(1346,9445602264932722991264),(1347,1144039658134380649),(1348,1026920778719633462),(1349,14429904959),(1350,74961665678110444395094101),(1351,8117414171977224265876),(1352,56630687973398),(1353,127558852092039),(1354,140754603008222),(1355,8302021240249378193558),(1356,127008962560166),(1357,468418346275381265),(1358,8191210148874247389329),(1359,7674638256168252801159),(1360,2150098845719447346883892655210500),(1361,1148541614534877334),(1362,100616455241791),(1364,1148518521837469846),(1366,1026937271394050132),(1367,140200686051478),(1368,9445746381770133438626),(1369,1139516821281816738),(1370,127006881923183),(1371,9445881510652762488994),(1372,9445881505701738938530),(1373,138553766617157),(1374,9445746397716005191887),(1375,1148541614803321039),(1376,138553766912105),(1377,140754603008190),(1378,572008833883758630),(1380,118210788769887),(1381,382843355748802580),(1382,2150190453584401461496005454520324),(1383,495452590638030889),(1384,140754602025055),(1385,118207835963539),(1387,47832917008403),(1388,981901280825409620),(1389,53332421550148),(1390,572010485097168925),(1391,572010485097603104),(1392,140754602877118),(1394,106115690905654),(1395,45633893752854),(1396,140754200232105),(1398,140204712845505),(1399,3837386691973973729321),(1400,981897982156210240),(1401,247725470047715335),(1402,1144034165945630846),(1403,1148524020469465248),(1404,441397847553171511),(1405,69827176046639),(1406,631425893412187144059192344604),(1407,69825296998447),(1408,91883048187080092137390096),(1409,118761685827767),(1410,4021795574921199894572),(1411,4021795576570601553969),(1412,12147581028),(1413,1117020816129425449),(1415,77378373754334914192621728),(1416,140204713033950),(1417,140754602934455),(1418,140204712902839),(1419,58830852235300),(1420,140204712902846),(1421,3837386676580274069545),(1422,1135025315879510148),(1423,247725470584791078),(1424,468430992672219143),(1425,486445941273698340),(1426,262473817100029646078455365636),(1427,3837386691975785865248),(1428,106115557138460),(1429,140754602877111),(1430,9445701345220747591734),(1431,1157564204669730870),(1432,138553432137854),(1433,486445941273698372),(1434,141299458506806),(1435,468429892825489444),(1436,1139536614907412668),(1437,118210252169382),(1438,4021732513529488326700),(1439,8523702366),(1440,69825297104955),(1441,69825297129531),(1442,17248010304),(1443,454899300049461268),(1444,1482836),(1445,544992186538844167),(1446,140204712845502),(1447,572024229395554336),(1448,468427692862652424),(1449,468396903785209861),(1450,1026940575633997924),(1451,140203236507838),(1452,423386199232012307),(1454,468429892288651341),(1455,1783486482179801134),(1456,58830852235332),(1457,69826370846779),(1458,5719867316400044381368080398434316),(1459,547232368000732618430704918670),(1460,140754603008175),(1462,2150187984959095415146879673450502),(1463,14905446628855839596585),(1464,571992890025566240),(1465,127558852468911),(1466,981902380337037398),(1467,53332018831392),(1468,292764215503298592),(1469,292768064599228445),(1470,21103644601263457654040081686669410348),(1471,1148539963723579554),(1472,1148544911525945506),(1473,468430992873914404),(1474,1153027620231151761),(1475,463926292258414633),(1476,105011884048467),(1477,140204444541150),(1478,140754602934447),(1479,122408425186410819356295234),(1480,119688342092277903713206338),(1481,53332622827552),(1483,139099496022056),(1484,1004420928631717972),(1485,954849442665644116),(1486,1004420928095387712),(1487,17114521783),(1488,16979877988),(1489,1013427027099844741),(1490,66498484090639526938181777),(1491,55531176370196),(1492,17114833071),(1493,468427692862636064),(1494,311992929939422362203423604802),(1495,571992890495352854),(1496,140203706212542),(1497,468430991464718404),(1498,463906499438460975),(1499,463901001544548359),(1500,468430992672694351),(1501,515041091276020755919761637440),(1502,1765480330611507246),(1503,144296838723723621971026709771024144056324),(1504,1148538315999994054),(1505,436900846606229533),(1506,67102983767830900373586054),(1507,9335065929974743072916),(1508,1139516820879065248),(1509,972895729294246036),(1510,123709555400902),(1511,8486515702584237539465),(1512,1044961021390258340),(1513,633901769136772302178475221033),(1514,122060287959223),(1515,1153060607593250989),(1516,1044931881915957381),(1517,140204444549336),(1518,122602056810576),(1519,1035946675980648582),(1520,14496702599),(1521,8560329699376254730374),(1522,126455112474729),(1523,118757994430599),(1524,2398355985748178935849),(1526,468430992404308006),(1527,55312193634059060834254911),(1528,1121527164670107745),(1529,572013784035156053),(1530,56631157776469),(1531,720662262109577349),(1532,4021795574921199894565),(1533,468429893161099300),(1534,7121298999747663904913),(1535,972895730301067399),(1536,436899747497435168),(1537,70126183859670450447646854),(1538,463901001544704022),(1539,972870438983278725),(1540,16711925975),(1541,66498889919009148548333701),(1542,633901773380108981306104496285),(1543,1153045214564942040),(1544,3837283092687923503141),(1545,4685909891720541642781),(1546,77380661308244735987212496),(1547,15053034108739421585474),(1548,2576128490155799620174094440783916),(1549,140204712927422),(1550,574473396352879371023644115080),(1553,1139540462862344349),(1554,1139540463197888669),(1555,15089819494550180372486),(1556,9445881514498435940514),(1557,7563957791726800871560),(1558,17114521813),(1559,436884902144081949),(1560,382841706011574301),(1561,382841706145816605),(1562,1148522920823586978),(1563,571992890830938160),(1564,10256777048639016419346),(1565,140750441922748),(1566,118761685901462),(1567,1013428676367401108),(1568,9334903781686459678748),(1569,92918800089233),(1570,571992890830938144),(1571,1044928033423761544),(1573,1153061707239088283),(1574,761196308493156485),(1575,122060287959175),(1576,3837377666631099293704),(1577,9445746396616225038496),(1578,1148554809681158241),(1579,972895727750643848),(1582,139103254118496),(1585,69827176308815),(1586,1040457421293019305),(1587,9150292207624044707960),(1589,82473305383048),(1591,572010484829167638),(1593,1013406682913554568),(1594,7969961814378463543431),(1595,140754602876991),(1596,1153061705090981983),(1598,15503646889),(1599,70126220897281482859790470),(1600,109411541114962),(1601,869299194304995488),(1602,114905475432480),(1603,972870438983204997),(1604,9335079443514820132892),(1605,9445872504003465158832),(1607,140754602934335),(1608,1153061707440644241),(1609,139101979811997),(1610,1153027619291398205),(1611,16616688747296235092697038377055305734),(1612,544996034964398118),(1613,544994935452770340),(1614,1035946675980648595),(1615,463926291520102436),(1616,454893802491289620),(1617,123314344747336099095494722),(1618,968379483134885942),(1620,3911173669917072728105),(1621,463926290647785513),(1622,9408974510595741392935),(1623,454892702778163205),(1624,55531511930965),(1625,1148557009174143198),(1626,8302025728451950051468),(1627,123709554851976),(1628,463918595878346759),(1629,463926292795285545),(1630,17614319707706164455336192668613386246),(1631,9187509969790390550692),(1632,3837386668333064380454),(1633,495453140528414807),(1634,495453140528439383),(1636,54432000286740),(1637,16912932990),(1638,14905446628856040955950),(1639,1044935730206638215),(1640,954862087519248519),(1643,47832447107091),(1645,74961665921338909738057876),(1646,292763115857453076),(1647,14315123789751604518916),(1648,972895729160028307),(1649,33551602663459632861003820),(1650,436899746758762513),(1651,869287647956467848),(1654,13429698115552707969092),(1655,981897982155816976),(1657,1148541614467629206),(1658,9445746397714998100125),(1659,3837377684775725506565),(1660,999917878961578119),(1661,69826371084375),(1663,544991085618315332),(1665,468425493705179204),(1666,1044935730676441223),(1667,252559716987521837668862312452),(1668,12876304794493026664514),(1669,262463237744553761983627837444),(1670,212945636320753039272520499204),(1671,1071983720276615337),(1672,8412679160296561352741),(1673,792726454291169425),(1674,138548129570897),(1676,262460819745340580137078677510),(1677,572017632325853246),(1678,972870438983221383),(1679,1008926177124515936),(1680,262470492037476332790507159556),(1681,122105418783588137889505312),(1682,468427693399597124),(1683,4058752127205888016406),(1684,999917878961954963),(1685,454892702778335252),(1686,9445746396616157954241),(1687,2028404386586195586886435954900998),(1688,36573990994972750910038069),(1689,69824827506767),(1690,441397847418920998),(1691,454896551270432813),(1692,1044962121572753543),(1694,1876075),(1695,119687567288493311217205314),(1700,89618654216292),(1701,47834259185671),(1702,19647332235249081842475045),(1704,117661570228361),(1705,76170739341917282603696156),(1707,118208238616712),(1708,138548599636100),(1711,119989097627488584571437060),(1712,55531042127892),(1714,1044962120432017543),(1715,463904850171043881),(1716,3837386668332997222408),(1717,106115154411670),(1719,436895898468089885),(1722,3800484172986658979881),(1724,972894628239032467),(1726,468400752277233669),(1727,972895729294246024),(1728,77380587377136757713928349),(1729,468427692728123400),(1730,891803995751981191),(1731,3837377684776531107872),(1732,454910295165779973),(1734,17613609726801645310645872814238875652),(1735,3837386689776091324457),(1736,15089914069593136472110),(1737,572013783833829438),(1738,119687567144360528807575596),(1739,92919269843089),(1740,1319612968828518444),(1741,3837386693624247787561),(1742,3173137230899041058820),(1744,140204713033953),(1745,117661570228375),(1746,468429891953074246),(1748,262474118076930293647676858374),(1749,14905541226988472623148),(1750,382836208453361669),(1751,7181320242),(1752,74961665921338912153976980),(1753,270245118056210477),(1754,860257354729111639),(1756,3837377677627222302761),(1757,7121298999745918779456),(1758,15033172020),(1759,123315119627687931564097602),(1760,122105418783589787358388268),(1761,3136189716049103593478),(1762,1010197459362776192571587182654),(1763,243207025469734916),(1764,9408974439677241401383),(1765,1153027620096893088),(1766,172881056431560996360063363657586268348422),(1771,58830852235349),(1773,1153060605781270688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3040a786a902b1 0x3d425683ff0726 0x238c25f861f07ee 0x21401d802d0936) (w 0x12414340c1846a 0x126c25f802d0542 0x53e01d808511c6 0xc020acc6d914b5)) (q (w 0x1bf41a282ef03ba 0x53c65186bb1246 0x12b41e8803b011a 0xf941f388e30092) (w 0x126c25f802d1a66 0x31943c1414f810a 0x29fc09880710ee2 0x3d449181a50162))) (q (q (w 0xffc270814f02b2 0x12e425283e707ca 0x8d425683d10cce 0x12fc02483f70182) (w 0x30604288e30936 0x16b20acc0db0ef5 0x3044208235029e 0x302c68e8780850f)) (q (w 0x1eac62080b10362 0x13f428284bf09d6 0x3d4415883509c2 0x1294471814f050e) (w 0x214333849b0972 0x210411a83d109f6 0x1d6c47140c18182 0x30424d84b1010a)))) (q (q (q (w 0x370c25940c18076 0x12fc024803b029e 0x53e04288e30936 0x1fd40de8bc91015) (w 0x3043f987c7029e 0x370c258414f811a 0x12401d814f050f 0x214471849b097e)) (q (w 0xbfc13781dc829f 0x328c17786fd0602 0x34cc1f383e509d6 0x8d425684fd0936) (w 0x21425f87f7005a 0xec24d814f0ffe 0xec143808d0182 0x238c24d84bf0092))) (q (q (w 0x34c469b4049810a 0x1c2c60b86510e7e 0x1c2414a867d06fe 0x11dc18a83130e02) (w 0xbac24d84bd07fe 0x2162a08309000e 0x1b1c1c28d030861 0x214261836101ee)) (q (w 0x1c24d80b7011a 0x14fc01d80490612 0x1882042c02d0a82 0x110c6e28cfb0702) (w 0x3063bb8309000e 0x53e4d3823d0d0d 0x1c3c05082691b65 0x53c1c0837f0e42))))) (q (q (q (q (w 0x112c22a842500da 0x1b2c38081970182 0x1ad435c86d10dea 0x12cc06a82370d7a) (w 0x34cc12582eb011a 0x2424461802d07fe 0x238c07b849b016e 0x12418480070076)) (q (w 0xe14363830a8143 0x284060c3e707ca 0xbac0168d3307fe 0xc24003849b016e) (w 0xec47180f71212 0xe7c39d40a18092 0x284651850309fa 0x126c05b8d331186))) (q (q (w 0x24240168309000e 0x12401d88e301ee 0x15041c24085810a 0x2dc257802d0a7e) (w 0x12c40668309000e 0xec024849b010a 0x2846e689088143 0xbac04284af0962)) (q (w 0xc24003849b016e 0xb6024803b005a 0x230201dca3d0791 0x17ec0f882130b62) (w 0xf942cb40498bfa 0x330c4608c65116e 0x20142fe85fb0bf2 0x2c22042c08d005a)))) (q (q (q (w 0x2c22050c02d07ca 0xb441080a116c2 0x21464083208143 0x1944175883b0092) (w 0x2842fe849b0bfe 0xb6016808d100a 0xc7a024c109083d 0x2f8c2e240858172)) (q (w 0x240447e408d8bd6 0x113c22140a1805a 0x65e29981d2829f 0x21ea0e9c4fb1961) (w 0x170211ac101020e 0x144c433423d8c52 0xa1e0c889e68497 0x1a94150c4970b11))) (q (q (w 0xd862aa86708617 0x21ea1c9c55d10cd 0xe7e061812900ea 0xf1220fc2a30309) (w 0x4043c041b5836a 0x1c408389048887 0x137c2f98a688897 0x1d4038877a88ab)) (q (w 0x1f0c28289a088ef 0x13ae1f684b28987 0x2342d6c00d03dd 0x187e122824704ee) (w 0x2ae2310c875048d 0x2a544624629971a 0x92e291824a8ce7 0x142a1c9c5650725)))))) (q (q (q (q (q (w 0x2eba34cc5110a42 0xb446b46bb85d6 0x1b460838d588d97 0x1b2a36ac6170b85) (w 0x16941cf46d98d56 0x84c046439f8fd2 0x110e08384428b4b 0x12cc0638c43141d)) (q (w 0x31bc07a853b0936 0x1b6445888db07ca 0x34946514721917a 0xf946a584b3184e) (w 0x284420887d0936 0x1b2c34d87208e57 0x108402085b28e43 0x1d060cd8c4c8e7b))) (q (q (w 0x23723a2c1f10629 0x1a6c45888db0a76 0x1d2c04388c68e97 0x1b2c36c849b0212) (w 0x185c10e83688e97 0x210436587210bc6 0x87636c88b10e96 0x8744638bf306d1)) (q (w 0x87636586d91162 0x21622f1c33d05b5 0x87636586ad043a 0x219a36cc39b13ad) (w 0xa142c281430916 0x1c860d98cf50fd2 0x1e3a3a5c49110cd 0x11543654753834a)))) (q (q (q (w 0x1694549861e8eab 0x169632a85eb0426 0xe8448d81970d1d 0x1d545f988b0832f) (w 0xbd436585a5118e 0x65a2d2c4b90142 0x65e2d288db043a 0x1d54458872b1961)) (q (w 0x195445e4197832e 0x65e3658197043b 0x1d4a2d2c7031a7d 0x71c120461f85c6) (w 0x17c433546cb838a 0x1d4e46e88c68e57 0x1b523aac2031a15 0x1a9445746d587ee))) (q (q (w 0x23123abc02d032e 0x1a9c42b475b98fa 0x253c0388c668ebf 0x66c60382350262) (w 0x15a427089b50f82 0x126c25c84a50eae 0xbfa11ac02d0142 0x1d7419f836f184e)) (q (w 0x10a432884310e6e 0x162c05082eb0936 0x1dc4cc879e86df 0xc041a281dc8853) (w 0x13ac363475785fe 0x53c25844eb984e 0xaf41dc475d8966 0x14cc084839e8ec3))))) (q (q (q (q (w 0x101a1cfc1b30a4a 0x28424d89a10932 0x1d445d7802d10f2 0x20fc1758d4b184e) (w 0x31c06987c1073e 0x21e40cb80a10936 0xe7e5d3802d115e 0x101e288852110cd)) (q (w 0x1e0e3f482f710ad 0x34c3e085250e41 0x3d4299802d018e 0x22bc3c1839f1ac2) (w 0x8d40cb80a10936 0x4ec05e439f805a 0x21e41b786728f07 0x2c4c41f85350a72))) (q (q (w 0x14cc11a853b11b2 0x1b5c42b436f805a 0x21e440346738fd2 0xdbc07c80f709d6) (w 0x2364589883f0ce6 0xe7c29d85390a6a 0x65c050849b0a66 0xdbe016823510f2)) (q (w 0x2fd4462439f91c6 0x152c433860f181a 0x8d43f483610e42 0x65c29280c706de) (w 0x3d406987c10366 0xb405088af073e 0x18441314235974e 0x13ae1ba8dc086df)))) (q (q (q (w 0x31c07a85691519 0x28406987c10336 0x2c3a050cba7005a 0xb541b28357070e) (w 0x2841cf42d5834a 0x196c45d40a1846a 0xb40cb80a1046b 0xe7e19e81728143)) (q (w 0x28e2339c26f0e45 0x4fc0b846d78786 0x65c35180a08e43 0x28432981968f1f) (w 0x1f3606987c4832f 0x23aa403ca5f0381 0xadc1a84875839e 0x1d1c25f43518252))) (q (q (w 0x19dc30287f88e8f 0x15e02b841090ef 0x166243fc4871535 0xe12440c58b03a2) (w 0x1134431438587a2 0xc0c3ee87909187 0x1f7630883888f23 0xcee1e4833b1479)) (q (w 0x29aa46fc0f90981 0x1f041b381b10fd2 0xb4329849b136a 0x23ae32f882491c3) (w 0x2386329802d11c2 0xf1c0b783391479 0x1f041b389730a4a 0x20946b080c701a6))))))) (q (q (q (q (q (q (w 0x238445781bd0cbe 0x194c01687e90936 0x1a9c329802d046a 0x16343ee863c91c3) (w 0x8d23eecb810c4a 0x1fa416a88090bba 0x23b647086a70ca6 0x2e82477c365070d)) (q (w 0xb5247ac7c70bb6 0x247e2e582e30d96 0x2e5a318c6310b81 0x23842ef85d9123e) (w 0x25ea470c6a711da 0x175c6cd48ed81a6 0x24c42ca8964923f 0x98c14486309247))) (q (q (w 0x24ae2ec802c8c63 0x24ee32988e110ae 0xb249ec5d310a1 0x24ec12649438bbe) (w 0xb4c523424d91c2 0x51e0a384f891c3 0x2c8a440c5d11101 0xdec6b3493b8ba2)) (q (w 0xdb43168c28928f 0x7c436a494b86b6 0x25460f889d08dab 0x36e24afc39b1869) (w 0x6124b1c33d0bba 0x1bc465e49d78172 0xf942ee849b1a4a 0x21da4f1c8791196)))) (q (q (q (w 0x1a941f285dd12c6 0x1f044f188af0a4a 0x8d424d8d6101a6 0x21de32988251012) (w 0x4c223fc47f0aed 0x1b0c66649638212 0x279e43a82fc93c7 0x19da507c2ed1271)) (q (w 0x18561ad82630c2a 0x27ca10bc21714f9 0x27d417f49f381ca 0x287e033822e942f) (w 0x1342514c0e91735 0x13545ea4a2b8ab2 0x110e08484429473 0x32424d5c5d11355))) (q (q (w 0x1a8452a4a3f8d3a 0x291e3528c8a9487 0x2cf24cdc3d51335 0x17546b44a4984da) (w 0x1f7634f87dc94ab 0x95a4a5c6951295 0xf440a742578342 0xa160cd8284829f)) (q (w 0xab252fc2011981 0xdfc5b142ad800a 0x29a61e98dc494cb 0x3024eecb3f13b9) (w 0x173c66240c187a2 0x164e06d859287a3 0x1d6a534cb3f14d1 0x21dc05082350b9e))))) (q (q (q (q (w 0x20923adc6531196 0x2843ad883f1246 0x1d6e32988cb10ee 0x1d6c491c6530469) (w 0x21c2388da28eb7 0x1d6a536cd0f18ca 0x2a7405a475b8cbe 0x50c0c04a7d8172)) (q (w 0x2a4e0c78c44951b 0x4aa43bc65f10ed 0x34c3d54aa780e6 0x2ae606987ba9557) (w 0x2074563c0d30f71 0x107e20f89ac95ab 0x31bc07a84290255 0xd6c4ab44298a76))) (q (q (w 0x231454a8b690726 0x1a5432d88bb0b9e 0x31c0cd842911b2 0x21dc050824d0fd2) (w 0x12e427088af1196 0x1d6c06987c1094a 0xe4e32988eb0ca6 0x18441d1825b0631)) (q (w 0x10442e788c5181a 0x196c1b080c31176 0x6cc29285cb0fd2 0x232c05084b90d4a) (w 0x21dc1c980d30f82 0x2094329875b018e 0x2002050c65f0ca6 0x27a218cc5df0bb2)))) (q (q (q (w 0x1b5434343938756 0xe8e29d898b158a 0xc64016442986f6 0xb236ac65b0142) (w 0x184c318475b950e 0xe6c2df855d06be 0x1a542c68625152a 0x18c40e385c08c63)) (q (w 0xb42e5875b0c4a 0x282318c6d50142 0x174c45a475b9256 0x18c445dc75b10ef) (w 0x1712318c0a1005a 0x229c475c98b07ee 0x172c24d82131256 0x10a441b49e9805a))) (q (q (w 0x172c24d892b114e 0x18c436a89e9005a 0x1b52214c0a1049a 0x31c142492b98fa) (w 0x3042a581430966 0x255c1b08b551a66 0xcf464487b9034e 0x2b5c64b80f51862)) (q (w 0xdec35d82eb016e 0x1f7c40e892b106e 0x126c3ad8869116e 0x93431886d50446) (w 0x10a435285690b42 0x196c050802d1176 0xbac05b8c96849b 0x197c12640b786f6)))))) (q (q (q (q (q (w 0xa162ec88a6849b 0x1702214c5d910ed 0x18c60e387ef0c4a 0x334236ac5d90fbd) (w 0x7443c8475b8366 0xc0c0ec80348f23 0x71c1904869968e 0x22ee49f83b490ef)) (q (w 0x212495c2b916e1 0x24c0c249e990ee 0x2b62575c55515c7 0x2b2584c5110a42) (w 0x11b6049818508da 0x9045ec828303dd 0x906151826283df 0x1662141c21318fd))) (q (q (w 0x27fc2e142a39492 0x239434083730c2e 0x23ae29d88eb0c8e 0x27fe28e85250f65) (w 0x21a2435c3db10d5 0xd243894869999a 0x19b427943418682 0xd0c1a58712961b)) (q (w 0x32bc1f48948961f 0xbbc05e494983b2 0x2cf617682fe9647 0x131448e83f71569) (w 0xd141c58302968f 0xd5e1ab8a3c8717 0xe8e29d88e50745 0x3e418a804b0989)))) (q (q (q (w 0x90c6a885c296b7 0x161433886370c66 0x16b420846338bd2 0x16140f086710c66) (w 0xb1411841e18bd2 0x16b610988ea8b0b 0xf4e1e983d5097d 0x247451a846716bd)) (q (w 0x1ae420243d5898a 0x1fc09f8772880b 0x1082319c16f02e6 0xa7447246378892) (w 0xf561ea891d0982 0x23ae0e881cb037d 0xeec1da837716dd 0x1c17588ea923b))) (q (q (w 0x252c4ab48eb8612 0x1454293850a96bf 0xbf40e5870e8a2b 0x2dae25084c08a4f) (w 0x14fc250891307a9 0x8940e04913812a 0xd1c0a882fd1372 0x1ae4369870101b2)) (q (w 0xdec17580950d6a 0x1b4c06c41519366 0xbf25b8c0950d6a 0x2d625c6cb71004e) (w 0x6742844b598946 0x22e425184c08a13 0x19c11644c196e2 0xe040f989a69173))))) (q (q (q (q (w 0x2e5e2838938972b 0x2a25cdc103010d 0x3e45794ba7811e 0x2f8e248834e95e7) (w 0x244c69986931a41 0x193c177802907c2 0x744110882f0606 0xc0a1f0c5df012a)) (q (w 0x1f9e0e8882f0fce 0x542489c1e5063d 0xbac4bd82fd004e 0x32406786c282a3) (w 0x2fce0a18ad897d7 0x1e44063816f06c2 0x24d44ab8889155a 0xcf41a389ff0f66))) (q (q (w 0x22223c8c6a5049a 0x1e441f08bf58cb6 0xc2408480870ff6 0x205c443888d0b42) (w 0x93432e88951122 0x18442a581e0810f 0x19dc4ab87fb15b2 0x1a943c8893506c2)) (q (w 0xcf41a389ff0f66 0x2b5c07c81f102a2 0x20c41bd86bb1366 0x205c2d084b9010e) (w 0x19744488895110e 0x2fac5874087849a 0x9343eb82f682a3 0x324c5f9816e83c3)))) (q (q (q (w 0x5444ff87b306c2 0xf8619e888d018e 0x2fd23c8cca117e9 0x2bcc3c883e10442) (w 0x2f2441882eb172a 0x21c42481e10ff6 0x225444387d7012a 0x69c126865d102e)) (q (w 0x21e126865d110e 0x10bc4ff87eb15b1 0x21a0f0c33d068e 0xbac11040878ca6) (w 0x1e4619e822087c3 0x3012587c0cf195d 0x8341824beb85d6 0x18f430481ee841b))) (q (q (w 0x12fa0f7c5e90512 0x12046d242898c96 0x301e2eb8d8e97e7 0x11b40be84f70309) (w 0x1774118446d8122 0xe2403444f783a2 0x1d142e2406986ca 0x15262a48a948713)) (q (w 0x1dba487c395121d 0x31e451d476f8e06 0x30360de8bc89817 0x1d1a60bc49115b1) (w 0x7ec1ff85df14c2 0x10ae0fd842a8e8f 0x2392530c61707a1 0x2fb447488dd061e)))))))) (q (q (q (q (q (q (q (w 0x74458b842a97db 0x2dc45198d7c8857 0x307e69989dc962f 0x15e21a0c3411a45) (w 0xd02283c4810a0e 0x1ac2c2434196f2 0x2de61bb8b7a8b0b 0x1db45678b870811)) (q (w 0x24ec1128c9896f7 0x2d641bf89e6844b 0x21d24f3c2eb15e6 0x279c17e8af31682) (w 0x279e59f82eb16b2 0x98a5a0cc850c7d 0x6941e44c2185a6 0x2d645b84c29872a))) (q (q (w 0x31060dc83ca986b 0x15da286cd090a19 0x2cfc4694a319462 0x28c629d8a309893) (w 0xd261a482bf0775 0x2394382c7050d01 0x23342624c598c8e 0x233646e83ff0c96)) (q (w 0x316e29a84ff0ae9 0xb52169c2d308d9 0x54c4bd446d8d4e 0x33c4a4415382aa) (w 0xf2c1578ab282ab 0x25ea157c0ad079a 0x344c3c34949971a 0x3c00a81c5038e)))) (q (q (q (w 0x3dc6af4b8d8032 0x17ec1e888c098bf 0x1c4414c8bbc98c3 0x2ef663083d10c46) (w 0x108c20e8025040d 0x31961ba870a98c3 0x319e630872d1a7d 0x1b3435c84a30dfd)) (q (w 0x12f41c4406d80da 0x94036438987ee 0xffc38c841d0846 0xbac4a44025812a) (w 0x12f658a883a80db 0x10a2366c5d9109d 0xdec1d146ff8cb6 0x31a62ec87b89293))) (q (q (w 0x1942464c5d31191 0xf446c9867b0976 0x2b9c54844bb8b16 0x19ec18684ba8cf7) (w 0x317c5db430d8c46 0xdd4275870f0d86 0x28ec18785b48977 0x170402e84108cf7)) (q (w 0xdf41d94ae78b7e 0x31be0598b7098db 0x8823afc6a30ebd 0x1c5a638cd2b02a2) (w 0xf5238bc2c70d82 0x6342bb43d581ea 0xad42844c79890e 0x63c0c88784856b))))) (q (q (q (q (w 0x19bc1bf868498f7 0x1c2c19f82fc98fb 0x704683870103b2 0x2b5c18980f91106) (w 0x2b0a63fc2eb134e 0x133a640c38f0d3e 0xdac18d4c8589b2 0x234c2b184bc9913)) (q (w 0x271a25ec89d119e 0x27962fd85ff13ca 0x20ea513c191144d 0x14cc343483b93ca) (w 0x17ec2ea85b093cb 0x189c2df45fd8bfa 0x261e4c384b09917 0x12f644e883b0979))) (q (q (w 0x22c2646c1f31b19 0x11841444c918d56 0xb7c13142899772 0x24c0bf8c730672) (w 0x6ec24588e115d6 0x133c2b0841295d7 0x16fc02e821a98e7 0xd4c51e4ca78b82)) (q (w 0x296652c8a6b1562 0x2cca542c2a91509 0x303a558c3e50b9e 0x313c2094c0f8a22) (w 0x32c632e8848989f 0x20c265ec65b1559 0x21c44587471bb6 0xb545218911112a)))) (q (q (q (w 0x135c44287d70ad2 0x212432f84db102e 0x303c26d856912b6 0x2224530888a85ab) (w 0x221432d8a951b42 0x1d1e60784db09ae 0xc344458b49010d 0x22541bd865b1112)) (q (w 0x221416a85690e8e 0xb5660784db09ae 0x222431181f10641 0x21c44581090cb6) (w 0xb54418825d1692 0x15a426d84d7110a 0x62c4bc42d5981e 0x1d1e02e8322861b))) (q (q (w 0x20621b2c36517ad 0x1b8a488c817049a 0x256e45080a18142 0x25e632e824d0ee5) (w 0x19c216ac54b05a9 0xf9459946718a9a 0x29862b386829487 0x2d260fa8afb045d)) (q (w 0x1f62660c34b03b9 0x9343eb4cc594ea 0x176c44c4cc78fb2 0x2b62669c7fd1142) (w 0x331a5bacb75049a 0x303632e8c0d14ea 0x331e23580170825 0x1e466ac10b0261)))))) (q (q (q (q (q (w 0x135c0de80170022 0x1aa453b85110a42 0x34b203cc4d7037a 0x160c2a387eb182e) (w 0x305e35481bd09ae 0x1e9c110865b15a9 0xd9c175897b01a6 0xf945aa4ad5867a)) (q (w 0xb3c67786091536 0x1fac56a8677085e 0xc62217c4790d52 0x194c3a5842f0cb6) (w 0x160c2a387eb1a5a 0x305c35481bd09ae 0x34b43f58c0d17c6 0x6f426b85830a8e))) (q (q (w 0x1244285442f8d52 0x1fac2a3842f0c13 0x6f403c8d2d0b06 0x124c03cc6a909ae) (w 0x151c3f58d2d0a16 0x1aa40de84d70b06 0x124c185842e8927 0xc2e25284d7037a)) (q (w 0x10be26b857b11ed 0x1aa426b81bd14e5 0x124c217830a8927 0x153424680788617) (w 0x6f4354851d1612 0x305a03cc30b09ae 0x197c18580790cba 0x104c54b801a80f3)))) (q (q (q (w 0x7bc66880f30242 0xcbc26b865d060a 0x25cc542825b04a6 0x1aa416583cb0562) (w 0x34b2090c1bd00f2 0x94e29081ef8922 0x1f4a090c6a90242 0x3d4082878111e6)) (q (w 0x3034090812d17ce 0xf2c1b9832f09ae 0x6f403c86a90596 0x4840178c868243) (w 0x6f435482cb150a 0x303a017c07909ae 0x1aa412941218a8e 0x1114559892c84a7))) (q (q (w 0x1aa4090802f04a6 0x29dc26b8079037a 0xbe35484d7037a 0x16fa03cc51713dd) (w 0x982129c62f0816 0x1740ef425b8a9e 0x30d4260405d8d12 0xac608b80c484c3)) (q (w 0x1df2165c3db0991 0xc1630b86250d06 0xc2e419824d1061 0x32c4197c02d1095) (w 0x12363298892885f 0x2702249c6690641 0x162260c1b10d5a 0xaa410f882d0eb6))))) (q (q (q (q (w 0x137c22a831f0642 0x28ec56884c48af7 0x10060d68400898b 0x914667807510d5) (w 0x221a122cb9b0426 0x19a612685bf8cba 0x142a3a5cb8b11b5 0x24423adc55f0ab2)) (q (w 0x28e43b947d38cba 0x1a1c322853317f6 0x170430b8631060a 0x18c60e38b3b06e6) (w 0x1b2a3f5c5f30d95 0x34d438546cb85c6 0x24ec136822a905b 0x71c2e441cd839a))) (q (q (w 0x23de32987ec90d7 0x643c0844310ed 0x1dca43bc015001e 0x644bc49118cba) (w 0x28ee3f68015001e 0x23dc3f44a858fb2 0x2a6e32a87de952f 0x2cc646864505d1)) (q (w 0x24c4441830516c6 0xbac1bd89b30d76 0x640e886310f02 0x1f8c3e88015001e) (w 0xba60e385c10c2e 0x23d4174865f0f91 0x196c3b887ef0ec6 0x3c00c89790efe)))) (q (q (q (w 0x276448842e9802a 0x54007896100c2 0x1dc417486d50032 0x1fb42e283f70cb6) (w 0x71c00a8019001e 0xc1626b858685d3 0x71c2e0862505d1 0x5400787e10ef2)) (q (w 0x113c68142e98032 0x1f644bc87ec8b0f 0x1dcc32e87ec8c63 0x5400c800f0dab) (w 0xdec5d8877c91eb 0x71c1b98b3b0f02 0x540078a850ef2 0x2c443f649618032))) (q (q (w 0x6400a877d0ac6 0x2df2568ca85001e 0xed41dc892b04d2 0x33b44d085710ad6) (w 0x1ce42f487690ec6 0xf9420e847b16ba 0x644b385e10ee2 0x1f8c3e88015001e)) (q (w 0x13c43ed4ad58b96 0x1de456883f715aa 0x2a143f0886b11ea 0x6400a800f05d2) (w 0x153c659486b92c2 0xdec59d878092c3 0x23e42684a8586e6 0x21ac17485b90972))))))) (q (q (q (q (q (q (w 0x2a12174c015001e 0x71c00a800f0032 0x1a1c29982e88b73 0x1de430b87ef0b72) (w 0x6400a800f10d6 0x18c43f0886b0c4a 0xba600a800f0032 0x13540888c731471)) (q (w 0x18c65dc8bb28b73 0x1f22435c0291599 0x157c222445988b2 0x10ac5d04a858ab2) (w 0x3c66287810fda 0xba42ea8019002a 0x6400a800f0ec6 0x33406a8d0c8857))) (q (q (w 0x168446a4ad185d6 0x158c085843305d2 0x964662825f074a 0x6454b8a3b0efe) (w 0x1b5a1d2c015001e 0xdec5c78a6912ce 0x1a5435287ef0fb6 0x111c3f187d112ae)) (q (w 0x1e9466686d78e2a 0xd1c19f83450fda 0x2ed43f1897b067a 0x3c3c082eb0ba6) (w 0x1fb246ac019002a 0xcfc1a28ccd0dae 0xc5236bc7e3067a 0x1af40ee82031696)))) (q (q (q (w 0x1f8c3e8870f0df2 0x2e2e1018ad095ab 0x23543e8837b1366 0x1e0447a877905d2) (w 0x2a5c51d8459198a 0x2e6e00c8015001e 0xdd45c5cb8b134d 0x88c3e8826715aa)) (q (w 0x1e9436b899f0856 0x235406680d51862 0xba42e982eb176a 0x33143c088f50ef2) (w 0x3c54b8a3b08b2 0x90a5d0c019002a 0x25c2f782e500ee 0x220c2b181870fbe))) (q (q (w 0xecc1ba8ad511f2 0x267c5cd877d1742 0x33406a87a50dae 0x174c5da88d51862) (w 0x10dc2158223074a 0x9640e381c50866 0x1de43bf82e904be 0x33143c082eb11ea)) (q (w 0x540078a971476 0x28aa121c4590032 0xe9600a84450826 0xe9421e857d030d) (w 0xdcc1bd877d150a 0x97c00a800f0032 0x1f445c5897a8857 0x90c47c842b11ea))))) (q (q (q (q (w 0x1dfc22c8cc50f02 0x2a5c17485a11476 0x5400780190ef2 0x11143528120886f) (w 0x14940d9867109ae 0x2ee06680ba8afb 0xd1c3d289a50889 0x90c22c84370fda)) (q (w 0x643bc8a3b0efe 0x1d5a2f7c015001e 0x30e45688003164a 0x1b146b389a70406) (w 0x328c38786f9199a 0x11743f187150fa2 0x1e041758bb50bde 0x1e942be87db05d2))) (q (q (w 0xd1466287ed068e 0x90c22c8437067e 0x2a5c51d88f50efe 0x5400780190ef2) (w 0x10dc47c842a886f 0x1dfc66287810486 0x2a5c17485a11476 0x5400780190ef2)) (q (w 0x35420186bc8487 0xf7c25a841d019a 0x1c546518573171e 0x1f8c3e8870f0e26) (w 0x10ae243887085d3 0x10de10184030b69 0x15f625a80c70855 0x3342f7c49f0961)))) (q (q (q (w 0x10dc2be83850ce3 0x1f8c2b9867f0a6e 0x9bc180457d890e 0xd9c0b980c712f6) (w 0xba42be84fb0fda 0x1e1c04585d3090e 0x24c0a5837f0702 0x17dc0c381810fde)) (q (w 0x6412a843d0ac2 0xbac12f8015001e 0x52e1b98243034a 0x12d41a583df1271) (w 0x74069850512f6 0x6041bf83810286 0xe94271855b0fde 0x3c00c814b088a))) (q (q (w 0x16843f187d1002a 0x52e1b98243034a 0x192c24e83e31271 0xd320c3c7e30fa2) (w 0x26d42588ca30e4e 0xc04193826f030e 0xbac3f187d112f6 0x1fb46498242830f)) (q (w 0x174c0c380d30f4a 0x1dfc47c814b088e 0xe9c00a8019001e 0x11cc209414b8486) (w 0x135c2a881850996 0x158404b4187802a 0x96400a89250302 0x1f6c0a58a96812f)))))) (q (q (q (q (q (w 0x6942d08373030e 0x5400c877f0486 0x320a0a5c00f11f2 0x108a0c3c243034a) (w 0x121c54b82598ba6 0xfdc20985b70fb6 0x5840c3817b0996 0x3cc00a85a102c6)) (q (w 0x1840078019094a 0x58612181a50262 0x132c5e2847302fd 0x121c63e82e882c7) (w 0x58c29985510fb6 0x174c4bd830104de 0xe543f788f710f6 0x8041758161012e))) (q (q (w 0x23e412181a50efe 0x129407980150f0e 0x25e17a800f0032 0x71404b812719cd) (w 0x1b0204bc243038e 0x7744cd86f715f2 0x9bc1f383df07ca 0x16ac4bd83010856)) (q (w 0x1f6c2e9848704b2 0x136426b806110f6 0x1e1c04b89690252 0x80410182eb0fc6) (w 0x90c0d2877f0f8e 0x6400a800f11f2 0x2641708b8c812f 0x1f1c1018ad1012e)))) (q (q (q (w 0x1f440a58d67134e 0xb8c3f540978486 0x168426a8bde8133 0x23e404b8773002a) (w 0x5400780190efe 0x1ab457440979476 0x71c0e28ce681e7 0x58623584128297)) (q (w 0x1e041c684430635 0x540078019012e 0x25e22c8243038e 0x286c04b8b871535) (w 0x2643e341638486 0x291204cc24302c6 0x1e1c1b981b90d3e 0x52c3b1806b1ace))) (q (q (w 0x26443d825900c2 0x11ec00a800f0032 0x90c50d809707f6 0x19144ca409988b2) (w 0x18641fd85d30b5e 0x52e04b80990fde 0x1f1c3ef85f10d95 0x32fa0b1c749120e)) (q (w 0x175c3ef87c705c6 0x61e0e381c50b9e 0x1fa40c3816310ed 0x2643f786190296) (w 0x25e04b824307f6 0x28ec3bf802f0fd9 0x3c00c80970fb6 0xc1204bc243002a))))) (q (q (q (q (w 0x12da04cc6a10a9e 0x115c2c1414b8a3e 0x61e287858282c7 0x2f3212cc11d14f9) (w 0x158c268425f89ae 0x52e26d814a85d3 0x772182c697181d 0xbb417e82ff01aa)) (q (w 0x3ac3bf43a5867e 0x4343bf43e381ba 0xf94442442b8206 0x1dfa22cc4db088b) (w 0x25b22bec07300de 0x2d622d5cc3101a6 0x236a2d2c2ad0b4a 0x246425745af849a))) (q (q (w 0x1a5e29c87388be3 0xe1a36bc40b1915 0x251417083cb04fe 0xbac3a241a98352) (w 0x14a428b801084ff 0x1d8e32e88da8e8b 0x146c629477f912a 0x9d413683ba8a37)) (q (w 0x1e961b988f284db 0x5ca2c9c19b0b25 0x17b20b9c16d066e 0x151c26643378d56) (w 0x1f4606d80c48bdb 0x1b220a5c0e90295 0x6ec15047df8c2e 0x1f8e43f87888543)))) (q (q (q (w 0x1fa641384b90fa5 0x26b23f5c4950155 0x314c28547ef8126 0x21c60908a770d32) (w 0x241a304c48b0c11 0x1ac52a487787ee 0x18f43028a4291ab 0xb9c4a048f58c2e)) (q (w 0x24662078bfe91ef 0xd523f1c8f70fc5 0x273c0cf8a6b05a2 0x250e4a188fc91ef) (w 0xe9c40d89590131 0x207c46a87888133 0x1f2415b8b8105ce 0x124404c48d591fa))) (q (q (w 0x66443f40999036 0x23f42ef84950f12 0x13cc05984ec8333 0x1c3435a8ca3065a) (w 0x1bf452f82670d82 0x24a452a822d0dee 0x208440983e70832 0xcb61fd81fb0bbe)) (q (w 0x1cec5a980b30d79 0xc441968adb0966 0x1934322864b07f6 0x16c469385b5086e) (w 0x185c312881f03f6 0x204c40e860b0c7e 0xcb622385df1042 0x66419683e50fc5))))))))) (q (q (q (q (q (q (q (q (w 0x23544a188190132 0x20a440788fd0bbe 0x17d447a8ace8133 0x2a542c78223103e) (w 0x18f20ccc5df0cce 0x28aa196c6250bc2 0x16d428580f507ee 0x1a2c30b862b1a4e)) (q (w 0x1834196881f03f6 0x2072196c75b0bbe 0x1d6c5bf832d0332 0x1f2440788d50132) (w 0x250c40c882911fa 0x2641c789c68133 0x2664a188191052 0x13420cccc4f1781))) (q (q (w 0xb440b432d823a 0x16c626b84db1032 0x17d6344805d0821 0x2c14303861d1501) (w 0x182e2cb859b04e6 0x1f4c2d881a710e1 0x1d6e41388fb104a 0xee23c4cb21176d)) (q (w 0x31c4fc47e38322 0x19dc0a3836e91ab 0xd6c4ab850b0a32 0x157c58841478f92) (w 0xf7c4fb436f8c56 0x1b5e2f086d691eb 0x19bc408837d0e29 0x1ea434386811846)))) (q (q (q (w 0x107427d850508ce 0x14f423d876b0ae6 0x20844098b050c0e 0x3f4602476b8c0a) (w 0x1b7440783ef03b6 0x1ae419687350df6 0x10c1fb86c70d86 0x109420e80270a66)) (q (w 0x193c24f84b50ae6 0x109c1b8850316ba 0x2fec2cb82730ed6 0x2b6c3e984b91026) (w 0xdc647d88250bb2 0x15ac213c7050d09 0x35c00283ef083a 0x1c4436987330eda))) (q (q (w 0x107206bc70d0e76 0x14f423d868108ce 0x841f784208e0b 0x1cec06b87330002) (w 0x26846b085050e0a 0x1914325858b11ea 0x204c4ed8adb06e2 0x17643e984b91042)) (q (w 0x35e47d8825103a 0x24da1b8c06f174d 0x217c3ad470d81ae 0x20742ec870d1036) (w 0x15fa386c8fb104a 0x1a642a783050c12 0x23ec41287d30b62 0x25343e943058d2a))))) (q (q (q (q (w 0x26ba2bfc70d1052 0x15e4240847b160a 0x19dc0348811031e 0x312c13182650c22) (w 0x176440984e309f2 0x1a54588862d0f92 0x13e628288fb104a 0x26bc1db8adb160d)) (q (w 0x20440c7857908f6 0x183c33b833d00d2 0x1ea428284f90a16 0x2c643168373028e) (w 0x17643e488131622 0x158c47d88250d2a 0x15fc26a881713b6 0x20a4182881b0fa6))) (q (q (w 0x209440e85d90e1a 0x158c3e943b791f6 0x48c26444f99052 0x1fc4411887709a2) (w 0x1f24408809900d2 0x1f4c58886170bb2 0x20a434a8a95103e 0x2fe204cc8fb104a)) (q (w 0x12044d785f115b6 0x11862ba857908c2 0x51c3d48099031e 0x276c27c8b110c5a) (w 0xedc27d8515102e 0x20a434a83051036 0x20742ec88130e1a 0xfba04cc8fb104a)))) (q (q (q (w 0x51e20e84250086 0x15ca12cc19d04b1 0x832182c53d08f6 0x34171835506c6) (w 0x103c267420d80e2 0x13e608b8320876f 0x142e0dc82e7015d 0xeda28ac65d104d)) (q (w 0x524569411b8236 0x15fe137859c876f 0x16c66d58aff0771 0x2e9a134c2690771) (w 0x6dc2c045f1892a 0x18261bd8674836f 0xde01b845b07e9 0xa2222dc10b0721))) (q (q (w 0x40c3b9428988be 0x9e4120445f821a 0x9e611f8241866a 0x311a19ac5a11779) (w 0x1c4310469980ee 0x136432c808d001a 0x103c6b2408d8bd6 0x1fec12687fc8c43)) (q (w 0x1d6e1f289ae8e1b 0x1dae5bc85071271 0x1ea62ec85d31a91 0x27e189809f0629) (w 0x243a3e4c65312b5 0x147458447f18d3e 0x10ae088842a8a3b 0x27ca407c55b1811)))))) (q (q (q (q (q (w 0x6940614811835e 0x204e0888c848187 0x116240ec11d13a9 0x17cc34c445989ae) (w 0x185629686148d33 0x17da40fc5d913b1 0x7140d445f78aca 0x7160868c748353)) (q (w 0x1d22410c5fb19c5 0x1ac452c48238baa 0x7362e881cc904b 0x18ca1e9c3d31469) (w 0x15545754633833a 0x21de61e8a0090bf 0x231a47dc09515a1 0x173445e48fd8ba6))) (q (q (w 0xf6c344490f918e 0x2bd400d80170022 0x152634e85489253 0x26e289854b0135) (w 0x202a1ccc3990d1d 0x2d5249bc8bd0bb6 0x122c24889290bb2 0x172c312854904fa)) (q (w 0x95612a869d0cf2 0x78c32184911441 0x10a416c860d1322 0x1a742e5825517ca) (w 0x9f60638cb484ab 0x257a321c5d30f75 0x129412a86790f52 0x155c34e868f005a)))) (q (q (q (w 0x36bc4c6865084ab 0x12e453688408aaf 0x3044b247a9849a 0xbac3848237055a) (w 0x126c6998309000e 0xb9424b8a9e8183 0x1c43e181730116 0x34c27d81a70186)) (q (w 0x25942578991018e 0x10c422383df07ea 0x30439f89a90cda 0x3424d84a51a66) (w 0x1c111858f007a 0x168412688cf0612 0x9542d787a90cc6 0x22e1268663104e))) (q (q (w 0x22c061c5df1015 0x2b02045c02d049a 0x22c0b9c02d049a 0x10c429f84268117) (w 0x122211bcdbf0eee 0x9f40b780370282 0x2dc0e0833d051a 0x69c2c788591366)) (q (w 0x1f0c25784fb018e 0x35435c870101a6 0x8dc1ef8965019a 0x21046a585df0182) (w 0x233c04584b90506 0x168446d849b1a66 0x1fb40618663104e 0xb42e5825502e6))))) (q (q (q (q (w 0x131c126887d094a 0xf7c4b280d30f86 0x198c41380c1046e 0x21f446787ed0b42) (w 0x95446d8d330bbe 0x30c14188411a96 0xb42e581730972 0x22e126849b0116)) (q (w 0x22c016824d11f9 0xf6c58187808117 0x229c4d588a8816f 0x5ce12688888183) (w 0x22c42542379132 0x8aa12ac8571092 0x1aa46c0427d963e 0xab6541857a8507))) (q (q (w 0x58e2a8816314e5 0x226c126865d1115 0x12262a68abc87eb 0x131e405865d0ff5) (w 0x14fe14a829d0b69 0x15742bdc19b1519 0xe7e27d839e8b5f 0x135c449808b1145)) (q (w 0x152c0c3470989b6 0x152e24887d4830f 0x13223bbc0f50d75 0x3d44de47a9989e) (w 0x14cc19b8abb11c6 0x24a624d81a709be 0x24a649486571125 0x22f24a1cabb0849)))) (q (q (q (w 0x324419b858303a6 0x137c4948569034e 0x1f520e9c6571126 0x203c0b18a7308d6) (w 0x11ae0d384df04be 0x324423581d31145 0x7ec47341d38ad2 0x13d4297446b8baa)) (q (w 0x1f520b8c17102fe 0x123c24a81710286 0x3a4413897b067a 0x2a42b480c701ce) (w 0x228a054cc6b0346 0xdec0c088eb1662 0x35341b9837906ea 0x209c4bd899f004e))) (q (q (w 0x4fc0b5833d06b2 0x1dc3bd880b0162 0x1fb44678c6b00e6 0x5c604780910346) (w 0xd660e9808b11ad 0x235c01685cb0b59 0xb406183591162 0x253a27ac8d711b6)) (q (w 0x66c3a081e702b2 0x3d43e18d1b06e6 0x268c4718c130b46 0x22c429d84a50972) (w 0xb42ea880b06b2 0x236c27a88c711ae 0x231c2d3890882b3 0x21041bd8949158a))))))) (q (q (q (q (q (q (w 0x14ec01685cb02b2 0xd6445888d711b6 0x235c47e802c82b3 0x279c1a9882683cf) (w 0xf1c1e5833d147a 0x25bc40587ed10fa 0x172c1d18373034a 0x22c446b853b005a)) (q (w 0x79e42081e706b2 0x26d43e181b11381 0x187c49b8663104e 0x1fb40ac885903ce) (w 0x235c46d802d0936 0xb20acc3591162 0x36c20f3c8d70186 0x12e447180f511aa))) (q (q (w 0x236c29d849b094a 0x22c43e181590d66 0x3074487435386b2 0x1dec1238215041a) (w 0x253c06d80e708ee 0x6c447180f5189a 0x1acc0f382e306a6 0x1fb446d853b02b2)) (q (w 0xd6445884a50972 0x56646b802d0b96 0x11dc41380ef0491 0x27ec06380db01ce) (w 0x172c1ac88b10936 0x210406388d7005a 0x1d5c1a28d9883cf 0x165401583bb06f2)))) (q (q (q (w 0x24c44b281910fc6 0xd7c42c87a1064a 0x233c17582e305ca 0xb41ac88b10fda) (w 0x83615b822311ae 0x209c192c0e713f5 0x126c42081e7041a 0x79e06383591162)) (q (w 0x83607580dd0ef5 0x333c68282771551 0xc243f6877b14c6 0xe412288fc84ef) (w 0x9de2e587ed04ee 0x79c13b81031235 0x79e0ac88d7005a 0x280c2d388f50b49))) (q (q (w 0xb424d80f719ae 0x235c560802c84ef 0x3d466d87c286a7 0x129425c88e31786) (w 0x21641ac88b103ce 0x14141c284ae86bf 0x3e44a7819b0f86 0x126c25284b901ea)) (q (w 0x88c13b853503ce 0x14e4467887d11ae 0x9de1af83591162 0x1f0c2828417095d) (w 0x129425c894f0336 0x280c0f3802d0936 0x235c1ac88b104ee 0x7a43448c0283cf))))) (q (q (q (q (w 0x79c368810700ea 0xd4c13b8a0307ee 0x56401685cb0612 0x28b4420410791ae) (w 0x41e0ac810703cf 0x1a7c13bc3951585 0xb40ac810711fa 0x235c01680c311ae)) (q (w 0xd6462a88b0820f 0x177445e4159820e 0x231a0acc80b02b2 0x56640581590bae) (w 0x8721a9cbb50975 0x209c405810703a2 0xd7e3568a6a843b 0xd7c42c834509d5))) (q (q (w 0x267c3f688cf067a 0x3543e186c30336 0xc041afc87d01a6 0x32e440581071ace) (w 0x87424d882705d6 0x87640581fb19ae 0x12ee17580cd0601 0x22c4299853b0e95)) (q (w 0x346a27ac10706b2 0x171c2e188db0c2e 0xd64458890907ee 0xc3c27a81070bce) (w 0x231c27a88e303e2 0xbac1af83108b2b 0x41c25d85950602 0x13d4175849b11be)))) (q (q (q (w 0x1adc413821d118e 0x199c480880b020e 0x13ec0f6421d820e 0x13ec2828d5283db) (w 0xc96063832486bf 0x130a25dcc130f85 0x22c424d87ed0982 0x210432a88bd06b2)) (q (w 0x130642c8107043a 0x2fc2261c933020d 0x157434744f58c4a 0x87408488408b2b) (w 0x1844a883208b47 0x34c3e181af0252 0x266425987a1018e 0x168c32a88bd1576))) (q (q (w 0x202c10e88410986 0x14ec260849b020e 0x22f210ec3591162 0x272432a88c7123e) (w 0x41c405821d11b6 0x36c25d421d8986 0x4a225dc3591162 0xf5225dc4bb0202)) (q (w 0xe445e81290b9e 0x1e3c43e801f03d2 0x22c41b4853b119e 0x1dc172824906b2) (w 0x7e083821d0be6 0x1dec10889b31081 0x1a640f884bb003e 0x1ab442c821d00ee)))))) (q (q (q (q (q (w 0x15da00fc10706d2 0x7c1ac88b11a2a 0xd6445883690a76 0x233c0cb401f820e) (w 0x105c4d14039843a 0x1f420f4c49b095e 0x23410a877b027e 0x3d44638c4d0caa)) (q (w 0x14143e188e311ba 0x126c29d803903d2 0x17cc33583591162 0x7e083821d003e) (w 0x22f446385cf032d 0x236c01cc6551392 0x41c10e88cf003e 0x8744678038803f))) (q (q (w 0x66c3e14039820e 0x236c29d85750a0a 0xd64458801f0072 0x8742f98106803f) (w 0x92435681a88073 0x1e8403b82e10072 0x7c0c7818d10b2 0xd644588107043a)) (q (w 0x21043bb87408073 0x365c10a82130ef6 0x22c40c887a1043a 0xe43e1801f06b2) (w 0x22c424d853b0ea6 0x173c463408d86b2 0x236c32a89c9117a 0x6443d08699011a)))) (q (q (q (w 0x41c10e88cf032e 0x7e00f83591162 0x7c42c86ad0195 0x1f0c083821d0fda) (w 0x7e08389330072 0x339201cc709187d 0x24c2046c7a11a2a 0x1dea065c99f02a2)) (q (w 0x1dea083c07300de 0x2a20cbc10f020a 0x68c68a40a982e2 0x14ec5f78d9282e3) (w 0xf4c38741a987fe 0x8563318ac083d3 0x2f0c2838bad0af1 0x1f0c24e8505031e))) (q (q (w 0x21f446780e7064a 0x8763328893003e 0x15dc56d8bab0a89 0x198c0c88abb16ee) (w 0x87462187a11a2a 0x21f446782150216 0x1994449801f1146 0x1f0c19e81ec86b3)) (q (w 0xd0469185750346 0x21fc39c85450f42 0x233c55d8adb1756 0x30c405801f10fa) (w 0x198c332889316ee 0x210442c867906b2 0x38408341ed945a 0x63c09487a10f86))))) (q (q (q (q (w 0x42c0f681890322 0x1994449801f1146 0x216433c821d10b2 0x7c08588a283db) (w 0x133210ec6651126 0x4bc23b80c502ea 0x1994449801f1146 0x224c00f88a30216)) (q (w 0x338423b41758cca 0x7c45181750266 0x250a0bac6651126 0x18403b8d150cc6) (w 0x355c3328893042a 0x1994449801f1146 0x34546b787c2842b 0x224c0c48c430336))) (q (q (w 0x85409182150cca 0x228c0ba84d71162 0x48e3328893003e 0x48c0bac65911ad) (w 0x6240b885788247 0x1f0c33288930a0a 0x1dea0b8c12301ce 0x49407580dd0896)) (q (w 0x4960b888b10246 0x5c63f689ed03d9 0x136446b84d71162 0x3ac0cb81250262) (w 0x228c09180dd08ee 0x7b63328893003e 0x85624e849f0709 0x236c19284b5060a)))) (q (q (q (w 0x135c458850503da 0x1dec01e81250262 0x3743e1819708ee 0x48c06380e701d6) (w 0x224c00f88a3119e 0x85425840dd8cca 0x7ac1c340eb896a 0x21645948185060e)) (q (w 0x2aec0c8818d0a66 0x345443f85790ae6 0x4a4083804d0f42 0x233c18280eb018e) (w 0x374061880b0fda 0x43c01e801311b6 0x1994449801f1146 0x48e2338422809b))) (q (q (w 0x135c098855119f1 0x228c087804d1162 0x1363328893003e 0x135c3e185051161) (w 0x228c094813101ce 0x4963328893003e 0x7ae1fd8a99118d 0x1bf439988d107dd)) (q (w 0xf9c0f58ca30e76 0x21fc2118abb07ca 0x233c27e85031a2a 0x7ae3d0801f10fa) (w 0x21040f5825f1161 0x41c02980510642 0xbd4026812500c2 0x4c06e80c31016)))))))) (q (q (q (q (q (q (q (w 0x7c451810f007a 0x228a009c6651126 0x1994449801f099a 0x207c2f088bc809b) (w 0x49630b85c100c2 0x4ac09283f70b91 0x7c40fd8617118e 0x1342998ac50d0e)) (q (w 0x3744058013041a 0x236c1bd86651126 0x24ac1a4876a809b 0x7ae5e1818f0a7a) (w 0x1dec083807f0151 0x1e840f587c301c2 0x135c458860912ce 0x228c43e88cf009a))) (q (q (w 0x202c009820d003e 0xdec332889301ba 0x7c451810b11b6 0x1dea026c6651126) (w 0x42c07081290062 0x228c3e18b29060e 0x8343328893003e 0xefc54e40a98026)) (q (w 0x267445e41eb94a6 0x7ac18381c90cc6 0x1414085808d12a6 0x83400f88a30fda) (w 0x224c06e80c30026 0x2a605485330cca 0x2a4458810b0071 0x4c106801f1146)))) (q (q (q (w 0x13442c86651126 0x4942338b6c8153 0x7ec0fc88f5118e 0x2b14472868703e2) (w 0x7c43e88cf12ce 0x224c331835e824b 0x7ae45880dd0cca 0x7e41168267045d)) (q (w 0x1ec0ae80d10d7a 0x99409e82630156 0x1cec39b89390dd6 0x4d424e8b0c80f7) (w 0x1f0c5fe833d00f6 0x2c406280e10292 0x11e468a8481020e 0xe040f583050ae6))) (q (q (w 0x22c4030812506e6 0x31f408580390252 0x233c02688590152 0x7c45187ed10fa) (w 0x236c06186651126 0x3744058013041a 0x1914337860a809b 0x134429986850d0e)) (q (w 0x207c21283f70902 0x22c445e8abb15b6 0xdcc26b80610cc6 0x44418f812d0252) (w 0x4c106804d1082 0x228c43e88cf11b6 0x30c3328893003e 0x22c40b8801381ba))))) (q (q (q (q (w 0x4c10e8aa2809b 0x224c00f88a309ae 0x2f72009c04d0cca 0x1f0c67c8d150a0a) (w 0x4c4073820d00de 0x13640e988b1025a 0x7c451801311ae 0x228c08586651126)) (q (w 0x4e3328893003e 0x22c43e185050119 0x4c0d3819b0346 0x2cca009c6651126) (w 0x114c4cd404d8b9a 0x1ee1f284b51ac2 0x30e2046cb050b2d 0x127c2188c190dca))) (q (q (w 0x1092054c64f093a 0x121c1f2806b0bba 0x31631b84228187 0xc4a068c3f916a1) (w 0xfc425b40dd9412 0x39e16f8c2081c3 0x496219843d0a5d 0x109a09ac5391725)) (q (w 0x283209ec7390eea 0x196c04c41498102 0x35c2c783d68133 0xdbc04c40d7902e) (w 0xa3c14985b48133 0xea0aec53f0772 0xde4360403b8d4e 0x35e06b882682e3)))) (q (q (q (w 0x206a04cc0991051 0x25ba06bc51501ae 0x35c04c41eb8d3e 0x26641387e91032) (w 0x135c43840d7834e 0x209c04c87d30d4a 0x147c0db409981ae 0x6de239863881af)) (q (w 0x1a041a584631831 0x1274224897b11ca 0x34c4da84b50c8e 0x9f20f6c5050ae6) (w 0x154c538420d83e6 0x8764f68098842b 0x9f631285e1194d 0x221216fca7b0795))) (q (q (w 0x1ed406983078cba 0xcf41b3897b064b 0x11121a0cc0d1066 0x309430287f90cba) (w 0x22646698d2b064a 0xbac33387fd0cb6 0x24b2192cc0d1066 0x226a192c3250682)) (q (w 0xdfc19943418b1a 0x224a178c66f05e2 0x1a944b543338a0a 0xd7e5ad826086b3) (w 0x4b20b9c65d02e5 0x145c4f8436989aa 0x257c2b28182877f 0xf4e07a88f28307)))))) (q (q (q (q (q (w 0x35d415b8c9507c1 0x228c00f889287ab 0x7e126801e87af 0x186c1008a5f053d) (w 0x1d52100c381052e 0xbac4798315052a 0x60423a817c852b 0xa7e2a78398852f)) (q (w 0xfc6452808b1129 0xfe63da808b0f65 0x146028804f0635 0x105e44d808b1115) (w 0xf12122c5e90489 0xe3408489e905ba 0x111632f80988867 0xe0a224c3671709))) (q (q (w 0xd5454743838e52 0x112e0cf82d1147a 0x2262231c669112d 0x2cec3ec447582e6) (w 0x3c00a81c712f2 0x71e1c680fb0032 0x24721c1c70b0705 0x2a3223bc92b199a)) (q (w 0xfcc008449b8aba 0x74e0e988b087e7 0x1ed225bc5250ced 0x74a25dc7b3049a) (w 0x194c42041d38ca6 0x130e32b83d68983 0x179c51145158ca6 0x14b456c452f8a2a)))) (q (q (q (w 0x1ce423b453f8a32 0x444249881288ef 0x1ab435188588927 0x124c0e945538a5e) (w 0x14bc35188a30982 0x14bc35184c28927 0x236a249c4930972 0x14d45b544c18ca6)) (q (w 0x443a280e08987 0x14be1478c7e81c3 0x13ac07c80270d85 0x335c17e82ff1106) (w 0xc2400389a7062a 0x195c24645a385d6 0x169e02388fa8b4b 0xdec35d89b30602))) (q (q (w 0x279426445ad85d6 0x169c18845b586f6 0x13422d3c2eb0626 0x13022e1c6bb01ea) (w 0x26ec2e045c79392 0x124c2e385eb05d6 0x4144f284cc8b93 0x16d42de8bd907b6)) (q (w 0xdec2e486170c6a 0x13643358d390b8e 0x17ac24986590132 0x154c1d382430a2a) (w 0x16d62488af08a2b 0x1c1068af318e1 0x171e0e882eb0612 0x17742e4c1d11339))))) (q (q (q (q (w 0xdc60d183708baf 0x124c1bd84f50981 0x124e2f3855303a6 0x22f227ac28f0765) (w 0x1e4a2a9c6550ca6 0x2fec44945eb8c12 0x195c3ce81d10bba 0x13042f38bf10c2e)) (q (w 0x202c2a984931392 0x5d404c81d30a2a 0xf943fd41758cce 0x15dc272850c8927) (w 0x5d632981748983 0x1456424824d1095 0x154e317855f0d15 0x1a1a2afc9750f69))) (q (q (w 0x6b40b145e78c3a 0x18be1ef8c188c3f 0x132626485430f51 0x2fda0b8c37502e1) (w 0x202a2a1c19d0212 0x197440546358ca6 0xb412681588c6f 0x25a20acc6351012)) (q (w 0x2bb440546398216 0x18dc3fd81590ffa 0x2e044a04159901a 0xda607483688cb3) (w 0xb3a332c56515c5 0xd5c1e3466b934a 0x14c0b043578796 0x6dc0408a0b014e)))) (q (q (q (w 0x11ec2b5813c82c3 0x131e01684c6827b 0x1a1640181751011 0x29dc167852118a5) (w 0xd662488358859f 0x2a9a314c5630c51 0x15640cc46998346 0x283c17f4199887a)) (q (w 0xed41dd82910716 0x16561d08594887b 0x1a8e467865d1119 0xd5a32fc65f010d) (w 0x1f5c356c1a50d4e 0x208235bc02d0cba 0x2b1447281f31a66 0x168429d8d1b18fa))) (q (q (w 0x1adc1c3826506e6 0x19743eb83b1112a 0x7ce1d8865f005a 0x7cc26387d708d9) (w 0xd920f9c02d0cba 0xe1c14143658d4e 0x222c65d84c705c6 0x30941b288ff03e6)) (q (w 0x1f5c25c84bb13fe 0x2ac1ad4283849a 0x26c56c89570106 0x1f5c24b86a506c2) (w 0x26e0a689ff0356 0x262055c35d0131 0xbd466841ab8cc6 0x21e17a808686bb))))))) (q (q (q (w 0xab21d8c8250131 0x4c04c42ad85ea 0x2661f180988027 0xbd61f6896d195d) (w 0x222a1f1c42b0251 0x6621f6c89102ea 0x9f444d419989ae 0x1114354832484fb)) (q (w 0x1f641d841ad835a 0xec60d683d6864b 0x3f21a8c3510795 0xdfc43a44c78dc2) (w 0x225c60688a28cbf 0x168c27584f48cc7 0x323450f86c289eb 0x1c2612180b68d6f))) (q (q (w 0x2252394c1a119e9 0x1d061b9837b1836 0x1d063a081f31091 0x22140f98cbd07d9) (w 0x22220f9c3ed1116 0x156434543ed9706 0x69465889028e8b 0x19a417b8cb08e97)) (q (w 0x1d4e6068cb085ef 0x12e4334865d0616 0x86406f877a8cd3 0x2104221831b0072) (w 0xc6c53f8059043e 0x216442084db0212 0x1d2c33488931162 0x73)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1491011),(4,869298093988085922),(5,1805979735667294212),(8,119860593524869),(9,2064436),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,712789),(18,31435871731116694447652880),(22,66527433515093),(23,139103322169537),(26,2150098844208105591415719610859524),(27,14228693133),(28,3854088678606837661159304309768246),(29,76471679389625042964070560),(36,123709555138708),(38,544994935452770372),(40,104465886683271),(43,117661570228367),(46,140203236565127),(47,7305658333200229924999),(52,1148557006153949346),(54,25389656068923176257732614),(60,140202431127709),(61,269902968825057839341090422788),(66,100616857993366),(67,9372085527150213128245),(69,123703179010133),(70,2109620692289712716720283197128748),(74,67),(75,1335399),(76,963852242866847796),(77,9335065927771961303124),(79,88859811125191751070040070),(80,16979525719),(84,21103644581454906052675932435790618668),(85,106115557072948),(90,549700692219197857197966205078),(91,65289927088805083517845558),(92,105015642783906),(93,14647097636781151133702),(95,999887088206897294),(96,69521647351997886754103337),(97,454916894382956561),(98,57179772600328),(101,262463237633904823839481896966),(104,468427693399597064),(107,68010268680586249578455185),(110,391851654649405462),(112,65894427121817113412665477),(113,117110270566547),(115,102266460979345),(117,3911124121526621863942),(119,90713400713236),(121,136903694753961),(125,139101174423714),(131,138548264181897),(138,1117010915222388856),(140,122060220317767),(141,127008090284167),(144,9445872500154771898583),(145,499956738612125704),(146,1135030266232471759),(154,53332153065504),(158,21103969149531304502127684517634867266),(163,98531291680774055686422596),(164,7674624745370176069774),(165,123709353918621),(167,32040076413534073967386652),(168,262463237855265752723526688774),(169,418865005472260125),(170,468429890140741637),(171,418870503634346005),(172,106114147401768),(173,1026908682682105910),(174,3837386676580475330592),(176,69520577224711166858862737),(177,9445746394417134674080),(179,4503242154706674700492680543191176),(184,14352044306644888641580),(185,139103522553943),(186,2040039),(193,77076658727187332730142862),(195,9445746396066469290144),(203,138552894742660),(204,1148544363917959383),(212,6752080345311889596503),(213,1876020),(214,9335065928873888653398),(218,7121298999746992775313),(219,15436669071),(223,1182075622925584638699248678375628351238979588),(224,10847144907794660253702),(225,14429905062),(226,972895729294246023),(227,16980123831),(230,463926289976598566),(233,2039904),(237,10773132750418941878276),(238,10773348923201055662084),(239,140203236565158),(240,348491185126489652519546851395752086183989),(242,869299743725289634),(243,17114824758),(244,262471701295256264959789809668),(245,1148524020603625632),(246,2576128492272010140842450311618589),(247,9445746396616157929665),(249,76472454251958073708675127),(256,4685941425712012869679),(258,10846928735012546469894),(259,11953940565911115702276),(260,139654956302436),(262,3837170492802037260324),(266,9445881507353825239200),(267,127005875363990),(269,819750800968704134),(270,1148524018724503604),(272,454896551270432809),(274,36574064813484140019458089),(276,122060220833942),(281,8781695141197050732597),(282,139104864895076),(283,1139536064413335652),(284,495453140528382039),(285,14315123785353289572356),(286,127558852403366),(288,105016045478050),(289,1573027),(290,1040432130579267746),(293,9150598491985956544632),(294,16979255381),(296,1806001728584532012),(297,1148545463832207567),(298,9150598488138068787264),(299,9408979012003527106710),(300,67103315912816914985099409),(301,1148557008301646014),(302,140204712927415),(303,15101255878),(304,28412966872730374338822148),(305,102266259734690),(308,292768064733552672),(310,59927746158624),(312,17248821312),(315,140754603008193),(316,57733181517058012800630920),(317,9371648620262064889941),(318,631418638934743092067461546070),(319,91812912341014),(320,113260906021007),(321,42041399433803699337729025150225408028),(322,1026943868463816800),(323,53332488495121),(324,468430991934496847),(330,17614360195764928077464281604348329988),(331,932349587209011350),(335,77380661308241984993198242),(336,1153045214430691473),(337,257522057164208510473557360676),(338,1008892638194090080),(339,17047527550),(341,999899734335553686),(342,9187491975184029761589),(343,5192923319065969886845369855385736),(344,968374535534575763),(345,140754603008225),(346,626467483461876804168786804881),(356,32038895664264827462058000),(357,67103352950414751847989380),(359,5192923324204827137584352015417384),(361,5152286701149666038394332898271368),(362,9445872500154771120212),(365,869298093987987519),(367,77379738826909367544381600),(372,140202162569366),(376,571990141984759834),(378,454910295165534213),(379,76470793819758131159924800),(386,69825498677327),(387,139102582915156),(389,1139528367697477686),(390,292763115588919313),(396,125355600846953),(402,8301998709603165716532),(404,33539064520742),(405,17046683748),(406,122060220711095),(407,7896071221203576725568),(408,9445876986155970773020),(409,1135023660840230941),(410,311992023466418580665611681858),(411,136904567431384),(413,77378373754336013234471069),(416,9408979005958091751510),(420,292758717542432797),(423,981897982156128310),(424,5192774760819871850736395191918630),(425,144296839149656702550584573363150118862852),(426,869298643609600157),(427,9445872482560639254688),(428,1139534415682797773),(429,1139514621251829917),(430,954848892909838389),(431,232759024621528839717965176836),(432,1139534415548506272),(434,139102986444973),(436,968391028611719318),(437,126457663250599),(439,140204712845519),(440,114358941220999),(449,32038895686787773938122796),(450,32039855016569794759639046),(451,106115691282594),(452,70126220361300344066990130),(453,292763115857379348),(456,118760209039496),(457,4538191810746502094868),(460,9445881505702342918306),(463,5903665250101810143293),(465,70126220505421030774784055),(466,722987209224391705216009207848),(472,8301998720050741059670),(475,118210050556051),(478,54429382639636),(479,8080633274370245238932),(480,972894630453682326),(481,314470321470415540720478142508),(487,80273342496835),(488,60480052568151),(489,83017289097269),(490,633883636688333136483735478313),(491,16913187028),(492,887309742778802308),(493,896305396087570564),(496,454896551404675113),(497,6752228988291063513174),(502,68916593605952107541200932),(503,12027736550504854511622),(504,9371959417022582866041),(505,1031444175261311109),(506,139103657705574),(508,8301998720048258031644),(512,123708011634857),(514,17282032914407886015162881710728724484),(515,9335169517714511872120),(516,1648386740299874350),(520,117661570228358),(521,126457663250566),(523,8486515701484524347494),(527,628940642424331268322118254734),(531,13503588686185123004494),(532,126459139006569),(533,100615448461398),(534,906210194384796718875747663942),(535,9335016377178527694912),(536,15053020595190753755202),(537,106115490046112),(538,923326993851793540),(539,495453140528062471),(540,31435797966661147397955637),(541,932334193106534532),(542,17614096554156082120668584334258864148),(543,441403896880578610),(544,986377388634980484),(546,2072628),(548,9445872482560639213713),(549,8117436684477937197204),(550,238715522013962260),(554,16711950505),(556,1013429219948675141),(557,118761685786760),(559,954863736451006548),(560,257522057127387094764858392608),(561,139103255052384),(565,4464575975085928947734),(566,139101174309026),(570,139103523487844),(571,21103644591356310488466182758279225376),(575,436900846203306001),(578,436895898266763281),(580,9445746396616225120463),(582,16711843924),(585,954855486757838888),(588,1567305453124837404),(589,9408825870374608806038),(603,9445872506202488275101),(605,1139528367697264668),(606,7181353014),(608,17614238568163927229129579126329704476),(609,53332421566486),(610,77380660763244850986926102),(611,1801487131491844102),(612,9445881510103007035607),(617,972894627433259077),(622,119311306784854),(629,14905446628856175190060),(630,52232909922324),(631,9335065933273747816608),(632,1843415),(634,67128163972646423129277604466977529900),(635,454892702644117512),(636,118209782268051),(643,53331481591837),(644,76472675441733133644497041),(645,936854835097075848),(646,262471399174598936929398964252),(650,1139528367697559616),(653,9445746394417000456352),(654,1139534415615606868),(659,980480549862111492157183737897),(663,1182078347511094949242299233910569138758418471),(664,42540407589477549259031706478897791132),(671,9335047913376740253780),(673,100615851221125),(674,311992929939422362203222278210),(676,140203236532443),(677,1135030815786934478),(681,1153061707843297487),(683,2474706541639984282934696663859250),(687,64683287120878963865829396),(691,554003234286264358),(701,999919526551462038),(702,963850594338021462),(703,3984965149812410785837),(706,468410098126192657),(707,57180846399558),(710,140204712976574),(713,122060555919507),(714,140754602909879),(721,262473816915472123455556984870),(722,2039892),(723,3173222820734921252885),(725,382843356084346909),(726,38386567995586860485615652),(727,1148538314254688406),(728,1000293939048493144323469443104),(730,8302016732800856096832),(731,68010194893611054185111712),(732,1035946126090887302),(735,139103254085716),(737,67103315980346163873636405),(739,262474724126444744934194225181),(740,3837377681477190721577),(747,454914145603985449),(753,869291495843684413),(755,572008835024666671),(757,524930102672417253277450035241),(758,1013430327178879126),(759,50583239294995),(760,7563885725885284810887),(762,1148544913942167758),(763,1148531717184946326),(766,544994385696464934),(768,436895897461628957),(769,140204712976567),(771,200118431744044),(772,4685909879623900274705),(773,172881887584471195191372177407473497948218),(777,77380034150470326601253037),(778,77380587431177754084917405),(783,9445746394417134674113),(784,1044962121572868231),(785,56631627538470),(788,1153061706769203362),(791,21103644591358426182450996003482296364),(792,468430992672677956),(793,544757697290689814531754999892),(794,16711483432),(795,14295564328),(796,118761685786772),(801,1035913684323213340),(812,1153061707843117218),(815,21103644531930654356122563617545666566),(817,963876435411075158),(818,9408771827179080302737),(820,9334484894695654162486),(821,76472491118430675107291176),(824,50583239565331),(825,32038895677780574146437148),(826,436884902143926289),(829,33249297426088228964261943),(834,92367030632488),(836,140203236565190),(841,3837314625581896466439),(843,1002763471934474052089535889474),(844,972859992817410181),(849,876628),(854,139101174481058),(858,1751936540138848260),(859,551275048792398485342395976227019240390660),(860,1769950938648330244),(861,571992890495377430),(862,1787965337157812228),(863,414377898519330836),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,1153061708313141438),(869,127556302217379),(870,1026926276277772352),(871,3350797),(872,16912670852),(874,734167012603887700),(875,127008962699471),(876,9408839379524223475862),(877,3186967),(879,3252503),(881,16979525716),(882,3350807),(883,3186971),(886,3318043),(887,3350811),(888,468422194566078471),(892,3252517),(894,3350821),(895,139103656943721),(897,3252519),(898,4686022491057880162372),(900,65289927223913072338960438),(901,1769972931565568044),(902,1139528367697362984),(903,1783483730447679532),(904,14499618272979467206722),(905,1819512527466643500),(906,1842030525603495980),(907,32038674262801896899411984),(908,468430991934283783),(910,3350833),(912,8117414157133615882380),(913,32038895677780574146494492),(915,3350845),(916,1153045214564819101),(917,1153058409174204585),(918,3252549),(921,3252551),(923,14794766178158820032578),(924,14942340130748496445506),(925,14610298737421724516418),(926,3837386691973973835783),(927,224307217989731),(928,42041521160453503227892017180629786679),(929,262472305868950137102397882384),(930,1153061708313092311),(931,896320791733518471),(932,4058752127206894788649),(934,1139536614571647133),(935,3318109),(937,1139534413064470592),(939,722987208486467894123423760388),(940,80273342496875),(941,486445941139406933),(942,2150173129678587115110931150110740),(943,141304223694912),(944,292768063793922065),(945,17047396478),(946,139097885409296),(951,3006759),(952,1026900988382969956),(953,954843394345042004),(956,864771401797632064),(957,138548264091780),(958,1143994578694602878),(959,17046683732),(960,819735405523927094),(961,5719862362221961777610431102353427),(963,657604719426961424),(964,3837386691972967055367),(968,851235858467405865),(978,105007051874326),(983,972895729294057607),(984,1008886589873487968),(991,1144053402029432901),(996,16980295800),(998,9371648620261259255829),(999,90719708946482),(1002,138553096519884),(1006,9408979015856448610466),(1007,1153061707440439407),(1010,454910295165706260),(1011,544758907138607916221928480809),(1013,923334141616988300),(1015,5152281747273962531056821728362641),(1016,17114456257),(1020,3984965149812410720297),(1027,2150187976193350061137708989063174),(1032,990895282651799685),(1034,3837377668281373466660),(1038,14429986999),(1039,544991085953859592),(1040,4095636594410358423596),(1041,4464607518426269147177),(1046,973052911028459847600014983206),(1047,3837377668281373466665),(1053,118206023688246),(1054,10805313564),(1059,1134992872366907445),(1066,141304223744096),(1071,8301967167362673287304),(1072,262474118076966323544475885574),(1073,2150098844208105591415721020260358),(1075,1117012568181407864),(1076,8194355953691415560143200380420102),(1077,17614360203194986091019809019274780693),(1078,9445746397715736690881),(1079,9445804950009323200717),(1081,139100435546166),(1083,8486475169634144403604),(1085,1116972980930379896),(1087,468427692124217361),(1088,486445391383273513),(1089,454899300049502253),(1095,70126220825214540153864254),(1103,572024230267854903),(1110,10804756496),(1116,468396903785332743),(1117,824241199543451680),(1121,2150098844208105591414070947512326),(1124,1144040757646008425),(1126,88859885128365020432220200),(1134,56631157776466),(1136,936844940499099784),(1138,69825297276990),(1140,56631157776406),(1141,17614035657403322253988199937570127876),(1142,382838957366747165),(1143,1139516821416157346),(1144,51682885394454),(1145,34088551882774),(1146,53332018872397),(1147,140750441693341),(1148,10134519894),(1149,25995041347460474903633926),(1150,138553901129833),(1151,130306355789908),(1153,138549270413376),(1154,123709554868360),(1155,495453140528439366),(1157,14295760960),(1158,12885590080),(1160,1139490979067232340),(1161,869295344940499094),(1162,972859992011702336),(1163,105015239254048),(1164,1040450275608289415),(1167,463926292661051433),(1168,572024229194113079),(1169,16979525732),(1170,855770251199168654),(1171,88515048620080),(1173,571992889958408224),(1175,999885439275024526),(1176,30240126828564),(1177,2039860),(1178,1153060608197492924),(1180,262470492037476332793191841836),(1181,486445391383175204),(1182,1035933475532513344),(1183,12282150975),(1187,4685936901221664596009),(1189,9408978992213727133853),(1194,1153060607593390268),(1195,1153060606586618013),(1197,139104865665144),(1198,963858837386477632),(1200,1148557009174143191),(1201,118759538032776),(1203,69825498669118),(1206,46733808001044),(1208,10939973686),(1209,1153060605781213341),(1210,292763116192899092),(1211,292764215905853460),(1213,32989040254996),(1214,999917327528231054),(1215,16912932928),(1216,571992890495352870),(1217,972865490979455109),(1218,628941247698974383220416757902),(1219,414377898989232148),(1220,633902377325937933076073472041),(1221,572010484829143110),(1223,274854729019115366590001463342),(1225,292763115253374996),(1227,292763116058705949),(1228,53332622712849),(1229,32039670540121858879045636),(1230,468429892758446116),(1231,32989040255012),(1232,55531511914578),(1234,139102919516317),(1235,34088551882790),(1237,463926291520200745),(1238,628940642424331266672850813070),(1239,3984965149814021595204),(1240,3837377660034230853670),(1241,571992890495377446),(1242,436895898602479645),(1243,1153049061915222125),(1244,69822679752751),(1247,454917442998018089),(1248,9445602261083559821469),(1249,140754603065559),(1250,1026926273861558336),(1253,9445804950007846592688),(1254,120411020517526),(1256,454892702174330888),(1257,55531511914516),(1258,12953510038),(1259,67102135271651103980306574),(1262,38387896237737305700835372),(1263,1026920776303419446),(1264,69825901322327),(1265,2150098845719558045365482201071620),(1269,4058752127206357917734),(1271,140202498285725),(1274,69825297104947),(1276,436895898602283028),(1278,436900846605959197),(1279,1139534415614607388),(1282,6715317457704702353462),(1283,30240126844950),(1288,999903581619470359),(1289,86321730322579),(1290,140203706269883),(1291,4685896367176086364180),(1292,140754602696873),(1294,7010483410271739207822),(1295,468400752277372935),(1298,1139534415481462938),(1299,436884902009708561),(1300,86321663098964),(1301,1148538315932745878),(1302,2089143),(1303,3726535066004918345748),(1304,572010484829118496),(1305,32038895677780574347837468),(1307,1153052362061488304),(1308,122060220833975),(1310,106115355779234),(1311,140202833797265),(1312,311994441502525245713119985710),(1313,486445941273698389),(1315,1139538264174731440),(1316,490934144717955118),(1317,972895730301067411),(1318,468429892288282644),(1319,1153061707440644286),(1320,1148541614467588279),(1322,4464575966839121977352),(1323,1139533863979843638),(1325,8412580035474758303764),(1326,13356163207),(1328,4685968447862754230310),(1330,69826370822199),(1331,130857387474983),(1332,15053115172981817532478),(1333,1153027620096721056),(1335,1139534415682830481),(1337,9445746394417134698656),(1338,14429905059),(1339,9445746394417134690464),(1340,77379554476576516559077533),(1343,118757994446981),(1347,1144039658134380649),(1348,1026920778719633462),(1349,14429904959),(1352,56630687973398),(1353,4685909879624235933725),(1354,140754603008222),(1360,2150098845719447346883892655210500),(1362,100616455241791),(1364,1148518521837469846),(1365,6715317451105015078933),(1366,1026937271394050132),(1367,140200686051478),(1368,59380540940373),(1369,1139516821281816738),(1370,127006881923183),(1371,9445881510652762488994),(1372,8486204891529061244949),(1373,138553766617157),(1375,1148541614803321039),(1376,138553766912105),(1379,8412417914134711410709),(1380,118210788769887),(1381,382843355748802580),(1382,2150190453584401461496005454520324),(1383,495452590638030889),(1387,47832917008403),(1388,981901280825409620),(1389,53332421550148),(1390,572010485097168925),(1391,572010485097603104),(1392,140754602877118),(1393,8191286718314249896081),(1394,106115690905654),(1395,1071984270166900942),(1398,140204712845505),(1399,3837386691973973729321),(1400,981897982156210240),(1401,391843407506776071),(1403,1148524020469465248),(1405,69827176046639),(1406,631425893412187144059192344604),(1408,91883048187080092137390096),(1410,4021795574921199894572),(1413,1117020816129425449),(1415,454892702778236933),(1416,140204713033950),(1417,140754602934455),(1418,140204712902839),(1419,1182081066944954317904660119170084953718407174),(1420,140204712902846),(1421,3837386676580274069545),(1422,1135025315879510148),(1424,468430992672219143),(1425,3025504733163744821267),(1427,3837386691975785865248),(1429,140754602877111),(1430,9445701345220747591734),(1431,1157564204669730870),(1432,138553432137854),(1433,486445941273698372),(1434,141299458506806),(1435,468429892825489444),(1436,1139536614907412668),(1437,118210252169382),(1438,32989308690452),(1439,8523702366),(1440,77380034168461628520775712),(1441,69825297129531),(1442,17248010304),(1443,8523143429417253658646),(1444,38387896246718663948828679),(1445,544992186538844167),(1446,140204712845502),(1447,572024229395554336),(1449,468396903785209861),(1451,140203236507838),(1452,51682885427219),(1453,423386197420032007),(1454,468429892288651341),(1455,77380661434337277001351325),(1456,58830852235332),(1457,69826370846779),(1458,5719867316400044381368080398434316),(1459,547232368000732618430704918670),(1460,140754603008175),(1463,14905446628855839596585),(1464,3099179116718851145732),(1465,127558852468911),(1466,9335034403677772824780),(1467,53332018831392),(1469,118479379365666524575940649),(1470,21103644601263457654040081686669410348),(1471,1148539963723579554),(1472,1148544911525945506),(1473,468430992873914404),(1475,463926292258414633),(1476,105011884048467),(1479,122408425186410819356295234),(1480,119688342092277903713206338),(1481,53332622827552),(1482,571987392802971689),(1483,17614238568165740544017971682778382365),(1484,1004420928631717972),(1486,1004420928095387712),(1487,17114521783),(1489,1013427027099844741),(1490,66498484090639526938181777),(1492,17114833071),(1493,468427692862636064),(1495,571992890495352854),(1498,463906499438460975),(1501,515041091276020755919761637440),(1503,144296838723723621971026709771024144056324),(1506,67102983767830900373586054),(1507,9335065929974743072916),(1508,1139516820879065248),(1509,972895729294246036),(1511,8486515702584237539465),(1512,1044961021390258340),(1513,633901769136772302178475221033),(1514,122060287959223),(1515,1153060607593250989),(1517,140204444549336),(1519,1035946675980648582),(1520,14496702599),(1524,2398355985748178935849),(1525,463901001746030614),(1526,4685941425714630418487),(1529,468429893093924934),(1530,139102448812116),(1531,720662262109577349),(1532,4021795574921199894565),(1533,468429893161099300),(1536,436899747497435168),(1538,463901001544704022),(1539,463922444504588329),(1541,5192928265382676990855906528378902),(1542,139103321989303),(1544,3837283092687923503141),(1546,77380661308244735987212496),(1548,2576128490155799620174094440783916),(1551,314473645979544013250186715180),(1553,1139540462862344349),(1555,15089819494550180372486),(1556,1153061705292939440),(1557,7563957791726800871560),(1558,17114521813),(1559,436884902144081949),(1560,382841706011574301),(1561,382841706145816605),(1563,571992890830938160),(1564,10256777048639016419346),(1565,140750441922748),(1566,118761685901462),(1568,1153027620231053457),(1570,571992890830938144),(1572,17046528094),(1576,3837377666631099293704),(1579,972895727750643848),(1580,13503588675189469765710),(1581,436899197472735261),(1582,139103254118496),(1583,14647106643980540108804),(1584,97926828761958442332684358),(1585,69827176308815),(1586,118780872779649556926545964),(1587,144297005566904261862805316873531551170626),(1588,1026906485068472348),(1590,571992890830880815),(1591,3099179117818564100100),(1595,140754602876991),(1596,53332622417937),(1597,702640713217089569),(1598,69825297080375),(1599,144296673280162957671179105701973771796520),(1600,140203236270263),(1604,8486430124843791212694),(1606,2150098843603716459575852614696964),(1607,140754602934335),(1609,139101979811997),(1611,16616688747296235092697038377055305734),(1612,544996034964398118),(1613,544994935452770340),(1614,1035946675980648595),(1615,463926291520102436),(1616,454893802491289620),(1617,123314344747336099095494722),(1618,968379483134885942),(1620,3911173669917072728105),(1621,463926290647785513),(1622,9408974510595741392935),(1627,123709554851976),(1629,463926292795285545),(1632,722987208338893936035987955716),(1633,495453140528414807),(1635,1035947775090065607),(1636,54432000286740),(1637,16912932990),(1638,14905446628856040955950),(1641,9150611998933997396054),(1642,118761685516424),(1643,47832447107091),(1646,292763115857453076),(1647,14315123789751604518916),(1654,13429698115552707969092),(1657,1148541614467629206),(1659,3837377684775725506565),(1663,544991085618315332),(1667,252559716987521837668862312452),(1670,212945636320753039272520499204),(1672,8412679160296561352741),(1674,138548129570897),(1676,262460819745340580137078677510),(1677,572017632325853246),(1679,1008926177124515936),(1684,999917878961954963),(1685,454892702778335252),(1687,2028404386586195586886435954900998),(1694,1876075),(1695,119687567288493311217205314),(1707,118208238616712),(1712,55531042127892),(1715,463904850171043881),(1717,106115154411670),(1724,972894628239032467),(1727,972895729294246024),(1729,468427692728123400),(1730,891803995751981191),(1731,3837377684776531107872),(1732,454910295165779973),(1736,15089914069593136472110),(1737,572013783833829438),(1738,119687567144360528807575596),(1742,3173137230899041058820),(1748,262474118076930293647676858374),(1749,14905541226988472623148),(1750,382836208453361669),(1754,860257354729111639),(1757,7121298999745918779456),(1758,15033172020),(1763,243207025469734916),(1764,9408974439677241401383),(1765,1153027620096893088),(1771,58830852235349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2516781 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16645884f11145 0x16fc3a9865d1061 0x100401c421f80b2 0x19a442088591162) (w 0x13c41eb4039843e 0x6b210fc4a51162 0x87c00f8a57005e 0x13c428a41ad8072)) (q (w 0x6b4252821f109a 0xa341be83810072 0x1e246ce403986e6 0x6b6327849f062a) (w 0x4b409880db0af9 0xc562ee899c843f 0x100653b84070b11 0x101e07280db0869))) (q (q (w 0x1a9c1ab88ef14d5 0x95e07a825686af 0x137c19b4443914a 0x1ff22bec897066f) (w 0x5d444d872b180a 0x11543fe45bf85d6 0x137c2df88991942 0x15a433188330d5e)) (q (w 0x4cc07a80c70132 0x15a4425895d14fe 0x32da2dfc00d09be 0x12dc45144df89be) (w 0x12de19e83470f6a 0x19a6440860507c2 0x1ed419b8a2f1131 0x137c06380e50132)))) (q (q (q (w 0x342df84550ffa 0x34441f28c9e801b 0x226c32b8933110a 0x226403a87fd02ea) (w 0x362b4800d0afa 0x20cc21586570559 0x226c3fe86ab0cd2 0x115444c800d02ea)) (q (w 0x3645089331142 0xc9422a83d50ff9 0x257444c81751136 0x212c33188330d5e) (w 0xcdc4508569001a 0x5c411d400d9142 0x26606a85a7133e 0x8ee45186531141))) (q (q (w 0x90634682410c79 0x334a156c64b0359 0x1ff433385d504fa 0xa6414e89a684fb) (w 0x22941ca81ea864b 0x281c07a8350866f 0x226c4bd81fb018e 0xb445c0833d04fa)) (q (w 0x1f6434f83cb078e 0x8ec3fe83950612 0x1f6410e8337114a 0x8760d28679114a) (w 0x8744198c8105bd 0x1a7c0d2839503d6 0x147c45841eb9096 0x13fc5cb421d908e))))) (q (q (q (q (w 0x16e02d874684fb 0x1a0a168c0430d8d 0x14a45d242df864a 0xd4619f8b3c866f) (w 0x267a1e3c65b1015 0x135c5ea43cb84ce 0x1bc087812887ab 0x137e3988146821f)) (q (w 0x13fe1ef84810839 0x261a134c2690769 0xa3c2b3457d81a6 0x45c26845bf95f6) (w 0xe040ff89a6822f 0x269c02388f283ff 0x34c1a389868c7b 0x19a605d80ea8cc7))) (q (q (w 0xd5a355cdab185d 0x202c3e386af834a 0x1c4426f472b8fea 0xbd606a82f489bf) (w 0x1f1c314c36d0c51 0x255c33547478d2a 0x202c34a836f0e8e 0x109402186b48cd7)) (q (w 0x76c5ae84ff0dee 0x76e013849f160a 0x1c1213ac2750afd 0x16742cd8b050c8a) (w 0x192c382808c8aff 0x15fc17d84b30c8e 0x9d422284390a06 0x4f40a3408d95b6)))) (q (q (q (w 0x290c2cb87310c8a 0x15fe2818b050e22 0xff430380bb0ecd 0x11ec322841d0b2e) (w 0x15fe281857f0e0a 0x3f43f982f10529 0x1b741968139028e 0x309c35c86e90e6a)) (q (w 0xfdc02185330176 0x2d7427f84250ae6 0x15fc4d78305160a 0x2b2c066881503ae) (w 0x12e43fb880505ea 0x1fec1e3880115b6 0x76c4d041398c6e 0x2b6c4d78305096a))) (q (q (w 0x1c1409e84de83b7 0x165c3ad86450a06 0x111209ecadb1486 0x1fdc18c808d0272) (w 0xf1c4008493029a 0x203440586370ff6 0x18d440441398cd6 0x48416741398272)) (q (w 0x1a940d984d7052b 0x173c34242cf9016 0xbc61e388010632 0x12cc18cc49d1609) (w 0x19442748b0489bf 0x137c17c8319095e 0xb3c3ff42f984e6 0x1c3440541398272)))))) (q (q (q (q (q (w 0x1fea09cc6370272 0xa52167c637003e 0x1ff440584d7034e 0xbc42304295859e) (w 0xf1c40087f70926 0x63c31b87fb0a0a 0xc663ff81390f4e 0x34c0ed4461852a)) (q (w 0x4f44ce89d304e6 0x1fd40ac849305e2 0xa543ff850508c2 0x18dc3fd87f7100a) (w 0x4e43d383c71002 0x1a944054139859e 0x4e639583190272 0x25520acc5df143d))) (q (q (w 0x9341d841db8a42 0xa56126800d094a 0xec41d3856905ed 0xb3e01782950fae) (w 0x1764017865b08e9 0xbde01787c885e3 0x28400642f185e2 0xc6622a895a801b)) (q (w 0x2b621e3c54710cd 0x375c45b445585aa 0x32c32f83f088c3 0xdcc07b80f90d1a) (w 0x2c6c2358617053a 0xb3c1ff81391046 0xec414181f3111a 0x1c01781bd052a)))) (q (q (q (w 0xbdc17886a90612 0x266a0f9c4450cba 0x1adc389428388fa 0x157a14ac309000e) (w 0x22145e3814b018e 0xb3e1ee83e508b2 0xbc644e807b060d 0x2ec38783750b4d)) (q (w 0x764178865d110a 0xb3c0268b830c62 0x1c2c58bb50f12 0x111417588830612) (w 0x11d40f985d9085e 0x207a178c319113a 0x281a17bc0410096 0xec63ec89b30886))) (q (q (w 0xbdc68383790b4d 0xbd406687b50762 0x10bc18480071866 0x319217bc1f30bb2) (w 0x27c479870106f2 0x1617580050166 0x27e11182f7060d 0x165c30286a5096d)) (q (w 0x19744428d610c96 0xbac167809f05fe 0x7cc2ec842f088a 0x27e178831908ea) (w 0xc3c167c4a31521 0xbc6184800706a6 0x2dc438d818b058d 0xed41d98ad718be))))) (q (q (q (q (w 0x1c641ff82f101ba 0x3761848007176a 0x18f463f86c309e9 0x3741fa80050e82) (w 0x25ec4cf85a303b2 0xbac4418309000e 0x19740f985d9085e 0x115206ec24d0d46)) (q (w 0x684352836112ae 0xcf41a384bb13fe 0x27c126865d01ba 0xc6423a85d9085e) (w 0x27e11181f3088a 0x23cc04382570975 0xfd43a084450b8e 0x15a412686a31976))) (q (q (w 0x4e42ef81f30486 0x376006809f08ea 0xcfc59b8a490529 0xbd43fc820d019a) (w 0x1f9444183e10872 0x227409c82eb1a22 0x10bc23a844507ca 0x7cc04f81390bbe)) (q (w 0x197406e8885001a 0xb7a04fc65b001b 0x9e418e40dd8702 0x1d0c3968c608343) (w 0x8416842578e76 0x1f0a010c425083a 0x281441842798666 0x225412688a4858f)))) (q (q (q (w 0x20c4045883285a3 0xfcc5e842df906a 0xa0449242f18022 0x1e52140c19b052e) (w 0x20ca17bc793049a 0xf8a183c1f3181a 0x193c6b0431980ee 0x221406988991862)) (q (w 0x10aa18ec65b0cba 0x82c0d0832100ea 0x20541ad81c91a22 0x22643ec84b70cee) (w 0x72412241a18a4a 0x1fe42ce83f50272 0x1ed40d086051562 0x1a943ec8445063a))) (q (q (w 0xf9400688330bb2 0x196c44c865d110a 0x68c571400d8476 0x91612481388343) (w 0x4e2124c4450025 0x25c3f042e385c6 0xc760d28d56812f 0x15d2029c053099d)) (q (w 0xb2199cb770a8a 0x4e21a9c8d91192 0x286409c407180e2 0xf8e2f981388763) (w 0x32720f7c52303dd 0x41626c8175020a 0x2aec09c89ab1179 0x194c46380f30caa))))))) (q (q (q (q (q (q (w 0x92400f823b09b2 0x3ce2d2866702ea 0xfce41a83e1114d 0x2da217c60d0c7d) (w 0x272a221c78114ea 0x1a2431285f51702 0x196222ac5e10d3e 0x269a22cc69f0fb6)) (q (w 0x245c51b446b8a5e 0xc9c5b144938d1a 0x12a421c882e864f 0x10e65e983e50fca) (w 0x4e2254c1390bb6 0xafc38a44af8fca 0x36441da83bb06ee 0xb7414544b79256))) (q (q (w 0x137e0138c6e85bb 0xc62274c8f30c7a 0x117a18cc1af0a86 0x43400e83d90296) (w 0xf66215808b0206 0x76a1fcc65d07f1 0x197418541db8d4a 0x136c0de81868617)) (q (w 0x24e437e83a488bf 0xe9627e85031946 0x57c0a080e7014d 0x1bc047810f125e) (w 0x164c0d78bf70f02 0x17c2053c10b0f96 0x57e0378083035e 0x13d64d28561069e)))) (q (q (q (w 0x42c297c1af17ed 0x150c09f87808a87 0x1f2c27a840702da 0x15841a78083035e) (w 0x29e18580a7134a 0x29c2968519069d 0x169c31e80ea82db 0x13d60478a28869f)) (q (w 0x15fa29fc52b0a7d 0x26744178adb04ea 0xf3c0e884af07ca 0x12be09c85db0eb2) (w 0x150e48884a90ee1 0x151e60681f30f01 0x1b2a2afc69d1829 0x25e04b82430bd2))) (q (q (w 0x1ec55845978272 0x25c254887a8b37 0x196c3b8824901e6 0x1dec12186d50d4e) (w 0x90e32e877a812f 0x12a62ec865b0ee1 0x1df22e7c65b0ef5 0x1dec2a18695095e)) (q (w 0x1dc41218773003e 0xdec47d44af8b9e 0xc6421280430f02 0xbe43c38b5d09fe) (w 0x31c2bf8305050e 0x2b2c00e859104e6 0x7c300813d102a 0xf943ac808d15b6))))) (q (q (q (q (w 0xf3c25785cf0ee2 0x1dec25482430ee6 0x742368778803b 0x7625780970ef6) (w 0x33b41da82fb0965 0x2c143b484eb0b3a 0x2b6c5bb8bab0e72 0x236175888307ca)) (q (w 0x743be810b05d1 0x1dec1218b7507b6 0x25c21d84350882 0x153c26b82ca803b) (w 0x10ec21a844116ea 0x743d88243012e 0x3d4267413d8ef6 0x1df426b80b70d76))) (q (q (w 0x1ec42a38779027a 0x90c5ba83db003a 0x10ec21a877b0882 0x194c433401d812e) (w 0x10d43bd8441003a 0x1a8a00ec0970876 0x6404b40b7803e 0x25e0898a128033)) (q (w 0x10ca070c0f101c1 0x1a7414f40f1834a 0x4f62fd898e8227 0x87a121c2930b7d) (w 0x1734216421f835e 0xa4e0cf833a84e7 0x23aa120c6950481 0x17e403d429f839e)))) (q (q (q (w 0xb2e04a8d9c80f7 0x4e216bc2d70271 0xb8409c42d985b2 0xba62f2813885c3) (w 0x4e218cc5e90271 0xb3409c42e585ca 0x1de03b8138859b 0x4e203ac0750271)) (q (w 0x83c09c420b8416 0x84e1098138841f 0x4e20f1c1e30271 0x8fc09c42118422) (w 0x4e61238138847f 0x182a10dc2230435 0x74222422396c2 0x23d4111401d8ef6))) (q (q (w 0x23945a186870c8a 0x88e1bd83e51242 0x30ea123c3870525 0xaa410d433b871e) (w 0xaa60338aa08437 0xc6c1e2820b06a9 0xc2408e838d12e2 0xf3e57d8716870f)) (q (w 0xf6e25c809f08c5 0x10b603a84f90039 0x328a219cb1d09a1 0x10d62bc85770a7a) (w 0xb3616c82cd04c5 0xf9418a839f105d 0x6c04185dd03a2 0x2c140b7845d028a)))))) (q (q (q (q (q (w 0x13ec281833d068a 0xc544178adb0ff2 0x254039806f003a 0xf9411d84d7115e) (w 0x6bc06385dd03a2 0x22443f280d30f82 0x454094407389ba 0x21fc3cf81af1022)) (q (w 0xc5441784fb067a 0x17740e883e5115e 0x1f9406987c1018e 0x19c14c8860822b) (w 0x274415489b0828b 0x21fc3cf42a98bba 0xf942ee811500e6 0x135c45784dd1122))) (q (q (w 0xc0ee40738476 0x1b1436080fd0dee 0xc04666833f068a 0x169c189820305fe) (w 0xf1a08ac2eb0622 0x1a545af42038a9a 0x5c008801c8623 0x1d45d140118036)) (q (w 0x6e0818d78802f 0x1464b180510039 0xf04099803307b1 0x136c0de814b01d2) (w 0x2d1c07a83208067 0x9c0ee43158426 0xf0606d801c873f 0x7165e58a7f038a)))) (q (q (q (w 0x32221e3c07108b5 0xf021ecc4cf187a 0x444098812d0f5e 0x133c52e84128877) (w 0x110661e81750222 0x19da1ecc11107b1 0xf8c5ed445788ae 0xec634f83b087c7)) (q (w 0x68222dc45b1099 0x6dc0c2445d8ac2 0x11bc1b541858996 0x13e027805288db) (w 0x22c2237c2130859 0x12be25c84a988c6 0x2b5c5da846b192d 0xbac5f4863d0766))) (q (q (w 0xc6409c446b86f2 0xa449841398426 0x40c55740298056 0x84c17485c48057) (w 0x18ec12084568207 0x18942ac8d1f0c1e 0x9062a987db152a 0xb2222bc2e312e5)) (q (w 0x32344d8822d00c6 0xd2c1a180cb0192 0xf840e88d2b041a 0x28ba031c2eb161e) (w 0x3041108c9910d6 0x22a44558865114e 0x2bf4132865b068e 0x22a46b388350732))))) (q (q (q (q (w 0x1a3c54a861706e6 0x118c3ed85590e8a 0x264c0e88c5c8183 0xb2632e888701a6) (w 0xc4432d833d07e5 0x347c16487b712ae 0x21343ed8dbd0182 0x306458846306de)) (q (w 0x1a3a120c3190481 0x347c2ac874515fa 0x1edc1b787db0622 0x1d9c3038ab08593) (w 0x221c19e897b0176 0x347c223865d12ae 0xbac3c48883134a 0x21943db82c9106a))) (q (q (w 0x22a42c5884d06de 0x22c423180c10482 0x9041f285aa8483 0x22c432e8887114e) (w 0x906458865b109a 0x3e00780150031 0x74406985050d7d 0x3d43d2868e802b)) (q (w 0x18c45fc40198ac6 0xb262c58ab11706 0x270a1f9c3091659 0x14cc60344cb8c4a) (w 0x8fa26ec3ff1312 0x197444a40ef81de 0x292c2368d288a87 0x14144e9820888db)))) (q (q (q (w 0x115c3e282490f9a 0x23b43e245438a86 0x8222a3c33d06ce 0x83c11e4015802a) (w 0x7ec4f5420f8632 0x14842888010847b 0x1486205825e8a23 0x21240f98c0d1061)) (q (w 0xe665eb839883e7 0x6642af8abf0a95 0x2afc2da454b89ae 0x66626b81990abe) (w 0x15363e188470af9 0x178436b886f0fa9 0xa8626d82a08aa7 0x18ac320842f1615))) (q (q (w 0x3d4679442f8916 0x7ec4c4831707ee 0x85400843178a9e 0x6f428d845f042b) (w 0x153c54a445f89b6 0x164626d886c8abf 0x160c245850f0021 0x136c0de85910a36)) (q (w 0x61c2aa80108917 0x29e40f780108a1f 0x143a0f7c1bd14ee 0x6f426d848b0a36) (w 0x1c403a801c8a1f 0x84408f83208aab 0xcbe1978848823f 0x1646418802d1065)))))))) (q (q (q (q (q (q (q (w 0xf9417a86310b35 0x2ed42cdc1150b16 0x18ca2cec5a705d6 0x8229fc53f1452) (w 0x169a2dac0cd095a 0x18f42ce45bf86e6 0x2b6c16445c586e6 0x20e432d883713be)) (q (w 0x15d41b58ac88b9b 0xcf433b84fb0386 0x184418f8373076a 0x1a542cb81111552) (w 0x2ddc2e645cf86de 0xbe22e6c0950b9e 0x2ac41f28bfb164e 0x2ddc32d88990b16))) (q (q (w 0xb404a85cd1136 0x21045cf83d685f3 0x1e2a17cc24905f2 0x2cac0b6c7ab02da) (w 0x1a540c7819106de 0x1e5403b89628b9b 0x199c2e684e10616 0x10ca2eec1910312)) (q (w 0x1e8459881610a5e 0x2aa416c86790f86 0x21041eb85970222 0x6240c8818f0bba) (w 0x23f20b0c02d05f2 0x9342ee42f98dfe 0x58617c8160849b 0x23414781151169)))) (q (q (q (w 0xdcc23089a70772 0x2664299868f0cb6 0x10ce34a802d012a 0x6bc2cbcc2b0021) (w 0x1e644d282e500ee 0x254230808d0f72 0x30cc32d843306de 0x177631489568867)) (q (w 0x254219808d1131 0x111432d8461005a 0xeec13380988867 0x266016899f12f6) (w 0xf9c25681dd0779 0xe961d28bab164e 0x179617280770b2d 0xdcc085849b0bee))) (q (q (w 0xa1c45681151a2a 0x1c3c37c83a50af2 0x2ed404c8345067e 0xf5c46387c3011a) (w 0x2541758c33119e 0x5842198013005a 0x2ed463b81148133 0x169a1d2c2eb116a)) (q (w 0xb942cb443398ee 0x1eec3cd8061134a 0x140c2b882c9084a 0x165e1f2836f0312) (w 0x2b6c2cb843313a5 0x64404a83a507ca 0xb432d8695031e 0x22621d2c65b08c2))))) (q (q (q (q (w 0x2ec6ca44338cb6 0x1e24318807b0b3a 0xbd4441858b1562 0x22745da843307ca) (w 0xb404a83a51136 0x1ee0b082eb0132 0x11121d2c9a50bc9 0x126c008407b80f6)) (q (w 0x42c61585c50bee 0x1f0c3d082e500ee 0x233c1eb802d118e 0x63c0c8818902c2) (w 0x1ec009807b0132 0x173c418407b85f2 0x139c21f40998b9a 0xdd40ab886882c3))) (q (q (w 0x58449c87390a1a 0x2cca0abc2eb1106 0xee420a833f1492 0x185c1b98907076a) (w 0x15d42998b110d1e 0x361c3c481570af2 0x196c444858b164e 0x2ed434a885d111a)) (q (w 0x1eca20ac5d305d6 0x6440c78793074a 0xdbc04c84150312 0x224c03d888b088a) (w 0x1dbc102409980f6 0x5cc31182731696 0x19e432d813502ba 0x1e4a0aec5d307fe)))) (q (q (q (w 0x6240c8813100ee 0xffc26280f502ba 0x5762e98695110a 0x361c19a81571801) (w 0x196c09a81730b16 0xbac5da87190cf2 0x23c29f41738ba6 0x2384056835b0126)) (q (w 0x1ecc172807708f2 0x6440c78793004a 0x1f5c0ae81730312 0x22142e9885d111a) (w 0x2642708893088a 0x1ee03d888b0cce 0x44422280191055 0x13fc57883f71456))) (q (q (w 0x213c56d82c9088e 0x1a541b7865b138a 0x21442e9832f108a 0x1ec42c807b1092) (w 0x22c434a82408033 0x1554093809680f7 0x9242e9807a811f 0x132200cc0191152)) (q (w 0x2662a7869d09ae 0x341eb41278032 0x64045812702bb 0x1844288867682e7) (w 0x2892102c69d06de 0x18b400882630672 0x25841b781db040a 0x148c00841db84b6)))))) (q (q (q (q (q (w 0x9060498010840b 0x19ea139ca2d1061 0x224a164c3730fbe 0x5cc0938273013e) (w 0x26412a41278032 0x6609380190cce 0x1f0c04cc65b0f71 0x661d88018824f)) (q (w 0x5ce007806903b5 0x95633c8b4507e5 0x442ac85190731 0x1a541b783111296) (w 0xce61b7851084e7 0x68c2d786650021 0xe960c78c5a8733 0xfb413684511609))) (q (q (w 0x6d2136c85d1936 0x84c0e141b585c2 0xec65988b568387 0x19e442089a706e6) (w 0x196c0ef821303e2 0x124c00843ed8032 0x9341b786950e8a 0xc6431288351082)) (q (w 0x1a544e1424d8032 0x13ec2d389d287e7 0x441cc89ef06e6 0x94c03b82e51856) (w 0x6240c887a10216 0x2b0446787c3011a 0x30cc1f988bd1162 0xc6431281c3049a)))) (q (q (q (w 0xfb404a84b90032 0x19e45a284ca811b 0x23600c808d049b 0xb94320848f15cd) (w 0x1a2c29989990f2a 0x7c1eb88970d2a 0x23400c83190c4a 0xfb428a885887db)) (q (w 0x1244008408d811a 0x105634e855e87db 0xc6431282130b81 0x22c04f88a2887f) (w 0x22c21f8833082a 0x23600c808d082a 0x40609981010aa9 0x1a7c3a282530021))) (q (q (w 0x28dc3ee83d70c4a 0xb8c34f86250632 0x9240468019001e 0x20416b80ae811b) (w 0x11141eb40af833a 0x13a40b886d28267 0x224a06cc02701b2 0x62129c62507e6)) (q (w 0xdcc11942d7887e 0x224c18c86250b1a 0x23416b88310032 0xace34e82b28467) (w 0x23444982330889 0x7f60fe8158811b 0x2e92119cc8f1acd 0x2ec01a42d7835e))))) (q (q (q (q (w 0xbf42568c10806b 0x1146085869887e7 0xbce179849f0ca1 0x836175820d0195) (w 0x3102249ca7f00a1 0x1634454449b871e 0xd041eb44c59162 0x13262ef808c8683)) (q (w 0x132e5a68b9f1081 0x66c2fb85950021 0x1ed434a83110212 0x3c265883307ae) (w 0x1ec0c783ba8623 0x13241888347074e 0x132e124801f06e6 0x7c0f582551055))) (q (q (w 0x2cb457681e684ab 0x7c26581eb168a 0x11a43a441e78cf2 0x328c20d84190aee) (w 0x127c33883ab0966 0x1c545df82cb006a 0x17f411581cb0e1e 0x29545f581fb007e)) (q (w 0xde41ba8309000e 0x231a01fc2eb1b5a 0x16341d842cb969a 0x19e401f82cb0763) (w 0x12e40f38373011a 0x220c0668c8c8833 0xc240038ca11362 0x922234c2eb1b5a)))) (q (q (q (w 0x337a20cc4c90832 0x175401f417182e2 0x1c2c5bd8170807f 0x10ca0b8c37906ea) (w 0x8c01f8171039a 0x175452a81fb0456 0x7c1a083d7113a 0x79c04683730cf2)) (q (w 0x2d1457040238832 0x7ac1b9803f8cf2 0x8e0118171803e 0x13142228ca918b9) (w 0x8c455808d1162 0x293a011c37303ce 0x8c1b981cd8d3a 0x97612e83d683cf))) (q (q (w 0x8c04581e71066 0x2104528885883cf 0x231c11980128833 0x1a44312854f0867) (w 0x23434e825b0a9e 0x131632d83d684b7 0x105c56784cb9132 0x96c36486170c4a)) (q (w 0x96e046869d06e6 0x139e04581cd03d5 0x8c045825b03cd 0xee40c783108047) (w 0x79c03d824883cf 0xb4011807b874e 0x34ac6e441e7807e 0x4c17589a70b4e))))))) (q (q (q (q (q (q (w 0xb2a12dc08d005a 0x96c2c684451ace 0x79e0f3808d0046 0x10e4274cb13106d) (w 0x13fe04686950cb6 0x1112291c3a11081 0x79c2b1852309fe 0x19e4572825483cf)) (q (w 0x13fe033838484ab 0x8f445a84390889 0x2345888a950c2e 0x14fe32d85630d2a) (w 0x1760ef805d0435 0x79c011853f04b5 0x30434a88b083bf 0x231c57688508183))) (q (q (w 0x924126808d1ace 0x20cc1d0807a83cf 0xcfc234407b83d6 0x196c44c84450437) (w 0x8c04683b3113a 0x1ec1eb802d03d6 0x1ee016802303be 0x7ac01fc255007d)) (q (w 0x79c0f541df805a 0x76c29141e7805a 0x3c0e683b3067a 0xb40ae807b0046) (w 0x86c00941cd80f6 0x18942a48553117a 0x1a7418b88c7119e 0x7341d9833d03b6)))) (q (q (q (w 0x1ec0078023011a 0x8c016815c8047 0x2a540cc402380f6 0x153c34e81730672) (w 0x5ce0f5841902bb 0x8c0f5815d10b1 0x139c1ca807b005a 0x2342ef807b0046)) (q (w 0x1ee32d88408047 0x666300802d0621 0xe8404683a70182 0x73601f824900f6) (w 0x86e41c891f106d 0x193417683eb0545 0x9360e88221105e 0x23410d83a10331))) (q (q (w 0x73404680c10492 0x111201fc03f074e 0xf5c32d8237123e 0xb401f889b011a) (w 0x7201fc08d0bbe 0x604297803d027e 0x1e843e180350346 0x3d432d870f1662)) (q (w 0xdcc1ba83a90bfa 0x19e46b381fb17d6 0xafc15c82c5000e 0xc246198dad0046) (w 0x196c4634035811a 0xd60d58035039b 0x328210dc5630465 0x86c45a82cb0b7e))))) (q (q (q (q (w 0x230212ac08d005a 0x17e42fd88b7044a 0x231c65488bc844b 0x8c11282550d2a) (w 0xd41248225811a 0x1db40d6882c806b 0x2b3c2c5840919ee 0x7ec32d8899170e)) (q (w 0xd444d889d07ae 0x8c33c82b9057e 0x23401f8309000e 0x5c40f34035805a) (w 0xd62648035007e 0x6ac01fc5230331 0x10e43cc41718cb6 0x44307863f092a))) (q (q (w 0x23434a836f0e8a 0xfc3128023056e 0x23401182c5006a 0x10e201fc24902e2) (w 0xf5c09988990d2a 0xb40468171007e 0x2340ef83a70182 0x19e402e83b0807f)) (q (w 0xfc1848035011a 0x183c1d78b408267 0xdcc299801117d2 0x16342228b110e8a) (w 0x189415b869506de 0x32841d485a682e3 0x22f4009819987c2 0xd4011813302e2)))) (q (q (q (w 0x4e046803f005a 0x17411b81990889 0x8c009834107ae 0xc2401680350b42) (w 0x1a42009c08d007e 0x7ac1b9858d1662 0x19e40098b4503ce 0xfc01680350c4a)) (q (w 0x4c22c80c08027 0x2342ef8035011a 0xd643988408027 0x81201fc65b0a95) (w 0x13ec19c854d0a26 0xadc333842f007e 0x44c011808d0d3a 0x1a74274800f0026))) (q (q (w 0x92400980350a9e 0x22c2658013082a 0x247c463403f8026 0xae4126833d03b6) (w 0x8c046800f0492 0x210201fc013007e 0xfc312896107aa 0x164201fc0130a9e)) (q (w 0xfe009803f04ba 0x306009808b02e5 0xfe06084c9007d 0xfc32d82250889) (w 0xfc2a7869d0866 0x1e82060c08d0026 0x3043128961147e 0x4c011808d058a)))))) (q (q (q (q (q (w 0x10540e688b48183 0x4c06085d50bb6 0x27c1eb40c1811a 0x27e01f80130182) (w 0xdcc05589030791 0x8c15b83170466 0x21645bf869d0ad2 0x27c0f5854f02ba)) (q (w 0x4c01f800f0116 0x105446385d5011a 0x23404f81eb02ba 0x224c009c0130116) (w 0x8e0098831162a 0xfe00986791732 0x2c6430b83730479 0x4c04688931622))) (q (q (w 0xfc00986791732 0xe6201fc0131116 0x185c11c409f8212 0x224c34a85330d1a) (w 0x4c44583a10026 0x4c44288310046 0x1a5426e4023807e 0x221404680231116)) (q (w 0x4c4498013007e 0x8c30188928047 0xfe00988310026 0x1eca055c01304a5) (w 0x2fa400883470c2a 0xdcc1cd855d0aca 0x1a542c6868b16d2 0x4c4498625001e)))) (q (q (q (w 0x8e046803f0046 0x4c01184451125 0x224a011c08d0bbe 0x3c011884900d2) (w 0x212434f833b0026 0x8ca01fc0130046 0x19e434f82491732 0x4c0118849011a)) (q (w 0x1a426e888480d3 0x222c2ea803f1062 0x23401188490d3e 0x1a6055803f8026) (w 0xcf41f084551111 0x3c5c0869f1852 0x23401188490492 0x20c40098069007e))) (q (q (w 0xe3c34640698026 0x1a7c01f862500d2 0x4e00980231092 0x4a011c4d507b1) (w 0x13042bc403f985a 0x236076801c80d3 0x22c2055c1af1855 0x18043e240c18cba)) (q (w 0x2252076c85b112a 0xe3459d411384f6 0x103426841338426 0x36c072877c82bb) (w 0x108c1fb811682e3 0x364208bc0610aaa 0x36ac1da83b90486 0x16a417941738716))))) (q (q (q (q (w 0x216c5a284568333 0x15143df8baa8357 0x12e42bc84e511b6 0x6b65bb803f11a6) (w 0xccc04984e30021 0x6bc17280ab015a 0x11ec2b587a300ee 0x12e40d68479090e)) (q (w 0x236a0d6c03f11a6 0x269400841ab8356 0xb9405580ad0126 0x1e8c46d8077035e) (w 0x6b42bb8479090e 0x6b604a803f112a 0xaf43ab8649079d 0x33341f383e50772))) (q (q (w 0x10f40a38dab067e 0x10c42da81730716 0x5ce2bc8b7715be 0x5740e6c0e50039) (w 0x6640e041db8252 0xca45328c390c7a 0xd3460c824f0cde 0xbac498897b04de)) (q (w 0x76c0084199812a 0x216408589a50b26 0x7060cd84fb0a66 0x56a0edc6a708ad) (w 0xa2c0e481e3149a 0xd6c05a82d90112 0x20ac652860f0556 0x66c29988590382)))) (q (q (q (w 0x1c0c5c787250332 0x14f404a8b910dbe 0x22600784b9029a 0xb8c0ed83871081) (w 0x20ac08b8088816b 0x5cc0cd8199016a 0x1c0c39987250b6a 0x2e3c21886df0df2)) (q (w 0x2540a684b91722 0x14f42998b7715be 0x76c42940898af2 0x233c41d889f0383) (w 0x2240efc5ff0bf6 0xe2c0ee86be8113 0x44409441dd93a6 0x23843f7816c83cf))) (q (q (w 0x22b4420878b0216 0x8161bd834e83d7 0x7ae45681e703d5 0x1dc2aa80970f15) (w 0x774063820503d6 0x53401f84b9074e 0x1be424384790a66 0x2ddc5c886690002)) (q (w 0x254044856b0a7a 0x98c06d83b683d7 0xb940578bbb11c2 0x534456878d00ee) (w 0x66405a40af801e 0x1b7c29e814d0972 0x2e3c3928b910e06 0x4945e240b5812a))))))))) (q (q (q (q (q (q (q (q (w 0x15540858593027e 0x2d4063831d00ee 0xf40f580af03b6 0x2542b48b910cd2) (w 0x14f42998b7715be 0x121c456856b08f2 0x6b40ef814d0112 0x1ce42d88b7c8113)) (q (w 0x109c201873c816b 0x99c17e86490c9a 0xe2c1dd8c27095a 0x10c42ba80b5068a) (w 0x15dc23d87390eea 0x25ea092cb7715be 0x2cd20efc9310ce6 0xf3402a81e501de))) (q (q (w 0x36c0b4801d036a 0x2040cb8129018e 0x1dc28580ad00fe 0xb8c0d881db0f42) (w 0x11e402ac0af001e 0x15dc24381250aee 0x25401f80891892 0x574514407f835a)) (q (w 0x2cc3ab408983ce 0xc07e40af8d7a 0x1bdc370804d015e 0x1b04128870f1b52) (w 0x9a41da89b9067e 0x2ebc4d9837b0772 0x10c044883105d6 0x161c6c184530022)))) (q (q (q (w 0x15542868447089e 0x53425c84fb0b26 0x14f4299888d012a 0x2694085819b0a6e) (w 0x90405640039126 0x1dc17280438156 0x15e414384790f26 0x66c44989a50006)) (q (w 0x21240ed88928007 0x1422001c003009b 0x2b427a889311c2 0x3c1728077035e) (w 0x11e424384fb0f26 0x1fc00185770aea 0x6740214003835a 0x1fe35384488087))) (q (q (w 0x22603b82e50085 0x236c07686a70a85 0x3ec3d540ab807e 0x9e428287ad0332) (w 0x10c42bc85b502e6 0x1ce439287070df6 0x14dc29e87370dc2 0x2ddc04a8b910e66)) (q (w 0x1dc0f340ad801e 0x1eac3c288ad018e 0x12e4102860103ba 0x429b87390df6) (w 0x14f45bb8b910cd2 0x33044c340af812a 0x2ce06989d30d7e 0x2cc45683570f59))))) (q (q (q (q (w 0x2cc3e140ef801e 0x19a400080af01de 0x1bec05684870ad6 0x25425c87391722) (w 0x2ac29b853d16ee 0x1ab446740018006 0x227c341885306e6 0x42ff85fb097a)) (q (w 0x3c00180ab0972 0x6e435382ae8003 0x1f0c03b82e5015b 0x11e424387850f5a) (w 0x31242bb89fd024a 0xfc04a80ab0002 0x222a000c00f0006 0x45c09c858f04da))) (q (q (w 0x841638267040e 0xadc6d580c9019e 0x265c1da843d1526 0x1cb45c78533068e) (w 0x217429e84311722 0x1ecc2838add111a 0x2ae01f88950af2 0x2d92057c00f0d5d)) (q (w 0xddc6d580c904d6 0x2ac1da843d0ad6 0x2bc4248347132e 0x2e3c29e87370dd6) (w 0x2b74283885d111a 0x1ecc01f88951126 0x31c0f382c68157 0xd1c1c58a930346)))) (q (q (q (w 0x2b7442e888d016a 0xfc44a85750f66 0x2b442440b380ee 0x1e4c03b82e50166) (w 0x15dc23c848708f6 0x1ecc44985070156 0x60018001001e 0x30ac021848f0021)) (q (w 0x2ae4d2800385ca 0x6443d1807711b6 0xfc0d5803f0312 0x2104053878a815b) (w 0x14bc1e081e6814f 0x201c4bd40b380ee 0x1a1c2d3859d064a 0x16b44d9837b008e))) (q (q (w 0x2d65a182eb175e 0x84c10880b30f35 0x79c3e7823e8167 0xf0c05984f90aaa) (w 0x27d434382cd04ca 0xc7c1b983970172 0x2d0c05a810b014e 0x15b427e85031892)) (q (w 0x62401f84b909f6 0x2ce0078191012a 0x1dc049841f02cd 0x21043c5816d014e) (w 0xf400e40ef829a 0x31c06d80e501d6 0x5b42b080ee82bb 0x3be085814d1082)))))) (q (q (q (q (q (w 0x3bc0f3808f0259 0x12e4102810b02ba 0x6441d38189007e 0x17ec44f84bc81df) (w 0xc1407741678bfe 0x2b425c81670166 0x36c0e640b38002 0x5a609f855481df)) (q (w 0x25ec498826f0699 0x1a1a0b9c7270b6a 0x296a0cbc381064a 0xc7c1b9865b11ca) (w 0x66608588591056 0x23dc17183871669 0x29a420e41ab801e 0xc7c2da84ad06e6))) (q (q (w 0x42c0d5882b0332 0x2cc05680950312 0x140c000856d0ae2 0x2c2638a068333) (w 0x10741fd83fd1a0e 0x77c06680d5095a 0x31f40b98ca3032e 0x15c42b68c490332)) (q (w 0x2540a6803f0972 0x2e0598001015a 0x155206ac11703cd 0x20ac18e810b1426) (w 0x624299856f01aa 0x11e42438054822f 0x57408b80558ae6 0x2b418284b9097a)))) (q (q (q (w 0x5a60b48180822f 0xf7c1f284ab0aad 0xbac6138021086e 0x4fc2aa81288043) (w 0xd3c1b9810b0302 0x5740c484b90a66 0x45c0568055060a 0x1540e088ce80ab)) (q (w 0x2e05980010016 0x1ae202ac0770155 0x169c36e84b50052 0xbac04a863d1872) (w 0x65c0ef40298ce2 0x224a055c56d18fa 0x6240c8879300aa 0x2e0058001009a))) (q (q (w 0x2cec1e2820b1565 0x216c3d18ae505c2 0x210c0c7818d11b6 0x3c0c4803f0f8a) (w 0x1a0c1e187ba809b 0xcfc32383df0386 0x12d435f83ab04de 0x15b429b89870962)) (q (w 0x79c063818f012a 0x2b60c48c7b00ee 0x2ce34083930d0d 0x21600782650109) (w 0xf0c3dd82e50271 0x63c04a84fd0a06 0x2cc5a18c7b00ee 0x12c41d588e4822f))))) (q (q (q (q (w 0x2b40428117130e 0x42c03b81e7018e 0x6240c78c7b0f56 0x2bc4204085809a) (w 0x70c42840ad9056 0x1e6c0d08412822f 0x16cc08b8133071a 0xfdc21180650082)) (q (w 0xd7466480eb065a 0x62408e80d5018e 0x15bc056853d0a66 0x402680850ada) (w 0x10600584b9097a 0x9e42828bc90f59 0x24fc4724065801e 0x1dc0f380c70962))) (q (q (w 0x121c40e878d0222 0x2b40c480650ae6 0x2c02680850082 0x15b401440418002) (w 0x3b43de837b016a 0xfc25c83a7031e 0x136020800b0002 0xcf41b982e10789)) (q (w 0x63447680290f46 0x12e43e2811301da 0xc72032c189007e 0x31c256842500c2) (w 0x15c43de87ad0156 0x104032804d02a6 0x18ba042c0010016 0xd3c25a849d0696)))) (q (q (q (w 0x2b606989b511da 0x1c3d68853060a 0x2bc3e140b58612 0x2a61ef80a881ab) (w 0x1c25c80ad01a9 0x233a056c53d0612 0x21405a80ad015e 0x2c020804d00ca)) (q (w 0x352056c4b90002 0xfc0568c4903da 0x21405a8309000e 0x2c020804d00ca) (w 0x224a003c4b90002 0x1ecc0c78849015e 0x6000800b000e 0x3ba003c07b1511))) (q (q (w 0x2e19081e70422 0x1c42aa80ef1425 0x66c08580070016 0x70c49e400b8002) (w 0xb7401b859e8083 0xd54004860d03c6 0x27540204009841e 0x70c3d540378222)) (q (w 0x1a020c6010c86 0x40058041006e 0xfc1538a86800f 0x15b4059400b8002) (w 0x36a44dc82990772 0x9bc19f82f90b42 0xa42d385ad12f6 0x59c1bd89b30c7a))))))) (q (q (q (q (q (q (w 0x1c00084b90016 0x1b3432d88588017 0xa02005c0010016 0x76c47e40378282) (w 0x76c0048ac08083 0x10400782e30b96 0x1f0a004c0010016 0x2e6198c690cb6)) (q (w 0x23b417181a50bc5 0x9e43e188590052 0x2bc56040418cb6 0x12e400580410d9a) (w 0x1e00080070012 0x2ab4004c65b1125 0x27d2000c001000e 0x16d466e4007954a))) (q (q (w 0x119414d89388017 0xcfc1a2842309da 0x26645bb80a305f6 0x19d42c2806b090e) (w 0x1060c882c5144e 0x15840b287eb0021 0xe74048825902fa 0x67408e835b06da)) (q (w 0x275a026c00f134a 0x123c04981490ac2 0x196007819d023a 0x125416b837102e1) (w 0x134008852d0106 0x1e8c46d8065134a 0x210c25c84bd0082 0x2d141984071807e)))) (q (q (q (w 0x254038885b029a 0x2d9a038c03f0002 0x123c049817f083e 0x29c085816d0ac2) (w 0x10445688410f16 0x12e425e803f074e 0x10e40ad4085829a 0x6c4420807b166a)) (q (w 0x404a80851056 0x15b425b8ca280f7 0x2c65140858a7a 0x140c27e86190786) (w 0x19241f985668017 0x1a1c34080b30756 0x4945a185710016 0xebc0fe400b810a))) (q (q (w 0xe12051c98701d6 0x18421284230806 0x15e405180c70252 0x15bc23b40a38ce2) (w 0x108a053c5370902 0x28a056c41d09fe 0x28e1828537014e 0x1cec5b781fd0cd1)) (q (w 0x19a437440b58e72 0x13cc1d6813703fa 0x2d424e866d12ce 0x4945a185730902) (w 0x2c33883050146 0x101a051c041115a 0x20c24a82d706e2 0x2694008852d0107))))) (q (q (q (q (w 0x231c3cd8065009a 0x57c20340b5801e 0x1944d282b50022 0x2f206ac00f09f6) (w 0x19240ac838501fe 0x31640a389390532 0x4ec66e80b3084e 0x16d43ba8b6f0e62)) (q (w 0x1ce438886ef0dca 0x2d0c28184fd1946 0x12f404281250ae2 0x3fc09d8b22817b) (w 0x19c36286ed0d7a 0x1c4c38783e7094e 0x119c30e841d0846 0x2ce25e8cdd0166))) (q (q (w 0xdf41d580bb0a4d 0x1c1453483fd0c92 0x2cc25685b5083a 0x4945a18571017a) (w 0x12f427e8503010a 0x2b608c80ac8167 0x4442998537014e 0x8c40e58b7c814f)) (q (w 0x19a40ac806703ea 0x2d0c39c873b16de 0x106c0e58230817b 0x259c56d89dd075a) (w 0x15cc24080bd0cda 0x19c418280a7024a 0x404a80a30166 0x1c40a684b9097a)))) (q (q (q (w 0x1e82051c07b0222 0x29e007878d1792 0x29a05ec1cb0699 0x2162076c78d0362) (w 0x66c0ad865b103a 0x448f80a300f6 0x2740e5807c81df 0xfbc0258045045a)) (q (w 0x3c2022c06b0846 0x178442c8b7306aa 0x3b405a80d500fb 0x1f941f3815b008a) (w 0x15b40cd85b5028e 0x328c367814d0ad6 0x13f428187110e62 0x11600784b9097a))) (q (q (w 0x27617f80bd0601 0x8b411781cb1601 0x19c210804b10fe 0x19bc04e84ad184e) (w 0x1dd402284270c92 0x328c39c87270e3a 0x13f40a684b9097a 0x1c8400e40458a06)) (q (w 0x18841b1852f0102 0x216446385e11226 0x12e00781110cb6 0x1f942bf8275105d) (w 0x1e0a040c4fd07ca 0x1b6c37386b501fe 0x1924337809d0e3e 0x129c23383fd0d02)))))) (q (q (q (q (q (w 0x21fc21183e7095a 0x56c02580a700d6 0x11ec2bb81890102 0x13ec27e80450a7a) (w 0x12e425e8001012a 0x28c03d8071029a 0xc14056404581de 0x1f2025c5370a66)) (q (w 0x121c0ad80b50cb6 0x12e425e819b0096 0x28c03d811100e2 0x1142e4867101de) (w 0x25fa025c00f0002 0x15d40c4815b0cb6 0x28c02285c90096 0x42022c07b0002))) (q (q (w 0x2694032804d0106 0x14b4008404b801e 0x12e4d280650096 0x141425e800b0165) (w 0xd940888d6a80e3 0x141416380710f5a 0xfc27d811304f2 0x11425c8001012a)) (q (w 0x1f1400a88da80e3 0x180404c854c802b 0x403880450b92 0x3c07d87ac80f7) (w 0x19c5a4893880fb 0x3ac32383df0686 0x11344da84b5130e 0x1f629b807d01a6)))) (q (q (q (w 0xd0c340829d0705 0x26d44c3864711ca 0x2f243d680d3089a 0xc1403e85750312) (w 0xcf4078407d801e 0x1f0c42c80d3130e 0xd425c84bd00fa 0x254038807b0b92)) (q (w 0xfc0008045002a 0x24450e877c806b 0x169c284810f06e6 0x42c29784b9018e) (w 0x1f941044045801e 0x10445687a3008a 0x25401f88d311b6 0x401a84fb029a))) (q (q (w 0x4f42b881228083 0x2c3438227024a 0xdec4d980850b5a 0x12e40208b9502ce) (w 0x13f401a8001012a 0x266c2ab400b8a06 0xdfc5a78d670c7a 0xbac0ef80ab0cde)) (q (w 0x2e5428184fd1b5a 0x151c49a88be8083 0x236c5a2885b0872 0x24450e801c80e3) (w 0x43c08585090a5e 0x1ee007819b0f1a 0x1ec1b386a70525 0x7e445c407b801e))))) (q (q (q (q (w 0x306465181cb0d8e 0x1bd203ec50309fa 0x10940c980670176 0x21fc03e847b1756) (w 0x10406685a7095a 0x233a020cdad0102 0x10423088530e9a 0x12e427d800b00e2)) (q (w 0xd40008095007e 0xea414a400b829a 0xdd41bc897b19ba 0x14b422e801080e3) (w 0x236c4d28071008a 0x22b401483730216 0xfc25c88d30f46 0xa1c338814d1b5a))) (q (q (w 0x59c1828204808b 0xcaa022c4b9008a 0xca2038c5c9007e 0x25ec0ef80eb03f2) (w 0x19f4010843080fb 0xc142b985370cfe 0x2e74049897c8043 0x1fc3b240818f1a)) (q (w 0x14b428c80110102 0x8203dc19b00f6 0x8643f848707be 0x50c09f81070085) (w 0x5ac05280428103 0x604048855b06aa 0xb9c0858081124a 0x14cc2bd4043801e)))) (q (q (q (w 0x123c24a85730022 0x67c085804308f2 0x8403d88590f42 0x1f406385a706e6) (w 0xc142e486710972 0x860a68071172a 0x84021cd3d08c1 0x404a800b008a)) (q (w 0x18f44f1400b806a 0x865ca837b17d2 0x44022c141052d 0xd9c4d28c930076) (w 0x26201dc00f033e 0x13f404a80850446 0x1ef402085050f7a 0x12e408982790a0a))) (q (q (w 0x401a8095007e 0x59c01040418016 0x26d405484b48043 0x1c618280d3089a) (w 0x10c03885c9024d 0xfc25c8041002a 0x2c0008035012a 0x34ac00488888017)) (q (w 0x1a200ac00b0002 0x1ac2438b4f1b06 0x53402587930322 0xd6446803f112a) (w 0x2c00a86491126 0x1e4a00ac001012a 0xd4025867d1332 0x404a803f112a)))))))) (q (q (q (q (q (q (w 0x2e9400840358016 0x1e4c0ce8065009a 0x44d280350cea 0x5444980c70016) (w 0xc9a00ac4fb0016 0xb041fb8723156a 0x108c17e81f10576 0x222c326822d0462)) (q (w 0x24ec2cc806b090e 0x23fc03f81d10f26 0xd9461181e50c0a 0x3c424814d111a) (w 0x225400080151126 0x13ec0058831007e 0xd60cd8cd4802b 0xa020c1050aaa))) (q (q (w 0x14f42f34043833a 0x11ec21a404d86f6 0xd141a88d911272 0x1d843cf406592f6) (w 0x2c42aa800300d7 0x7fc4d2819b01fa 0xbac189837b0972 0x13465186e506f6)) (q (w 0x194c43c88cb00ca 0x16b2001c4fd0a06 0x12e40018c4505f6 0x64402a879e8007) (w 0x194c001804d8312 0x26942ee88668007 0xc46c869506de 0xe0078653107e)))) (q (q (q (w 0x156545804b00d5 0x1964658d910769 0x1ae29e86190d0d 0x1ac651805500c9) (w 0x236454581c3118a 0x21e4465800304e6 0x194c026800f0ca6 0x121c044879e8007)) (q (w 0xc371405588f2 0x1f0428286e28007 0x235c001c6530006 0x9e426c804080cb) (w 0xe00180650cae 0x235a020c0e90f71 0x1cc09640658dc6 0x42c0cd80c70972))) (q (q (w 0x1f0400188d71246 0x248a035c0650a0a 0x19446b80030fca 0x13640e2406580d6) (w 0x5d432988c680d7 0x41c62b407180ca 0x41443f87a1035e 0x1aa039c4d9018e)) (q (w 0x1694032406b8222 0x1cc4b68d2a80f7 0x195445e85d11576 0x194c13c40738ca6) (w 0x1c403d84a500e6 0x74c001c00300ca 0x16dc2f683ec80cb 0x154412f810b0b02))))) (q (q (q (q (w 0x80a038c1b309ae 0x1a9420085830922 0x484244801080e7 0x154403dc6a506b2) (w 0x19445784fb09ae 0xe03288d70006 0x3c1b28367048d 0x1d7c37185050f82)) (q (w 0xc42b84fb11ae 0xbc46b4065915e 0x196032800310ae 0x1f626b86b103dd) (w 0x1fe079865310b1 0x42001c00300ca 0x98a032c5290a2e 0x3c1aa4083801e))) (q (q (w 0x2260078ab6810b 0x2e2048c00f1479 0x3c5e44099801e 0x28e0078614813b) (w 0xad2052c00f0a11 0x3c42f40a7801e 0x2ae00780e68153 0x60a056c00f0895)) (q (w 0x3c1ab40b3801e 0xce0078032816b 0x1552007c00f1381 0xe4431c80b981be) (w 0x2bc42b40bd8216 0x24fc4fa40cd91ae 0x187c4e6853081ab 0xbc26b85510216)))) (q (q (q (w 0x33c68640e7837a 0x235a075c2eb0192 0x198c44840ed8cba 0x1f0407680cd0006) (w 0x63c1a38c44819b 0x4b406d855481db 0x2d446b40db8262 0x2d606688570362)) (q (w 0x1344d280550af1 0x235c06680b50006 0x1564a388d8809b 0x33402a804b107d) (w 0x235c00182870f3e 0x15646280b5009a 0x26945d480a310cd 0x1b6446b836f0d2a))) (q (q (w 0x3340cd810b0ac6 0x1ca02ac8af00aa 0x135c0d988d70a4a 0x22ba02ac0cd00aa) (w 0x2dcc042404d809a 0x175a039c5e101e2 0x224411a804d0006 0x92a026c8d70cba)) (q (w 0x334038825f0816 0x612026c04d00aa 0x1aa02ac55106e6 0x58c663406b835e) (w 0x1c60d3825f14e6 0x21043d0806b0f85 0x2f7c1ae812e80d7 0x155432b810b006a)))))) (q (q (q (q (w 0xd60ba810509b2 0x231a042c9770f85 0x236c420837b1ace 0x1fc01a81750ca6) (w 0x198c143806a806b 0xd4329848d0612 0xd60e9807f0cae 0x42c43b406b985a)) (q (w 0x31c55c807f835e 0x22d406187e50f36 0x195403581751116 0x28e26c803507c6) (w 0xd41f1869b0435 0x1e2a051c0a309b2 0x30c0638aab00fe 0x19540ba88370fca))) (q (q (w 0x123426c803507c6 0x110201ac06b0146 0x74a035c4d90222 0xc026806b006a) (w 0x84c17485c08007 0x75c0ec81e8806b 0x26142398056809b 0x1ae173849a80af)) (q (w 0xf1417380370121 0x6c41c681090636 0x1fc403280ac806f 0x28446b406595ee) (w 0xc8203fc0031142 0x37c04640918426 0x17e10c805e811b 0xfdc02b8b89097d)))) (q (q (q (w 0x2861ce82d280af 0x10a051c52b0149 0x5a409540a580ee 0x12405c8962815b) (w 0x142024c4db034e 0xc02015c02b071e 0x36a028c2fd02a2 0x88205ac19b0202)) (q (w 0x1fa061cc51159a 0x1fe03f848d0cae 0x1b2066c56b18cd 0xcd206fc0f701f2) (w 0x2102077c5350a72 0x7c03f40f38cba 0x36a2001c0030476 0x2c3d9407f8c7a))) (w 0x2c44a40f78006 0xfd446340f98006 0x3f632e87c281f7 0x3fe1ff8c0b11d1))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7933054781343073214504),(1,983093),(2,2150187977402165231815292388286483),(3,6752256010987735072819),(4,15369666644),(5,64987584768766307017072693),(6,1139534415144861761),(7,1153027619761160349),(8,14631420108),(9,17114497145),(10,4361242998816569142752942875918389),(11,1013427027099820072),(12,1148544363044741160),(13,972894629782618259),(14,9798992004),(15,712789),(16,2576078965300193577346666502176772),(17,1035946126090944695),(18,31435871731116694447652880),(20,3394588265863916740661),(21,9408812361226537664644),(22,66527433515093),(23,139103322169537),(25,68009936535593635279740956),(26,1071983720276615208),(27,106115490046109),(28,572023679572500527),(29,9335020881332541825174),(31,17114521721),(32,1026937823028871196),(33,981871040161447976),(34,7637807833260030664854),(36,123709353812008),(37,1139528915506929809),(38,2150185510287979467404467859922966),(39,118761685328007),(40,262463237560104336745761579014),(41,972895727079465095),(42,69521536635570074594492479),(43,5152286701149998012228166157582423),(44,16912220246),(45,109414159147143),(46,9408879935012694573097),(47,69822771817639228734505095),(49,2150192940043060627783320254881821),(50,77076880182706103070728340),(52,2150175603745092470993302069706780),(53,1153061705292898449),(54,25389656068923176257732614),(56,9445768917363275268311),(57,1040457420957474973),(58,9195003944),(59,9731907624),(60,140202431127709),(61,9335065933273747882199),(62,123709488111773),(63,17614339903451804111510816558892253223),(64,9298095858639667683473),(65,12483674284),(66,9297861610429303136276),(67,9372085527150213128245),(68,1153061707843354796),(69,123703179010133),(70,14295408774),(71,977381734990553128),(72,127005875159080),(74,67),(75,100615851245715),(76,12819292332),(77,9335065927771961303124),(78,139101174423712),(79,9408758316381741752465),(80,5152286701149407783977300964548744),(81,9335011863685711954065),(82,119857304707112),(83,76473081477279882985767057),(84,1013423725679353992),(85,12483698833),(86,549710666447451442302384504872),(87,2072769),(89,9408771817283475685518),(90,118757793103912),(91,876631),(92,117107988701224),(93,14647097636781151133702),(94,972895731307782184),(95,999887088206897294),(96,15034130528),(97,1182081070102621269430686958723325527658135556),(98,57179772600328),(101,262463237633904823839481896966),(102,144297005566904261863026691315413971157058),(104,468427693399597064),(106,824241203704479795),(107,68010268680586249578455185),(108,17613974827505671848963242545522057234),(109,972865490979569704),(110,572024226576769071),(111,26297235899868785523523607),(112,8043753310768690602117),(113,117110270566547),(115,9445746393867177435292),(117,212945636320753040922526261254),(118,4685909879623900373021),(119,311992023466450110261653766210),(120,12953551031),(121,14295679030),(123,64987584926392293974777884),(124,76774722600313044916248629),(125,15436791910),(126,14295466012),(127,77380661150554969770483734),(129,1040457421293019176),(131,138548264181897),(137,9371900838335818244189),(138,144296839413377551044330620662847837159464),(141,127008090284167),(143,118209782013992),(144,9445872500154771898583),(154,53332153065504),(162,2251609940123412383380589655678985),(164,7674624745370176069774),(165,123709353918621),(167,32040076413534073967386652),(170,468429890140741637),(171,9683574668355899441942485220078167212158760632326),(176,53882311630898),(179,69826169716801),(194,69521425955105634350530710),(195,9445746396066469290144),(203,572008833413980207),(212,6752080345311889596503),(219,15436669071),(223,1182075622925584638699248678375628351238979588),(225,127008022913064),(227,16980123831),(240,348491185126489652519546851395752086183989),(243,968374535937228936),(249,1139534415010627648),(254,544992182982221831),(256,4685941425712012869679),(259,11953940565911115702276),(262,2150192929464553828238399742648326),(264,100616522227752),(266,77380661308243636475494560),(267,127005875363990),(270,76170481055921719178928181),(271,7969957296484513882198),(272,454896551270432809),(276,122060220833942),(284,495453140528382039),(287,792724804889280552),(290,1044931881580167208),(292,52),(299,144297005566901784471458764106455837065232),(303,15101255878),(304,28412966872730374338822148),(312,17248821312),(315,140754603008193),(318,2150175606465101724096830399414301),(319,91812912341014),(321,262468981064691778736762175492),(322,1026943868463816800),(323,53332488495121),(324,468430991934496847),(335,2150150837085366486082543937691666),(336,1153045214430666897),(338,1008892638194090080),(340,17614319630947836504988222104965103620),(342,2109625640422907954469257880059908),(344,968374535534575763),(345,17114652897),(356,5192928275960777912479512619638839),(359,56630687481875),(360,1144053407936053374),(362,9445872500154771120212),(365,869298093987987519),(367,7896161326732369723446),(368,106114751537192),(369,12953460776),(376,8560320694376492990597),(377,549493036313665555),(378,55531041890309),(379,1139528367697166352),(387,1139534415145738326),(389,139102583701558),(390,292763115588919313),(394,8523219990610918957096),(396,15638257704),(407,7896161332229927927872),(411,64382863906313925882445969),(420,292758717542432797),(424,35738087759892),(425,9372063008604333727829),(431,232759024621528839717965176836),(432,1139534415548506272),(436,968391028611719318),(437,126457663250599),(452,70126220361300344066990130),(463,10773348923201055662101),(465,70126220505421030774784055),(466,436899197473005597),(475,118210050556051),(478,54429382639636),(479,8080633274370245238932),(481,314470321470415540720478142508),(483,972895729965129768),(485,270246217769164845),(488,60480052568151),(489,83017289097269),(491,16913187028),(493,139094664077367),(496,454896551404675113),(502,123709689569486),(504,9371959417022582866041),(506,139103657705574),(508,9335065928871405625372),(514,17282032914407886015162881710728724484),(520,117661570228358),(523,8486515701484524347494),(532,126459139006569),(533,100615448461398),(534,7932924201695576113192),(536,15053020595190753755202),(540,633901769136785821773651681321),(541,7969961814378463600772),(542,17614096554156082120668584334258864148),(543,140203236188200),(545,7969961794035753451574),(552,972895726945312901),(557,8265114240748018729024),(559,1153061707440627905),(561,139103255052384),(565,262469584900340221157644345391),(566,8486475169635688046739),(567,8523364136588206456872),(570,139103523487844),(575,436900846203306001),(578,436895898266763281),(581,1153045214564884673),(585,7969849224387779281042),(588,1567305453124837404),(596,15034138720),(599,15033172055),(605,1139528367697264668),(606,7181353014),(609,53332421566486),(610,15369683156),(617,972894627433259077),(622,77380660763244850986803241),(623,3099219652964123844614),(629,14905446628856175190060),(631,9335065933273747816608),(632,1843415),(635,454892702644117512),(643,53331481591837),(647,140752589594817),(648,139103322218702),(650,1139528367697559616),(653,9445746394417000456352),(654,1139534415615606868),(656,127008694264015),(657,140204645539894),(663,86321730297989),(682,9799016488),(702,414377898989232157),(706,468410098126192657),(707,57180846399558),(712,7896161326732369788982),(717,9683608126278181522049873922518276969990587580422),(721,262473816915472123455556984870),(723,3173222820734921252885),(725,382843356084346909),(726,38386567995586860485615652),(732,1035946126090887302),(737,67103315980346163873636405),(739,262474724126444744934194225181),(757,524930102672417253277450035241),(759,50583239294995),(762,1148544913942167758),(768,436895897461628957),(772,4685909879623900274705),(777,77380034150470326601253037),(796,118761685786772),(798,34088551882759),(836,140203236565190),(841,3837314625581896466439),(843,1002763471934474052089535889474),(853,1000293939048506655123223969821),(861,571992890495377430),(862,1787965337157812228),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(870,1026926276277772352),(872,16912670852),(888,468422194566078471),(892,3252517),(900,65289927223913072338960438),(901,1769972931565568044),(903,1783483730447679532),(908,468430991934283783),(916,1153045214564819101),(918,3252549),(924,14942340130748496445506),(925,14610298737421724516418),(927,224307217989731),(935,3318109),(942,2150173129678587115110931150110740),(945,17047396478),(959,17046683732),(968,851235858467405865),(983,972895729294057607),(1010,454910295165706260),(1011,544758907138607916221928480809),(1038,14429986999),(1039,544991085953859592),(1040,4095636594410358423596),(1047,3837377668281373466665),(1054,10805313564),(1059,1134992872366907445),(1066,141304223744096),(1073,2150098844208105591415721020260358),(1076,8194355953691415560143200380420102),(1083,8486475169634144403604),(1089,454899300049502253),(1095,70126220825214540153864254),(1110,10804756496),(1117,824241199543451680),(1121,2150098844208105591414070947512326),(1124,1144040757646008425),(1126,88859885128365020432220200),(1134,56631157776466),(1138,69825297276990),(1140,56631157776406),(1144,51682885394454),(1145,34088551882774),(1148,10134519894),(1149,25995041347460474903633926),(1150,138553901129833),(1154,123709554868360),(1157,14295760960),(1158,12885590080),(1162,972859992011702336),(1164,1040450275608289415),(1167,463926292661051433),(1171,88515048620080),(1173,571992889958408224),(1176,30240126828564),(1180,262470492037476332793191841836),(1181,486445391383175204),(1187,4685936901221664596009),(1210,292763116192899092),(1213,32989040254996),(1216,571992890495352870),(1217,972865490979455109),(1219,414377898989232148),(1221,572010484829143110),(1225,292763115253374996),(1227,292763116058705949),(1228,53332622712849),(1231,32989040255012),(1234,139102919516317),(1235,34088551882790),(1237,463926291520200745),(1238,628940642424331266672850813070),(1240,3837377660034230853670),(1241,571992890495377446),(1243,1153049061915222125),(1247,454917442998018089),(1254,120411020517526),(1264,69825901322327),(1276,436895898602283028),(1279,1139534415614607388),(1283,30240126844950),(1288,999903581619470359),(1290,140203706269883),(1291,4685896367176086364180),(1299,436884902009708561),(1300,86321663098964),(1303,3726535066004918345748),(1304,572010484829118496),(1305,32038895677780574347837468),(1308,122060220833975),(1312,311994441502525245713119985710),(1315,1139538264174731440),(1328,4685968447862754230310),(1331,130857387474983),(1335,1139534415682830481),(1339,9445746394417134690464),(1343,118757994446981),(1347,1144039658134380649),(1348,1026920778719633462),(1352,56630687973398),(1376,138553766912105),(1379,8412417914134711410709),(1381,382843355748802580),(1390,572010485097168925),(1391,572010485097603104),(1399,3837386691973973729321),(1401,391843407506776071),(1413,1117020816129425449),(1419,1182081066944954317904660119170084953718407174),(1424,468430992672219143),(1431,1157564204669730870),(1435,468429892825489444),(1436,1139536614907412668),(1437,118210252169382),(1439,8523702366),(1441,69825297129531),(1442,17248010304),(1449,468396903785209861),(1452,51682885427219),(1453,423386197420032007),(1454,468429892288651341),(1464,3099179116718851145732),(1466,9335034403677772824780),(1479,122408425186410819356295234),(1481,53332622827552),(1482,571987392802971689),(1498,463906499438460975),(1511,8486515702584237539465),(1519,1035946675980648582),(1520,14496702599),(1524,2398355985748178935849),(1526,4685941425714630418487),(1529,468429893093924934),(1530,139102448812116),(1551,314473645979544013250186715180),(1559,436884902144081949),(1560,382841706011574301),(1561,382841706145816605),(1563,571992890830938160),(1564,10256777048639016419346),(1566,118761685901462),(1572,17046528094),(1582,139103254118496),(1584,97926828761958442332684358),(1585,69827176308815),(1590,571992890830880815),(1596,53332622417937),(1598,69825297080375),(1599,144296673280162957671179105701973771796520),(1609,139101979811997),(1616,454893802491289620),(1621,463926290647785513),(1622,9408974510595741392935),(1633,495453140528414807),(1637,16912932990),(1638,14905446628856040955950),(1643,47832447107091),(1646,292763115857453076),(1663,544991085618315332),(1674,138548129570897),(1676,262460819745340580137078677510),(1677,572017632325853246),(1685,454892702778335252),(1687,2028404386586195586886435954900998),(1695,119687567288493311217205314),(1712,55531042127892),(1715,463904850171043881),(1727,972895729294246024),(1730,891803995751981191),(1732,454910295165779973),(1736,15089914069593136472110),(1737,572013783833829438),(1749,14905541226988472623148),(1750,382836208453361669),(1754,860257354729111639),(1757,7121298999745918779456),(1763,243207025469734916),(1765,1153027620096893088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2516781 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26e3d9809b0f25 0x224a080c3071095 0x404451410583e6 0x12e43b183f08203) (w 0x45e3238d60821f 0xc44380011109 0x22cc00588a48233 0x4760018013112a)) (q (w 0x48e419803f1085 0x49646d803f1145 0x49e001800b1115 0x4ce001800b1125) (w 0x212a09bc00b1061 0x22ca09cc85b007e 0x210209dc897007e 0x197404d413d8616))) (q (q (w 0x2e3c5c987388137 0x24c209fc50715ba 0x4fa0a0c97b04de 0x4fe1a386ab031e) (w 0x50e1a283cb186d 0x51e4cf839f12f5 0x221a080c101112d 0x1fc4d94151820a)) (q (w 0x2e3c23f407f86f6 0x223a0a9cccd1272 0x26cc2e181f10a66 0x26459d415986f6) (w 0x57619e8dba82b7 0xb420afc0b71139 0x197408241638026 0x22e23181010116)))) (q (q (q (w 0x186c0fb803914c1 0xfc3da40398baa 0x176444c41058f8a 0x10a400181c302cb) (w 0x43420841698006 0x40c0e184710122 0x13c444d4035806a 0xd60b480351152)) (q (w 0x12a4451800d0201 0x162415b8926801b 0x14440088491148e 0x1b34090837b0a42) (w 0x135c560802f0d4a 0x2a1c01a8a890b96 0xa140018165007e 0xd600184290006))) (q (q (w 0x13c4080c65b1161 0x1c201ac035001a 0x42404840718242 0x40e358850e8123) (w 0xbac04a80eb12e9 0x20aa075c37b0c7a 0x32086c841005e 0xa0c3cb416589e2)) (q (w 0x169c4d280430966 0x1845ae863d1156 0xf942108cff05ea 0x1edc1fb865d0232) (w 0xdec07581591162 0x20d401a813b0632 0xd600188a90386 0x2134021c0af1161))))) (q (q (q (q (w 0x340b288a7006a 0x10ac03a8982806b 0x40401a407581b6 0x124420403582ca) (w 0x56601a865d095e 0x12e40ac809105bd 0x2b20acc003006a 0x26b4074816f02f2)) (q (w 0xcf4423821d0a66 0xa34235819701ea 0x2dc63f81a70d76 0x2541d3837b117a) (w 0x136c32e83090cf2 0x2162056c035095e 0x56425780ad0206 0xf5a056c0350cba))) (q (q (w 0x19e401a84b9010e 0x10fc3bf40ad815a 0x2b4159810e816f 0x2b60018035095e) (w 0x21606380e90109 0x4f20acc6a108bd 0x198405641658972 0x4b405c813082d3)) (q (w 0x12e426280ac8173 0x12e407d803502d2 0x24441940ad806a 0x444237812e8263) (w 0x1e2c0d1812c82d3 0x42c26685331332 0x135408d808d02d2 0x4c62d080ad0262)))) (q (q (q (w 0x2de25280b702ca 0x2dc29d83150279 0x4c42d080ad0972 0x63c2838696816f) (w 0xdd406c84c3009a 0x31fc002830f09d6 0x11ac17e82ff0b46 0x2b41758883012a)) (q (w 0x1a41c48586800b 0x6441438999026a 0xc6405287a11a2a 0x141a3884700f2) (w 0x198446d8ac1117a 0x2b404a865d119e 0xbac00184a50b42 0x19740924005816e))) (q (q (w 0x160018005009b 0x1a617e84df05fd 0x3f43ca80e90145 0x64429982291146) (w 0xa3c14c83b90d0e 0x1a419f807f051a 0x50c4c0863d02ce 0x2b447980f501da)) (q (w 0xdec17584a50b42 0xe8a051c005016e 0x141bd80a30632 0x1605b85a1015a) (w 0x912051c3d30259 0x9fa052c07705c2 0xb84094823f01ea 0x2d1413b40b780ee)))))) (q (q (q (q (q (w 0x1974002885911b6 0xbf4013835e81b3 0xe8a098c2eb05fe 0xcf418c82e305b6) (w 0x12940d2853b0262 0x1406c890b015a 0xe0406541658b42 0x25405283a30392)) (q (w 0x14ec59f82eb16b6 0x1e8418c85a1015a 0x1684056853b18f2 0x364002890b02ca) (w 0xc5442040a58cba 0x2b432e853b014a 0x2f2052c0d90b42 0x1448540bd89aa))) (q (q (w 0x2f405788a2800b 0x2262002c0a5000a 0x1fc32d80dd022e 0x18f408c88fb06a2) (w 0xb441bd81430746 0xc641eb815f0a2a 0x168405685690026 0x140008003000a)) (q (w 0x1fe00185a1015a 0x36c05a80e511f1 0x1fc05783d6814b 0x16840568001000a) (w 0x4f203fc003000a 0x14000807f0122 0x1600185a1015a 0x267c1dd8267028d)))) (q (q (q (w 0x34fc21886f91b22 0x2542b7848101de 0x14d429c82eb176a 0x3342c5815680ff) (w 0x9420e8287089e 0x1c6404a853900fe 0x1fe1ff82eb176a 0x9414484811481)) (q (w 0x237411c89990942 0x3ec42c8bb500fe 0x1404a88cf11fa 0xc32e82eb094a) (w 0x28c34e82c8804b 0x236c04283ff034e 0x197400288fd10b2 0x12a426d80ad0006))) (q (q (w 0x144634025804a 0x37c167806c80ff 0x1b600185d30e32 0x31e2048c3a702b9) (w 0x34bc3d08bf31a7e 0x9c06480b70d7a 0x267c03680c70392 0xbac04a809105fe)) (q (w 0xffc1ca81a50e32 0x141c63040b591b6 0x34543d0872f031a 0x75c06480b70d8e) (w 0x267c03681c9004e 0x2d40a080c70122 0x1c641ff81a5072a 0x1fc47e815f11b6))))) (q (q (q (q (w 0x19742528005012a 0x2322013c0250006 0x1b6002800302b2 0x236c479837301fd) (w 0x2e407a86b100da 0x2b425481bd09b6 0x9632e8025004e 0x94013c65d1145)) (q (w 0x61c28d8214804b 0x1b634e84db034e 0x12a203fc65d1995 0x1fc09e40498092) (w 0x69c0514025804a 0x364c29d84a909b6 0x4f442c808506f6 0x1974012800501f6))) (q (q (w 0x24629d8bec80ff 0x136c00b86d10171 0x4f40d280910952 0x1403f88fd01f6) (w 0x5e001865d004a 0x5c01281a90091 0x1432e88fd01f6 0x225200bc0270006)) (q (w 0x174c048402586a6 0xf5c07d813d07b6 0x6433380250006 0x1260018005002e) (w 0x5c00c86670049 0x6a200cc003000a 0x6402480258ba6 0x1fe001800501f6)))) (q (q (q (w 0xeec1da82c31b55 0x13bc4ff83470316 0x1ce438388cd0a66 0xbdc23c848308fa) (w 0x25403080770846 0x69c4f0815f0612 0xffc2e9807f08c6 0x12400280fb003e)) (q (w 0xf5c00185150032 0xd845ba4077802e 0x24635285250e52 0x11c6e381d51a31) (w 0x330c2d98a910c36 0x25d4326864f05de 0xd441ff85d31326 0x36d418d40478006))) (q (q (w 0x28a404882110a66 0x4a406380470976 0x69c35282d500ee 0x6402483090212) (w 0x7c0af800501f6 0xf5c03f84630a2a 0xf5a00cc003002e 0x5c0248019038e)) (q (w 0x66c27080a48033 0x199c2b486010976 0x5c1eb8019110a 0x6600c800d0006) (w 0x641eb80af0a29 0x12e40264017802e 0x7e00180170033 0x1f0c023c19b10ed))))))) (q (q (q (q (q (q (w 0x12e407584d5010a 0x1400b86bb01ea 0x3cc485865d003e 0xc0008016803f) (w 0x4840f04049803e 0x135c0d980690d4a 0x1de17587b3110e 0x12e444985a70b35)) (q (w 0x1d7203fc0170c7a 0xbcc33680290932 0x21a4361874f093e 0x169c08a858b1b12) (w 0x80431e807f00ee 0xbac1bd80eb0d76 0x12401a801f012a 0x1de00b84b902ce))) (q (q (w 0x20d426b8b2f00e1 0x12400280771082 0xfb42c44071802e 0x13ec03d407794ee) (w 0x15440c283730052 0x216426b810b034e 0x1c4424882b109a 0x12e4024801f000a)) (q (w 0x48403b4029802e 0x41429281b310aa 0x49409d8c3309ae 0xa444a81230272) (w 0x12400f8003007e 0xd200fc0170972 0x12e400180490ba6 0x200fc01f002e)))) (q (q (q (w 0xc00f8017017a 0x6dc05f85548053 0x18e40858551120a 0x5c00288b104be) (w 0x10a01ac0af034a 0xa400b803509ae 0x5dc51c401f803e 0x426a80b90046)) (q (w 0x7c0888003000a 0x145e74023802e 0xa600b801f0222 0x135c0f3811f0549) (w 0x12e400f819b00ea 0x23c00f4035802e 0x7c0cd8075006a 0xd600b84b90046))) (q (q (w 0x4446bf81891175 0x2f7a021c017003e 0x1edc1a380430f5e 0x7c0888005109a) (w 0x12601a8023002e 0x245441e83470085 0x44402480291afe 0x10e0118017003e)) (q (w 0x2b2c45883e518b9 0x221c024c34701a6 0x135c26a884d0f6e 0x5c01180350086) (w 0x41e385b88047 0x7c00b80050006 0xe9c22d40358046 0x10b2021c023002e))))) (q (q (q (q (w 0x10c3d7855508da 0x5c00f8005006a 0x6f40148d7e800b 0x14011801f002e) (w 0x8c0e3801e800b 0x135426b80011162 0x60018017000a 0x1eac3d689470f75)) (q (w 0x17ac42440058002 0x3b442440179062 0x212200fc7b31062 0x49c0058831128e) (w 0xda2011c0030002 0xd2409f40298336 0xa40028035831e 0x42c25c809502ce))) (q (q (w 0x8c48580230002 0x15d42698420800b 0x14cc1fb80610312 0x8a4267812f025a) (w 0x14085811b011a 0x4b45f08a28800b 0x5c00f810b035e 0xc00080050016)) (q (w 0x143b1811c800b 0x16001803f0972 0x12cc24c8161029d 0x328424f85ef0e7e) (w 0x1d446d680bb0042 0x3046c8870f110e 0x3ac0fc8be9067e 0x26cc5ca894706f6)))) (q (q (q (w 0x213445582eb0286 0x12e404a88350276 0x3612010c0030002 0x30e4058801d081e) (w 0x7c45f48ccd0d8a 0x2e541bd810b0a5e 0x5c00f82eb1366 0x8c4188849111a)) (q (w 0x1426a800b01f2 0xfc25c80010042 0x5dc02d40058006 0x2f7c2678a3910ee) (w 0x198402040178222 0x5c0638d2b12ea 0x133c000836b000e 0x28e42998111187a))) (q (q (w 0x38c0708708800f 0x68c3d040178612 0x8bc15b8612803b 0xc8c0f885bb0b7a) (w 0xedc158808302f6 0x7e08882170002 0x7c38484510f41 0x289c00e812b00c2)) (q (w 0x19743598017108e 0x1c48c808d139a 0x4184803f0cce 0x30f42678a390006) (w 0x1e48580050222 0xd200ec34502a5 0x4ca00fc001012a 0x5414387930096)))))) (q (q (q (q (q (w 0x212400ac01f01ee 0xc2425e80070016 0x1e00184b9000a 0x445887e518b9) (w 0x13c61e8016803f 0x14c0954017939a 0x11a010c1110336 0x178417840238222)) (q (w 0x110c40f8031114e 0x30f4267809707ee 0x1844e683090006 0x8c088819b0256) (w 0x4ac00b88870042 0x1c00281110336 0x12e432e80588043 0x415c8c6c8047))) (q (q (w 0xff463184228053 0xa4461893900ce 0x33741ef86490a02 0x16ac618898706a2) (w 0xd1c011888701a6 0x12f404a80210f6e 0x425c80050612 0x221a010c007109a)) (q (w 0x31c074801f803e 0x28bc08088a68047 0x8406380230f6e 0x1e0008007109a) (w 0x8644a81130af9 0x8e44a8113130d 0x66c09580170239 0x1400384b90222)))) (q (q (q (w 0x8400c8002802f 0x22cc00b8105068e 0xc25c8139007e 0x39421d4017800e) (w 0xa4446140198336 0x23401e83b50776 0xc2425e8001012a 0x8c1a380c70972)) (q (w 0x64082818f068e 0x4e44598017018e 0xc01f84b9000e 0x5408e4007800a) (w 0x12e40028309097a 0x1c26a800b1092 0x12c45840158006 0x5e1dd82c50f2e))) (q (q (w 0x161400cc04b0f2d 0x400282fb1162 0x2010c015109a 0x13dc62e4017802e) (w 0x1bcc0338195058a 0x254387870b0176 0x12e418484bd0002 0x62011c14d110e)) (q (w 0x8c1bb83b3058a 0x5c00080291162 0x56a00bc4b9023a 0x72c15f822b03e2) (w 0x7c010801704ca 0x213400084d5000a 0x1243db8007002a 0x135400a884d110e))))) (q (q (q (q (w 0xc340004005800e 0x177c2788004800f 0x22f2002c0010006 0x5600088c71956) (w 0xab200bc0af0009 0x1ee456389f91b5a 0x2540fd8cab1112 0x198400a40198002)) (q (w 0x1546b3401f8cba 0x409988c71162 0x8600281a50216 0x317425c865b0031) (w 0x359c65583730076 0x7c010802f0216 0x22a200cc0050002 0x840178019024e))) (q (q (w 0x22c200cc005003e 0x7e26a84d70266 0x49c0058cab17e9 0x3172010c0030002) (w 0x844548887123e 0x6426b84d5003e 0x4dc00140198002 0x6400b8840803f)) (q (w 0x18c51984f6802f 0x197433088bd07c2 0x14cc0308c4918fa 0x42c0d282290256) (w 0x141d38095172a 0x2340018001007e 0x13426a80170236 0x222200cc0030972)))) (q (q (q (w 0x324c32d80f700c6 0x400283a7012a 0x64001800b111a 0x189c53389a68043) (w 0xec00883730816 0x222403187b3134a 0x404a80210cb6 0xe9c446810b002e)) (q (w 0x64001800b000a 0xc00c800b1126 0x5e03e88b08017 0x10e2010c02f18b9) (w 0x1401080238d4e 0x8600580030002 0x22c400b86b101cd 0x6400581510042))) (q (q (w 0x7a005c005074e 0x43442088350cba 0x2e0058005074e 0x177c005881d0009) (w 0x2082002c0030002 0x144518d1b01a2 0xcfc09480610cba 0x3d403488ad01d2)) (q (w 0xdec30480fd03f2 0x3b40a189b30d76 0x12940008b95128e 0x2d4c5b8400b85d6) (w 0x2bbc14f83bd00a2 0x2ed41ff8cd706ea 0x5407d8cad1ace 0x228c579815f012a)))))))) (q (q (q (q (q (q (w 0x5600082eb000a 0x15942398a11140d 0x17d43448cad00ba 0x5e002813d0002) (w 0x52405580810165 0x15942478093142a 0xcf43d083370022 0x22f40e883e10b0a)) (q (w 0x2140cd8079002e 0x4f448680150c4a 0x560008005094a 0xdd406480cf037d) (w 0x25d41a4820d08d6 0x211c2e3818f185e 0x236c579801501fa 0xbac0af80951146))) (q (q (w 0x4f4252890d0016 0x2e32e8001000a 0x4b41a380e901f9 0x1aec1bd80f517d2) (w 0x1b446d40158002 0x136c0d380150cba 0x1294486800b0952 0x2c5a005c005027a)) (q (w 0xa7c4cf893100a2 0x2bcc29d8c7d16b2 0xbac002815f012a 0x9c00ac001172a) (w 0x6600284a5074e 0x3ec09885330111 0x19426e833d06c6 0xe9c2528001168a)))) (q (q (q (w 0x228c00c88db034a 0x7e00280fd01d2 0x2d1426e801701f5 0x14451813d0002) (w 0x7c2e388bd11b6 0xe9c0af80011146 0x4f40058019034a 0x12a200bc65d000a)) (q (w 0x1400580170206 0xfa43498b708017 0x20bc181864f05de 0x5e00081d10442) (w 0x145200cc0050989 0x11d40e885ad0046 0x164400088850032 0xf5c001801305a2))) (q (q (w 0x262a00cc00b000a 0x1a1c472882108ce 0x50c4a3837b18fa 0x6401680150a76) (w 0x41eb82d1172a 0x2c25485910026 0x3200ac003000a 0xfd4043800d800a)) (q (w 0x41eb808b128e 0x541f885690b22 0x14001800b0026 0x1401388848017) (w 0x660d8809c802b 0x72006c5690019 0x2b7c495833f090a 0x404a8191144e))))) (q (q (q (q (w 0x87a00ec0050952 0x42400e82f709c2 0x12940b1889d0cce 0x641978003000a) (w 0x129425d80030016 0x6600288a3002a 0x6430081c70a29 0x1294451800b0952)) (q (w 0x360068005002a 0x52404c80450105 0x4200ac093091e 0x1612008c3bf066e) (w 0x5200cc00103a2 0x38c00881070142 0x6bc00280e90212 0x44291809e8023))) (q (q (w 0x6bc00b833d066e 0x198445e80190f42 0x1974016800b0612 0xc07e80e9001a) (w 0x74433088bc8023 0x197400087a10b0a 0x19143258c1e802b 0x1f9c4df89ab068a)) (q (w 0x14cc0878661117a 0x125c15080d70d3a 0x147c26d83dd002a 0x197400080110296) (w 0x4600180fd001a 0x2d14012807301f5 0x1442c81a5001e 0x34008865d0016)))) (q (q (q (w 0x3e00284a90006 0x5601b833d002d 0x22f200cc0111215 0x3432e802d002a) (w 0x3c00c800b0006 0xcc42c400f81fa 0x1974008800f0016 0x40c3d640158006)) (q (w 0x3e00a8011001e 0x1b1c11082070de1 0x1cb406780c905da 0x10c439d843d1272) (w 0x141c1a481350572 0xd1c0c788cf132e 0x40168095074a 0x14254800f0cba))) (q (q (w 0x242c008c003001a 0x197429d8cca802b 0x2c00284a9001a 0x236c5a2806a8033) (w 0x3c406a8790803b 0x7433088bd0212 0x400c8c790f42 0x44254800f0cba)) (q (w 0x46002800b002a 0x1a4c03080c30809 0x193c176812b0552 0x28bc11080c70192) (w 0x198445e81d102aa 0xd1c3d081bb0212 0x2c1848095000e 0x136c007865d0002)))))) (q (q (q (q (w 0x140af800d0022 0x31c1b98a16801f 0x56005812d0926 0x29fc00a802b11b5) (w 0x2c0de801b0cba 0x22f200ac01109b6 0x3d447886610442 0x372c299833d002a)) (q (w 0x216413881bd0916 0x1974000800b001e 0x15d2007c00d0022 0xa41a48a3104fa) (w 0x223404a8347031e 0x14254853b1686 0x3c00988950002 0x46001800d005a))) (q (q (w 0x34016800f0011 0x27841e140098006 0x1bc02f401587a2 0x541fa80a71452) (w 0x1404a84fb166e 0xb40078013112a 0x2c0848003001a 0x51200ac00103a2)) (q (w 0x13dc4d88d1b1b26 0x542ba83af0756 0x5c02b82f7068a 0x66c00488891332) (w 0x2d0c08480110976 0xc2400284a90a76 0x4c44a80010016 0xb40078893111a)))) (q (q (q (w 0x218a004c003001a 0x72c0e7833d04c2 0x161459c853303fa 0x26c4ff8091058a) (w 0x69c446809507f2 0x15a4043841705aa 0x1400780010026 0xc352800d005a)) (q (w 0x2c840678dc68023 0x193c32584a312ea 0x2c18488dd11d2 0x1840624015801a) (w 0x29bc12b851d0152 0xbdc00a85330a82 0x27840848011000e 0x21c20b803907fe))) (q (q (w 0x2c00280950b1e 0x223400988950002 0x34016800f1126 0x1e00485690006) (w 0xf4449d8497136d 0x161420b8b0b05ee 0x1c44481d1010e 0x199c00485690d4a)) (q (w 0x224c0098001000a 0xc006802d001e 0x2c0e3832e800f 0x3c00380051126) (w 0x177c0068003005a 0x12480010006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h92 h100 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z4101,Z287,Z287⟩,(R u85 Z1108 85),(R u36 Z2022 36),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2336,Z3500⟩,⟨(R u79 Z773 79),Z1571,Z2483,Z3871⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z988,(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2829 u56 56)⟩,⟨⟨(R Z377 u136 136),Z4130,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3300⟩,⟨(R u76 Z593 76),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2369,Z3601⟩,⟨(R u79 Z807 79),(R u79 Z1598 79),Z2594,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4063 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1037 u92 92),(R u101 Z1898 101),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u79 Z647 79),Z1503,Z2399,Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),Z1641,(R (R Z2642 u113 113) u123 123),Z3958⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u85 Z1073 85),(R u37 Z1960 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z491,Z1225,(R Z2270 u100 100),Z3427⟩,⟨Z703,Z1539,(R u79 Z2426 79),Z3773⟩,⟨Z920,(R u36 Z1724 36),(R u120 Z2674 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4031,(R u1 Z16 1),(R u1 Z16 1)⟩,Z962,Z1791,(R u120 Z2790 120)⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,(R u85 Z1112 85),(R Z2035 u56 56),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1341,Z2347,Z3506⟩,⟨Z777,Z1583,Z2487,Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,(R u37 Z1875 37),(R u120 Z2839 120)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u85 Z1166 85),Z2124,Z3306⟩,⟨(R (R u76 Z612 76) u92 92),(R u21 Z1452 21),Z2373,Z3608⟩,⟨(R u79 Z811 79),Z1608,Z2607,Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨Z465,Z4153,Z465,Z465⟩,(R Z1206 u56 56),(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨(R u79 Z656 79),Z1514,Z2411,Z3742⟩,⟨Z883,Z1656,(R (R Z2646 u113 113) u123 123),Z3984⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4087,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R u122 Z3090 122)⟩,⟨(R u76 Z498 76),Z1229,(R u37 Z2284 37),Z3445⟩,⟨Z714,Z1543,Z2435,Z3816⟩,⟨Z925,(R u36 Z1728 36),(R u120 Z2680 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R Z1813 u100 100),(R u120 Z2794 120)⟩,⟨⟨(R u79 Z334 79),Z4121,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R Z3261 u125 125)⟩,⟨(R u76 Z548 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2358,Z3522⟩,⟨Z797,(R u79 Z1587 79),Z2548,Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2850⟩,⟨⟨Z406,(R Z4139 u62 62),Z406,Z406⟩,(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3310 120)⟩,⟨(R (R u76 Z616 76) u92 92),(R u21 Z1467 21),Z2380,Z3644⟩,⟨(R u76 Z815 76),(R (R Z1627 u28 28) u160 160),(R (R Z2616 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z477,(R Z4159 u62 62),Z477,Z477⟩,(R u120 Z1217 120),(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨Z683,(R Z1526 u62 62),(R u79 Z2415 79),Z3749⟩,⟨Z898,(R u37 (R u1 Z1666 1) 37),Z2651,Z3991⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4091,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1082 21),(R u101 Z1996 101),(R u57 Z3124 57)⟩,⟨Z503,(R u57 Z1248 57),(R u37 Z2296 37),Z3469⟩,⟨Z721,Z1548,Z2450,Z3822⟩,⟨Z936,Z1756,Z2688,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u36 Z1822 36),Z2823⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,(R u21 Z1142 21),(R Z2059 u100 100),Z3294⟩,⟨(R u79 Z555 79),Z1384,Z2365,Z3546⟩,⟨(R (R Z802 u12 12) u15 15),Z1592,(R (R Z2563 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u101 Z1892 101),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1187,Z2170,Z3319⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1487 85),Z2387,Z3663⟩,⟨(R u76 Z820 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2626,Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4077 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z481 u12 12),Z4166,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u120 Z1221 120),(R u76 Z2259 76),Z3420⟩,⟨(R Z692 u142 142),Z1532,Z2420,Z3756⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),(R u36 Z2661 36),Z3998⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4097,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1104 85),Z2011,Z3211⟩,⟨Z532,Z1296,(R (R Z2325 u105 105) u125 125),Z3491⟩,⟨(R u79 Z764 79),Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨Z944,(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,(R u36 Z1775 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z4102,Z288,Z288⟩,(R u85 Z1109 85),(R u36 Z2024 36),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z541 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3501⟩,⟨(R u79 Z774 79),(R Z1574 u15 15),Z2484,Z3872⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2830 u56 56)⟩,⟨⟨(R Z378 u136 136),(R Z4131 u62 62),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R u120 Z3301 120)⟩,⟨(R u76 Z598 76),(R (R Z1393 u89 89) u123 123),Z2370,Z3602⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1599 79),Z2600,Z3917⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1901 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u79 Z648 79),Z1506,(R Z2406 u15 15),Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),Z1647,(R Z2643 u113 113),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z147,Z4084,Z147,Z147⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z492,(R u120 Z1226 120),Z2276,Z3428⟩,⟨Z704,Z1540,(R u79 Z2427 79),Z3774⟩,⟨Z922,(R u36 Z1725 36),Z2675,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4032 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,Z1808,(R u120 Z2791 120)⟩,⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u120 Z2045 120),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1353,(R Z2353 u62 62),Z3517⟩,⟨Z791,Z1584,(R u57 Z2490 57),Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1878 37),(R u120 Z2840 120)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R u85 Z1167 85),Z2126,(R u120 Z3307 120)⟩,⟨(R u76 Z613 76),(R u21 Z1456 21),Z2374,Z3613⟩,⟨(R u79 Z812 79),Z1609,Z2610,Z3945⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨⟨Z466,Z4156,Z466,Z466⟩,Z1213,(R Z2218 u105 105),Z3351⟩,⟨(R Z669 u69 69),Z1517,(R u79 Z2412 79),Z3745⟩,⟨Z894,(R Z1657 u92 92),Z2647,Z3986⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4088,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R (R Z3103 u92 92) u123 123)⟩,⟨(R u76 Z499 76),(R u57 Z1239 57),(R u37 Z2285 37),Z3446⟩,⟨Z718,Z1545,Z2437,Z3817⟩,⟨Z927,Z1729,Z2682,(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R Z1814 u100 100),(R u120 Z2795 120)⟩,⟨⟨(R u79 Z335 79),(R Z4122 u62 62),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1133 21),Z2052,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u79 Z550 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2359,Z3524⟩,⟨(R (R Z798 u12 12) u15 15),Z1588,Z2551,Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u101 Z1889 101),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3313⟩,⟨(R (R u76 Z617 76) u92 92),(R Z1470 u157 157),Z2382,Z3645⟩,⟨(R u76 Z816 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4073,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,(R u120 Z1218 120),Z2250,Z3412⟩,⟨Z684,Z1527,Z2416,Z3752⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),(R u36 Z2655 36),Z3992⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4092,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R Z3129 u62 62)⟩,⟨Z510,(R u57 Z1251 57),(R Z2299 u173 173),Z3470⟩,⟨Z723,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z941,Z1757,(R u120 Z2691 120),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u36 Z1831 36),Z2824⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R u21 Z1143 21),(R u57 Z2067 57),(R u120 Z3295 120)⟩,⟨(R u79 Z556 79),(R (R Z1388 u89 89) u92 92),Z2366,Z3547⟩,⟨(R u79 (R u76 Z804 76) 79),(R u79 Z1595 79),(R (R Z2565 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z1025,(R u101 Z1894 101),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1188,Z2183,Z3320⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1496 u89 89) u125 125),Z2388,Z3665⟩,⟨(R u76 Z821 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2630,Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u76 Z486 76),(R Z4167 u62 62),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1222,(R u76 Z2262 76),Z3422⟩,⟨(R Z695 u142 142),Z1536,(R u79 Z2421 79),Z3757⟩,⟨Z904,(R u101 (R u65 Z1698 65) 101),Z2662,Z4000⟩⟩,⟨⟨⟨Z247,Z4098,Z247,Z247⟩,(R u85 Z1105 85),(R u36 Z2016 36),Z3225⟩,⟨(R (R Z533 u12 12) u15 15),Z1305,Z2329,Z3495⟩,⟨(R u79 Z766 79),Z1560,Z2463,Z3866⟩,⟨Z945,(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,Z957,Z1782,Z2753⟩,⟨⟨Z290,Z4114,Z290,Z290⟩,(R u85 Z1110 85),Z2026,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z542 76),Z1331,Z2342,Z3503⟩,⟨(R u79 Z775 79),Z1580,Z2485,Z3896⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2837 120)⟩,⟨⟨Z380,Z4132,Z380,Z380⟩,(R u85 Z1158 85),Z2117,(R u120 Z3304 120)⟩,⟨(R u76 Z604 76),Z1447,Z2371,Z3603⟩,⟨(R u79 (R u76 Z809 76) 79),Z1601,Z2601,Z3942⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4065,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4151,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨Z651,Z1511,(R Z2408 u15 15),Z3690⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R (R Z2644 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4085,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1076,(R u37 Z1969 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u76 Z496 76),(R u120 Z1227 120),(R u37 Z2278 37),Z3430⟩,⟨Z705,Z1541,(R u79 Z2428 79),Z3810⟩,⟨Z923,(R u36 Z1726 36),Z2677,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,Z1809,(R u120 Z2792 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4118,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1129,Z2046,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u76 Z546 76),Z1355,(R Z2354 u62 62),Z3519⟩,⟨Z792,(R u79 Z1585 79),Z2511,Z3903⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1879 37),(R u120 Z2841 120)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R u85 Z1168 85),Z2135,(R u120 Z3308 120)⟩,⟨(R (R u76 Z614 76) u92 92),(R u21 Z1461 21),Z2375,Z3635⟩,⟨(R u79 Z813 79),Z1614,Z2613,Z3946⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1048 21),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4157,Z469,Z469⟩,(R u120 Z1215 120),(R (R Z2219 u105 105) u123 123),Z3352⟩,⟨Z671,(R Z1524 u62 62),Z2413,Z3746⟩,⟨Z896,(R Z1658 u92 92),Z2649,Z3988⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4089,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨(R u76 Z500 76),(R u57 Z1242 57),(R u37 Z2287 37),Z3447⟩,⟨Z719,Z1546,Z2439,Z3820⟩,⟨Z932,Z1732,(R u120 Z2684 120),(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u36 Z1819 36),Z2799⟩,⟨⟨(R u79 Z346 79),Z4123,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R u120 Z3292 120)⟩,⟨(R u79 Z551 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2361,Z3525⟩,⟨(R (R Z799 u12 12) u15 15),(R u79 Z1589 79),Z2557,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R u101 Z1890 101),(R u120 Z2894 120)⟩,⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨Z618,(R u85 Z1475 85),Z2383,Z3651⟩,⟨Z817,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),(R u37 Z1914 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,Z1219,(R u76 Z2253 76),Z3413⟩,⟨Z687,Z1529,(R u79 Z2417 79),Z3754⟩,⟨Z900,(R u37 (R u1 Z1677 1) 37),Z2656,Z3995⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4093,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R u122 Z3196 122)⟩,⟨Z512,Z1288,(R u101 Z2304 101),Z3471⟩,⟨(R u79 Z754 79),Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨Z942,(R Z1760 u100 100),(R Z2697 u100 100),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2826⟩,⟨⟨(R Z375 u136 136),Z4127,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R u120 Z3298 120)⟩,⟨(R u79 Z557 79),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2367,Z3551⟩,⟨(R u79 Z805 79),(R u79 Z1596 79),(R (R Z2567 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1027,(R u101 Z1895 101),(R u120 Z2907 120)⟩,⟨⟨(R Z429 u137 137),(R Z4146 u62 62),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1190,Z2188,Z3321⟩,⟨(R (R Z644 u5 5) u15 15),Z1500,Z2390,Z3666⟩,⟨(R u76 Z822 76),Z1634,Z2639,Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z1958,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u76 Z488 76),(R u120 Z1223 120),(R u76 Z2265 76),Z3424⟩,⟨(R Z696 u142 142),Z1537,(R u79 Z2424 79),Z3765⟩,⟨Z906,Z1712,(R u36 Z2663 36),Z4001⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4099 u62 62),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),(R u36 Z2018 36),Z3227⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3496⟩,⟨(R u79 Z771 79),Z1562,Z2476,Z3868⟩,⟨Z946,(R u36 Z1772 36),(R u37 (R u21 Z2719 21) 37),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4029,(R u1 Z11 1),(R u1 Z11 1)⟩,Z959,Z1785,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z291,Z4115,Z291,Z291⟩,(R u85 Z1111 85),(R u36 Z2029 36),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1335 u89 89) u92 92),Z2344,Z3505⟩,⟨(R u79 Z776 79),(R u79 Z1582 79),Z2486,Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4048 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u37 Z1873 37),(R u120 Z2838 120)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u85 Z1159 85),Z2122,(R u120 Z3305 120)⟩,⟨(R u76 Z606 76),(R u21 Z1449 21),Z2372,Z3604⟩,⟨(R u79 (R u76 Z810 76) 79),Z1606,Z2604,Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u92 92),Z1905,(R u57 Z2924 57)⟩,⟨⟨Z459,(R Z4152 u62 62),Z459,Z459⟩,(R Z1205 u56 56),Z2201,Z3327⟩,⟨Z654,Z1512,Z2409,Z3694⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u92 92),(R Z2645 u123 123),Z3982⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4086,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1077 21),(R u37 Z1970 37),Z3052⟩,⟨(R u76 Z497 76),(R u120 Z1228 120),(R u37 Z2281 37),Z3441⟩,⟨Z706,Z1542,Z2429,Z3813⟩,⟨Z924,(R u36 Z1727 36),(R u120 Z2678 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z1811,(R u120 Z2793 120)⟩,⟨⟨(R u79 Z331 79),Z4119,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),(R u120 Z2047 120),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u76 Z547 76),Z1358,Z2356,Z3521⟩,⟨Z793,Z1586,Z2541,Z3904⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1882 37),Z2849⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3309⟩,⟨(R (R u76 Z615 76) u92 92),(R u21 Z1462 21),Z2376,Z3641⟩,⟨(R u76 Z814 76),Z1620,(R (R Z2615 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z476,(R Z4158 u62 62),Z476,Z476⟩,Z1216,(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨Z681,(R Z1525 u62 62),Z2414,Z3747⟩,⟨Z897,Z1659,(R u36 Z2650 36),Z3989⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4090,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨Z502,(R u57 Z1245 57),(R u37 Z2290 37),Z3449⟩,⟨Z720,Z1547,Z2444,Z3821⟩,⟨Z934,Z1737,(R u120 Z2686 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u36 Z1821 36),Z2806⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),(R u120 Z2057 120),Z3293⟩,⟨Z554,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2362,Z3545⟩,⟨(R (R Z800 u12 12) u15 15),(R u79 Z1591 79),(R (R Z2562 u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R u101 Z1891 101),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R Z2165 u105 105),Z3318⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1481 85),Z2385,Z3661⟩,⟨Z818,(R (R Z1630 u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z480 u12 12),(R Z4165 u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1220,(R u76 Z2256 76),Z3415⟩,⟨Z690,Z1530,(R u79 Z2418 79),Z3755⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),(R u36 Z2657 36),Z3996⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4094,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R Z3208 u125 125)⟩,⟨Z528,Z1293,(R u101 Z2317 101),Z3488⟩,⟨(R u79 Z760 79),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨Z943,Z1765,Z2700,Z4020⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z985,(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2827 u56 56)⟩,⟨⟨(R Z376 u136 136),Z4128,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1154 u151 151),(R u57 Z2074 57),(R u120 Z3299 120)⟩,⟨Z558,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2368,Z3598⟩,⟨(R u79 Z806 79),Z1597,(R Z2590 u113 113),Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4062,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1036 u92 92),(R u101 Z1896 101),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u79 Z645 79),Z1501,Z2394,Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),Z1636,(R (R Z2641 u113 113) u123 123),Z3956⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u76 Z489 76),(R u120 Z1224 120),(R u76 Z2268 76),Z3425⟩,⟨Z702,Z1538,Z2425,Z3769⟩,⟨Z908,(R u36 Z1723 36),(R u36 Z2667 36),Z4002⟩⟩,⟨⟨⟨Z284,(R Z4100 u62 62),Z284,Z284⟩,(R u85 Z1107 85),Z2020,Z3231⟩,⟨(R (R Z537 u12 12) u15 15),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3498⟩,⟨(R u79 Z772 79),Z1566,Z2482,Z3870⟩,⟨Z953,(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
