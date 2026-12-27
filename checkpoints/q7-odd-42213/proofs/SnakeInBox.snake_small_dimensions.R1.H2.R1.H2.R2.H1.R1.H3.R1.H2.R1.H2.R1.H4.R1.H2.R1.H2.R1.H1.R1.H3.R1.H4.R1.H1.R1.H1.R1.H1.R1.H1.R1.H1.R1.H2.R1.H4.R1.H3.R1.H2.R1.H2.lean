import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 59930162520101)) (node (node (lf 13490004101) (lf 16643981347) (lf 13490004101) (lf 13490004101)) (lf 11611185293) (lf 1925339) (lf 139104127590605)) (node (node (lf 10182836931262867980292) (lf 17047249022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 32988905898004) (lf 6107603027) (lf 8523833435)) (node (lf 51131384569877) (lf 7084401006900703232156) (lf 8255152219) (lf 3178785))) (node (node (node (lf 1597587) (lf 109960827043856) (lf 1597587) (lf 1597587)) (lf 2751782919) (lf 5839052807) (lf 7047012391)) (node (node (lf 774704907479523460) (lf 15771959336) (lf 774704907479523460) (lf 774704907479523460)) (lf 4058562945784431820814) (lf 15906480269) (lf 16040927409)) (node (node (lf 117108525670533) (lf 16913170516) (lf 117108525670533) (lf 117108525670533)) (lf 1581237) (lf 414377900465750036) (lf 69827243663455)) (node (lf 14966546575) (lf 17114341567) (lf 12839352759550854397980) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637815465) (lf 468418346611163144) (lf 7047028777)) (node (node (lf 2951695233922430500872) (lf 139650057355316) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416605713) (lf 14966972615) (lf 2056437)) (node (node (lf 1237141) (lf 15772450916) (lf 1237141) (lf 1237141)) (lf 12685107379) (lf 122610110881991) (lf 3187075)) (node (lf 10805813393) (lf 12953575601) (lf 15101321431) (lf 3293511))) (node (node (node (lf 22541129293831) (lf 548899) (lf 22541129293831) (lf 22541129293831)) (lf 1925307) (lf 745549) (lf 893035)) (node (node (lf 5570224147) (lf 14228676692) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 14027448521) (lf 16712114405)) (node (lf 14698127515) (lf 11658617006051033448476) (lf 136903762043081) (lf 3244303)) (node (lf 319523) (lf 55531042054213) (lf 53332555735073) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 125906229469349) (lf 7822338331541218279556) (lf 486445941139456068)) (node (node (lf 13490266249) (lf 17046683683) (lf 13490266249) (lf 13490266249)) (lf 15906218125) (lf 6241787981) (lf 8523735119)) (node (node (lf 12147925139) (lf 125357748158536) (lf 12147925139) (lf 12147925139)) (lf 12148056213) (lf 14430150867) (lf 17114833147)) (node (lf 3394471143134332141580) (lf 4362592315) (lf 14967070875) (lf 3195173))) (node (node (node (lf 2483101701) (lf 125353990062096) (lf 2483101701) (lf 2483101701)) (lf 95668720124038) (lf 118211393151111) (lf 7449665575)) (node (node (lf 9731956871) (lf 105565196386356) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 6376005711) (lf 1071986469257216176)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 1581225) (lf 972894631594852500) (lf 69827176546398)) (node (lf 999903581619568790) (lf 1581121) (lf 53332690001999) (lf 3277117))) (node (node (node (lf 4764803079) (lf 125354795368476) (lf 4764803079) (lf 4764803079)) (lf 876589) (lf 119311039013063) (lf 66527500509225)) (node (node (lf 6493974569610265067656) (lf 116561118134336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14966972559) (lf 2056439)) (node (node (lf 1319061) (lf 16643981419) (lf 1319061) (lf 1319061)) (lf 12550824091) (lf 8191327264458147414166) (lf 3260675)) (node (lf 1581217) (lf 1597507) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 876623) (lf 1941739)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 123709085556937) (lf 16980549845)) (node (lf 14698373275) (lf 103916399665309) (lf 136904298930389) (lf 3293461)) (node (lf 1368227) (lf 46734412128261) (lf 53332622835744) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 1630279) (lf 130307497435301)) (node (node (lf 9887797121271134789636) (lf 11274838056) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 5167947789) (lf 17114718415)) (node (node (lf 117110136283283) (lf 16913072200) (lf 117110136283283) (lf 117110136283283)) (lf 4228276247) (lf 14430134419) (lf 17114816699)) (node (lf 103914654638229) (lf 69823350956079) (lf 53332555817045) (lf 3326245))) (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 44535120453701) (lf 60480119423014)) (node (node (lf 113811198713999) (lf 116560312827956) (lf 113811198713999) (lf 113811198713999)) (lf 16040452239) (lf 5302181903) (lf 1007715)) (node (node (lf 1237139) (lf 139652339056726) (lf 1237139) (lf 1237139)) (lf 136352328220840) (lf 1098997070629994644) (lf 572024230268092478)) (node (lf 35736342732817) (lf 35738221944865) (lf 69825364418639) (lf 3309887))) (node (node (node (lf 10134560903) (lf 16912711708) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 8560262142083443769540) (lf 15638241449)) (node (node (lf 7674638256168252850312) (lf 12885778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 53331750412305) (lf 2056419)) (node (node (lf 1777801) (lf 17046683755) (lf 1777801) (lf 1777801)) (lf 35738222026805) (lf 9076798001593970114710) (lf 3350935)) (node (lf 10805813393) (lf 811075) (lf 14967038159) (lf 3178833))) (node (node (node (lf 9731907719) (lf 14362632278) (lf 9731907719) (lf 9731907719)) (lf 7315234853) (lf 1695949) (lf 1941613)) (node (node (lf 1220629) (lf 1925187) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 123709085556881) (lf 16443416757)) (node (lf 15944730714125) (lf 139101174472885) (lf 16711885013) (lf 3277079)) (node (lf 29140078370853) (lf 97926681115943859833552900) (lf 123709958062240) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 3154452519) (lf 5839069255) (lf 9003056068993060733092)) (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 15906513101) (lf 1144045712696787118)) (node (node (lf 12147925125) (lf 125358553464916) (lf 12147925125) (lf 12147925125)) (lf 4161159190) (lf 51132995510293) (lf 139105000063164)) (node (lf 846764701413228684) (lf 12953575611) (lf 53332555767837) (lf 3260715))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 468400752277372936) (lf 44535120437257) (lf 7047258185)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941189333009) (lf 14027448519) (lf 811059)) (node (node (lf 14429642887) (lf 136354475212896) (lf 14429642887) (lf 14429642887)) (lf 4228341787) (lf 51682885648454) (lf 1148555359906676926)) (node (lf 1297071879269613584) (lf 292768064666468384) (lf 140202833862875) (lf 3260741))) (node (node (node (lf 13355901063) (lf 12080021539) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 12953460905) (lf 12396644407632502292552) (lf 1859763)) (node (node (lf 1270064576834273307) (lf 17047715966) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 35738221977629) (lf 14564384981) (lf 3178765)) (node (lf 15100813457) (lf 1859779) (lf 1843297) (lf 3178845))) (node (node (node (lf 13490004103) (lf 15302156388) (lf 13490004103) (lf 13490004103)) (lf 12685025453) (lf 1695939) (lf 15906676909)) (node (node (lf 29139004465157) (lf 16644595832) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 14027399313) (lf 2039929)) (node (lf 33537319477269) (lf 103915996946589) (lf 9150593986187843240136) (lf 3244315)) (node (lf 55528088969221) (lf 125908377215173) (lf 1859683) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 88255274414894044026257412) (lf 125907840311429) (lf 55531981545509)) (node (node (lf 11342585993) (lf 16644333688) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 10182981046450943836164) (lf 116561655005256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12685058213) (lf 5704933395) (lf 8523833403)) (node (lf 51131384569869) (lf 9298023808194401697964) (lf 6376087635) (lf 3211553))) (node (node (node (lf 873787397950718084) (lf 116557896908816) (lf 873787397950718084) (lf 873787397950718084)) (lf 385063) (lf 98530627489893313900199942) (lf 7449894983)) (node (node (lf 918828891648401540) (lf 136350717116456) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 1062963875027648652) (lf 15638077617)) (node (node (lf 117110136348821) (lf 139652204838996) (lf 117110136348821) (lf 117110136348821)) (lf 16711688373) (lf 50583239688212) (lf 69827243663423)) (node (lf 14966841499) (lf 17114325179) (lf 1826911) (lf 3244337))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 468418346611146760) (lf 66527500738633)) (node (node (lf 2951695242168969052172) (lf 12885450816) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416572945) (lf 16040714439) (lf 2007267)) (node (node (lf 1319063) (lf 136354743648356) (lf 1319063) (lf 1319063)) (lf 12685107355) (lf 135804250415303) (lf 3195139)) (node (lf 12953329821) (lf 12953559217) (lf 140202833862863) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 1335363) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 876621) (lf 909419)) (node (node (lf 3025491222364862709779) (lf 14362001475) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 434227) (lf 15101206735) (lf 16712114389)) (node (lf 120409073885339) (lf 106115557187765) (lf 14564384969) (lf 3178773)) (node (lf 417827) (lf 46734143692805) (lf 53332622934096) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3277179) (lf 286727) (lf 286727)) (lf 125906229502117) (lf 8412634141899923931268) (lf 486445941139456036)) (node (node (lf 7379454313395251101828) (lf 17046986878) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 7315529805) (lf 8523735087)) (node (node (lf 14295408787) (lf 13422649416) (lf 14295408787) (lf 14295408787)) (lf 16443154581) (lf 14698586323) (lf 16980599003)) (node (lf 103914654638235) (lf 69823350956091) (lf 14698569883) (lf 3227941))) (node (node (node (lf 4630585349) (lf 15771762704) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 927851487757353094) (lf 60480119652422)) (node (node (lf 96216999387271) (lf 12080144436) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 7449747535) (lf 130857723101360)) (node (node (lf 5838659603) (lf 15772336214) (lf 5838659603) (lf 5838659603)) (lf 16711688361) (lf 1098997070630109332) (lf 69827176546366)) (node (lf 999903581619536014) (lf 35738356260913) (lf 69825498701911) (lf 3309885))) (node (node (node (lf 2617434119) (lf 10469859356) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 128107668906183) (lf 13282196222757233557544)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702697) (lf 16040714383) (lf 2023651)) (node (node (lf 1220745) (lf 16644923512) (lf 1220745) (lf 1220745)) (lf 16845856923) (lf 9076798002144061571222) (lf 3293443)) (node (lf 1843361) (lf 565315) (lf 14967070935) (lf 3260747))) (node (node (node (lf 9740061023700435124228) (lf 14227767331) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 745539) (lf 1958123)) (node (node (lf 12013756563) (lf 15301640259) (lf 12013756563) (lf 12013756563)) (lf 417811) (lf 14027432137) (lf 16980549813)) (node (lf 981886983818403986) (lf 139100906021045) (lf 15101272277) (lf 3326229)) (node (lf 1466531) (lf 55531042021381) (lf 53332488618016) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 8412526037914533249156) (lf 47834058006599) (lf 9003074085041039229124)) (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 7315628109) (lf 17114718383)) (node (node (lf 10537312389) (lf 139651399532616) (lf 10537312389) (lf 10537312389)) (lf 3422871575) (lf 14698569875) (lf 139105000128748)) (node (lf 6936696433977169445004) (lf 8523341883) (lf 53332555816989) (lf 3162411))) (node (node (node (lf 9463472261) (lf 10469269532) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 57729259987013) (lf 60479716769830)) (node (node (lf 11745222791) (lf 117659824472116) (lf 11745222791) (lf 11745222791)) (lf 8781505959783715618958) (lf 7449862223) (lf 1007699)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 1761367) (lf 1148555360443678942)) (node (lf 53328528777233) (lf 292768064666468384) (lf 12913288357932669026382) (lf 3350935))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 15772155968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 53331750395977) (lf 2056403)) (node (node (lf 972865490509791368) (lf 17047576702) (lf 972865490509791368) (lf 972865490509791368)) (lf 35738222026781) (lf 123709622509781) (lf 3178761)) (node (lf 12953329821) (lf 1614019) (lf 17114587351) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 15033172003) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 1679555) (lf 1639370194860736556)) (node (node (lf 29139004465171) (lf 1597547) (lf 29139004465171) (lf 29139004465171)) (lf 837768498751226002) (lf 14027432081) (lf 17114800375)) (node (lf 33537051025429) (lf 106115557073053) (lf 15101272265) (lf 3293463)) (node (lf 55528357437477) (lf 117111747322053) (lf 123709957996704) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 47833655336967) (lf 9003074083391570215076)) (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 4228243471) (lf 14027432077) (lf 16040960233)) (node (node (lf 14295408773) (lf 14227955796) (lf 14295408773) (lf 14295408773)) (lf 3355754518) (lf 50583239802948) (lf 1139548161054703804)) (node (lf 846764701413179532) (lf 140200686117051) (lf 53332555702301) (lf 3309867))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 468400752277356552) (lf 468418346611163204) (lf 7047258153)) (node (node (lf 1187857) (lf 15772057652) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 14966989007) (lf 679987)) (node (node (lf 14429642899) (lf 16913268832) (lf 14429642899) (lf 14429642899)) (lf 8254906427) (lf 51682885648406) (lf 1148553160883421374)) (node (lf 1297089471455658000) (lf 35738289045536) (lf 15101321435) (lf 3293509))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (lf 11879653521) (lf 12396576851988690042896) (lf 1728691)) (node (lf 1270064576834265106) (lf 35738221912093) (lf 123709622509769) (lf 3244301)) (node (lf 15101075617) (lf 1613893) (lf 53332690051153) (lf 3244381))) (node (node (node (lf 9731907717) (lf 1925155) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 1794255) (lf 16980484301)) (node (node (lf 46731190509573) (lf 2064451) (lf 46731190509573) (lf 46731190509573)) (lf 32988906012708) (lf 15101206673) (lf 16712130777)) (node (lf 51129505521685) (lf 139100905971885) (lf 1794139) (lf 3277083)) (node (lf 55528894341157) (lf 117111478853765) (lf 827491) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3162491) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 125908377182341) (lf 57731139018789)) (node (node (lf 13490069641) (lf 2064419) (lf 13490069641) (lf 13490069641)) (lf 12684992653) (lf 1679437) (lf 130307497500845)) (node (node (lf 10182981059645083369476) (lf 117661166649416) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12685058197) (lf 6107619411) (lf 8255135803)) (node (lf 2213753419977885646860) (lf 9298023808194401632412) (lf 8255168603) (lf 3244321))) (node (node (node (lf 1089541) (lf 117657408552976) (lf 1089541) (lf 1089541)) (lf 319495) (lf 118211393167559) (lf 7449894951)) (node (node (lf 918828892453707908) (lf 16912810024) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 1695823) (lf 130857723298000)) (node (node (lf 117110136283269) (lf 123159664394326) (lf 117110136283269) (lf 117110136283269)) (lf 1482921) (lf 117112149942421) (lf 69827243532351)) (node (lf 855771900466610318) (lf 17114325167) (lf 53332690034775) (lf 3178813))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 128106595147973) (lf 66527500738601)) (node (node (lf 2951695242168969035784) (lf 13087801408) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11215841098488869093392) (lf 13893165199) (lf 2007251)) (node (node (lf 1237129) (lf 16913301604) (lf 1237129) (lf 1237129)) (lf 16845873339) (lf 135804653068487) (lf 3227907)) (node (lf 15100813469) (lf 12953460897) (lf 15101321423) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 1597603) (lf 22541129293829) (lf 22541129293829)) (lf 1417261) (lf 647235) (lf 876643)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 123709085573265) (lf 16712114357)) (node (lf 12550627475) (lf 106115557187741) (lf 16711885015) (lf 3227925)) (node (lf 811043) (lf 55530236715013) (lf 436900847076114464) (lf 3277151)))) (node (node (node (node (lf 548871) (lf 3309947) (lf 548871) (lf 548871)) (lf 125906229436549) (lf 8412670170696942895236) (lf 468429893160960036)) (node (node (lf 24740957921293) (lf 98967321215016) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 6241755205) (lf 69826438094895)) (node (node (lf 99516339626131) (lf 15772221512) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14295916691) (lf 16980598971)) (node (lf 103914386186381) (lf 4362592303) (lf 16846119067) (lf 3260709))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 963883583311200390) (lf 60480119652390)) (node (node (lf 11745239183) (lf 13087703092) (lf 11745239183) (lf 11745239183)) (lf 12819226767) (lf 6375989319) (lf 130857454665904)) (node (node (lf 5838659591) (lf 136353804124246) (lf 5838659591) (lf 5838659591)) (lf 2040001) (lf 9002984002601856041108) (lf 69827176415294)) (node (lf 999903581216882830) (lf 35738356260897) (lf 69825498701903) (lf 3326269))) (node (node (node (lf 4764917767) (lf 15771861020) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 119311039013061) (lf 16712016101)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460911) (lf 1712209) (lf 2023635)) (node (node (lf 1777813) (lf 2064491) (lf 1777813) (lf 1777813)) (lf 9224227824150620029082) (lf 9076770979996205891734) (lf 3318163)) (node (lf 12953329809) (lf 581699) (lf 17114587355) (lf 3293515))) (node (node (node (lf 9740205138888510980100) (lf 14228414548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094009381) (lf 876635) (lf 1925347)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 114912724066449) (lf 16443547861)) (node (lf 1286173) (lf 139100906021021) (lf 136903762026697) (lf 3211543)) (node (lf 1859747) (lf 97926090784102505085681668) (lf 123709958062288) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 5302198343) (lf 9003074085041039229092)) (node (node (lf 95118293082253) (lf 109962437656616) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 6241755149) (lf 16040714415)) (node (node (lf 12147990677) (lf 117661971955796) (lf 12147990677) (lf 12147990677)) (lf 4228177943) (lf 8043744303020015894674) (lf 1139548161054703804)) (node (lf 720662262378037388) (lf 8523341871) (lf 51133398294557) (lf 3195179))) (node (node (node (lf 13221568645) (lf 10940022812) (lf 13221568645) (lf 13221568645)) (lf 468400752277372964) (lf 40136939708425) (lf 1908841)) (node (node (lf 13892706439) (lf 123157382692916) (lf 13892706439) (lf 13892706439)) (lf 1450033) (lf 6375989263) (lf 1007667)) (node (node (lf 1237127) (lf 15033262176) (lf 1237127) (lf 1237127)) (lf 4094124083) (lf 52232641470487) (lf 1148555360443678910)) (node (lf 53330676293661) (lf 35738289143856) (lf 12913288357382577635406) (lf 3178821))) (node (node (node (lf 11208351879) (lf 11274616867) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 8560226109437932765320) (lf 16712016073)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 53331750395921) (lf 2056371)) (node (node (lf 1269787) (lf 16913465464) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 119311441764553) (lf 3211529)) (node (lf 15100813469) (lf 1630403) (lf 17114587343) (lf 3293521))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 1794253) (lf 16980484325)) (node (node (lf 46731190509587) (lf 1925315) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 15101206729) (lf 16712130775)) (node (lf 51129237069845) (lf 139101174472877) (lf 16711950553) (lf 3326231)) (node (lf 29139809902597) (lf 125907840344261) (lf 1013431976446263456) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 2751782919) (lf 4899528711) (lf 9003074085041038983332)) (node (node (lf 112710479093893) (lf 125355600674856) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 15906480325) (lf 16040960209)) (node (node (lf 14295670933) (lf 15772319828) (lf 14295670933) (lf 14295670933)) (lf 4161060886) (lf 50583239802900) (lf 139104597409980)) (node (lf 12819112091) (lf 12953575599) (lf 51132995575837) (lf 3326251))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 11879653541) (lf 360328107062231048) (lf 8121032777)) (node (node (lf 26940249612297) (lf 136351522422836) (lf 26940249612297) (lf 26940249612297)) (lf 35737416605737) (lf 16040730831) (lf 67076786634802)) (node (node (lf 14429642887) (lf 139653010145376) (lf 14429642887) (lf 14429642887)) (lf 4501284810151336230938) (lf 47834259308566) (lf 9408965512754617893054)) (node (lf 1297089473536073756) (lf 35738154827808) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 647245) (lf 1117020815994978472)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 12953460881) (lf 12396644407632502292496) (lf 9224480056518695862450)) (node (lf 10537361555) (lf 33538661785629) (lf 136904298930391) (lf 3293453)) (node (lf 1335331) (lf 46734412161093) (lf 53332690051105) (lf 3277149))) (node (node (node (lf 110510650499205) (lf 1335403) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 1925327) (lf 16980484269)) (node (node (lf 46732801187861) (lf 2064579) (lf 46732801187861) (lf 46732801187861)) (lf 32988906012692) (lf 1728595) (lf 1121531563521933528)) (node (lf 51131384602653) (lf 139100905971869) (lf 6376104027) (lf 3293467)) (node (lf 55528894275589) (lf 125907571875973) (lf 1053967672365564066) (lf 3260783))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (lf 125905692598437) (lf 8412670172896167502018) (lf 59930162274341)) (node (node (lf 110512261177481) (lf 2064547) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 5436448837) (lf 1957999)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (lf 16443220149) (lf 5839151123) (lf 13946306040904549089338)) (node (lf 3394345040695296950284) (lf 1564735) (lf 4501428942933745877018) (lf 3178789))) (node (node (node (lf 1409359877) (lf 123154966773776) (lf 1409359877) (lf 1409359877)) (lf 92370185240710) (lf 118210990497927) (lf 6644359207)) (node (node (lf 1216014783430647814) (lf 139649252048936) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040468655) (lf 5436465223) (lf 130857723297968)) (node (node (lf 7822230220957683957892) (lf 125358687682646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 2039989) (lf 1098997070630109380) (lf 69826438225983)) (node (lf 999887088542466190) (lf 1144019871287689390) (lf 69825498701915) (lf 3244349))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 79724190736521) (lf 109964048269376) (lf 79724190736521) (lf 79724190736521)) (lf 11215908654132681342992) (lf 16040845519) (lf 2007219)) (node (node (lf 1777815) (lf 139653278580836) (lf 1777815) (lf 1777815)) (lf 12819325083) (lf 9076798002144061571270) (lf 3252619)) (node (lf 1319057) (lf 869299194305052832) (lf 17114603743) (lf 3195211))) (node (node (node (lf 40134925950981) (lf 13422362659) (lf 40134925950981) (lf 40134925950981)) (lf 3288703013) (lf 745551) (lf 1007723)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 14027448465) (lf 16980549861)) (node (lf 14698111123) (lf 139101174472891) (lf 123709622493385) (lf 3277077)) (node (lf 1351843) (lf 55531042086981) (lf 53332622934048) (lf 3293535)))) (node (node (node (node (lf 548883) (lf 3342715) (lf 548883) (lf 548883)) (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 486445941139210276)) (node (node (lf 9887797121270329483268) (lf 105564391079976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 7315497029) (lf 13503584176538449985582)) (node (node (lf 117108525670547) (lf 136352864600136) (lf 117108525670547) (lf 117108525670547)) (lf 9002857884217955877012) (lf 14698602707) (lf 17114816731)) (node (lf 88521223348365) (lf 8523358271) (lf 1126021967331868826) (lf 3309861))) (node (node (node (lf 4630683653) (lf 16912613392) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 1646665) (lf 57181181886502)) (node (node (lf 13892722831) (lf 109963242962996) (lf 13892722831) (lf 13892722831)) (lf 16040583343) (lf 7449731143) (lf 129757943038128)) (node (node (lf 1252047976952643590) (lf 16913186902) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 2039977) (lf 1098995421161226388) (lf 69826371108926)) (node (lf 1318945) (lf 35738356162593) (lf 69825364451415) (lf 3244351))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 114912455598217) (lf 15638241481)) (node (node (lf 7674638256168252850316) (lf 125357211287616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702673) (lf 53331750412361) (lf 2023603)) (node (node (lf 1777825) (lf 2064619) (lf 1777825) (lf 1777825)) (lf 1548349) (lf 9076798002144061472918) (lf 3326211)) (node (lf 15101075617) (lf 680003) (lf 140202699579599) (lf 3342667))) (node (node (node (lf 9740205152082650513412) (lf 14362001443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3020201997) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 876611) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 15101206733) (lf 16443547829)) (node (lf 18143888236565) (lf 106115557138605) (lf 14564368585) (lf 3227927)) (node (lf 1351717) (lf 97926681079912863791333380) (lf 1013431976446263456) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 43435608825863) (lf 8707908163813707907236)) (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 14027432133) (lf 140203773255855)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (lf 4161159206) (lf 1744981) (lf 139105000128700)) (node (lf 846764701413228692) (lf 11732696719620923932718) (lf 53332555767885) (lf 3244331))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 468396903785332744) (lf 44535120453641) (lf 8121032805)) (node (node (lf 13892968591) (lf 125356405981236) (lf 13892968591) (lf 13892968591)) (lf 35737416622121) (lf 7449731087) (lf 811091)) (node (node (lf 1761431) (lf 15772418144) (lf 1761431) (lf 1761431)) (lf 8254890043) (lf 52232641372183) (lf 1148555360443547838)) (node (lf 53330676293649) (lf 35738289143840) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 8560262138234951729288) (lf 16712016041)) (node (node (lf 1543675923) (lf 16913006656) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 53331750363153) (lf 1859795)) (node (node (lf 1270064574820999186) (lf 139654620758136) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738221977645) (lf 136903762043093) (lf 3326217)) (node (lf 12953329809) (lf 1728707) (lf 9371954918371161194702) (lf 3342673))) (node (node (node (lf 11342520455) (lf 15301640227) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 1925325) (lf 15906676941)) (node (node (lf 46732801122323) (lf 16643981379) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 123709085524113) (lf 17114783959)) (node (lf 51131384569883) (lf 139101174472861) (lf 16711885001) (lf 3162395)) (node (lf 55528894308389) (lf 112713432342661) (lf 123709555343520) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 335911) (lf 5839118407) (lf 7449944135)) (node (node (lf 112711552966797) (lf 11275165736) (lf 112711552966797) (lf 112711552966797)) (lf 7449468943) (lf 13758931085) (lf 16040960177)) (node (node (lf 99516339626117) (lf 136353669906516) (lf 99516339626117) (lf 99516339626117)) (lf 34088216215574) (lf 46734747664404) (lf 2089087)) (node (lf 12819062927) (lf 140200686117039) (lf 12839366271999406604316) (lf 3178801))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 15637749925) (lf 468414498119122952) (lf 8121032745)) (node (node (lf 2951623176328392572936) (lf 16912908340) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941055115281) (lf 14027448463) (lf 2023669)) (node (node (lf 10134659209) (lf 15301697636) (lf 10134659209) (lf 10134659209)) (lf 12819341499) (lf 51682885550102) (lf 3162371)) (node (lf 1319069) (lf 12953575613) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 630851) (lf 1925227)) (node (node (lf 3422740499) (lf 14227767363) (lf 3422740499) (lf 3422740499)) (lf 7084346957107568115856) (lf 123709085573321) (lf 16980582645)) (node (lf 12550643867) (lf 11658630518499585654812) (lf 15101272279) (lf 3211535)) (node (lf 303139) (lf 55530505183301) (lf 53332689952801) (lf 3293533))) (node (node (node (lf 11342520453) (lf 1925283) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 1794243) (lf 15906480301)) (node (node (lf 46732801122309) (lf 17046683715) (lf 46732801122309) (lf 46732801122309)) (lf 29140413874196) (lf 5839167571) (lf 2056315)) (node (lf 51129237020685) (lf 139100905906333) (lf 6241869907) (lf 3326235)) (node (lf 88253503491431971867082756) (lf 125908377247941) (lf 1876069) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14e2383c6670e0d 0x16a429c495b8832 0x13fc29d495d883e 0xe6c1cf826292bf) (w 0xe7e359872c8737 0x1c624b0c49f0145 0xc6a38cc71d0d82 0x14fa38ec62f0d72)) (q (w 0x1b0c30e49638832 0x86418b46178c2e 0x1e5c100824f072a 0x1d143a087470f0e) (w 0x1cca30ec0110e7e 0x102a361c6cd0da6 0x149c2958675007a 0x142c374870b0e26))) (q (q (w 0x259e35a831892cb 0x25a62e285bb0905 0x14a24b5c6bb0a75 0x14aa294c5310d8a) (w 0x1ba438985318da6 0x25be171831892db 0x1ba44b8c7090e25 0x25d627f851c92e7)) (q (w 0x4dc4bbc6f70a95 0x574086819292f3 0x4c409a802292f7 0x1524366854e92fb) (w 0x25fe2de84250a93 0x260609283fb0a59 0x260e46a832f111d 0x23044b8c6df12e1)))) (q (q (q (w 0x22da4c2c8bd117e 0x24624c3c8bf0cea 0x1c4a4c4c9210cea 0x73c46b498b8d92) (w 0xc84447498d9276 0x98a4c8c325131f 0x18aa1ccc399073a 0x15b445849938bf6)) (q (w 0x240a4cac8bd115e 0x247a4cbc5710aee 0x265e4cb890f0ade 0x26662bb8575120d) (w 0x266449c8573121d 0x267638487169337 0x14e24cfc11d0a55 0xcb44c149a189fe))) (q (q (w 0x269633a89729347 0x232446b88d9119e 0x22944d2889c934f 0x1f1a4d2c897114e) (w 0xca445149a99012 0x6924c1c9831346 0x15ac44d49ab8742 0x1bac4ce49ad912e)) (q (w 0x1bf24d8c371135f 0xc9c45149b38dc6 0x98a4dbc325136b 0x15bc48b49b9874a) (w 0x15ac48149bb920e 0x24924ddc9bb0ae6 0x24124dec9070ac6 0x26f64de855f0ae6))))) (q (q (q (q (w 0x184a4dfc6b70c19 0x15bc46449c18cea 0x194c30949c3918e 0x271e2e0854a938b) (w 0x272629c86b30e51 0x149a4d5c1c91355 0x15cc46649cb87e6 0xcbc45e49cd918e)) (q (w 0x1c524e7c9b7111a 0x109c2a749d18e12 0x267a2a7c6f70ba6 0x109c2a4499f8de2) (w 0x27561c7872c93a7 0x24ca4ebc5bf13a5 0x6fc0d249d98c6e 0x20e408e884293b7))) (q (q (w 0x277e3b6812e93bb 0x278645785771179 0x278e41d8329106d 0xa5e14d8297062d) (w 0x69a4f2c3f30a51 0x13d42fb49e7837e 0x27ae17182fe93d3 0x27b637986f51261)) (q (w 0x1b9637286df117d 0x247a4f7c5d30a91 0x1c624f8c8bd023a 0x1d343b949f38cea) (w 0x1b7c374891e8e9b 0x22a4194888c8ee7 0x1ba445849f59322 0x230408e892293ef)))) (q (q (q (w 0x27de37589f693f3 0x11bc3cd87e90f99 0x1a4c13149fb849e 0xd9c1ba866b13fb) (w 0x12c425b89c893ff 0x27262138022896f 0x1c5a500c6e90e2d 0x1e72501c6eb06e2)) (q (w 0x15323cec24f0ea2 0x14242954a058d8a 0x282635c860c940f 0x282e1be86eb0e2d) (w 0x22ca4bcc5d312f1 0x54a506c899064a 0x200c3b74a0f837e 0x45408b88b08edf))) (q (q (w 0x1ba429549dd93ba 0x115c24b84589423 0x1dd63a887749427 0x23e644188f90045) (w 0x1c6250ac6c50e2d 0x109c2a64a178cf6 0x22d40ed88a89433 0x27261ea89c89437)) (q (w 0x287648b81db1191 0x287e0ea81d31199 0x147a510c6710e31 0x16dc4e94a2389fe) (w 0x289e0ea8152944b 0x1cb2514c5c10a91 0x19d43524a2b8e02 0x28be385858e945b)))))) (q (q (q (q (q (w 0x93a518c6bb0a3d 0x171c2fa479b8f36 0x130c34c4a338396 0x21c4472897c946b) (w 0xd6417e497d826e 0xc0251cc2e3146f 0xb8c17e4a3b83ee 0x28fe0428152947b)) (q (w 0x22c2520c1af0779 0x168c4ea4a43864e 0x291e1c78316948b 0x13042ebc5890bad) (w 0x1862524c1ab034a 0x13ac22d4a4b87f2 0x293e35d82fc949b 0x14e2528c387062d))) (q (q (w 0x26a43fc4a538b56 0x1ad44ea4a5588de 0xef252bc5ab148e 0x6dc2f44a5986b2) (w 0x2976384873294b7 0x1e5c52fc8030e89 0xdec1314a618022 0x297c3e44a6386d6)) (q (w 0x8da52fc46f0022 0xb8c17d4a658062 0x29a640187c894cf 0x294a535c3e10a35) (w 0x5842c74a6d89fe 0x29c6171831694df 0x29ce1b6837f04c5 0x7dc3064a758336)))) (q (q (q (w 0x69c1a383a694ef 0x1d443a74a798356 0x1d4617780ee8e9f 0x10f253dc0f10a45) (w 0x1adc3044a7d80be 0x9fc1314a7f8a36 0x2a0e37f872c9503 0x29c2542c1f70469)) (q (w 0x3f428e4a87871e 0x70c1e34a898b32 0x2a3635a83169517 0x2a3e0fb86470c19) (w 0x2a4646783e1118d 0x1a92549c34f078d 0x98a13ec6ad04fa 0xb845234a958e22))) (q (q (w 0xf1c1a782fa952f 0x2a6e2e5854a9533 0x1d163a387450021 0x184a3a3c6bb0a39) (w 0xf842914a9d8dc2 0x1d1e3a382fe953f 0x10fa550c15f0351 0x4a418e4aa387c2)) (q (w 0x22bc1f088b6954b 0x2986530824e954f 0x93a554c4d70bd5 0x1ae418b47978f2e) (w 0x1f263e4846e9557 0x98a1b1c36304c5 0x29ba1bcc37906d2 0x1852556c70f0b9a))))) (q (q (q (q (w 0x3ac1794aaf8cea 0xbce049819a81d7 0x1cb2558c6830c29 0x165c28d4ab38d6a) (w 0x1d0439f8010956b 0x1d062cc851c8e7f 0x16642f34ab790a2 0x2a563378a949573)) (q (w 0x1cd255dc3db0a35 0x13fc29e4abd8e12 0x2b065438922957f 0x14f2561c2e30635) (w 0x5740cb4ac58d76 0x1dde4038776958f 0x296a564c5a312ed 0x10142944a5b89ae))) (q (q (w 0x22642d588a69597 0x2b3e0ae80ee959b 0x1bf2568c07b0195 0x20c0684ad38aca) (w 0x2b5e0b0819695ab 0xc6a56cc15d0349 0x3f417e4adb8252 0x2b7e16183bc95bb)) (q (w 0x16d423789a90fc5 0xe0e1a183828b6b 0x179a4d4c1290a79 0x71c0684ae1836a) (w 0xd8e1b7836295c7 0x26ca56ac2db15a9 0x171c39949b38ae2 0x2b9e0f7830095cb)))) (q (q (q (w 0x116a574c5c10bdd 0x14242964aeb8102 0xbfc35c860a95db 0x1ab424c86a695df) (w 0x18ac358873095e3 0x14f435b862a8e63 0x2bd605680d095e7 0x2bde2ad84f508a5)) (q (w 0xd8a57cc3ff0a4d 0x98a1b1c371129e 0x1cda1b2c36506e6 0x1a2c4fd4afb8b8e) (w 0x1adc3174afd8d12 0x2c0627a845a95ff 0x25a2581c4e90bed 0x147a4b4c8ad1176))) (q (q (w 0x2c1621784ff154e 0x17d2583c4e30be9 0x240a584c4e30b7a 0x46c2954b0b8caa) (w 0x2c3e57f853c961b 0x114a588c15f0699 0x57c0cb4b1387b6 0x2c5e33a8714962b)) (q (w 0x14b258cc4190a79 0xf6c2214b1b823a 0x1bc42848b1a963b 0x2c8624c85f6963f) (w 0x15223a7c74f0021 0x16fc2a44b238b6e 0x2c9e0348442964b 0x25da594c5fb0c59))))))) (q (q (q (q (q (q (w 0xdc0cd4b2b8b7e 0x2cbe2fd862e965b 0x2a5439a4b318832 0xdd41b382629667) (w 0x2cde01a852c966b 0x1cec39b86931529 0x11bc53487b69673 0x1b4430d4a6987de)) (q (w 0x1cda59ec7131677 0x2cfe54a82630746 0x1ce639c86c90e75 0x1cee48883e11289) (w 0x2d0601b82810421 0x2d024b0c03912c1 0x7a41134b4183ce 0x1a663358698844f))) (q (q (w 0x10aa216c3d50859 0xf642fe442b87aa 0x101e1e984068bfb 0x103a28ac3d70a29) (w 0xf4c204440f87a6 0x102e1e9840a8813 0x25fa206c3d30819 0x7a4114497f8ab6)) (q (w 0x8460f382108453 0x84a107c1e7041d 0x79c10a421383ce 0x28d63358a34842b) (w 0x2c7a075c34901d5 0x198433943498ab2 0xfc61e583f08ce7 0x108a1f7c3cb07dd)))) (q (q (q (w 0x77c0ff4423879a 0x1a3e331868e83ff 0x8021f6c3cb07d9 0x77c101420183be) (w 0x275e2ad89d68407 0x292a2a7c13d0a9d 0x1b9c5584a4b8dda 0x2c6e3788b1a9563)) (q (w 0x268a58fc6391661 0x1b9c59e49a38df2 0x259623f89649663 0x2bf225bc5b1096d) (w 0x77c30e4afd8cc6 0x1d2e3a580108c3b 0x423a1c7430021 0x1e4c12740118e92))) (q (q (w 0x1e4e3ca824e8e93 0x11ba127c799049d 0x1f1c23747958f8a 0x1f163e5846e8f33) (w 0x11ba3e3c7cd08dd 0x202c383446f8f9e 0x1f3640787068f97 0x1c1a3e7c80d0e0d)) (q (w 0x201c3fb4707900a 0x1d2640387488fef 0x1c1a3cac8070f29 0x20243c44707900e) (w 0x1d0e40487428f13 0x1e623c9c8090f25 0x200c3b247999012 0x1e2e401878a8ecb))))) (q (q (q (q (w 0x1e323dbc8030f6d 0x1ffc3fe478d8ffe 0x1ee63ff87b88ffb 0x93a008c7ff0021) (w 0x1ffc3e2424f8ffe 0x1d763f4875c8f8b 0x1df23b4c7e90ed1 0x1fa43dd477d8fd2)) (q (w 0x1f063f487c08f77 0x1f7a3eac7e90fa9 0x1fa43f347df8fd2 0x1d2e3f4874a8fcf) (w 0x1e423e3c7e90f8d 0x1ecc3bf47918f66 0x1d5e3d987568eff 0x1eb23b5c7b30ed5))) (q (q (w 0x23d401147ad8f66 0x11e623c80228f67 0x8a1ebc3d70045 0x23cc01143d387a6) (w 0xf261e480228fd3 0x8a1eac3d50045 0x11cc01143d987b2 0x11fe23f802288e7)) (q (w 0x8a3ffc8930045 0x2374011480391da 0x201e4708022900b 0x8a404c8c50045) (w 0x2404011480b91fa 0x203e4728022901b 0x8a449c8e90045 0x207c01148ad915a)))) (q (q (q (w 0x8e41f8022903f 0x120a010c0210905 0x5c241483f90ca 0x7600e8482802f) (w 0x1eca241c87f107d 0x7b42fe47b390fe 0x3ae0f580ea8bfb 0xf223f4c87d0fd1)) (q (w 0x7b41ec43c990c6 0x1ffe42b87fe87b3 0x2012401c8791005 0x21b4403480590d2) (w 0x202642f8808900f 0x2032405c8871015 0x21c4407480d9116 0x20fe43a8892901f))) (q (q (w 0x207a432c85b1159 0x20d40114815902a 0x207e23a89648047 0x2bba43fc6b905fd) (w 0x7dc307489383ee 0x231650482fa915b 0xfec1eb48dd83ee 0x1ba429585290a1a)) (q (w 0x23961ac885091c3 0x23a632486451211 0x23b617382e514c1 0x23ce32783f908b5) (w 0x5c00e802111f1 0xff422d48f59296 0xe0247ec64f09ea 0x1c4c357870d05a6)))))) (q (q (q (q (q (w 0x194437386750e32 0x259614387169203 0x1ffa577c0fd0a3d 0x116259ec10b0236) (w 0x27ea5a1c4f50cb2 0x1834330826b091e 0x10644574b458c16 0x251c1f08912968f)) (q (w 0x2d2e27185ec9693 0x14341e94b4d8b86 0x24425a7c529133e 0x18225a8c9450c86) (w 0xf6c2974b5387b6 0xa9415680c896ab 0x140c2808a5e96af 0x2d660f7860c94bf))) (q (q (w 0x29825adca3105f9 0x1cda10dc21b0442 0x169c5154b5d8e12 0x37606e81569457) (w 0x2ca25afc6d30a99 0xbb45884b61843e 0x7840ef823496c7 0x172c2878a6e96cb)) (q (w 0x4ec0774b678e16 0x5741778b698a22 0xbac18c410d821a 0x2db6078851e96d7) (w 0x179a5b7c5910a35 0x2dce2c88b718b4e 0x2dd637b85d316b9 0x23d25bbc6f716b9)))) (q (q (q (w 0x1aec18c4b798b92 0x2df6386871696f7 0x2dfe1b0824f0f51 0x2e062e983a116ed) (w 0x18ba5b8c59316e1 0x2e162fd8b83843e 0x2e1e37581230a55 0x2e262e885cb11e9)) (q (w 0x5c00e80211011 0x2e3610e831a9717 0x254c00b801d1019 0x24c03e80d2971f) (w 0x2e461d083c680fb 0x77c0f2860b10ed 0x274e09e89d29727 0x14aa5cac0a91015))) (q (q (w 0xe42054b9781e2 0x14bc5cdc49f1733 0x2e7637881230336 0x28625cfc5550a55) (w 0xba435e4a19827a 0x2e8e2e885489743 0x23e24c0c6f11301 0x1caa5d2c13b027a)) (q (w 0x146a5d3c2910526 0x1cba5d4c3cf0796 0x2e425d5c2910526 0x1fbc3394bad8386) (w 0x9ac2458baf8f2a 0x1f1c3f94bb18cc2 0x2ebe3308bae9767 0x2a345d34bb584d6))))) (q (q (q (q (w 0x1e7a546c291051e 0x2ee61638bb78e92 0x1f425ddc02f0c1d 0xc5a3e8c4db0f2a) (w 0x8b418b4bbd8726 0x2f061358672977f 0x1ef25dec2e91779 0xf2c01783ed0e9e)) (q (w 0x2f0e332860a87db 0x298a5e2c4d7118d 0xaae0f4866b0556 0xc725e3c6b90c5d) (w 0xc5a5e4c291051e 0x17ec35e4bcb8522 0x7840ef8236979b 0x2f46026862e979f))) (q (q (w 0x2f4e149828f1651 0x297a5eac5fb0c15 0x2ea428e852307ce 0x2f66259862a97af) (w 0x12c5e84bdb895a 0x2f762e9895897a3 0x2eea5efc5fb0c11 0x298c1874bbb83f2)) (q (w 0x133c3e44be18dd6 0x1234249860e97c7 0x2e7e2848b9e97cb 0x2f9e18786d50e2d) (w 0x1fd25dac4931769 0x2fa63308bc10f3a 0x2fae33386630e51 0x1cb25f6c6b10e51)))) (q (q (q (w 0x2fc61c58bef8e06 0x253446889b112a1 0x2fd628c83ec97e7 0x2f9a5fbc4930c11) (w 0x1bc44904be78dd6 0x2fee2fd8bd097f3 0xeda5fec4f908a9 0x19c43894bff869e)) (q (w 0x17a425587289803 0x19845e14c038b5a 0x301601f83d29787 0x200a603c02d046d) (w 0x302600b8021003a 0x2fe2605c4870a35 0x221c1b14bf98dd6 0x3c40cb436386e2))) (q (q (w 0x303e1c3872c981b 0x1522602c1e71809 0x234c5c54c118b46 0x304e0f7860e9717) (w 0x3056243848b14fd 0x1822608c4111821 0x1caa60bc6610cca 0x1a4452e4c198e06)) (q (w 0x307633e89d09837 0xf5260fc6eb06f6 0xb541e34c218042 0x308e1d081c31672) (w 0x254145c67d0515 0x2d4e5a9852e984b 0x309e15b82bd0f35 0x26ba614c3910775)))))))) (q (q (q (q (q (q (q (w 0x744074c2b86fa 0x30b64958021002e 0xeea617c4d30bd5 0xd4c1db4c31871a) (w 0x30d65f889fa9867 0x1c6a61bc5010a35 0x2e242a44c398e1a 0xe6c59c4c3b974a)) (q (w 0xb341cd8b32987b 0x17ec3064b3385aa 0x310610f8236987f 0x23d2621c6c30a8d) (w 0x7341e34c458e16 0x12bc31741cd85ba 0x87c2fd863b16c2 0x138427588f4988f))) (q (q (w 0x446088852a9893 0x2ddc52e82af167d 0x19f438a4c4b983e 0x10fa626c26314c6) (w 0x746024c4f87b6 0x314e00b840a98a3 0x1f1a62ac3a51671 0x30c262bc5ad0b4e)) (q (w 0x169c3e44c31856e 0x1ad45234c598b5a 0x317626785e898b7 0xc5a5b7c50116dd) (w 0x165c6174c5f85d2 0x254c0108b8e985f 0x31860f9860c971f 0x14aa631c5d31245)))) (q (q (q (w 0x23fa632c5090aae 0x17445c54c678ba6 0x18ec5c24c698b96 0xb54166826298d7) (w 0x19bc399895298db 0x109c6104c6f8cd6 0xfdc22d4c21884a 0x1d427c845898e3)) (q (w 0x31d633685fc98e7 0x31de22c803508a1 0x114a63cc21f0469 0x2a942a44c7b80a2) (w 0x31f604b819a954b 0x33a63fc67b12e5 0x1cd2640c2cf015a 0x322641c693074a))) (q (q (w 0x1b6c1874c858152 0x1bcc37e4c879682 0x322e177830e9913 0x133c21d84ad0bd1) (w 0x323e5e983ba991b 0x237a5ecc41517b1 0x174c39e4c919752 0x325624e840a9927)) (q (w 0x17a264bc4150875 0x13c2114bdb97b6 0x2ede5db82c49933 0x326e1c68223062d) (w 0x18aa64ec2250635 0x2f6c64fc4ab094e 0x2a4049880897b7 0x1a3a650c0d101a6))))) (q (q (q (q (w 0x10ec46d4ca38ff2 0x33a652c3cd0796 0x151a653c0d10066 0x130c2154ca98b92) (w 0x34401980a49957 0x6d455c40cf819e 0x32be05280d2995b 0x1714658c4df0be9)) (q (w 0x69c15680b89967 0x13142164cb58352 0x32e6371852c996f 0x1c4a65dc5a30e59) (w 0x32fe3738cbd8cea 0x14c2154cc18e16 0x157c09b89c69987 0x331633b86ae938f))) (q (q (w 0x1822663c1330ffd 0x332e2fd8cc98ce2 0xf5a666c67d0e31 0x13042154ccf80f2) (w 0x334e2a68cd18a96 0x225266ac6f50a22 0x1ed41f74cd78c7a 0xddc41b4cd98e7e)) (q (w 0x337657f895a99b7 0x256a66fc3a50e6d 0x14242a64ce189fe 0x339626686aa99c7) (w 0x149a673c271175d 0x1bcc5ae4ce98a12 0x33b61f0860c99d7 0x17d2677c5a50bcd)))) (q (q (q (w 0x33ce2ad8cf189ea 0x14721f4c3e90a45 0xc5a2c1c57d0b06 0x147a67ac1e103c6) (w 0x2c3267bc3cb079e 0x87c18d4cf98dc6 0x33f609b854a99f7 0x1bd42c4858b0aca)) (q (w 0x10f6266843c99ff 0x2242680c0e70791 0xf3431a86571706 0x337c47f4d0387a2) (w 0xd0c1318cdf94a6 0x1b7c3898717050e 0xf3c4788863079a 0x337a682c5890b1a))) (q (q (w 0x23ea66fc3cf079a 0x341667f88e31a0a 0x1b8c2958cf91a01 0x17c2683c58b0ae2) (w 0x34144738d098396 0x294c47f4d0b8b12 0x15d468288e69a1b 0x15d46844d059a16)) (q (w 0xf3453688e71a17 0x34462d58cac9a1f 0x237a687c5891a1d 0x1bcc47f8d0f1a0e) (w 0x33fe67f88e31a0a 0x6aa682c6930e71 0x343e39c8d078562 0x238a680c11b1a01)))))) (q (q (q (q (q (w 0x14ac2ac8d1394a6 0x34561e783cd1a02 0x267a68bc3211155 0x156c2f64d198ad6) (w 0xfec2944d1b89ea 0xfe446d4d1d8242 0x348612787ca9a3f 0xe341c7838904ce)) (q (w 0x6d41db82fb077a 0x11ac477886106b2 0x190c3044d2385c6 0xf2c338867511d6) (w 0x18dc3044d2587a2 0x349a694c8eb1a4f 0x23ac693c3d10796 0x163438986710cea))) (q (q (w 0x13ec2f94d2b91f6 0x34be32188da9a5b 0xf3c0b08aef1079 0x1bac46f88ab0796) (w 0x23dc47d8d2b0dd2 0x20447e4aef99fe 0x33fe6978ca491fb 0x11941e6868f0c65)) (q (w 0x2b453a4d2b87a2 0x29d647888630126 0x34be1e783cd1351 0x414046835b0309) (w 0x1c1c3e58763049e 0x14f418886bd1a46 0x23bc43083cf079a 0x11ac1e8800f000e)))) (q (q (q (w 0x2361c4838f071a 0x5741be82f30791 0x6d40db883d103a 0x1f2c3fe8d2a8e0f) (w 0x14f418883150d7a 0xf341c6838f0712 0x34ae23583d1079e 0x5c1d280b70355)) (q (w 0x66c04d809d04c6 0x6fc0ae834f0792 0x4a441e83b702be 0x16642ee88ff0b46) (w 0x324452989a10a7a 0xf3446f8a2301e2 0xf2c1e788f110c6 0x1c245004d319a56))) (q (q (w 0x34d6322860c9a67 0x1da40478105030d 0x218461382c30eba 0x117c007800711de) (w 0x23c1928890811f 0x4161a78d32811f 0xf345294187876e 0x61c698475d879e)) (q (w 0x61e695875d11fe 0x66c19882c914e5 0x1ec53a80930192 0x20f440e815d0792) (w 0x6bc0da81b70e0e 0x1be44788863030e 0x2bbc4618d311a02 0x1014629418791f6))))) (q (q (q (q (w 0x1af41478d208e0f 0x22ac1718a7106a2 0x21841e7871f135e 0xd3c23583d111de) (w 0x23ec1dd83b704d2 0x4bc3b787968ed3 0x23bc430896f06a2 0x3452006c00f001a)) (q (w 0x34562cc88df0a12 0x2dfc68a851b011d 0xf2c4778861079e 0x22ac37588e302aa) (w 0xeec1348a8d001a 0x2e82047c8fb076e 0x2e861e883cf066e 0x25e2047c3b7011e))) (q (q (w 0x23fa68ac5090ab2 0x322047c08f0ed2 0x66c53a8a73059e 0x44c049807b11f6) (w 0x20f440e815d0792 0x218c0d781b5036e 0x2ddc47d476991e2 0xe1c1c788ff18ce)) (q (w 0x230c4738769011e 0xb8c35e408f91c6 0x29d61e883cf0ed3 0x23e4738187011d) (w 0x340429586bf138d 0x1c4a0c3c55f0a12 0x17c21e4c679a4a 0x4dc2e081530bde)))) (q (q (q (w 0x157c1e583cd0396 0xf2c1e78b6d11b6 0x5a0c3c18711be 0x17044bf85ef09d2) (w 0x32c221ec55f026e 0x10f41e44cb18b7a 0x13a4574443d91e2 0x23c4658843d0042)) (q (w 0x61e0e581870abe 0x10f61e783cd0a79 0x54a658ca2311bd 0xf3451180f114fa) (w 0x19244484a7d8796 0x17c03f843f1a57 0x5a698c3cb079a 0x23c42f984ef09c6))) (q (q (w 0xf3c1e685390b46 0x23c0c388e30396 0x1f9c3e74d3795de 0xe2418885b30d7a) (w 0x6040bd83b7071e 0xf3c2328a231922 0x237c23583d10796 0xf3c1e684658a72)) (q (w 0x190c21f47e78bb2 0x17c04488eb11b6 0x14ac0a983310dda 0x20f43f3856b169e) (w 0xf2407380ed02ba 0xf3421e81291a6e 0x238c37c83cb10c6 0x230c04781cb030e))))))) (q (q (q (q (q (q (w 0x5c1e4408f95de 0x1f9e27181878042 0xb8c69bc0fd146d 0x2c5e3738b169a73) (w 0x54c0408d3111b5 0x10fa698c3c90392 0x34ee1e583cd0c92 0xf441e581f71a69)) (q (w 0x34f6141820e9a6b 0x17c2968d3b1a3d 0x724698815301da 0x14f447581290dda) (w 0x34041e783cd1a6a 0x18aa68fc3211156 0x23fc1d087390d0e 0x192429c8a530b46))) (q (q (w 0x15bc47388e311b6 0xf3c1e6856b0ab2 0x168c2f94d3b87a2 0xf3447185790a72) (w 0x1c6269fc3cf0df2 0x20f46928d4186ee 0x157c473859911f6 0x1a440e81d71a7e)) (q (w 0x192421d843f099a 0x237c1e583cd085e 0x1c5a69fcd3b1922 0xe845ae83770d7e) (w 0x23fc41e85a30e12 0x294c2cc853911f6 0x15cc2b188e711c6 0x237c6488d3f11b6)))) (q (q (q (w 0x34ee1e783cd1a76 0x34ec69fc3291121 0x347e68f8d3e9a77 0x1bb44758d351a7d) (w 0x347c47185090a56 0x34ec19088ab1a02 0x20f42cc8c909a03 0x76c0e988e71a3f)) (q (w 0x14f44714d3f91be 0xf3c1e68129026e 0x3f40ae883c9a87 0xf2c1e7851f1a62) (w 0xf441e68b829a63 0x351e1bb87169a8b 0x350c6984d498dce 0x237c69d83211156))) (q (q (w 0x237c5b6808f1a02 0x23c1e583cf1a02 0x125c25d8186811f 0x15ac2fb85f10a52) (w 0x1f9a680c8f103b6 0x184429747e789de 0x350e1fc852c9a63 0x1ce26a5c5c70e71)) (q (w 0x1c6a6a6c6910baa 0x349446d4d4f8dd2 0x354e1ba87149aa3 0xf441e786ff0d79) (w 0x39c09083c89aab 0x2e841348b7e8243 0x355e1dd83b7151a 0x1b7c0b583430e2d))))) (q (q (q (q (w 0x12643834d598e12 0x17dc47085290b8a 0x5ac0e281210be2 0x1b4c38b87130686) (w 0x23c4431856919f2 0x54a090c3c90dbe 0x6fc1e783cd1352 0x319429488e3006a)) (q (w 0x1c1e2b8811b0dbe 0x22ac470c359076d 0xf2408d8c05061e 0x32e42848d129353) (w 0xd0c47f838f1352 0x20f40b58d59036a 0x239c08d85710e0e 0x1b7c1e783cd0242))) (q (q (w 0x3f429041218792 0x22aa383c3cb079e 0x166438389a9864e 0xcc0a94707907a) (w 0x1c5a019c1130336 0x23dc17186df1aaa 0x10fc46d4c05811e 0x54c31a805f0102)) (q (w 0x1bd42b281370dfa 0x32e608983cb079a 0x5a689c7091905 0x2af434b85fd0d02) (w 0x1c241d287130dba 0x145453688ff0de6 0x23c41e68cb911c6 0xed228ac8df0dbe)))) (q (q (q (w 0x62c28a45fd871e 0xc9c4558c0514e6 0xf2447888630e0e 0x23dc461812111be) (w 0x5a090caef011e 0x342c2fb85c50932 0x13bc00b45158aea 0x15d468585f70b8a)) (q (w 0x23c41a1816b038a 0x1c640e285148e0f 0x1c5a28ac70711e2 0x1c1c28a816b0696) (w 0x1b7c577812111ce 0x4861e4808f11ee 0x23dc090832701d5 0x23c47b832d011e))) (q (q (w 0x152c260854c81d7 0x1bd42ab854a8243 0x145636f87168983 0x3222383c1c7147d) (w 0x29d44d44aef8caa 0x2ea24d4c5150dfe 0x1d7447f4c058b32 0x1b7c2b8852a9973)) (q (w 0x237a685c0ed01ce 0xb8c1a78d0b15ba 0x57441e83271156 0xe3c1db49a99352) (w 0x1b7c2b4852a9a17 0x23dc4d480ea9ab3 0x1e84162408f811e 0x26a63208d4481d7)))))) (q (q (q (q (q (w 0xeea047c08f11f5 0x23c43f34d458586 0xd2c1a387368fcf 0x356e29c88e28697) (w 0x35762a380590a95 0x4f609e84290a91 0x10a636f86f515a5 0x1bd428485571ab9)) (q (w 0x1b7c37a86fc9abf 0x23ec36f8ad29ac3 0x72569cd030dea 0x13bc2fb4d038976) (w 0x359636f88fa9ac7 0x18526b3c57511cd 0x19ec2054d698606 0x13bc00e4d6b8cea))) (q (q (w 0x17c42fb85890976 0x239c6b6c8f10396 0x295a6b3c08f1ace 0x1bcc65c4a57843e) (w 0x19546b7c6df0dfa 0x359c56988e311f6 0x2a45714ad38aee 0x133426b881d05b6)) (q (w 0xcbc4484ae380ee 0x2b4c46d89a91acf 0x35c607882fc95a7 0x34413d83471371) (w 0x71c05480cb0356 0x133426b805f103a 0x218c1e68ca5087e 0x26e646d83cb11e2)))) (q (q (q (w 0x14e409485a30c7a 0x236c1e783cd087a 0x34361e783cd1a1a 0x350a046c08d0775) (w 0x174400e4d438dda 0x35d637489ca9ae7 0x5aa6bbc5090aaa 0x2dfa6bcc70d0b1a)) (q (w 0x2e841348599001a 0xeec1db8ba9151a 0x361c788ef10c2 0x2e8637481170a55) (w 0xedc1ac899f1155 0x237c2ac8509071e 0x14242ac8ba1107a 0x36471800d11be))) (q (q (w 0x35ee28485591741 0xf2c1e78b6d02a5 0x15242c48d729afb 0x35ce09c84271aee) (w 0x1ba46b98c6711b5 0x22ac53a86ff11f6 0x35ce47885590642 0xddc03c8d510e31)) (q (w 0x23ec69d883d02a6 0x147c69f859901e2 0xf3c6b988df1752 0x20f269fc1390796) (w 0x23ec0068d7b036a 0x345447f400d8a66 0x3669f88c3001a 0x62c6be80770661))))) (q (q (q (q (w 0x3546569808f06fa 0xf441e586e71a51 0x357452288fe9a53 0x1c5c36486ff0e12) (w 0x34a638c86711a52 0x354469486d31429 0x23dc461808f0272 0x2b8c6524a1595a6)) (q (w 0x23ac69a86431122 0xb8c6aa87130dce 0x349438c837d1156 0x20f450a856311b6) (w 0x237c47d8ba90b32 0x23dc0478d3f001a 0xe1c682400d95a6 0x20f41db8a73142b))) (q (q (w 0x14e42cc85a30bba 0xf343ae88ff1752 0xd3c1e788f110c6 0x2b8c69d88c295c7) (w 0x66c144826295c7 0x20f40df815f19be 0x14e435f85990b46 0x3c438487171752)) (q (w 0x1c643ae8a2311fe 0x23c443183cd15c6 0x238c47d83cb079e 0x1e446d4ae391ee) (w 0x20f40df8d7d14fa 0x14e42cc81290bb6 0xf345718ba9087a 0x26e253ec8e3079e)))) (q (q (q (w 0x1e403b88db1a56 0x280447d49b9826a 0x29d417e86ff069e 0x3c408e88ab05c6) (w 0x22aa500c13502a6 0x90c1db820906b2 0x18dc10b831511d6 0x224431586330c6a)) (q (w 0x1a1c04682b50586 0x230c39c883d103a 0x7240ce81bf038e 0x5541e88a01035e) (w 0x23fc4dc843d11be 0xf3429c85a314a6 0x162c295408d879e 0x2342b78d0c833b))) (q (q (w 0x344718a7d11be 0x3656988f7011e 0x5ac1c0858b1a31 0x1c5c3898343050e) (w 0x641d486e91af2 0x23600688e7011e 0x16240e78d2f0355 0x2cd40b5839d0166)) (q (w 0x23446187170686 0x239c47888630dd2 0x23c00c8d79001a 0x33dc07e8d16811b) (w 0x119421e43d1907a 0xf4446183cf079a 0x3404688df107a 0x13342b98cfe811b))))))))) (q (q (q (q (q (q (q (q (w 0x14e42d185f30be2 0xf3c1e686e711d6 0x34473808d03aa 0x319a1e8cad311ee) (w 0x40446d82e31aaa 0x1f842f8876b0ae6 0x324429c859f0b46 0x1c1e783cd1446)) (q (w 0x11ac22f83cb001e 0x5b41e8851711ce 0x34473808d03aa 0x340a003cad311ee) (w 0x1c4c2fb85f1093a 0x14ac29486d3001f 0x1ba42b58117033a 0x23c40ea800711be))) (q (q (w 0x34473808d011e 0x23bc4308d56800f 0x1b4c6ae408d871e 0x2c8438c419d8d92) (w 0x117e2af8d6c87a3 0x28e2232c1db0be1 0x117c471446b81e2 0x34473808f000e)) (q (w 0x362c485f0800f 0x114a047c4e90bdd 0x23ea22fc4e907ea 0xb643574007800e) (w 0x13340e585f28c67 0xf344d08ca50b46 0x237c2b9855f11c6 0x3554389481d8ad6)))) (q (q (q (w 0xb8c37386751373 0x207432188eb11f6 0x22aa500c57311b6 0x19244488a01064a) (w 0x20762b988db103a 0x138c3f3c01d0fcd 0x1c4c2fb870b09de 0x1bbc47d88f10cea)) (q (w 0x4741fc85289403 0x20740e58a0094fb 0x2b4e0e585f69403 0x72c2fb84cd1949) (w 0xbbc28880ee95c7 0x72077c1330212 0x17b2512c97f144a 0x298c4d74b218b7e))) (q (q (w 0x324627a8ad298cf 0x324266fc50d0a55 0x22422d4cf7903a 0x236c3218ae299ff) (w 0x207450088eb19ee 0x2b8e3868c6c9403 0x30e20c3c01d030d 0x23c43f34cf78cea)) (q (w 0x23c40c347e789c6 0x340e15286aa830f 0x4e4213845f1449 0x3c40a9445f80f2) (w 0x34362868d42944b 0x2db268bc5b7145d 0x2db646f83cb079e 0x23ac30b867511f5))))) (q (q (q (q (w 0x28c3218635006e 0x13ec46d8ca512c2 0x65c14284cd09ea 0x7540ca8d630bee) (w 0xf3c28f80fd107a 0x237c45580070796 0x2db640e8a0116da 0x163c2d185b71ab5)) (q (w 0xf3c1e68a750dfe 0x17dc3f3850b000e 0x280445581c51ac6 0x1ce23f3cb6d103a) (w 0x3402652c4bb097a 0x14ac28581db001e 0xd3c17e80f10a52 0x23c447d86e90e2e))) (q (q (w 0x61a007c6ff05c6 0x72c2f885c50b76 0x3c42948497030f 0x3c461835905fa) (w 0x20745698a7505c6 0x22ac3f3883d16da 0x1b4c389400f9402 0x1ba424b84990a4e)) (q (w 0x20761c783188fcf 0x61a500c50f1ab9 0x23dc2ba8ad309de 0xe1c0d4400f801e) (w 0x1bd46b286fc830f 0x239a569c5610caa 0x238c32a800f1ade 0x2b4e47d857715a6)))) (q (q (q (w 0x2db6371811718c9 0x359c56989a911b5 0x13cc04b80d29353 0x34061be89f295a7) (w 0xdf458b4d1991f6 0x13843564d258e12 0x34ae37b8d129a53 0x21864778861176d)) (q (w 0x185a477c0f11479 0x1a543534bb783de 0x34fe0da83b69a77 0x54a6a8c13702a5) (w 0x4540cb4d5780f2 0x15bc53e4d5b83a6 0x3c408b8cb094fb 0x6a41d28a73032e))) (q (q (w 0xf2c4788863037e 0x294c47f88fb000e 0x14e42d1843d0252 0xf3c00788e7079a) (w 0xe840e481a89963 0x32c441e8d231186 0x14e447f81290b46 0xf3453a8a53087a)) (q (w 0x3c4738007079e 0x1ce41588c66887b 0x6b447d88f110c6 0xe946334cb1800e) (w 0xf3429c85a31962 0x22ac1e788f110c6 0x32e469788fb087a 0x23da21ec00f11ce)))))) (q (q (q (q (q (w 0x319e33889a91a4e 0x2b7441e8d2b14e5 0x25cc38c88df069e 0x238c47d88f110c6) (w 0x3032658c2e3087a 0x348c41e851f037e 0x1c1e583cf14ea 0x1c6a606c00f11ce)) (q (w 0xb8c47d86e91aaa 0x32e460688de9973 0x99c4304c0d98ce 0xed417d8d35036e) (w 0x1c0c539828d076e 0x218c56e8a75107a 0x23ec00788e711e2 0x32c447f838f05c6))) (q (q (w 0xd3c4d488f718ce 0x35c42954861981a 0x237c37485590a12 0x23ec606834f10c2) (w 0x2186171843d11c6 0x2a2446f86e91371 0x230c38c8377107a 0x3c47383cf10c2)) (q (w 0x218663382e311f6 0x6bc4d7808d11fd 0x5b41be8115032e 0x218445588fb000e) (w 0x3c60288e6811b 0x281e2ac8a069353 0x356c4614a75823a 0x23ec003837d011a)))) (q (q (q (w 0x237c68f88611156 0x218445586eb14ea 0x23ec00788e711d6 0x20f2003c43d11c6) (w 0x29d446f89a91a32 0x1c373843d11c6 0xb8c4dc400f91f6 0x19d4373800f1156)) (q (w 0x33a2003c8fb000e 0x143c54d400f87f2 0x10f6287854a811b 0x184a41ec6d70c25) (w 0x1b1436b86191a7a 0x26a60858d0c90c3 0x27024dcc6790c2d 0x1c2465e4a9b8dce))) (q (q (w 0x30043044c058dce 0x319e17b86bc981b 0x17ca658c6e90a4d 0x16fc3994cb983aa) (w 0x306e2e18c1a997b 0x1852674c281041d 0x12742074d0d8cf2 0x201a228c45118ee)) (q (w 0x247400e80170042 0x2d8e1d18b629a33 0x347e0838113100d 0xc6c1c480d714c1) (w 0x29b2691c3171936 0xe544fd4a6d883e 0xfc1074d278726 0x185454e827f1a57))))) (q (q (q (q (w 0x19d44f987130da2 0x34f61be883a9a5f 0x30e61318a731871 0x355607b80ff0e9d) (w 0x5aa68bc50f1a2d 0x1b3457d4d5b868e 0x13a400e4d658da6 0xcfc1314d6789be)) (q (w 0x1c5c38982871adb 0x23b647682fc9adf 0x32a2007c6ed001d 0x283a654c6f70a1e) (w 0x356c0d34d73826a 0x35e628c8a3c9ab7 0x802342c6850c35 0x1d2c3c5812d171a))) (q (q (w 0x1f326bec79b0f2e 0x257c6aa8d7f8b0a 0x13fc31386bd05fa 0xd5c6904d81957e) (w 0x189c35e85851b02 0x34864af8abf09fe 0x4b418d804f0a79 0x360e52388889b03)) (q (w 0x257a6c2c7c70f9d 0x10643174d878b56 0x3440c780cc9b13 0x7940f08d88831f) (w 0x2c6e2b88b1a9b13 0x1b434787f70ea5 0x18b431782c3095e 0x7940ef8cec8fef)))) (q (q (q (w 0x26062b789809b17 0x2d9411b8d890fed 0x3636338860a8fef 0x219a6c7c67b13a1) (w 0x17c5e74d919b12 0x36563208d889b27 0x1fda6cbc38716e9 0x22245ba886f0c7e)) (q (w 0x217467a8a47070e 0x784192832110aa 0x77c005800503c6 0xc9c440824b03ca) (w 0x17a40db8812800b 0x2e4a005c4cd09f2 0x2c35286710cea 0x1a1c29b88670cb2))) (q (q (w 0x784316862f1b12 0xd3c38d400b83ca 0x1a1c2d187388497 0x1cf436985508fef) (w 0x219c31a8d889027 0x144424b938caa 0x36260948550800b 0x1a3a6ccc4310bc5)) (q (w 0xad45b24a5594aa 0x34a63488d289b37 0x21da6ceca871111 0x27a26cfc645197e) (w 0x190c6c549e98ae6 0x20cc1ac82fa9b43 0x78c0ed81d510ba 0x368e002885903be))))))) (q (q (q (q (q (q (w 0x27a443b8da110cd 0x28826d1cda3197e 0x368c4424da5869e 0x7940f186bd0dfe) (w 0x366c1e34da389fe 0xcc467a83871b3e 0x1af437f888510aa 0x77c17d834f03ca)) (q (w 0x220427f800510b2 0x18dc0054d9b83c6 0x217418d8b1710ee 0xbec1a78d9b0652) (w 0x1bfc44281df03c2 0x21cc0f281e30d7a 0x1442c88811b46 0x78c17f400b89fe))) (q (q (w 0x796002885903be 0x2a2441981bf0015 0x216427f8da310e6 0x21da005c881000a) (w 0x2a419c645162e 0x1bcc6ce4873865a 0x365443385770dfa 0x217400586df03c2)) (q (w 0x2214002885910e6 0x2c19788551726 0x18d432d8d908017 0x21ce1a787168cb7) (w 0x78c0f086f31b05 0x21ac4d9832d10ba 0x1b4c2974b938016 0x196e32d8b929b07)))) (q (q (q (w 0x3c40a981c910b9 0xbec094805f0756 0xc6c5e78b6505fe 0x77c0f181e119ea) (w 0x2e4c31a800510b2 0x21ac2b8865b10aa 0x72454c465b8016 0x1442c81df03c6)) (q (w 0xeac17d4a99870e 0x78c15a8a9910ba 0xeae002885903be 0x2174543899d1111) (w 0x215417d834f0652 0x1ba40ef83ab16ca 0x2164442800b10d6 0x78c0f08cf5000a))) (q (q (w 0x2a6637488728757 0x72c5b2c5c70be1 0x1c2454c82fa9727 0x22140ef8a871112) (w 0x1442c800b10d6 0x2cd2005c1e303c2 0x2b8c4194a998d26 0xd3c19483c710aa)) (q (w 0x21ec0ee83ab05f6 0xe1c002885903be 0x2c42e81c919ea 0x196c440888503c6) (w 0x7761648af48017 0x2240a943ab8106 0x20ce25d85f68cb7 0x294a43dc7010d79))))) (q (q (q (q (w 0x2b8e60184a70d66 0x362a5e7c6df1109 0x195443b88670c8e 0x1bd42b286fd0c9a) (w 0x21545e7800b10de 0x2e5c17f4d8b865e 0x1442c81df03c6 0x21ac2ab8509179e)) (q (w 0x2f3e005886f1b16 0x2b6a6c5c41108ad 0x1a620f0c1e303c2 0x364635386af097a) (w 0x18fc0e48d9302a5 0x7940788bcf1102 0x21ba0f2c32910aa 0x222242ac00b16ea))) (q (q (w 0x33d41c38855071e 0x7860f081e510ba 0x1c620f2c03f0811 0x19d417d8855869e) (w 0x21ac4338da110ee 0x78c0f085590ac6 0x2204005886f03be 0x160028859179e)) (q (w 0x2e33d84ef0d5d 0x17d20efc38716b9 0x14aa0f0c1d909f6 0x78e28486e90aa6) (w 0x285a002c0051109 0x1bb45cd485986ee 0x2176295819b0a52 0x3192433c6df13a1)))) (q (q (q (w 0x1424260486b8dc6 0x3e2aa800e8983 0x29d2437c56f1351 0x18dc59748778de2) (w 0x221631b8b289103 0x33da444c63717f5 0x15cc47e49a98dce 0x29d631b8bd491fb)) (q (w 0x3352088c6f10221 0x158c22f4b9b8032 0x2d3e08e8b4e88bf 0x31325e7c6e11a5d) (w 0x18ec5b04c4d8dd6 0x31960e08ca096c3 0x3052088c50d0221 0x19345e74c158912))) (q (q (w 0x312e37b8c4a979f 0x27aa650c6371051 0x165c2374cd583ee 0x17ec53b4cf58b22) (w 0x2f9c3698d3094ef 0x48c1be87170e32 0x31460108c5099ef 0x8f422686ad0d2a)) (q (w 0x1274108840b047e 0x14ac2978263007e 0x1c3438581e70506 0x2f9c38c866f0da6) (w 0x1ba4091837d1416 0x8fe31f8cd6847b 0x147a226c63714ed 0x2ebc52f870118ce)))))) (q (q (q (q (q (w 0x122c1388029008e 0x1834440843b087e 0x1431b85fb0c12 0x23746d288ac8917) (w 0x2f445304c678c86 0xbec148833301ae 0x29c418d823505fe 0x2986002821f05c6)) (q (w 0x298411a826905f5 0xbfa530c21f05c6 0x1c1718a61004e 0x87c31d8a61846e) (w 0x198c66bc1f70bf6 0x1fec3474d2f96c2 0x34c60fe82fe8ff7 0x33626c9c4ff14d5))) (q (q (w 0x7140cd4cd9800a 0x1c2c5054d959682 0x367624e87189b37 0x2c7a6cfc4cd0881) (w 0xcd418b4da1843e 0x2aac31643358666 0x369e14982911b47 0x17ec6d4c4190c55)) (q (w 0x10ec27e8b549b57 0x25046044dad8a72 0x19f41bd87189813 0xa1c6b78b389b5f) (w 0x30242dc8a5d0d26 0x306c4ce87130cf6 0x306e38488791282 0x229a0f0c55f03c1)))) (q (q (q (w 0x1f8c2d94db18c8a 0x23fc4a88db38f32 0x1bdc28785509b6b 0x6b40df816a9b6f) (w 0xbac18d4db98356 0x4026dec12b1b77 0x36fe002873f0ec6 0x80a6e0c2670405)) (q (w 0x6cc2f54dc38f0e 0x182413886729b8b 0x20526e3c6b70c1a 0x20ac00e80170042) (w 0x20ce41985f09b93 0x372e095812d1b7d 0x373637b85bf0aa1 0x32c26e7c4ef0be5))) (q (q (w 0xe8457d4dd18aa6 0xab41428d6c95f7 0x6a44f38195032e 0xc5c025812e850b) (w 0x14c2a442ad8632 0x259c395405180a2 0x16bc2d889fa92cf 0x139400b49e7800a)) (q (w 0x12242f344e589e2 0x1457e4d6d8bd2 0x86e002821a95fb 0x1cfa5a2c0051689) (w 0x14008473f800a 0x1d0e00287428023 0x1d3a52fc00514bd 0x143a2474f800a))))) (q (q (q (q (w 0x1d2e002874a8e8b 0x1e723cdc0050f35 0x143cb479d800a 0x1d2600287488f2f) (w 0x93a3c9c0050f25 0x145eb424f800a 0x30d60028c3497af 0x309a4fdc00513f5)) (q (w 0x145dc4c27800a 0x2dfe0028b7e9773 0xfb25fac00517e9 0x145f443ed800a) (w 0x34860028d2097d3 0x349a691c0051a45 0x144764d27800a 0x35560028d5491db))) (q (q (w 0x24b2002c0051af9 0x24526bec5710ab2 0x44c47c4dd38aca 0x4a429d4dd5820e) (w 0x37663e287dc9baf 0x1e6a6edc64f1495 0xb044fd4ddd8e96 0x35f46e94ddf8fa2)) (q (w 0x19d42054dd38df2 0x249c0fb88989bc3 0x244426b882e9bc7 0x379e24786729bcb) (w 0x37a614182770d51 0x1e3a6f5c73f0ea5 0x29726f6c2010e96 0x16c43974def8de6)))) (q (q (q (w 0x2f5c2c08d849be3 0x17ec6764d858d7a 0x5c00e883e9be7 0x1a926fac9370042) (w 0x11ba6fbc67b09d6 0xe246134df98e9e 0x18b26fdc3b7077a 0xbfa6fec31b0d72)) (q (w 0x2a6455e4dff83ee 0x2af435f87129533 0x157c2fb4e018e12 0xa1c0cd4e0383b6) (w 0x162c0b542878512 0x1440a940ed81da 0x10ac2a440518272 0xbf40168dec8513))) (q (q (w 0x104c29c458b85f6 0x96c1c04e058b62 0x7ec17d4e0784a2 0x28fe2b18a3e9c13) (w 0x1f22705c0d71b7d 0x17ba706c5a90b4a 0xf746fc4e0f8932 0x46c2b785289c23)) (q (w 0x1ae45474e1387f6 0xb644504a8f85fe 0x19ac27a86a49c2b 0x1b9c38a4e178cd2) (w 0x184c0f286149c33 0x386e336866908ee 0x27aa70ec0690475 0x1bac38a4e1f81e2)))))))) (q (q (q (q (q (q (q (w 0xc5a710c6690cde 0x87c11c4e23843e 0x389e1718e229c4b 0x184a70ac63f1c29) (w 0x19b433483f90dda 0x18541918d2a9c53 0x95c370864d153a 0x17aa191c66d0cd2)) (q (w 0x37d442681b30b32 0x2474240847708fa 0xc242668e170336 0x18543528e1b1a56) (w 0x19b4334866b04ae 0x24340348e249c2f 0x258470b864f1c37 0x11f46e488a104ae))) (q (q (w 0x243270bc4770902 0x186c32781ef1c3a 0x19a470b8e1d8c26 0x11f46e488a10cda) (w 0x387270bc4770902 0x37243368669056a 0x11dc240847d05ba 0x38741fc8e1a9c3b)) (q (w 0xad41e283c31c2e 0x11f416e8dc91142 0x252c70a84770902 0x1b9c4a743238646) (w 0x22ea191c9410646 0x42c3d943c58642 0x385e10f8a849c2b 0xc8c450863b056a)))) (q (q (q (w 0x194c7144323878a 0xc8e16c8322878b 0x1c4a70dcd4f129d 0x3876334866f0dbe) (w 0x3882714c0350815 0xd8e4a7825d06c6 0x34ae30a8d2b0c25 0x38ae336866904ae)) (q (w 0x1af2716c0f71239 0x4ac29d4e2f8a0e 0x16402b8db89c63 0x39c1ea40598032) (w 0x41c1ea403d807a 0x38ce0e881530226 0x38d6426837d129d 0x1c4a71bc34f1a9d))) (q (q (w 0x38e6334866f0dd2 0x213271dcab3062d 0x14246e84e3d822a 0x1ba42848b0c9ba3) (w 0x385608d8e149c7f 0x39061a7871b129d 0xad4334866f0bfa 0x390e35f832311a6)) (q (w 0x19a4337834f1c35 0x1af42c287ca9c37 0x8943a285070a76 0x1e5c2fd88f10636) (w 0x348a722c65f049e 0x7f4722812d062a 0xbec17e838903f6 0xad4478865f076a))))) (q (q (q (q (w 0xc8c46982e31936 0x3916334866f1c82 0x18540f78e4105f5 0x22ec1718e451282) (w 0x254c37b892b064a 0x19a433786bf1c86 0x38644a74e418cda 0x3866334866f069e)) (q (w 0x19bc1c78c9312a5 0x234a721c3870cd6 0x254a722c323071e 0x19bc1c38e450e6a) (w 0x1c644a74e458cd6 0x19a472283b5069e 0x391619188d3056a 0x3912723c0ff1a61))) (q (q (w 0x14dc18e4e419c82 0x7fa724c8811c8b 0x9d43054e4b805a 0x1bdc4a94e4d84da) (w 0x32f2721ce43071e 0x32f6335866f0dee 0x393e1a883570f39 0xe7c4ad4e5199ea)) (q (w 0x387670e894e9ca7 0x116270bc63b1c2d 0xc9c45d4e55810a 0x228415a89411c2e) (w 0x1b841938e2a9caf 0x291a715ce411cae 0x1f0a72cc21f178e 0x1a9272dc4230e9e)))) (q (q (q (w 0x95c16f8e5d89f2 0x3904335866904ba 0x18fc72c4e5f8646 0x39562b18e549cc3) (w 0x277a731c3e114ed 0x19c1758e658e86 0x389418e8a4700c6 0x23c4299821f071e)) (q (w 0x228431f8e5f121a 0x234c715894b1c82 0x3962733c2b50646 0x2434733892b0832) (w 0x38ac4a5863f1cbe 0x3904450832311a6 0x24ac58f89409c57 0x19a435f86f70c2a))) (q (q (w 0x10644ef4e5f8cda 0x1ae4175862f0e86 0x23c41c3831d062e 0x337620c8cdc93bf) (w 0x168c66e85d31255 0x19c72f89df0e7a 0x8d411c81ef00c6 0xad4335866f043e)) (q (w 0x38ac4a988a10c7e 0x45451f4e2b9c82 0x6d445d8129109a 0xeec538831d035e) (w 0xc8c46982b51c86 0x37ae6f5806c9cbf 0x2c3e210812d161d 0x397c4958dbd1bd6)))))) (q (q (q (q (q (w 0xa448680bb11e2 0x38ac72e890c9cbf 0x390416f86690cd6 0x38ae12e82570646) (w 0x38ae7158e1d1295 0x3894031806713bd 0x33724efc2b5043e 0x168c4958e41843e)) (q (w 0x19bc39a87390dee 0x18d44ef8e5d8cd6 0x397c11a49df9c56 0xb7c4ef821f1c4a) (w 0xad412e82570456 0x277e71586350646 0x228271ec1b51c79 0x277e71589df0482))) (q (q (w 0x38aa72fc78b0f2d 0x38641da4e678ca2 0x39a619188d3056a 0x39ae33583871a95) (w 0x2f1e10f8bc7062d 0x32f449584191cd6 0x399c450864f121a 0x277c49b8e2b0c6a)) (q (w 0x14740948a24997b 0x28ca512c4ff12be 0x1be432e86a30ae6 0x277c49b8e2b0482) (w 0x1bcc57246a3997a 0x277c49b86a31296 0x395a351c66b0cde 0x15224efce2b0c9a)))) (q (q (q (w 0x195c4ef4ae5826e 0x168c71d49df9c56 0x158c734865c997b 0x38ec20885a30a92) (w 0x228409b821f1cb2 0x38ac31a838f0482 0x254c19188d313be 0x330c0a949df8d46)) (q (w 0x9047154cc38a9a 0x39647228e3a8483 0x2502722c21f071e 0x228272bc90d0c9e) (w 0x38ac31a82411c8a 0x1a8c4a9832311a6 0xbea120c9df1256 0x19ac353432383de))) (q (q (w 0x1cba351c2410cd2 0x7dc17d49df871e 0x399e43b891c9c57 0x39a64ad86b71b51) (w 0x1c4a735c4ff0a35 0xed2736c6690cde 0xf8428f4e6f869e 0x39ce01d820e9ce3)) (q (w 0x39d62d686890e51 0x1d2a73bc6f71925 0x1d243f74e799112 0x7cc15e823a9cf7) (w 0x7e41f5860c9cfb 0x88421088809cff 0x110c24685ea9d03 0x1ba45cf4e8389a6))))) (q (q (q (q (w 0xf7c5fb85ea973f 0x1d0c3d04e8589a6 0x2ba62ad8ae89d0f 0x19bc375837d0e35) (w 0x13dc2f74e898cd2 0x3a2e1c3873889ef 0x10ea746c85505f9 0x1b9c30d4e8f87be)) (q (w 0x562748c66d0cd2 0xe2c3cd4e938672 0x6c41db4e958722 0x388427d834f1056) (w 0x904334866b0d56 0x253c1c78e89109a 0x2afa1b1c36311a6 0x10642204e899112))) (q (q (w 0x13ec486882b00d2 0x19ac35584cd09ea 0x122a74bc2410cd2 0xf846d48b1f0c52) (w 0x243427f85fb1c0a 0x194427a891d1282 0x1a9c3558e391142 0x19a432f866b1d2e)) (q (w 0xd8c45d824111e2 0x24dc4a78e1d1296 0x252e1a788ee8917 0x1c6435f86c51986) (w 0x34dc42681d51cda 0x1aac71c84f5123a 0xb8c1c783190252 0x253c245892b0abe)))) (q (q (q (w 0x904334847d0cd6 0x24dc1b188bb11a6 0x3816051819a8917 0x3f417186691d19) (w 0x38e448e8d41109a 0x253c1b188bb0cd2 0x39b21b1c9370916 0x19ac2e38a5d0d7e)) (q (w 0x24dc1b18953129e 0x122e0448b4286c7 0xbea49bc1d516c9 0x2d962c58b4384ce) (w 0xd8c351c6350d45 0x17a40db882a86c7 0x38e61b184cd09f2 0x39b62f484d71055))) (q (q (w 0x3a364508e4512a5 0x3a36746832111a5 0x3a3271cce390d51 0x14144ad4e8d864a) (w 0x3a661f088dc9d2f 0x38e274dc6b10c59 0x904334866b0cb2 0x3a763148a529c73)) (q (w 0x2a1c1c7839f0e5e 0x22ec4a983630b56 0x87c6de4e9f9d1a 0x7dc0f880051d43) (w 0x197c51e82fb005a 0xe541c982e311e2 0x3a9603484409d47 0x9041c38a931d45))))))) (q (q (q (q (q (q (w 0x72474688bb12a6 0x22ec7138e9f11a6 0x234c19488a11d1a 0x1bac3894e8d9d3e) (w 0x253c45d86690cde 0x3a8e09687449d3f 0xcc2753c3890f2d 0x387474f8ea985ea)) (q (w 0x39740fb8e569d57 0x2e44353834f05f6 0x19a433583a10392 0x3a7c45082e30482) (w 0x1afc38a4e579d1a 0xd3c4a787331cbb 0x395e72b8eaa9d5b 0x1e8413381b70589))) (q (q (w 0xc543a183b5076e 0x337411289630256 0xb471c890d1936 0xb8c47882fd05f6) (w 0xd8c72b822b1d3e 0x1d2c07f851c8f43 0x25743ce879b19ea 0xd8c478865f1936)) (q (w 0x360409584ff05c6 0xd4448e84ff12be 0xb8c3d08e1b06ae 0xca446947a19d3e) (w 0x2c3a3d0ce570f42 0x19ac7454e39844a 0x3a1c1624eab8b46 0x99c0db812d0256)))) (q (q (q (w 0xedc5388319051e 0xbec0168eab076a 0xb8c74688f105fa 0x1e8472b822b1d3e) (w 0x19bc756836311a6 0x168c74686690cd6 0xa743164e578f42 0xe8439c4e87852a)) (q (w 0x3a343d085a31cae 0x156471647a18cd6 0x17c03181530e8a 0x2842716c0f111e2) (w 0x182272bc5090ab2 0x19bc6494e8d9762 0x39dc4a94c938cd6 0x19ac337821f1c76))) (q (q (w 0x39de3d0892b1c86 0x1c7c37b85d318dd 0x98412e8e77074e 0x31be46987a11256) (w 0x39de538822d05f5 0x1dc274fc2e3076a 0xb4008c2ad0022 0x29c417d804b01ae)) (q (w 0x22ec1718a3d12de 0x24ac72188f1064a 0x45c3834eab8f42 0x31bc75588a09d5b) (w 0x2b644264c6f91a6 0x2040d980b90f66 0x28fc0a9882b00f2 0xd8c23e825d0ac6))))) (q (q (q (q (w 0xe543c94ad9835e 0x6e44a987830726 0x3f41c3865f1926 0x104402f8c4e8f07) (w 0x1bb42a681530c36 0x1e0c48e85090ab2 0x24340d7866d0cd2 0x24ac1c380f115b2)) (q (w 0x38b471247838f42 0xe4c1ca87971772 0x197c3c186f712a6 0x24340d788bb1142) (w 0x24ac1c380f115b2 0x1bb448e47838f42 0x110c1ed85190c36 0x1e0c26b80690bc6))) (q (q (w 0x19b43348ad9121a 0xe1c3d0892b06c6 0x1aaa336c0f11142 0x133412086690cd6) (w 0xea41b1866d0bd2 0x7dc0f889410642 0x4dc17d81ef03ea 0xc8445d82e3147a)) (q (w 0x22843d0892b18de 0x2472334cc6f0652 0x19b62f3884d0b32 0x31ba3c1c1b31571) (w 0x2ae44264ad98642 0x313e1b181af03a6 0x22ec45086691c4d 0x19a6637832915b2)))) (q (q (q (w 0x47408a8e3d0cd9 0xadc5bf466d86c6 0x197c1dd8ab904d2 0x20aa56cc8a106c6) (w 0xd8c0d781b7147e 0x2dfc56c8e6696ff 0x390c450821f066a 0x1eca336c8bb0cda)) (q (w 0x87c4504b7f85e6 0x18c0338e6498df 0xbac56c83b10472 0x31bc18e8317066a) (w 0x390c450866911e2 0x243473387a11256 0x19a43d0892b0cda 0x1e8449581371176))) (q (q (w 0x389a336c8bb064a 0xf845474ad99c86 0x2b644504a8f83ee 0x234c33687a11256) (w 0x7bc32c824295b3 0x390c53889eb042e 0x31be03b88d30482 0x18243a287f10ce5)) (q (w 0x147c2cb86b70a06 0x25041f08a9f1a62 0xb8c4f581ef1d22 0x10c637890d0812) (w 0x3c408981070f66 0x1e8449588f108ee 0xd64426894f06ae 0x234c1b18e1b123a)))))) (q (q (q (q (q (w 0x158c0448a0e8813 0x6bc0e88e6c941f 0x1ccc53c4c6f86c6 0x2a402e85430a82) (w 0x19ac33781b71056 0x150e469836304ba 0x1644267828f13f5 0x179c2f48d6d0776)) (q (w 0x23c61b188f10cbe 0x20c0a9854316fd 0x23c40db8ac71056 0x31bc7218a71042e) (w 0x24ac2048a0f121a 0xd441ab834f0f42 0x386c48e8359109a 0x234c33683630cd2))) (q (q (w 0x390c4b7482b95b2 0x234c336882b0252 0xc84336c7a11256 0x7dc70c89409057) (w 0x9041c383c691e3 0x19b46278669069e 0x20ae41588bb1c4e 0x25060fb85fb14c1)) (q (w 0x20ac48e8e1b0cd1 0x19a633683291142 0x29ac336c3e1137d 0x253c71088ba9057) (w 0xedc0da8e34937f 0x390c45d8363069e 0x234c4df87a11256 0x283e08982f2937f)))) (q (q (q (w 0x11f412e87b30172 0x2b660db8d4494c3 0x2dfe69b86bb1511 0x26fe70e8ea9137d) (w 0x74c5304c4f8642 0x15240a6819a94c3 0x4c02c80a90146 0x6a40d5815d14c2)) (q (w 0x120423b826104ae 0x19a42d187a11256 0x389a23bc9bf03a6 0xddc4a74a61870e) (w 0x22ec4508a6108ee 0xbf223bc9bf189e 0x213407e89eb11e2 0x313c45d82e308ee))) (q (q (w 0x396446944779142 0x10aa478c9530822 0x1442968153088e 0x23c40e486bf08fa) (w 0x25dc45085490a96 0x11dc48e85090ab2 0x19a43d0892b0b46 0x5ac02b81a6888f)) (q (w 0x111c08b810b1c2a 0x15244bb88f10392 0x11dc48e85090ab2 0x24ac24082611142) (w 0x111e33485a30f42 0x158c32d4477864a 0x23c637386149143 0x2a7c35b82f90c19))))) (q (q (q (q (w 0xd3c179494f94d6 0x29e437b873285e7 0x19bc3d982f30172 0x168c23e825d0cd6) (w 0x6fc1a78ac70cd2 0x234c75584091256 0x1e8423b88bb088e 0x27ac1f0820085e7)) (q (w 0xc07080f70a3e 0x1d243b68787055a 0x150c1dd828f0f26 0x243417980771ae6) (w 0x29c410b81bf1142 0xd5c1a8840912de 0x22ec7558e4305c6 0x1e84495865f08ee))) (q (q (w 0xbce46984470456 0x213423b8b7f1175 0xca41b188d305e6 0x85412142f3888e) (w 0xf141fd8445064a 0x10ac114852d0112 0x11f412e82571c2a 0x8a62ac85090482)) (q (w 0x8a402c8329074d 0x15242a589770d7e 0xbcc48e85090ab2 0x1204130825d088e) (w 0x19a42d187a11256 0x8a63d0892b026e 0x8a2120c0ff0e89 0x7bc4f542298d46)))) (q (q (q (w 0xe241c68d2084af 0xd6c74a425d8636 0x1347054261877a 0x1c27f895f0a72) (w 0x9c0fc823a85e7 0xeec0bc83b486c7 0x1026096874e878b 0x14f2222ccd90a35)) (q (w 0x15f461b44478842 0x11de3de846f07de 0x108411c8045157d 0x2fdc28d447d8442) (w 0x12bc347448187ce 0x29d41168b291102 0x2f4c3fa88011782 0x197e347862c8a87))) (q (q (w 0x3a22334c5810d79 0x1f742cf466b8842 0x2a4216466f8f8a 0x10b622a80d1098a) (w 0x34b2351c4670b3d 0x16443e447a18b8e 0x14e46b685e7094e 0x17aa3d9c4ff0bd2)) (q (w 0xf9c28d484d982a 0x234e67a846f1177 0x2d846de86631bf1 0xdc469e490d843e) (w 0x24ae4d788d8923b 0x251a4a9c04f046d 0x189435e49bf9a02 0x2fde24385ea9653)))))))))) (q (q (q (q (w 0x214a61bc38f0e55 0x27cc65f837d0e12 0x1f3e3e786bc989f 0x31be7128dc1046d) (w 0x324e3a5878f043e 0x3362690c29d072d 0xc7269ec02b086a 0xe3c6b9c9670c52)) (q (w 0x12b43a187e30b66 0x98613083ba9c2b 0x1ea270cc3590601 0x9a43d4c35f049e) (w 0x387601088649c37 0xdce61183731671 0xc02611cd2d1031 0x2022710c35703f6))) (q (q (w 0x66c03c8b411916 0x1bac48e803302a6 0x235c4e681d5022a 0x2d0646688c71076) (w 0x27a2645c1f30469 0xd841da4e2d8396 0xba4613823503e6 0x17ec10f86bd0622)) (q (w 0x2d04095874b0f56 0x14e40268129000e 0x5c70e43618bfe 0x20cc2fb8b031ace) (w 0x2a9c41c857303aa 0x16042ca8361116a 0x17fc4af84ff0af6 0xd8611483e107d6)))) (q (w 0x1c237812b0e9d 0xfac026851d091a 0x23625a0c4ff0a3e 0x33c25c9c9cd1726) (w 0x38762b981cb0b8e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,67),(5,1139538264174731440),(6,1013430327178428571),(7,125908511531209),(8,25994340371182922812669956),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(25,7969840204543939494021),(30,7342691439533838475398),(40,8191327264454791561351),(44,8191336262859966857351),(62,62871559003799854209179781),(70,1108005919353659542),(71,8302034751047589240992),(103,515044718053547161499015979150),(110,1270064574820999191),(117,14462468055461750177808),(118,116010960257179),(119,118209647952019),(130,140204712828989),(134,118209647976595),(136,118761551470739),(144,9076770979996205965462),(158,999917878962151559),(195,999887088542466111),(199,62870636581021727692275848),(206,1130525566757953671),(230,106115624304785),(238,7674633757517434462344),(239,1148557009710989375),(240,123709958054033),(241,1139534415213011092),(242,954875284611965093),(255,10773132750418941878276),(256,10773348923201055662084),(257,10773348927599370608644),(263,810742502202318980),(264,1026915284316102788),(265,1026919682362613892),(266,1026919682631049348),(269,262463237744544753136515039236),(275,11275657350),(276,235),(286,1139536064345972893),(287,109962438058089),(288,119989023840511190087385094),(293,1139548161054703677),(295,1806001728584532012),(299,11073396756),(302,171519926963877240994905003246184168603654),(304,122106193731489566722097181),(318,130857454665901),(322,579423039746012322716259106964),(323,1067448230181314708),(324,67103352950438944727810182),(325,9334899274795613192332),(331,3355828239),(341,1139542110049312935),(342,1252047979570151442),(377,28412966877247168575610884),(401,90713736257586),(410,4094124070),(420,118211795779765),(421,1148553159809392795),(432,143686803905450124721949100255630563651094153494167593),(433,3837377657284981858309),(434,8633945525139679756445),(441,77078097798422107887255709),(444,8633927506343123763357),(449,9298023808193998979227),(460,1053948428495978658),(461,9408893426020367302818),(463,69825297276990),(469,936844941103202449),(482,292768063861006357),(484,80273342496835),(488,9335065929974206136480),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(500,414377900129812485),(502,25390246441303524251942918),(503,11953940561512800755716),(504,11953940565911115702276),(515,1026937276964864197),(516,15089828501747421822980),(517,1026932878649892996),(518,1026937276696404100),(519,1026937276964839556),(529,12027664488512367419398),(532,139104932921559),(533,113263121064070),(534,4706048929255560774994062174462088),(542,9076798003793396162710),(546,16617216139469576827022732693669462020),(547,47834258915335),(550,544991084812869673),(552,586853704731496090487578239174),(559,8634107674520226177159),(562,123709958062273),(565,81917978779677),(567,15053020595190753755202),(569,923326993851793540),(571,67792777968065419576748815993490915332),(572,932334193106534532),(574,3837314627231633711111),(575,986377388634980484),(576,3837377684775725842509),(577,119860593524899),(581,1013428676904665257),(603,69824827482127),(608,1121518367436087446),(626,8634089656273022886021),(635,8302034751047320469649),(650,139105000169660),(660,118761551593620),(664,1130537661385842836),(673,1010197157684768660866084511785),(676,999917878962077846),(679,1148536666665328775),(705,52232909922324),(709,2028404386586195586886435954900998),(730,311992929939422362203222278210),(747,9371954918370892693659),(766,69823350931504),(779,1062977070777794724),(782,172881056695185275556332245608118544809988),(793,1062977069368484009),(813,7969898756287098962068),(815,110621361542673386843783206),(820,441403896880578610),(821,544991086088200199),(822,3837377677628765970468),(823,262472305979671133941301526556),(825,200118431744044),(834,73752924623204367514050724),(839,1648386740299874350),(844,139654017433774),(849,12839366271998668406812),(865,140203706269907),(882,16712114228),(899,972888030498160785),(908,16980476092),(910,57179302576150),(920,4685968447862150316094),(924,140203706269886),(925,1135032463845400645),(927,1751936540138848260),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,414377898519330836),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,1842008532686258180),(936,7748447747163028619411),(939,3350793),(942,69825498636355),(946,3252501),(948,67076786634805),(949,3350805),(951,3252503),(953,139104663568468),(954,3350807),(955,3186971),(958,3318043),(959,3350811),(961,436900846605934609),(964,3219749),(965,3252517),(966,3285285),(968,3350821),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,140202833346705),(980,32038895677780574146494492),(982,3350845),(985,980480551227332701892322541600),(987,3252549),(988,3285317),(989,3318085),(992,3318087),(994,14794766178158820032578),(995,14942340130748496445506),(996,14610298737421724516418),(997,1801509128435875898),(998,1837537925454839866),(999,122106156801986368461291570),(1000,262470492148165809933201719312),(1002,3318097),(1007,3318109),(1011,1139529467276435661),(1012,80273342496875),(1019,140200484135007),(1021,1783494729120989230),(1022,3285359),(1023,756685010740740136),(1025,1026900988382969956),(1026,900800198816596040),(1027,954843394345042004),(1028,864771401797632064),(1029,138548264091780),(1030,1143994578694602878),(1031,963850593599782998),(1033,631423777755100336306609701014),(1034,657604719426961424),(1038,69823350849558),(1039,1139531116745236680),(1045,3837377681477190885412),(1049,123709555335328),(1054,9003074085041039106244),(1055,1008886589873487968),(1062,31435797989182994966487072),(1066,16980475965),(1068,139101979811997),(1070,534854480019712092008292262036),(1072,70126147096801536703266948),(1074,810728206269186100),(1075,1148557009912430780),(1077,136903627808916),(1079,125908377215123),(1081,139105000128573),(1083,14430150837),(1085,572011034853392434),(1087,54429382639636),(1088,66527232049190),(1090,66527836282918),(1092,66527231664135),(1097,3984965149811403989012),(1104,7933005268139679858836),(1110,3984965149812410720297),(1117,454914145604223053),(1122,3837377668281373466660),(1129,8275485592107166052579144664465474),(1134,3837377668281373466665),(1136,292768064196575261),(1138,1134992872366907445),(1140,1026930674324283433),(1142,2150098844208105591415719610859524),(1143,9999712309),(1144,9335115478367811158180),(1145,8449581680390435315848),(1146,1117012568181407864),(1148,1116972980930379896),(1150,125909182521477),(1152,76473007636265341965115548),(1158,2048746225472904692271695777546244),(1166,1139514621720789020),(1173,9334917295791729000512),(1179,140202833805469),(1184,3911178173516565782566),(1189,12684795957),(1191,257522056942888122233301475381),(1193,3837242545447534395399),(1197,51682885648457),(1198,53332153090127),(1199,51682885672982),(1200,108313439240333),(1201,51682885574678),(1202,1139548161054711981),(1203,69826370846742),(1204,1013432525396541492),(1205,51682885394454),(1206,1139540462594072724),(1207,4161183766),(1208,140204713124076),(1209,140204713017557),(1210,50583374045204),(1211,9408839395470833500310),(1212,140202229817554),(1213,6936791011218812985484),(1214,10134519894),(1215,1013428127551529110),(1216,959382182841196677),(1217,8053588008),(1218,1062948476562636852),(1219,130304208306228),(1220,130306355789908),(1221,139104798802156),(1222,138549270413376),(1223,99517077127208),(1224,12147228712),(1225,60480119676998),(1226,8006697641899207491636),(1227,119305065365576),(1228,136903761068104),(1229,119305065463880),(1230,140204713083068),(1231,118761551708341),(1232,51682885673030),(1233,16710631464),(1234,756674013342367784),(1235,864760404399259712),(1236,139103590383803),(1237,1148524018187550862),(1238,977373484559269928),(1239,140204712624309),(1240,140204712665269),(1241,136905708339413),(1242,99517077585960),(1243,12147687464),(1244,1044961020786090148),(1245,119303454752840),(1246,119303454769224),(1247,9372085499666516394084),(1248,9335151507164830122180),(1249,977386677893398592),(1250,73753182891143743537709225),(1251,135255031472338),(1252,7933005284632488460420),(1253,9002984002601856114889),(1254,977386678698704960),(1255,8053489704),(1256,1148557009576886460),(1257,999917878962102407),(1258,69827176415297),(1259,9408852905719019782279),(1260,1026943868463816800),(1261,855770251199168654),(1262,81919253839900),(1263,69826371108929),(1264,977380083239551028),(1265,85766202261532),(1266,972894631259349140),(1267,2576128491667288936085707345477676),(1268,15101141152),(1269,3557064724),(1270,136905774579798),(1271,1148536666665304214),(1272,1116974629257904180),(1273,16980418748),(1274,4295393320),(1275,139104663273524),(1276,1143996227424780340),(1277,262470492037476332793191841836),(1278,9408915966558156980386),(1279,9408979019702189138082),(1280,9076798003793396162695),(1281,139104999710901),(1282,9076901584935490994326),(1283,134154848739476),(1284,468429891147554852),(1285,139104999612573),(1286,117653515960360),(1287,846764701413154949),(1288,1139529467276443796),(1289,8560262140434176327816),(1290,140202632142911),(1291,16980222140),(1292,9076770979996205916295),(1293,810736450055700532),(1294,954851638131720256),(1295,88521222914112),(1296,16980082797),(1297,47834460618772),(1298,65287897829834795034271829),(1299,8302007697010540576904),(1300,1013428677844189334),(1301,69825498669118),(1302,1139541563179573456),(1303,1139532766213980314),(1304,46733808001044),(1305,140202833805520),(1306,139654017376430),(1307,292763116192899092),(1308,35737684910100),(1309,454896551270359060),(1310,4026966036),(1311,7933005263191206428817),(1312,88515048603696),(1313,136903425425460),(1314,122604070322241),(1315,69823350849574),(1316,628941247698974383220416757902),(1317,8560320698775009566884),(1318,8560262140434176311432),(1319,45633759518740),(1320,12818202662),(1321,572010484829143110),(1322,311994441502525245713119985710),(1323,572010484829003817),(1324,292763116058705949),(1325,436900845800923153),(1326,1148557009711120606),(1327,262468981064678267941168398340),(1328,12818227241),(1329,9335106447525834768546),(1330,3837233538248413872133),(1331,4026966052),(1332,2150183033198643116711202311913476),(1333,454914145604223049),(1334,572010484829167695),(1335,1126021967331868829),(1336,4161183782),(1337,9335106447525364908189),(1338,66527702065188),(1339,468429891147571241),(1340,76774980764684476340158606),(1341,81919790981188),(1342,125908377215157),(1343,3984965149814021595204),(1344,8633927509091902857378),(1345,137997232881726),(1346,3837377660034230853670),(1347,69823350874150),(1348,436895898602479645),(1349,869299194305052829),(1350,8523227183),(1351,3726625148993387438100),(1352,8412616123095850721344),(1353,869299193499615293),(1354,1148555905367113890),(1355,98414814044198),(1356,631425893670486598187381924002),(1357,1139538264443338948),(1358,9187541525778134745284),(1359,454914145604149268),(1360,8191210155471317213334),(1361,3837377677628094857224),(1362,8191327264457340993574),(1363,8412616116498780954676),(1364,436899746289025041),(1365,6644285478),(1366,140202431103133),(1367,9335151507164830122148),(1368,9335097462319832473764),(1369,69825297104947),(1370,436895898602676292),(1371,9297861628023502684180),(1372,436900846605959197),(1373,108308070047826),(1374,1148557009711120574),(1375,47834460635158),(1376,9371900798749305643046),(1377,3557081110),(1378,47833453846550),(1379,846764701413179539),(1380,9408812373322977427551),(1381,1031443076219043973),(1382,9371909852130196578344),(1383,7748434238013413949587),(1384,7674566190327676371077),(1385,7563957791726800871560),(1386,936841641964216462),(1387,986391683225854100),(1388,436884902143926289),(1389,10133848102),(1390,382838957232504861),(1391,292766963879641105),(1392,436900847075991581),(1393,4685909891720273322016),(1394,122060287959238),(1395,90713736257556),(1396,1013428127618637984),(1397,8560262142083443753093),(1398,9002984003701568995476),(1399,1148554810553467081),(1400,130857454641328),(1401,495453139454443542),(1402,7674638264415596716168),(1403,8302003217603390636168),(1404,9003042551046480740557),(1405,1148555360443572417),(1406,38387490355314592152240172),(1407,57180175253542),(1408,8560302678878136598664),(1409,1013428677173125280),(1410,68915412937760300121620500),(1411,1013431976446255264),(1412,1013428677844263072),(1413,1121524414547656776),(1414,1098997070630109317),(1415,57180443426823),(1416,9224227824150620029085),(1417,7969930299079226622021),(1418,846779545021554836),(1419,139105000005820),(1420,47834259333142),(1421,1121513419298078901),(1422,887266306565939208),(1423,55531176271910),(1424,1148541614534877392),(1425,8302021240249378193558),(1426,9408852906269715513494),(1427,3837283095438514528273),(1428,549500182937878567),(1429,9408852906269715611798),(1430,6936718953624775065733),(1431,57181383213094),(1432,1139540463466348708),(1433,77078097870502242115002530),(1434,9335106449725394895010),(1435,73752444949314401467441285),(1436,9408947485158747242658),(1437,9261364533069014925476),(1438,959359089606967336),(1439,77078097852481245260644514),(1440,2150185509079053769400774197174292),(1441,270245118056210477),(1442,17282012711237326575327518455906025508),(1443,900818887359651892),(1444,9371972920119111884869),(1445,123709958062287),(1446,140202833805519),(1447,7969952806079831261316),(1448,1135032463845695593),(1449,604179122219459156237796286562),(1450,1098995421160833093),(1451,7047444454062500708488),(1452,743151119899574340),(1453,382843355748802580),(1454,1148557009710989502),(1455,9261373529272213880982),(1456,7382802473),(1457,9408965480865357799581),(1458,2028404386586195586889184733970438),(1459,139102919516317),(1460,968371786755506323),(1461,4160929811),(1462,136903627808925),(1463,53332421550148),(1464,572010485097168925),(1465,572010485097603104),(1466,140204712845502),(1467,1148557008100319422),(1468,77078171589914098054824056),(1469,5570543638),(1470,139104597016763),(1471,436895897461628957),(1472,140204712845505),(1473,57181181886505),(1474,57181383213097),(1475,9335025395928627847325),(1476,1117015317564457080),(1477,981897982156210240),(1478,27490542338055),(1479,1144034165945630846),(1480,1148524020469465248),(1481,8301899593573428953152),(1482,1134987380178149508),(1483,1098997070630109205),(1484,1026932878649893005),(1485,9187451444437791719571),(1486,564565040962561218607280554141),(1487,1139528917520556180),(1488,1139529467276443805),(1489,972895730905170070),(1490,1117010915222388856),(1491,69827176046639),(1492,6174711875),(1493,69825296998447),(1494,1148524020469465245),(1495,4021795574921199894572),(1496,4021795576570601553969),(1497,13466600604851732316226),(1498,4021809092317285990449),(1499,1062977070777794597),(1500,32038895664264827462058000),(1501,3984965149810598518789),(1502,8523309094),(1503,279250667976335397),(1504,200118431744049),(1505,58830852235300),(1506,7379562373944026071057),(1507,57179302772777),(1508,3288719382),(1509,27491079413798),(1510,67076987961394),(1511,1139547610291798184),(1512,57181181501447),(1513,57181383041071),(1514,59380608049188),(1515,262473817100029646078455365636),(1516,468428243692281929),(1517,468428243826499616),(1518,138553432137854),(1519,59380608049220),(1520,626468388717372965990725599380),(1521,980480551227314684194674253890),(1522,468429892825489444),(1523,1139514071965794452),(1524,4021732513529488326700),(1525,8523702366),(1526,69826371149918),(1527,69825297104955),(1528,69825297129531),(1529,99514258907200),(1530,28110329535436439895031814),(1531,436899746557763616),(1532,16443154516),(1533,57181382828039),(1534,8560194582591139094664),(1535,103908211408928),(1536,139105000128621),(1537,572024229395554336),(1538,17114833125),(1539,3837107435808439205893),(1540,1026940575633997924),(1541,414377900465856589),(1542,76473782561597640537817156),(1543,105011884277854),(1544,972895727079120967),(1545,743153319124181060),(1546,468429892288651341),(1547,58830852235332),(1548,69826370846779),(1549,77078356160953570975031396),(1550,1148557009576493229),(1551,140204712566957),(1552,579421832775745762476176982148),(1553,8302034731253358821392),(1554,76471494859125663271723153),(1555,14905446628855839596585),(1556,571992890025566240),(1557,140204712566941),(1558,981902380337037398),(1559,436895898267099168),(1560,35737282355232),(1561,292768064599228445),(1562,21103644601263457654040081686669410348),(1563,69827176546369),(1564,626471413061316052251382661277),(1565,74961370777932934717407352),(1566,77078097852481246535712930),(1567,57181383196708),(1568,57177356402696),(1569,77078097870495646589051078),(1570,9335183041156771053688),(1571,6778642473),(1572,1117012568382709880),(1573,77078356106898279945904290),(1574,76473782516606729610182818),(1575,1139536611953852444),(1576,8634058124478226407589),(1577,70730573144651400432124101),(1578,9408947485157740609698),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1581,69827243286566),(1582,436900846203641888),(1583,4161232934),(1584,3837377684774584688681),(1585,1004420928631717972),(1586,515041091276020755919761637440),(1587,76469022657594832114327593),(1588,1004420928095387712),(1589,6778568745),(1590,1053948428160475298),(1591,722988418703555085364703068164),(1592,70125667467949770584162437),(1593,8560262138234951311495),(1594,1868003),(1595,8560262142083443769477),(1596,57177826205732),(1597,65289669010057028514799751),(1598,7564011834922329342097),(1599,140204712829133),(1600,936844940499099788),(1601,140204511772847),(1602,6493974569610130817159),(1603,604183655728356383366185123981),(1604,1148554810553598168),(1605,3837377657285250457638),(1606,3837359659931050475552),(1607,3837377666632240193568),(1608,15101264073),(1609,2109618206736825469828021998370820),(1610,1067478469435760772),(1611,468418347013840964),(1612,12027664488512367419431),(1613,4362485807),(1614,3355623431),(1615,57181181976655),(1616,1026899887998705680),(1617,1765480330611507246),(1618,140201759989950),(1619,7674638256168252850309),(1620,1148538315999994054),(1621,131405062922374),(1622,436900846606229533),(1623,4219246330294658346999938901147780),(1624,1139529467276443844),(1625,1013428677307343008),(1626,67102983767830900373586054),(1627,117661100007558),(1628,123709957996701),(1629,122604070322238),(1630,122604069830694),(1631,16980590821),(1632,16980418779),(1633,4990007617582793573218541529907348),(1634,1044961021591658672),(1635,7932856639454627004456),(1636,1067410293070250052),(1637,130299108040772),(1638,16980082861),(1639,7785431311700773118084),(1640,609131789255712102807176921222),(1641,74356907868128918799302790),(1642,55528894308372),(1643,58280894701609),(1644,247610980104290664207699984388),(1645,9334921799940239065116),(1646,468426044132106278),(1647,1098997070629601427),(1648,51682885673033),(1649,9076770979996407218326),(1650,130857722839121),(1651,4021795574921199894565),(1652,810740302977540228),(1653,1148557009912316094),(1654,3837377684775725768740),(1655,436899747497435168),(1656,1013431976446206112),(1657,1013431976379097248),(1658,123314344747336099095494722),(1659,9335151505514488570013),(1660,1121515068766961797),(1661,3355779094),(1662,1108007568621101266),(1663,8560262142083443753129),(1664,139103590326429),(1665,1071986467646464175),(1666,140202632265903),(1667,8818543570815791923350),(1668,15101313240),(1669,69823350931488),(1670,9003056068993060544676),(1671,9408839381174497575062),(1672,4685909891720541642781),(1673,140204713099439),(1674,17114521813),(1675,1139534415481462938),(1676,981901280825409620),(1677,123709958054089),(1678,972894630990553221),(1679,954849442665644116),(1680,11732696745459514335290),(1681,2150098845719152176459066099417092),(1682,1148557008569802909),(1683,314468809833471633322033012780),(1684,1148545462221480112),(1685,604186074354943536044875022504),(1686,123709957603473),(1687,6778429481),(1688,454892702778163205),(1689,140204712829116),(1690,544991084745760809),(1691,382841706011574301),(1692,46733606690845),(1693,1062977069301235887),(1694,247610980067397176060280905734),(1695,436884902144081949),(1696,139104060186781),(1697,8449581680390569533588),(1698,292768063391268881),(1699,1139548161054351517),(1700,1139548160047718557),(1701,140203706294462),(1702,17114456254),(1703,1139548160517644476),(1704,972895727750643848),(1705,9335178535360133603501),(1706,15089819494550180372486),(1707,7969898751338625532039),(1708,9335174021313602404500),(1709,549711270947254737214635131022),(1710,9076798002144061571207),(1711,1121518367436087431),(1712,1139547610493419735),(1713,123709555318944),(1714,140202833764542),(1715,8634089656273023344775),(1716,73753182904656193364926645),(1717,1139541011276013700),(1718,53332622811168),(1719,76473782561669114834043042),(1720,81917643235378),(1721,69823753601046),(1722,9335025395928628043977),(1723,1139528917520589001),(1724,418881499220639797),(1725,139102651064477),(1726,119311306784854),(1727,1837537925454880826),(1728,47834259144711),(1729,1130537661184376980),(1730,94294077202159563629329497809289752055072775804600324),(1731,572010484829167638),(1732,9076798001593970114583),(1733,8560262138234817019975),(1734,1067410293070250020),(1735,1148557009576632508),(1736,1144044063294881966),(1737,454914145738465353),(1738,68917073599636132253114516),(1739,140204712845375),(1740,3579091739247060246597),(1741,139102919237789),(1742,139101979844796),(1743,941309501624598536),(1744,55531176271913),(1745,60480119357478),(1746,16979435581),(1747,57177893363750),(1748,495453140192780361),(1749,495453140394106953),(1750,4949435350481835827335046489514054),(1751,16980025517),(1752,9371702663459204046949),(1753,311992929976338370547801489474),(1754,76771438557433324471173196),(1755,9408839397120100843670),(1756,67103426624814250410000526),(1757,2550317075),(1758,5838782483),(1759,19949194611137382822494212),(1760,10773348927599706152964),(1761,14315123789751604518916),(1762,436899746758762513),(1763,13429698115552707969092),(1764,981897982155816976),(1765,26296571781038489540403204),(1766,9408852905719624155286),(1767,123709957972128),(1768,1139534415213011140),(1769,136903760986196),(1770,1116979029250982008),(1771,83019436843090),(1772,12876304794493026664514),(1773,1031448573777617060),(1774,262463237744553761983627837444),(1775,144294679032498808326202026140991415001134),(1776,9335119966572329345156),(1777,8412679160296561352741),(1778,1135017066924613713),(1779,200118431686700),(1780,1071984268623061157),(1781,21763099804354644795244548),(1782,247607956756593339174915981316),(1783,1148557009912447198),(1784,572017631654699070),(1785,468429892288585764),(1786,1008926177124515936),(1787,1139541563179376841),(1788,262470492037476332790507159556),(1789,14905446628855973748768),(1790,60480119160854),(1791,454892702778335252),(1792,1148557009174233278),(1793,123709488234689),(1794,505136361888357663348114980996),(1795,864795044384989340),(1796,454896551270432813),(1797,19949194611138482535448580),(1798,119687567288493311217205314),(1799,8744770122914773704864),(1800,17614096571487847391846150224063021060),(1801,14295834757),(1802,15952663001182005323465532663205511172),(1803,55528894365737),(1804,292763115253374996),(1805,32038895677780574347837468),(1806,17114603721),(1807,9999654948),(1808,454899300049461268),(1809,4161159209),(1810,57177826205704),(1811,4161183785),(1812,1026932878649893001),(1813,454896551270432809),(1814,1843401),(1815,549493036447842323),(1816,51682885648403),(1817,534850247008262334054359171206),(1819,1139548160517644349),(1820,6980034567),(1821,69825297104934),(1823,1139529467410686085),(1824,468426044132106281),(1826,572014333119701033),(1827,454910295165779973),(1828,4464566981632717209638),(1829,10773132750418941878293),(1830,468429893160902701),(1831,15089914069593136472110),(1832,17614238568164229386743457245607403566),(1833,572008835561627710),(1834,8560257638483816398993),(1835,139102651064468),(1836,572014331978850345),(1837,212949263467218831024366600196),(1838,1139548161256030396),(1839,1319612968828518444),(1840,572023677827686441),(1841,3837377677628094717993),(1842,3173137230899041058820),(1844,495453139924344905),(1845,50583374045252),(1847,103908211408944),(1848,454910297112125460),(1849,810742502202318997),(1850,69827176439887),(1851,2287666510258040610857),(1852,122408203802946889442279428),(1853,1643872141999194156),(1854,3837377666631099293704),(1855,3837377684775725506565),(1856,544991086087839751),(1857,3837359658831538552840),(1858,31435797993689342836023328),(1859,57181181829167),(1861,140203706269759),(1862,2109620692289712730232181590868017),(1863,3837377674879584247878),(1865,1270064577169817627),(1866,14905541226988472623148),(1867,51683154124873),(1868,31435797935129352399659049),(1869,67627347935270),(1870,4685972947613017325607),(1871,292768064666509353),(1872,5838807059),(1873,14647106643978392584196),(1874,3837283095438648746001),(1875,14610298723676822290476),(1876,136352328122421),(1878,7969952817074612125841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e44af841f1681 0x13fc28e851f06c2 0x2d0603c880a86c3 0x22d45538a1b13d1) (w 0x38d61d485ff0642 0xd8627f851f06c2 0xd84234846d1219 0x147c246800707d6)) (q (w 0x13fc29c804d0a3a 0x193c357436192be 0xc462044698cea 0x4ac66c4e3d8056) (w 0x1064026848d000e 0x230460288b69c87 0x38f47214e67917e 0x38f627f853912be))) (q (q (w 0x3362721c2030469 0x34f420c821f14ca 0xf8c2098df894cb 0x3a262b987069cdb) (w 0x13fc28e8e3d0a3d 0x4ac532436186c2 0x7cc11b4e3d809a 0xe541c983150f36)) (q (w 0x1d2c67a84af1be2 0x14e4026812b0e9e 0x1e5a748c95f09fe 0xe4c18a8c8b9916) (w 0x17a46f880bd072a 0x1d1467a84a7095e 0x3a440958deb0e9e 0x13fc29c804d000e)))) (q (q (q (w 0x3a461f083eb12be 0x24ae46b891d1255 0xc5c358822d0c15 0xebc1d882e9067a) (w 0xcdc35e4eab984e 0xc4c301879b076a 0x8e411d8219062a 0x39f673e86731d56)) (q (w 0x24ac3d981b71bd6 0x1d2c3fa877901ba 0x1c095874f0e8a 0x13fc29c804d091a) (w 0xfac2cc859112be 0x39f2495ce9107c2 0x1d5406e81b700da 0x1d2c3fa87790f66))) (q (q (w 0x4ac3a787450e86 0xfac1f0892b1152 0x14e4026848d000e 0x16642c8895f09fe) (w 0x29a40018a6481bb 0x1c06e8ce112ba 0x13fc29c804d091a 0x8d206ec59112be)) (q (w 0xc543cb81f3057e 0x37c40dc8393072a 0x1e1425384af0bd2 0x4ac3a7874519ea) (w 0x13fc29c804d000e 0x24ae1d4859912be 0x2eb473ec69f1579 0xddc38b86bf0742))))) (q (q (q (q (w 0x230441c87091a82 0xfac4958321117e 0x38f206ec0dd0b32 0x3522495c539000e) (w 0x3744954bad8e12 0x37624684ff12be 0x7bc5e18d3d046d 0xb8406f830f0626)) (q (w 0x1af4375811506fa 0x199445c894d1096 0xd842cc80dd0cce 0x147c29c848d009a) (w 0x1c27f895f0a3a 0x2f9c3388c1281bb 0x16746fc43618e32 0xd82495c0fb0b2a))) (q (q (w 0x304e06e851901e2 0xe4c3588c610f2d 0x1d142578df10e52 0x298c07d892b051a) (w 0x14640038c13123a 0x14e402680dd01ae 0x217c5f5895f09fe 0x104c4954c138452)) (q (w 0x27a468088c71076 0x35c0038c13119e 0x13fc29c804d01ba 0x23340e58beb12be) (w 0x301e0138c069827 0x8ea609cc1311ad 0x304a630c027005a 0x24ac48e4c139c8a)))) (q (q (q (w 0x1bac5c9899d0826 0x235c46c88cd11a2 0x14e402680d7000e 0xd825c9c95f09fe) (w 0xd8642989bf06fa 0x20444dfc1cb0f41 0xd861b08c2b108e 0x26fe49d89bf105d)) (q (w 0x1af23d0c7a11041 0x1e8269ec6670cca 0x26fc4ac47a193d2 0x318416183611a93) (w 0x37c628c80f105e6 0x72c20989e91225 0x38f649e89511256 0x104c4958c17127d))) (q (q (w 0x72c28c8c050f42 0x1e8602680d70586 0x34f4748c41f1255 0x5ec27f83b30622) (w 0x3aae02680d70302 0x38f43d089351bf5 0x3ec3a5818102f6 0x14e4755804d01ae)) (q (w 0x3524003895f09fe 0x2e4c6f88eab0586 0x257c06e80071826 0xbd419084ff0a72) (w 0x17fc4f48a908f43 0x2892609c8cd0396 0x146c02f8435139a 0x31026a4c4ff0a72)))))) (q (q (q (q (q (w 0x1e3c28d8c131b82 0x13fc29c804d0e96 0x23340e58d4912be 0x23340e58d491c4a) (w 0x1e8428d802f000e 0xbd406e895f01ae 0x309c1e24c1389fe 0x37c65f58bf1071e)) (q (w 0x304a71ec3dd08dd 0x382c06b874b1be2 0x1c3d0851b005e 0x257c27f8539009a) (w 0x1e5a3d0c2f501ba 0x5ac0c342b98572 0xb8417682ef062e 0x61e11a81ef061e))) (q (q (w 0xcc23d0c3210f41 0x37c63d08c138df2 0x1cb4257870108dd 0x7dc5324eaf8e5e) (w 0x14e4026812b13d6 0x147428f848d12be 0x3ace0038eb189fe 0x388a75ac34f13e5)) (q (w 0x324a711c39305d2 0x22bc2b98a2500be 0x14640178e3519c2 0x13fc29c804d000e) (w 0xea450d895f01ae 0x1e846f880dd116a 0x104c4f488ae9d6f 0x1340038e0b1256)))) (q (q (q (w 0x35c45c84ff0a72 0x6c4324eb992be 0xa1c0cb839902ba 0xad46a08377078e) (w 0x9407d8c611072 0x3c475b851b1d72 0x13fc06e88b51436 0x8a46f883a90f42)) (q (w 0x3ae60618dea9d6f 0x9a41398ebb8476 0xf846334ebd800e 0x7c475e82fa98cf) (w 0xe541c98797014e 0xfbc22e84871c4e 0x1d846aa87bd0832 0x1c07b80ff0e8a))) (q (q (w 0x3afe27f82e31a7a 0x187617181f10c39 0x3b061af826918f1 0x34bc711861d05f6) (w 0x1d143d382e31a7a 0x3acc07e80ff01ee 0x13fc29c804d000e 0x3adc6f883a912be)) (q (w 0x18760fb861c9d67 0x1e8675987a1117d 0x3b0202ec0a900b9 0x187417d8df10752) (w 0x3fc3a287a71c46 0xb8c0958eb101fa 0x13475987a1129a 0x1c27f895f0a72))))) (q (q (q (q (w 0x129c24384da8f43 0x146c2f181b319c2 0x1d3c2cc8ab90fae 0x14e402680071c16) (w 0x37c64af80d709fe 0x3106013802d1881 0x37c63d080dd1be2 0x3ace38183330e59)) (q (w 0xc541af82690469 0xbec7138eb7871e 0x1d143d38e230c3a 0xb8c0958eb101fe) (w 0x2fac0038df11512 0x257c27f8539009a 0x104c1f747a18f42 0x1f643ee87950f72))) (q (q (w 0x30a3d3c48d0b3e 0x1ee611c806d09b2 0xae23eec1d513d1 0x193c30b42b9857e) (w 0x37ac11b42bf8cea 0x1d143cb82b9051e 0x2e4c4544df1800e 0x1a8e22e86a29727)) (q (w 0xb1a711c6b10679 0xb1e26c80bf817e 0x3ac60038eb90471 0x1e5a75cc233017d) (w 0x3362760c2350432 0x3b0e28e851f091a 0x1112762c21f1a45 0x1f32222c45d0d46)))) (q (q (q (w 0xf1a19bc581066e 0x7d44f54ec786ee 0x10647614ec981fe 0x3b2e76484ff19aa) (w 0xd5c1a88c271d81 0x146a760c2e305f6 0x1f842224e3d9c7a 0x2443dc44458e9e)) (q (w 0x12542448eb08f73 0x1f5c14b87b98f72 0x1d543a2875b0e9e 0x1ee2766c0070e86) (w 0x1d3c3eb8ecd014e 0x1d543a287610eb6 0x1ee6003821f0e86 0x2fa163c091058d))) (q (q (w 0x29c16384950912 0x1f5c3dc8da70466 0x1e8c3b0875b0e9e 0x1d143c281bd043e) (w 0xa6c053475b800e 0x3ac46d38eb88537 0x146c66c84870922 0x7c476281bd0eb6)) (q (w 0x1e8c3c282e31a7a 0x1114713829b043e 0x1d143b084ff01fa 0xcd46f84445800e) (w 0x8d417d875b84d2 0xb8c69e821f088a 0x1c75d444589fe 0x1ee411880be8f73))))))) (q (q (q (q (q (q (w 0x10646978444817f 0x4ac0038ec91d96 0xc844684445825a 0x24aa75cc8b91be3) (w 0x3aee1f08a6b182e 0x56c6f581b10311 0x146c66c84611926 0x1d143bc84ff1d56)) (q (w 0x3b36003812d0256 0xc8445a8573168d 0x3ac40d78d49144a 0x17c28d8cd9090e) (w 0x324c053892b043e 0x1d8417984ff0a72 0x257c096812b0e8a 0x5cc1d94a25800e))) (q (q (w 0x6c435a83110b0e 0x3a2441741739d8a 0x2bea1d9c1291222 0x280c38988c10d7e) (w 0x26c449d4ecf8766 0x1bfc767893d116a 0x180428d86bd1726 0x13fc6f5823b0c0e)) (q (w 0x19c4078895f000e 0x5fc0bd80c28c0f 0x111471a8d488187 0x13fc28d895f0a72) (w 0x20043478b609727 0xcec35e4d498e9e 0xc8445a4e35862e 0x2f4e5e98d489d9f)))) (q (q (q (w 0x1e5c248826d1d99 0xe2466c82351a7a 0x146c18a8311071a 0x1d1427f8eab078a) (w 0xc46003812d0256 0x289410f82451c85 0x336422e84630922 0x1c095874b0f1e)) (q (w 0x22e2512c95f025a 0x146c7488bf397e6 0x13fc29c8311144a 0x4b4003812b05e6) (w 0x37ac649431192be 0x4b409580070586 0x111406e8ce10622 0x1e844af84ff0a72))) (q (q (w 0xc5c19c8188944b 0x2f415c82e9066a 0x1244649821f1bd6 0x1c3a2851919b2) (w 0x2f4748851a817b 0x33841888a251d72 0xbcc096812b000e 0x13fc29c844501ba)) (q (w 0x3aea0c4c7a112be 0x161a188c4ff0826 0xc5c75886b502e2 0x352426c829d053e) (w 0x2d8410f874f0fae 0x5cc5c981af000e 0x8d43318deb03e6 0x87c5b08e25121a))))) (q (q (q (q (w 0x4ac09682f30622 0x111406e8519000e 0x1e844af84ff0a72 0x1e5a0b8c18907ce) (w 0xe24645417383e6 0xa7e1e28315071a 0x13fc29c841f02e1 0x1e5c711860882e3)) (q (w 0xc5418981f30c0e 0x30c75887b90432 0x3aac49584a70962 0x6040bf817502f6) (w 0x1d140b8851b182e 0x37417981890622 0x13fc29c87a1088a 0x1c4af812b025a))) (q (q (w 0x62420f8bd28187 0x4b427f85390f42 0x30c003895f0256 0x14e422280dd1882) (w 0x2532061c4ff12be 0x5c64a8893f180a 0x5d646b8c05119d 0x234449f8bad1299)) (q (w 0x3b2a0bfc9511096 0x257c003804d0256 0x62628c84ff0a72 0x8e417c83150769) (w 0x1ecc0db8deb1d82 0x35c07f874b0e8a 0x13fc29c804d000e 0xb8c69e431192be)))) (q (q (q (w 0xc4627f8311078b 0xb941a883af1ced 0x1d2c3a28c270f66 0x13400380d701fe) (w 0xc440b884ff0a72 0x62428f8ce112be 0x257467a417189fe 0x35540b8817f0623)) (q (w 0x2a2400381890a3e 0x257c27f8539009a 0x5fe15f88c682e3 0x3fc66c84870bc5) (w 0x5c428e851b01ae 0x13fc29c804d000e 0x1e840618ce112be 0x166462082f282e3))) (q (q (w 0x5c40c4c0dd0186 0xbc0da82f2888b 0x12c627f851b0bce 0x399c501817511b1) (w 0x17940d98dea8c0f 0x1c66c84871926 0xbc02682f31b32 0x257c06b851b0a72)) (q (w 0x5c406e80c309fe 0xbce6978171888a 0x2f8446b41898312 0x111611488a910be) (w 0x6c00e8b351b1d 0x1ce426480b90d7e 0x22fc1d089ab157a 0x55419088c10452)))))) (q (q (q (q (q (w 0xb8435a84450b0e 0x37ac18b81ef0176 0x1a1c14e8235051a 0x87c6a48e250af6) (w 0x25742a1890d16c2 0x29ac09480f10f42 0x1d3c1f380c30962 0x5c40c4851b07d6)) (q (w 0x1c27f8539009a 0xbcc06e895f01ae 0x24442668ea48187 0x34b44f485f3105e) (w 0x55620c891081bb 0x27cc1a78ae71661 0x106c73641718cea 0xcfc4fe418987ba))) (q (q (w 0x9fc3658b3914ba 0x193c15f861303ce 0x1c2458b86750dce 0x15cc67842f38452) (w 0x150e3858b8e888b 0x373c2f9871309c6 0x1a3c31845e583aa 0x27f60e584448f43)) (q (w 0x1d124a9c04912a5 0x11411b4a259d02 0x254e4a9853d0096 0x1c2c2718017041d) (w 0x2cc465f85f306fe 0x2424420867513e6 0x2b9e0e58229088a 0x350259cc4190875)))) (q (q (q (w 0xdc6744b8f8cea 0xbf25c9c61b006f 0xd74180424b8496 0x4ac39f4bad83e2) (w 0x167c3d387d90a7a 0x4ac07147a7891a 0x86425986308fb3 0x1d3c002841908de)) (q (w 0xd540bb87d91d86 0x160c6c08d3d1d92 0x147c24682e305fa 0x27ac0f884ff0a3a) (w 0x2f86095853c97a7 0x29a43a28c418832 0x2f4c3d385a91c1a 0x147428f8583091a))) (q (q (w 0xb8c6c08d3d1d92 0x7c476247a789fe 0x1d143a58d3d1d82 0xb8c6c087a701ee) (w 0x2f4e764800709fe 0x389c318829d0d1d 0x11dc20c8c8b843e 0xb8c69e846708c2)) (q (w 0x18c2649c80109fe 0x33c62598ce9843e 0x1fac2d98d2d895a 0x324e6aa8c931b33) (w 0x87c71387270c61 0x6f46498ebf1c47 0x3dc39f878101fa 0x35546cc4c93800e))))) (q (q (q (q (w 0x33ec29b8e229b33 0x324c28d857d1b32 0x3b2406187a717a6 0x1c27f82e31b02) (w 0x324e29b8cfa97a7 0x322a0bfc17f119d 0x2f4c2d485ab1926 0x1c3d38d551002)) (q (w 0x13fc1718d810186 0x1ee411882c68f4f 0x1d6426c8ebd0122 0x29c003873f0f3e) (w 0x1d0c3af81f70432 0x1e040de83e107ce 0x2a12163c0070e7e 0xb1a26cc1f70eb6))) (q (q (w 0x34f41f084d90fae 0x2fa163c4ff05c6 0x12a425a8ebd0122 0x6f426c8219058e) (w 0xb8c69e83e107ce 0x355407e81f709fe 0x1cfc3cf87810eb2 0x167a048c00701ee)) (q (w 0x146a05fcbe50afa 0x7dc27f80bf0122 0x1c6aa87e101fa 0x383467a88ba8123) (w 0x1d1476080910b52 0xbec07b8d550e96 0x36043d381f713d6 0x13fc1718ec91a7a)))) (q (q (q (w 0x2a02048c0c3000e 0x2cc4703870d03ce 0x261c37387190e26 0x98205fc229116e) (w 0x1e3a0dec2c30362 0x110463783ef0f76 0x12a429e80450096 0x14f2130c001095a)) (q (w 0x106c0318c6f0096 0x9843e38a690f1e 0x27f442042618002 0x12d63688612858f) (w 0x308a26cc0f51255 0x16c433787c7037a 0x22d42d181cb1cce 0x147c24685831172))) (q (q (w 0x33a20dec4ff0a3a 0x1ce45a3859f8d0e 0x31043a747598742 0x1d6446085b108de) (w 0x11942b988af07c6 0x22e413081bd1152 0x160c2d18007116a 0x13fc28e851f091a)) (q (w 0x36cc602893e837b 0x2daa3accd2d1b6a 0x39143ac475b8256 0x2fcc6968db28eb3) (w 0xac11b4781800e 0x1e7e6de874f0062 0x1ee623787a7843e 0x16c400384ff04c2)))))))) (q (q (q (q (q (q (q (w 0x6f43ac87811be2 0x147428f848d0b06 0x3720dec00709fe 0x25342d18db3095a) (w 0x1ee206ec93b0396 0x253413080dd0b62 0x147c2c1848d037a 0x6f600384ff0a3a)) (q (w 0x31ba3acc32111b1 0x1ee610e87818092 0x4b410e87810a79 0x304a3c0c7890e86) (w 0x1ee43d348bb8752 0x118423684770f22 0x13fc29b8b1908ef 0x1ce23dcc02f000e))) (q (q (w 0x18bc34386b914a2 0x168c495c21f19d2 0x2b45314a518186 0xe1c15e81ab030e) (w 0x1a418b8ec51062 0x87c3178c6f0d72 0x8a444586eb01e2 0x1e1c528893d0396)) (q (w 0x372c39f8cd902da 0x14f409480d7025a 0x11b4230857b0f72 0x30c2d1800709fe) (w 0x1e020c3c02f0122 0x61c2d987e31d42 0x244061800709fe 0x2440de8d2d005e)))) (q (q (q (w 0x197a0c3c8bb0186 0xc6c18e86b9071a 0x16cc3f287fd043e 0x11b62be84ad0a6e) (w 0x3ec63082c306c1 0x3c42d987e30f02 0x11b429e80d70afa 0x6f427f80070a36)) (q (w 0x61c28d846d19e2 0x22ec061809109fe 0x6040bd83b6830f 0x36f423b8e1486c3) (w 0x14dc10f84211632 0x168c003892b09fe 0xbc722818712b2 0x34b40618091037a))) (q (q (w 0x2c9c488446d8186 0x37424489bf13d2 0x72c236851b0afa 0x39140c3893b12b2) (w 0x61e061800709fe 0xe6a236c7591181 0x8a4131439b8452 0xe66114839884c7)) (q (w 0xde223bc22914e5 0x8a41b243798452 0x197e1148b3486cb 0x2cfa3acc22914c5) (w 0x8a400b47b98452 0x76114801c802f 0x312a010c2290041 0x8a459947e38452))))) (q (q (q (q (w 0x26fe1148c4c8ffb 0x314a528c2291879 0x8a46364a638452 0x2a061148c2094e7) (w 0x35ba22fc22908bd 0x8a46b34b338452 0x2cfe1148c38966b 0xa12272c22909c9)) (q (w 0x8a462842858452 0x8a61148a9896d7 0x61c23687090c0d 0xae2236c22b0122) (w 0x1d146f58231177a 0x1c9c6744231800e 0xc3c1708c93062e 0x8d40f7817f06e2))) (q (q (w 0x37c423783dd0462 0x16bc07881870dd6 0x1e7c1ed846d0b62 0x2c3c39f878718de) (w 0xbc10f8dbd000e 0x8ac0618091037a 0xf7422288ae82ff 0x22d445c8a1b08de)) (q (w 0x168c003879f02fe 0x16c42d781870122 0x87c58780c308da 0x3ae426c417f8456) (w 0x5fc28d8c071b7e 0x16c410f8dbd161e 0x13fc0de818708da 0x8ac00380910186)))) (q (q (q (w 0x6f61748e3482ff 0x1a3c35c829d062d 0x8c610f8ce90c5e 0x2f418e829b1d61) (w 0x37ac0d982310a6e 0x11bc24383dd0922 0x5fc2d285ab0b52 0x1e7c4008dbf0186)) (q (w 0x31bc27f87810ebe 0x36f4587873f0f0e 0xbc10f8091000e 0x299467440bd8456) (w 0x2f423182318cc6 0x1c10f8dbd161e 0x36f46038100817b 0x1e543b1821f0537))) (q (q (w 0x146c2cc859717e6 0x1c04884ff017a 0x5fc2d285ab0b52 0x33d205ec22b0186) (w 0x165c5f982610f4e 0x13fc05e851d0a3e 0x16ac2d480070122 0x8ac061817f0b4a)) (q (w 0x6d45fb846e817b 0xbc0038dbf0e9e 0x121c21c8cd88573 0x1e1c28d85eb18de) (w 0x36fc39f8599036a 0x11ba170c007180e 0x147c2cb879f0462 0x36f458782e10a3a)))))) (q (q (q (q (q (w 0x16a42d280bd043e 0x24406184ff02fe 0x235a05ec22b000e 0x8c645f817f8642) (w 0x3702170c1311015 0x1d9c4a9847d0f1a 0x24427f81011b7e 0x8d2231c22b000e)) (q (w 0x8c2236c1ef056a 0x8c605e822b0122 0x118a23ec01710c9 0xe343cd44639d42) (w 0x3d413082b88c0f 0x17ac28e851b090e 0x24427f81b50b32 0x16942d4894d000e))) (q (q (w 0x8c411581870186 0xbc231475f817a 0x1d7c27f851d0a36 0x147c130879e88c7) (w 0x33d43b5821f0536 0x16943af84630b2e 0x8c44a681870b52 0x24406184ff017a)) (q (w 0x36ca05ec22b000e 0x244864187800e 0x16a42d28e0d144a 0x6f46908e488013) (w 0x13fc2fd8b61043e 0xfac7508a250f5e 0x2f427f851b000e 0x279a118c22b0186)))) (q (q (q (w 0xba418e81f3072a 0x4b46c0821d12a6 0x16bc2d887c90e8a 0xfac1f38ea10462) (w 0x1c06184ff0a36 0x147a118c0bd0456 0x39fc486426189b2 0x17ec6238e810902)) (q (w 0xa6e05e800709fe 0x30c11884638afa 0xf9c00442318456 0x30c27f851b07d6) (w 0x1d7e11580bd000e 0x1c06183eb0011 0x1d7c2cb80bd0456 0xd8c5e08bba8ecf))) (q (q (w 0x1fcc3b3851f0012 0x16943af85970f8e 0x1c06184ff0b52 0x61c004c22b017a) (w 0x2f427f851b07ce 0x61e11580c3095a 0x5c1b1c0211015 0x28cc27484df166a)) (q (w 0x15cc4ac81870af6 0x2f427f8a6b1222 0xa7a0c3c0091276 0x372c1d987450586) (w 0x61c29e812b025a 0x29ac28d80f107d6 0x1c04884ff0a3a 0x24ec1158231017a))))) (q (q (q (q (w 0x93c3f241878012 0xc642d9838d0712 0x7cc28f86b91b96 0x2f941f3848103f2) (w 0x1c04884ff0cde 0x15f40048231017a 0x37214fc22b0186 0x167406e43b388ba)) (q (w 0x61c2be83b3053e 0x2411580070186 0x22d4615884681bb 0xa347408d48830f) (w 0x21d400389af0eb2 0x119c0c380f5127a 0x24445a893d0536 0xfac28e80dd0012))) (q (q (w 0x2f427f822b0a36 0x2464fe89128013 0x87c3438e8b1c91 0x168c04885a316c2) (w 0x2405e8a6b0186 0x30c231822b09fe 0x261188e450456 0x243318b610179)) (q (w 0x2f61718d808013 0x24061c3291149 0x12b4254843a81bb 0x37606e88d6830f) (w 0x229a118c0bd1aa9 0x2364004829b8652 0x22432c8b00853f 0x8400e847c8767)))) (q (q (q (w 0x1a7c350861288c7 0x1b2c34983651722 0xe841b987390d7e 0x74c1ed88570b46) (w 0x11f644680fd106e 0x137e32882071371 0x117622e84610b65 0x10842378d5513e9)) (q (w 0x1a1c28d899307ce 0x2427f83a10e72 0x16942d480070b46 0x1ffa230c4ff0a3a) (w 0x119234fc0170042 0x29ac44a86a18ae6 0xca400484ff1136 0x11f2230c5a308c2))) (q (q (w 0x227428e851b1322 0x1184194800909fe 0x1ee214dc0090536 0xe9468244619906) (w 0x98a3afc75908fb 0xbcc4634767874a 0x11bc1f383dd119e 0x147428d8d5507b6)) (q (w 0x16a42d289f5017a 0x3742d1800909fe 0x1dae14d88d91186 0x1c6435f869d14b9) (w 0x1e062f987090e2e 0x1afc5c584990e25 0x35945ae8ca5155a 0x1e0423b8709074a))))))) (q (q (q (q (q (q (w 0x3f441d8a1f0be6 0x2d46ad81aa8f1b 0x1e3428e47a7826a 0x23643b588cd13ea) (w 0x13fc06e829b10be 0x8c206ec5a30012 0x4b45e4423189fe 0xe343ad83bb0e8a)) (q (w 0x2ea411888be8537 0xc94452476b92ea 0x16a43b5846e8f1b 0x245d4878d0b4a) (w 0x13e416d842c8ed7 0x20bc32880890f5f 0x6bc0db89451222 0xf9c24383dd0bd6))) (q (q (w 0x2429988a50ed6 0x37427f851b07b6 0x97612e896e8ed7 0x9723c6c0090f19) (w 0x196422a425d85c6 0x5c00e83628fcb 0x196e2b9865a86c7 0xbec2c582670769)) (q (w 0xd5c1118796921b 0x18c418a890d06a2 0x4a432d873b0bfe 0x36cc25684b30a7a) (w 0x24ec00488a509fe 0x1fac171845d0e8a 0x14dc313831a9323 0x243418a87a09373)))) (q (q (q (w 0xd5c3cd47a185c6 0x326c3d08a2586a2 0x4a432d873b0bfe 0x161435e89b90a7a) (w 0x1d2c0ea899108ce 0x2f417188511002 0x24ec07e80f70462 0x1dac00488a5117e)) (q (w 0x146c01780f1000e 0x13fc06e878d0a3a 0x122e2b9848a88cf 0x1dae32886750c2d) (w 0x14f44dc83890f9d 0x4046e580d90eb6 0x99c5a24101800e 0xba44fd8e4d077a))) (q (q (w 0xa6c15c8d810d72 0xbd408081b501ea 0x16a43e38975005e 0xf9c70687650b4a) (w 0x1c27f80dd0a36 0x119c69288368537 0x1e36004889d114e 0x29a420dc41b0a79)) (q (w 0x17ac15c8487025a 0x1e343d0c1b501ea 0x16942d4800705ea 0x25d427f851b005e) (w 0xa6e192829b01ba 0x2444d89fd1129 0xf84192829b0b46 0xece2b983b28537))))) (q (q (q (q (w 0xa6e27f829b0a35 0x2c5a3c6c3a51a1d 0x227438487cf8ebe 0x168c0048857114e) (w 0xa6e233829b064a 0x4a40a38d8b0a79 0x26e60f382629323 0x11bc3b282310201)) (q (w 0x16a427f8e0d0f8e 0x196421641018b4a 0x22441484f905b6 0x17ac48481bf036e) (w 0xf9c24383dd113a 0x24299816d0202 0x146c01783db000e 0x1d9606e84ff0a3a))) (q (q (w 0x8c407a866b0571 0x1c1f3846f0202 0x13fc28e851b005e 0xae606e85a50b52) (w 0xae445b8b7f1091 0xae606e829b0eca 0x194c29e841117f9 0x22bc6e588190112)) (q (w 0x1e341b689b88ecb 0x1c2458b876b09be 0x1d9405e825d0252 0x17ac0d781b71176) (w 0x5b4080848707ba 0xbc1ed80070b46 0xa6c27f851d0a36 0x97615c80dd08ce)))) (q (q (q (w 0xbc27f87a11071 0xf74179884086db 0x9741b68b7f0202 0x16a42d282b90bfe) (w 0xf6c00384670b46 0xa6c28e851b005e 0x111212ec4ff01ba 0xae645a8aa703aa)) (q (w 0xbce25684b31325 0xbcc6d985851799 0x1c11887eb08ba 0x97417184ff0a3a) (w 0x1e340948b1885e7 0xfbc3c0847706db 0x6fc179893310f2 0x8c43de87eb08ba))) (q (q (w 0xbc00385a30572 0x13fc14d851d0a36 0x2a9a15cc25d08ce 0xbce2d188b513fa) (w 0x21244238a6b058d 0x168c15c82f301fa 0x13fc14d851d0a36 0x4b420d425d84ba)) (q (w 0x6fc0e588468573 0x119c602825c858f 0x194c3d7883084bb 0x17ac48981b70112) (w 0xf9c24383dd128e 0xf6c00385330202 0x24453851b005e 0x230407e8853037e)))))) (q (q (q (q (q (w 0x13fc06e829b0a3a 0x29ac04840dd84ba 0x1792048c93d0b46 0x2444a386e70cea) (w 0x3f442980dd127a 0x13fc28e825d1182 0x24614d84670b46 0x3760df81c71021)) (q (w 0x9764d88c2b1075 0x361214dc1bf106d 0x1d7c4d742f38712 0x1176192889a8837) (w 0x119e42b841b1149 0x119a26fc78d0eb1 0x16162d18009064a 0x17ec17582f30eb5))) (q (q (w 0x22ac73383eb0e8a 0x10c179c4ff0a3e 0x3c4083811310ca 0x16a42be85970f92) (w 0x22a42cc88391156 0x1614004888d0652 0x19ac17945e58122 0x940808e670cd7)) (q (w 0x1f24098813510ca 0x22ac2d4857d0b2e 0x223419488a90b32 0x161445a80910012) (w 0x10bc3358a688ebf 0x4040a9851f0af2 0x14cc28b802500fe 0x165c3e486f909fe)))) (q (q (q (w 0x6fc45585a90afa 0xca445485991072 0x17940488009111a 0x19ae3af8585116a) (w 0x4043b2c02d187d 0x1f2473382f30a32 0x15f42cb88ab0b52 0x2444683291152)) (q (w 0x57433588650086 0x6fc2d1875f050a 0x166441c885b0bca 0x4062c288b50122) (w 0xdb2179c3291151 0x1e021b6c8af09fe 0x15f46d945e588ee 0xf8405f459d8b3a))) (q (q (w 0x20e42ce818707b6 0x176417983a91156 0x15cc4578009111a 0x168c45f81cb0be2) (w 0x17942c281010122 0x72c2f8857306da 0x216c2d188bf0202 0xb4c13140bf8b0a)) (q (w 0x196412181018596 0x1d6c74987d885e7 0xbfc28f80310e8a 0x13fc05e82e30462) (w 0x3014499436d8efe 0x2540af82628b0b 0x167623b819b032e 0x33d42cb836d0f91))))) (q (q (q (q (w 0x2fc2cc80070b52 0x147a335c0910afa 0x16cc24687eb1aaa 0x1f6a2d9c57d1b66) (w 0x16cc35187e106da 0x1d7e27f80bd0afa 0xca4466477f800e 0xb8c3bf8d370f03)) (q (w 0x244004866b1136 0x1e1c100466b817e 0x76c0ea883a8eff 0x13de2b984f68f43) (w 0x3023d7c329118d 0x1af23edc26f04ce 0x1d7c04847eb8c4e 0x2fc003866b0bb2))) (q (q (w 0x1af430182008cd7 0x1d3c39f87cd0f0e 0xd540bb835d0fb2 0x27ac17e851f0062) (w 0xb8c003866b01fa 0x2427f80bf017a 0x236205fc0910afa 0x22ee453866b8652)) (q (w 0x244dcc325114d 0xc944604a33817e 0x33d4706836d14cb 0x15f42d485990b2e) (w 0x23fc00488a70122 0x34dc335436d817e 0x28cc46082e30ebe 0x2fc45388ff06da)))) (q (q (q (w 0x115a048c0090122 0x12c428e40bf8cb2 0x2243f2436d89fe 0xf6c2088431118e) (w 0x130c39944b1899a 0x132400e80b88ebf 0x29cc0af89ab0352 0xddc42c83c7059a)) (q (w 0x278c0dc80bb114a 0x1f242bd89f51512 0x179c2f184a7090e 0x7241d0853910ae) (w 0xbc3a28785111e 0x1c27f851d0a36 0x267435f8e7c8177 0x20dc1bb8d41078e))) (q (q (w 0x72405d8599114a 0x4a4095812d0742 0x244004888f12be 0x180c19b86bc8177) (w 0xc476186038e9e 0x1f964f58a3d0a3e 0x178a4d5c3290175 0x13fc28d85390962)) (q (w 0x28ce15387588963 0x29a62e685d51715 0x2a66384867b0e25 0x2442584b018dd6) (w 0x1f9205dc9ab0176 0x8c418844b185c6 0x257c09584b10fcb 0x13fc05e85390832))))))))) (q (q (q (q (q (q (q (q (w 0x235c12e88a90963 0x1c05d80910b32 0x34c430140bb9356 0x97628f82ff05fa) (w 0x129c21887d709b5 0xdb40db8d55090e 0x179c4ba85e30a36 0x13fc29c804d000e)) (q (w 0xc9445f436d92be 0x30ac4464603914a 0x1d946df47d7906e 0x20623b2c0070a32) (w 0x1ecc22a81b709f2 0x2a9c3a280890cb2 0x1d9428f83db07d6 0x10440038e67180a))) (q (q (w 0x4ac27f8539009a 0x166430187d71856 0x2444af836d0012 0x7401147658176) (w 0x17543d9c0170042 0x20d4580841b0b9a 0x2430187651072 0x24405d836d0b32)) (q (w 0x24405d836d0962 0xb2423b40bb800e 0x13b404b80d30336 0x1f4207842c8963) (w 0xa12207c4b100fb 0x244fa442d82ba 0x1176004845c8963 0x117419285c708cd)))) (q (q (q (w 0xeca22ec0bb0012 0x29ac733446787b6 0x3c432d88af09fe 0x257c094851d0396) (w 0x13fc22e888d116a 0x180e04880bb0012 0x9823b2c5c70835 0x165427f84130312)) (q (w 0x9842f2883884c3 0x1e3429c8573115e 0x4b42e381cb0be2 0x22fc4af81290256) (w 0x180c22e885b116a 0x2ec04884ff000e 0x104e0188ec284c3 0x117600487811135))) (q (q (w 0x147417f825d0825 0x1c143cd44138a3e 0x17ec64d846f0d7a 0xd5c7044603883e) (w 0x17ec24086028e0b 0x180e17184ff0e0a 0x1f5e2c583510f35 0x1d2c49d86030b09)) (q (w 0x16164738d5501fe 0x4ac2c284190825 0x257c29c804d05c6 0x24427f88e708ba) (w 0x179222ec2610176 0x9ec0cd45858f1a 0xd940af83c704c6 0x171c1d0878d0352))))) (q (q (q (q (w 0x9ee42b888f106e 0x14e432d84190f5d 0x1e844af812904f6 0x2427f80f101fa) (w 0x9ee22e82610122 0xc4136825d1bd9 0x27ac17e851d0a3e 0xb8c05e895f0256)) (q (w 0x24400484ff04f6 0x6ea13dc00704c2 0x171c2c241bb8182 0x215c45288370b0b) (w 0x4a432d81548c07 0x1e3443485e482ab 0x196c0aa84190b8e 0x3c409480090c06))) (q (q (w 0x117427f8539058e 0x98407e809112be 0x106442041558176 0xb1c301865b02aa) (w 0x4a400480f101fa 0x2444af84ff0a72 0x2ee05d826108ba 0x37b20aac01d0d3d)) (q (w 0xbf412e803106ae 0x147c171812b13d6 0x14e402680bb0a3a 0x984003827b12be) (w 0x2ee048800909fe 0xa7a12ec59910a5 0x2ec4dc42618176 0xc441b6427b8012)))) (q (q (q (w 0x24453865b127a 0x1346aa80f10252 0x6fc47f84ff0a72 0x214c048826112be) (w 0x2ec13d88c101fa 0x98420c891284c3 0x2ec04884ff0a72 0xb8c095841284c3)) (q (w 0x13fc29c804d11fe 0x2ec13d88c112be 0x14e420c82610122 0x3632048c4ff0122) (w 0x1c943f540bb83de 0x6aa130c3190636 0x1d3c71e427b870e 0x4c4216429f89b2))) (q (q (w 0x3ec07a829e8623 0x13fc6b9853c853f 0x355a1b6c091071e 0x9c21f44138ae6) (w 0x3842216c3e30a3e 0x1224337445d87c6 0x147c28d843b053e 0x13fc4fe889508ba)) (q (w 0x16c42d785a31122 0x2404885ab1136 0x1d6c1b68537025a 0x179604884b1071e) (w 0xe3c39786291c75 0x180e04884ff0a72 0xef22f2c4b10bca 0x7c188469f84ce)))))) (q (q (q (q (q (w 0x147c14f8dca8623 0x1d6c27f845d085a 0x4b42588091071e 0x179619285e48f43) (w 0x22ba3f5c5fb0901 0x22d429b87a113fa 0x16ac2d785b106da 0x179445586030b46)) (q (w 0x17ca1b6c0910962 0x137422044b189c6 0x14f40c280450362 0x11740c4815b04de) (w 0xc0417382e50402 0x2427f83591a6e 0x1f4c28c85ab06da 0x1e443e2877b0f32))) (q (q (w 0x16c42d7848d08de 0xf841f183cb0122 0x279c5d383b482b7 0xc41f78e211d2a) (w 0x34dc18086b505ca 0x14641b6815b06b2 0x12343ca87b50f8e 0xf2c04885af0b62)) (q (w 0x16bc2d5848d0cde 0x56e1e580910b62 0x194433a86e70969 0xecc4634185997e) (w 0x17960ea865a8313 0x11bc3bdc4890875 0x10b4095874f08ba 0x13fc05e84190a7a)))) (q (q (q (w 0x16c42d7836d000e 0x14dc130442d8122 0xa5c0dd83ba84c3 0x1f5a0ddc38f151a) (w 0x1fac29bc90d06ae 0x1e143a9806f0376 0x1cfc3a58489092a 0x147c07f866f0e8a)) (q (w 0xb8c69b838f000e 0x4ac2d885af02b6 0x2f421682610a7a 0xdb4004809105c6) (w 0x196c3d7415b89fe 0x3c407e82c70913 0x37e23d0c5d9092b 0x147c17f848d0062))) (q (q (w 0x4a4095815b0f42 0x16c421682610a7a 0x13fc05e82e30b5e 0x17641b68091000e) (w 0x176424a851e84c3 0x1e5c1ca8eae892b 0xc4136874f0e8a 0x35e417f87a19d66)) (q (w 0x338424a8519091a 0x180c4af81290256 0x2f417182611342 0xdb4048800709fe) (w 0x16ac0ad878084c3 0x1e8224ac2610122 0x147c17f82fd091a 0x3023d0c00705c6))))) (q (q (q (q (w 0xbea139c27304d2 0x1e5c0dc82730fb6 0x12dc1ca83930bd2 0x165c67a8eaf094e) (w 0x1e144d0800705c6 0x1d4c037878104e7 0x3fc11887450e7e 0x4ac67087a101fa)) (q (w 0x12544d0860312be 0x13fc05e800904c2 0x9861b68091000e 0xb8c1c781bb0a6d) (w 0xca40c441bb800e 0x124424381bb0f02 0x1174237806f07ce 0x242d585af0b62))) (q (q (w 0x3f428d83db0122 0x1d143c2874b0462 0x2f407f873f0ea6 0x98428e80f7000e) (w 0x1e020c4c36d09fe 0x6ee07882c70912 0xfbc23785fb10f5 0x12262f184a7090e)) (q (w 0x257c20c81290376 0x1ef40c489a10c06 0x147407e80ff0462 0x13fc17182610a36) (w 0x6261b68091000e 0x56c44a86a1111d 0x16ac44d85a3085a 0x56e0c480090122)))) (q (q (q (w 0x229424283e715cd 0x3f4118845d08de 0x146c28e83db01ee 0x16bc2d8889b02b6) (w 0xbd400485a30b56 0x24400384ff017a 0x1ffa0adc18906da 0x5742b984130066)) (q (w 0xddc13981971136 0x1cfc3a988a500de 0x3fc11888370e8a 0x1e8444a80f101fa) (w 0x268427f80bd19c2 0x7244af812b0252 0x1c0ad8603111e 0x624004836d0122))) (q (q (w 0xcc1438e048377 0x15cc7448d411606 0x226a019c3770392 0x225445280330912) (w 0x8c420c88370f7a 0x147407880fd01fe 0x223c09481bb0a36 0x56c4d0860312be)) (q (w 0x13fc17180090312 0xce1b68091000e 0x22e2048ca73078d 0xcc004889f064a) (w 0x13fc33387688013 0x2601980090cca 0x2ac2019c48d0cdd 0x2a545b1415b840e))))))) (q (q (q (q (q (q (w 0x6dc554418984c6 0x98627d85f68377 0x1aaa139c5c50961 0x173447a42878d2a) (w 0x104e2e6873886db 0x10b62cc8a0b109d 0x122633a86510c29 0x6aa248c68304c5)) (q (w 0x38e43a74495854a 0x202a25bc95d08de 0x372a29bc07f00ee 0x13fc7384573805a) (w 0x19be1f5851e8c07 0x1a8641c83771151 0x1ee23d0caad11e9 0x344c23b47af98aa))) (q (q (w 0x8ac00489ce8f7b 0x107c2d885388fa7 0x19dc1fa8616883f 0xdb62ea836c8b63) (w 0x18323edc3a30201 0x21ee35e851f05ee 0xb824bac2e31039 0xc45ad42e1826a)) (q (w 0x3f42f2884e9357 0x11c31745e581e2 0x33d428d4047887e 0x279e11589829373) (w 0x23d24fec3a31541 0xa142f9816109c6 0x282e0ea8dcf1106 0x23d254ac00912a9)))) (q (q (q (w 0x20cc2dd8aa189de 0x1aba554c5f70be2 0xcbc54a4ab189d6 0x2b9e1128ddc952b) (w 0x56a580c59715f9 0xc428f4b0f8da2 0xbf259ac2ff1d86 0x1f2c1a884471aaa)) (q (w 0x1fac35e846f0f8a 0x17ec3e982e309fe 0xe34111831e968b 0xcdc3a7879d0256) (w 0xbf4698851d06a2 0xb8c27f86bd0e0a 0x1e1a18fc5fb0fa6 0x8042c881590eee))) (q (q (w 0x4ac071835706a2 0xbf417f851d0006 0x13fc54482e3166a 0x20c52d882c81c7) (w 0xbfc1ab8200866f 0x10444d0477785fa 0x3554337874e9343 0xb4416482628cdf)) (q (w 0x39ac20f8cf48593 0x361c0968d5509fe 0x107c2374b638fa6 0xf9c5158ba989fe) (w 0xf9c5d44b6396c6 0x4b451183eb0e9e 0x361c095800911ee 0x2ea42c8851c9753))))) (q (q (q (q (w 0x397c1004ba989fe 0x1e263c487549777 0xce28f80330a39 0x13fc53586a30b65) (w 0x207400488f70fa6 0xb8c15c8d550fc2 0x213c0ea85f11336 0x23dc3e984ff01fa)) (q (w 0x16ce00489390b46 0x1f8627f8e71121d 0x2ef62f88e711335 0x213a5e0c4ff03aa) (w 0x16cc1718bc11a6e 0x2449c85a30fa6 0x3f4505884e8b67 0x4a42d1800901e2))) (q (q (w 0x2f06266843a9417 0x2ef25e4c99b0be1 0x279c2d98a0b0396 0x243e984ff1272) (w 0x23dc5a245b38b46 0x242d585a50b52 0x19bc47b88d29417 0x279c505812d0256)) (q (w 0x13fc2d985a90b4a 0x16ce00488f70fa6 0x266c581466f92be 0x3382469c939121e) (w 0x4a42f2890f0b66 0x243e989390cde 0x243c2338a228bcb 0x16ec47a44678c06)))) (q (q (q (w 0x119c49c4a0b9966 0x98a233c5e50012 0xe3c5b145e58cfa 0x23dc09687d31aaa) (w 0x255a581c00912ae 0x2c0e58180091752 0x12da5a2cdf706d9 0x3dc27f85970b22)) (q (w 0x181a5b1c7d301fe 0x256c48746078712 0x11525d4c00909fe 0x12dc2bd8c491342) (w 0x2d8c28d83db07ce 0x13fc5d480890cb2 0x3fc07b800911ee 0x4b418f44558fa6))) (q (q (w 0x2c0c38f800911ee 0x119c337898308aa 0xc7e004822b0b66 0x9cc65f84ef1889) (w 0x24e40e58bc888ab 0x32fc368848888cf 0x1c3408044b78dce 0x19d422a8cbf0d5e)) (q (w 0x66a22ac8830ca2 0x234c50545b3869e 0x72c487899b08ce 0x72c22a44679272) (w 0x24e454a831f1286 0x1a5c3d0466f8012 0xe9439b87390d9a 0x1c4c38b868108ee)))))) (q (q (q (q (q (w 0x1a5e38486e71106 0x16ac4ab8a89109e 0x2a543e984ff0b46 0x19bc004831f1286) (w 0x234e37f89d48f43 0xc7c4a18a95197e 0xdb23d0c0090f42 0x1b9c34b87130d02)) (q (w 0x213c3d089570e12 0x2a543e984ff1512 0x19bc004831f1286 0xc7e004822b1306) (w 0x1c2c27184ef16d5 0x32fc25b8901030a 0x19be13687a8896f 0x1a5e09881351011))) (q (q (w 0xc7a3d0c0071669 0x1bfc60647a9865e 0x13fc1f085fb10f6 0x21ee23b87168fa7) (w 0x279a480c1e70911 0x7d430e49a18df2 0x111e09684468c3b 0xbea4f3ce230a71)) (q (w 0x389c1c9861d1d6e 0x16ac505c53b05c6 0x335417187a0952b 0x2c0e20c89e68f43) (w 0x233a5b1c34f11b9 0x3f454a4ba9979e 0x1c07f873f0f4a 0x3dc27f888f088e)))) (q (q (q (w 0x17c42d18a0a952b 0x2a544668a1f0aea 0x3dc41d873f0f4a 0x13fc22380fd01fe) (w 0x2684196888f000e 0x36f458187a08f4b 0x223c223821f0f4a 0x1e864d084ff065a)) (q (w 0x182a3d2c4d7164d 0x19c44d0c5fb03ee 0x145638485149417 0x217c07e883b0f7a) (w 0xd3c51e4a1f8de6 0xcb446c8a1f133a 0x22da3d0c6df0f42 0x167c39a4a1f9b26))) (q (q (w 0x22a254ac4190e12 0x2ef61968b03864e 0xf2c22e47a18f42 0xc046d2889288bb) (w 0x1e8419688d09127 0x231c3238ba88f43 0x1bf419789830aee 0x1e8431a86df0df2)) (q (w 0x7725d4c32d064e 0x15dc44a4bc9810e 0x2fce31d89a297a7 0xff45fbc27f041d) (w 0x19d458b8a9d0c2a 0xcbc1938641118e 0x18d436f86f91306 0x2fcc46786cb0d92))))) (q (q (q (q (w 0x1e865d4832d0f42 0x2a761e38b1114e5 0x22f2588c411087d 0x1a1c3534ba98642) (w 0x2dac27086ae97e7 0x184c3858a7307ea 0x19144994b6b8c2a 0x1b9c5574bfd9136)) (q (w 0x215c3228879155f 0x303631a81e703da 0x2c5c4d486d116d5 0x251a5b5c6750dce) (w 0x5dc3ec4c219b62 0x3f428e8b3505fa 0x22f20bbc2e309fe 0xc7c45183211a5e))) (q (q (w 0x2dac611c9431292 0x308a61cc90f1106 0x308e4878c390c9e 0x220c31d8b6b1285) (w 0x243c61189830c6a 0x2dac44e4c238f42 0x18d4194889510ae 0x2431f86370012)) (q (w 0x3f451e4c239846 0x13fc54484669873 0xdc445e8377109e 0x278a61ec7a11846) (w 0xddc1a782e315ba 0x30f4004863f1846 0x30f4004863f13ea 0x106427f89e69847)))) (q (q (q (w 0x31ac4a14c3d8c82 0x310620c8709162e 0x255a622c6411cc5 0x308c4c18c3d1882) (w 0x2ea63d08ba90f42 0xdc44278c391179 0x1e845d4834f06ee 0x2ea431e80089753)) (q (w 0x1b9c4a14ba99846 0x2dae3278b6a9847 0x242234c4f508d1 0x744024c3d8732) (w 0x288a620c021002e 0x612624c9eb0c0a 0x29ca625ca2307b6 0x273464849a99352))) (q (q (w 0x224e6c8c7119a 0x1e8446a8c4d8c6e 0x2aec0c24c519752 0x312c1188a6d19ea) (w 0x234446184ff139a 0x2431f888f1152 0x314446787a111aa 0x18dc0ba42319752)) (q (w 0x2431e823111b2 0x5d65d487a111aa 0x1abc155844f05e5 0x18f416588c70d4e) (w 0x1b4458b875906d6 0x223c104876b0c2a 0x314446786750c7e 0x2354004863510be)))))))) (q (q (q (q (q (q (w 0x5d437587a11752 0x8265be826282eb 0x2bd2118c3a304c5 0x27c47a42ab859e) (w 0x113e0cb819b02c2 0x1b1436081630b1d 0x1b2450587148f43 0x251c31d85770dfa)) (q (w 0x268238ac6df1226 0x15dc48489a18c76 0x1c5464488670ce2 0x282c43347158dbe) (w 0x18d432a89091226 0x278464447158e2a 0x22bc460865510cf 0x2f5238ac6df0e2a))) (q (q (w 0xe3c71349cd8c76 0x26664cc86fc9417 0x29b64cc86c90e2d 0x1c5455dca0b02e9) (w 0x29b452b817495eb 0x1c5457a88af0caa 0x7dc53347158dbe 0x2a243de884094db)) (q (w 0x2bd643489130de6 0x32225bec34f14d9 0x24244a38ba98aee 0x2bd25bec6df16fa) (w 0x2bd627f8b7d0caa 0x26643798a6d128d 0xb1c2c249998dbe 0xc6c07e81291082)))) (q (q (q (w 0x241c171821f1476 0x195443489091226 0x16161a78af51332 0x26660fb8c011399) (w 0x2bd637e8a3b8d92 0x161638a8abb0b09 0x22bc32a86df10cd 0xb3c056818e90cf)) (q (w 0x206404284f90e0e 0x20e423b8d0b036e 0x361c09489e11a22 0x22bc42d834f02ea) (w 0x63c71688b4831f 0x161445788671182 0x6dc036418f8e2a 0x3fc3828d2280db))) (q (q (w 0xb8c10f844713d6 0x23dc45e894303ee 0x5d427f818f1292 0x34ac13f8614831f) (w 0x1b9c36486cb162e 0x11da2c2c64d0cea 0x1b9c38489d11906 0x2f3c0c747158cea)) (q (w 0x34ac13b8614831f 0x34ac3688cbe90cf 0x2aee385871a93c3 0xcc25bec6d10e35) (w 0x63e0ba83a9031e 0x20403c8acf0ffd 0xd3c51e80f102a6 0x229c6c381290e2e))))) (q (q (q (q (w 0x322436486cd0d9e 0x2f4c41b829b0dfa 0x1b7c44684ff1512 0x38b444d88950caa) (w 0x63e0c788a3112a 0x21ea567ce63128d 0x1bcc54488491906 0x39c443c89470e12)) (q (w 0x2b3a5e9c6df09fe 0x1d9a5eac647133a 0x190454a87678746 0x2f5443c89470de6) (w 0x2b3a54ac6df0cfa 0x2a544e889470c8e 0x1ef44244a958dbe 0x3a623dec879128e))) (q (q (w 0x1bcc3de4acf8c8e 0x3f41a78acf128e 0x5d452b8a9517a6 0x2c142b98b188f7b) (w 0x13fc50f8df30b32 0x1ef445b8647000e 0x20cc2a14573831e 0x15d40ea8717142e)) (q (w 0x282c36f893d10a6 0x5d473880fd0a2a 0x191c1f08b6309fe 0x306a28ac18f0ae6) (w 0x251a2a1c6df0de6 0x24cc2a187bd9416 0x14562b981750a2a 0x63c28a8da1116d)))) (q (q (q (w 0x18e43e94515979e 0x22722a1c88d0dbe 0x63c28a8543179e 0x5d41d48330831f) (w 0x2a24424418f831e 0x7142fb45159266 0x15ce2e285ec8a87 0x12423e9c74b1449)) (q (w 0x1a0438944918e1a 0x17342ea8c40943f 0x2b3e30e82fa952b 0x27ea582c6b51805) (w 0x124438c4b6385ca 0xe02248c4770e2e 0x9fc30d4bd3867e 0x13b404b84a297ab))) (q (q (w 0x1862600c68107ea 0x2041fe81530076 0x300e03182388c33 0x347a60dc07111f1) (w 0x17246db4c4b822e 0x314e2a98e3e98a3 0x2fd22d8c64f0b61 0x18ec53b4bf5891a)) (q (w 0x31563778cf694ef 0x122227bc1d909ed 0x7b448044898dce 0x287e3738a1e9203) (w 0x1f8a52fc3cf14bd 0x9ac5f447e38ba6 0x31b60038dbe97d3 0x38921e5c3cb19b1)))))) (q (q (q (q (w 0x1c7054c838c7e 0x1f6617587d89917 0x12420c4c3790311 0x643d344918dce) (w 0xa160df82848f4f 0xdca648c2231b4d 0xe4c60c43738742 0x32961e68eae9927)) (q (w 0x8f24c8c1451321 0x1b9c480423d98aa 0x315631c8daa9203 0x1e9a3ecc5070fb1) (w 0x41c18847a788f6 0x32965f58ca48623 0x26fa659c327031d 0x21e41d283a38746))) (q (q (w 0xcbc6594cd98e12 0x1c6438685e499ef 0x344623b8d0f8e2e 0x347e27086950d59) (w 0x22f2683c2af1a0d 0x25240c7831f1892 0x11dc60e4c4999ee 0x27f64fe878d04c6)) (q (w 0x1a4469487db0e71 0x19d45be84888fb7 0xbf417f834f03de 0x33dc4a186e705c6) (w 0x33dc0c788bd1892 0xf6c25a871a983b 0x270632789c0896b 0x255c1928a571145)))) (q (w 0x119c67b8c1d02ea 0x1f84624ccf7085e 0x165422e47e199ee 0x14f4095851f0a3a) (w 0x213c20c8447083e 0x13fc3f089431a02 0x243c4ab8c1d1292 0x2caccf71892))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,67),(4,66527433515093),(5,1139538264174731440),(6,1013430327178428571),(7,125908511531209),(8,25994340371182922812669956),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(25,2150173129678587115110931150110740),(27,98967322140813),(30,7342691439533838475398),(35,3837364160231941636103),(40,8191327264454791561351),(44,8191336262859966857351),(46,7305658333200229924999),(54,653661659850430338636724617220),(62,2587196816109333453424014647478282970144579720),(70,1108005919353659542),(71,8302034751047589240992),(72,7121298999747663904928),(93,1067443828376248418),(94,47834259169287),(95,7969898772232433639560),(97,16913014824),(103,515044718053547161499015979150),(110,10804756496),(113,136129065422604384577782659207627224023046),(117,14462468055461750177808),(118,116010960257179),(119,118209647952019),(128,102266461036706),(130,140204712828989),(134,118209647976595),(136,118761551470739),(144,9076770979996205965462),(158,999917878962151559),(170,981897982156013608),(173,9335097462319832473769),(184,1139536612959887380),(185,119687567306487366009823269),(186,139094060081216),(187,247614305129923461155609878534),(191,16912916544),(194,139103590449321),(195,468426593351049284),(196,9408654724793481052317),(199,9334863241596990316629),(206,1130525566757953671),(221,436899746289295377),(222,53881573171238),(230,106115624304785),(238,7674633757517434462344),(239,1148557009710989375),(240,123709958054033),(241,1139534415213011092),(242,954875284611965093),(255,10773132750418941878276),(256,10773348923201055662084),(257,10773348927599370608644),(260,9335151482971882881186),(263,810742502202318980),(264,1026915284316102788),(265,1026919682362613892),(266,1026919682631049348),(269,262463237744544753136515039236),(275,11275657350),(276,77078356160925530878091426),(280,1148522920018280610),(286,139102516584605),(287,109962438058089),(288,119989023840511190087385094),(293,76473782561670205083631636),(295,1806001728584532012),(299,11073396756),(302,9371648620262064889941),(304,123709554950289),(305,102266259734690),(313,15101190304),(317,999887088273965119),(318,130857454665901),(322,8191084038188673712276),(323,1062963875161702575),(324,67103352950438944727810182),(325,9334899274795613192332),(331,3355828239),(333,92369781587996),(335,17614096571489056502151219989581045766),(341,936844940499099784),(342,1252047979570151442),(348,47834259333127),(351,1139536613296603300),(355,10805313564),(356,837766848812695697),(368,16912670852),(377,60755385385630143480086664),(392,122056529387667),(399,9150346227178059522133),(401,90713736257586),(410,4094124070),(411,614069341656375695916921331777),(420,118211795779765),(421,1148553159809392795),(432,418870503634346005),(433,138553096519884),(434,869298643609600157),(438,1148554259388268664),(441,9408947485158948487325),(444,851279847053607069),(449,9298023808193998979227),(460,106115691282594),(461,1148524020670759074),(463,69825297276990),(465,77078356178938829271842978),(469,936844941103202449),(473,123708548612265),(482,7181320245),(484,80273342496835),(485,30225949719762040749342724),(488,9335065929974206136480),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(500,414377900129812485),(502,25390246441303524251942918),(503,11953940561512800755716),(504,11953940565911115702276),(515,1026937276964864197),(516,15089828501747421822980),(517,1026932878649892996),(518,1026937276696404100),(519,1551059111195553038926503613100296593391296822814402814088),(521,140203706245310),(525,1148557008100040866),(527,69824827506767),(529,12027664488512367419398),(532,139104932921559),(533,113263121064070),(534,626473226892528611492075642965),(542,9076798003793396162710),(546,123709957939360),(547,5839142919),(550,544991084812869673),(551,614080526102013752174257012856),(552,586853704731496090487578239174),(554,76473708707133876306444408),(558,262470492295739760873408970758),(559,1031448024156020871),(560,9408965512753543741602),(561,981897982156111924),(562,123709958062273),(563,136347495694408),(564,1139536614907257008),(565,81917978779677),(566,797227850733527078),(567,15053020595190753755202),(569,923326993851793540),(571,1139514621251829917),(572,932334193106534532),(574,17114579119),(575,986377388634980484),(576,3837377684775725842509),(577,119860593524899),(580,1139536614974103716),(581,123708548628649),(584,1139536611484385437),(586,8191151602079091572878),(600,123709957988512),(602,76473561164710336339083333),(603,76473007712826535630413980),(608,1121518367436087446),(620,262471398990104467994314973190),(623,631425892784840214067142721686),(626,1013429776952729733),(635,123709957939345),(650,68917036561995407993487413),(660,118761551593620),(664,1130537661385842836),(667,138549807693961),(673,123709555343517),(676,999917878962077846),(679,1148536666665328775),(697,123709555343567),(705,52232909922324),(706,9335174033409303806120),(709,2028404386586195586886435954900998),(714,9372085466126713790484),(718,76470978287234057325674641),(719,131398619414569),(728,125907840344228),(729,720662261975318589),(730,311992929939422362203222278210),(747,9371954918370892693659),(754,1139541010336301218),(766,69823350931504),(769,454911396825079828),(771,1819512527936544812),(779,1062977070777794724),(780,4949482416688578074037550645952645),(782,2576128482901506729126833940480006),(793,1062977069368484009),(813,8301940149613870891156),(815,1139516821281816738),(820,441403896880578610),(821,139649319157824),(822,3837377677628765970468),(823,32038895677780574146437148),(825,200118431744044),(834,73752924623204367514050724),(839,1648386740299874350),(843,105563250786368),(844,139654017433774),(847,292766964148117536),(848,9334903780586948034588),(849,1567305453124837404),(865,140203706269907),(882,16712114228),(898,454899300049502253),(899,972888030498160785),(906,9408979023552895533213),(908,16980476092),(910,57179302576150),(920,4685968447862150316094),(924,140203706269886),(925,1135032463845400645),(927,1751936540138848260),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,414377898519330836),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,1842008532686258180),(936,7748447747163028619411),(939,3350793),(940,1139514621721690274),(941,5838979091),(942,69825498636355),(943,9408965512753544028359),(946,1148557008301367458),(947,140200551743650),(948,67076786634805),(949,1139536612960837796),(951,3252503),(953,139104663568468),(954,3350807),(955,722987208486467894123423760388),(957,3837341644433029382212),(958,3318043),(959,14315123785353289572356),(960,123156644495424),(961,436900846605934609),(964,2400521),(965,3252517),(966,1148539962515521686),(968,3350821),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(975,1012666387416795298712412012550),(976,1103503969194827933),(978,3837359656632179826705),(979,999912927468421255),(980,761166618121920597),(982,3350845),(983,1148553159809269922),(985,981897982155915292),(987,3252549),(988,9408947485157673500834),(989,3318085),(990,9371972865139436593193),(992,3318087),(994,14794766178158820032578),(995,14942340130748496445506),(996,14610298737421724516418),(997,1801509128435875898),(998,1837537925454839866),(999,77078356178959722744291490),(1000,262470492148165809933201719312),(1001,2150098845719558045365482201071620),(1002,3318097),(1003,4504894826443449099792238202545015585224409094),(1004,47830500802579),(1005,77077581289595741339459746),(1006,15101141149),(1007,3318109),(1009,1148557007630278818),(1010,2150175606465433851071745573167125),(1011,1139529467276435661),(1012,80273342496875),(1013,468429892288659533),(1019,140200484135007),(1021,1783494729120989230),(1022,9408947493955041632418),(1023,756685010740740136),(1025,1026900988382969956),(1026,900800198816596040),(1027,954843394345042004),(1028,864771401797632064),(1029,138548264091780),(1030,1143994578694602878),(1031,963850593599782998),(1033,631423777755100336306609701014),(1034,657604719426961424),(1038,69823350849558),(1039,1139531116745236680),(1045,3837377681477190885412),(1049,123709555335328),(1054,9003074085041039106244),(1055,1008886589873487968),(1062,31435797989182994966487072),(1066,16980475965),(1068,139101979811997),(1070,534854480019712092008292262036),(1072,70126147096801536703266948),(1074,810728206269186100),(1075,604186074354943536044875063464),(1077,136903627808916),(1079,125908377215123),(1081,139105000128573),(1083,14430150837),(1085,9335178535355972599965),(1087,54429382639636),(1088,66527232049190),(1090,66527836282918),(1092,66527231664135),(1097,76468395468285329061216276),(1104,7933005268139679858836),(1110,3984965149812410720297),(1117,139646432968744),(1122,3837377668281373466660),(1129,137997232881729),(1134,3837377668281373466665),(1136,292768064196575261),(1138,1134992872366907445),(1140,1026930674324283433),(1142,2150098844208105591415719610859524),(1143,9999712309),(1144,9335115478367811158180),(1145,8449581680390435315848),(1146,1117012568181407864),(1148,1116972980930379896),(1150,125909182521477),(1152,139103590228131),(1158,16616688747296235092697038377055305734),(1166,1139514621720789020),(1173,1148539957750054953),(1179,140202833805469),(1184,3911178173516565782566),(1189,12684795957),(1191,257522056942888122233301475381),(1193,3837314625581896466439),(1197,51682885648457),(1198,53332153090127),(1199,51682885672982),(1200,108313439240333),(1201,51682885574678),(1202,1139548161054711981),(1203,69826370846742),(1204,1013432525396541492),(1205,51682885394454),(1206,1139540462594072724),(1207,4161183766),(1208,140204713124076),(1209,140204713017557),(1210,69823350874134),(1211,9408839395470833500310),(1212,140202229817554),(1213,6936791011218812985484),(1214,10134519894),(1215,1013428127551529110),(1216,959382182841196677),(1217,8053588008),(1218,1062948476562636852),(1219,130304208306228),(1220,130306355789908),(1221,139104798802156),(1222,138549270413376),(1223,99517077127208),(1224,8560194581488607092818),(1225,60480119676998),(1226,8006697641899207491636),(1227,119305065365576),(1228,9335178535351072759849),(1229,119305065463880),(1230,140204713083068),(1231,118761551708341),(1232,59380406329385),(1233,16710631464),(1234,756674013342367784),(1235,864760404399259712),(1236,9335083931727190958242),(1237,3136216737647807332357),(1238,977373484559269928),(1239,140204712624309),(1240,140204712665269),(1241,136905708339413),(1242,99517077585960),(1243,12147687464),(1244,1010191112170141293344006373442),(1245,119303454752840),(1246,119303454769224),(1247,9335178503470605254818),(1248,9335151505515361149124),(1249,977386677893398592),(1250,73753182891143743537709225),(1251,135255031472338),(1252,7933005284632488460420),(1253,9002984002601856114889),(1254,59380406231076),(1255,8053489704),(1256,1148557009576886460),(1257,999917878962102407),(1258,69827176415297),(1259,9408852905719019782279),(1260,1026943868463816800),(1261,855770251199168654),(1262,81919253839900),(1263,69826371108929),(1264,626471413061307075289234636968),(1265,85766202261532),(1266,972894631259349140),(1267,38387232087390060139683881),(1268,15101141152),(1269,3557064724),(1270,136905774579798),(1271,1148536666665304214),(1272,1116974629257904180),(1273,16980418748),(1274,4295393320),(1275,139104663273524),(1276,1143996227424780340),(1277,262470492037476332793191841836),(1278,631425893596645561652571512982),(1279,9408979019702189138082),(1280,9076798003793396162695),(1281,139104999710901),(1282,9076901584935490994326),(1283,134154848739476),(1284,468429891147554852),(1285,69823350874153),(1286,117653515960360),(1287,846764701413154949),(1288,1139529467276443796),(1289,8560262140434176327816),(1290,140202632142911),(1291,16980222140),(1292,9076770979996205916295),(1293,810736450055700532),(1294,954851638131720256),(1295,139105000005837),(1296,16980082797),(1297,47834460618772),(1298,14905446628856040955950),(1299,8302007697010540576904),(1300,1013428677844189334),(1301,69825498669118),(1302,1139541563179573456),(1303,1139532766213980314),(1304,46733808001044),(1305,9335128965523971645602),(1306,139654017376430),(1307,292763116192899092),(1308,35737684910100),(1309,9335165024552190648361),(1310,4026966036),(1311,7933005263191206428817),(1312,88515048603696),(1313,136903425425460),(1314,122604070322241),(1315,69823350849574),(1316,628941247698974383220416757902),(1317,8560320698775009566884),(1318,8560262140434176311432),(1319,45633759518740),(1320,9408947485158948569250),(1321,572010484829143110),(1322,311994441502525245713119985710),(1323,572010484829003817),(1324,292763116058705949),(1325,436900845800923153),(1326,1148557009711120606),(1327,32039670540121858879045636),(1328,12818227241),(1329,8412697195593711812805),(1330,139649319157812),(1331,4026966052),(1332,1148540514217754688),(1333,454914145604223049),(1334,55529364168745),(1335,1126021967331868829),(1336,4161183782),(1337,106115355779234),(1338,66527702065188),(1339,55529901039657),(1340,76774980764684476340158606),(1341,81919790981188),(1342,125908377215157),(1343,3984965149814021595204),(1344,65894390187793823386845316),(1345,137997232881726),(1346,3837377660034230853670),(1347,69823350874150),(1348,436895898602479645),(1349,869299194305052829),(1350,8523227183),(1351,3726625148993387438100),(1352,8412616123095850721344),(1353,869299193499615293),(1354,1148540514217820232),(1355,98414814044198),(1356,140204713083085),(1357,1139538264443338948),(1358,619028357324096065914224771229),(1359,454914145604149268),(1360,9150598490336890830968),(1361,3837377677628094857224),(1362,8191327264457340993574),(1363,8412616116498780954676),(1364,1117016417142833272),(1365,6644285478),(1366,140202431103133),(1367,1139538264443338916),(1368,1062977069167222960),(1369,69825297104947),(1370,436895898602676292),(1371,9297861628023502684180),(1372,436900846605959197),(1373,1139544861982810300),(1374,1148557009711120574),(1375,47834460635158),(1376,9371900798749305643046),(1377,3557081110),(1378,47833453846550),(1379,846764701413179539),(1380,9408812373322977427551),(1381,1031443076219043973),(1382,9371909852130196578344),(1383,21103644531929747772438322035992707078),(1384,7674566190327676371077),(1385,7563957791726800871560),(1386,936841641964216462),(1387,986391683225854100),(1388,436884902143926289),(1389,10133848102),(1390,382838957232504861),(1391,292766963879641105),(1392,436900847075991581),(1393,4685909891720273322016),(1394,122060287959238),(1395,262463237744553761985037221892),(1396,1013428127618637984),(1397,8560262142083443753093),(1398,9002984003701568995476),(1399,1148554810553467081),(1400,130857454641328),(1401,495453139454443542),(1402,626472924513729491602927689769),(1403,8302003217603390636168),(1404,9003042551046480740557),(1405,1148555360443572417),(1406,38387490355314592152240172),(1407,57180175253542),(1408,2576140871672366123685496119312428),(1409,136902083084340),(1410,572010484292018208),(1411,1013431976446255264),(1412,1013428677844263072),(1413,1121524414547656776),(1414,1098997070630109317),(1415,9335183032362221281449),(1416,896273505350877192),(1417,7969930299079226622021),(1418,846779545021554836),(1419,139105000005820),(1420,47834259333142),(1421,1121513419298078901),(1422,887266306565939208),(1423,55531176271910),(1424,1148541614534877392),(1425,8302021240249378193558),(1426,9408852906269715513494),(1427,3837283095438514528273),(1428,549500182937878567),(1429,9408852906269715611798),(1430,6936718953624775065733),(1431,57181383213094),(1432,1139540463466348708),(1433,9335178535357113548962),(1434,16617074155171688346047988177509171206),(1435,73752444949314401467441285),(1436,468422195371647044),(1437,9261364533069014925476),(1438,959359089606967336),(1439,76473561164678446676459677),(1440,1135017616814973060),(1441,270245118056210477),(1442,631425893744291610323421044856),(1443,900818887359651892),(1444,9371972920119111884869),(1445,123709958062287),(1446,140202833805519),(1447,7969952806079831261316),(1448,1135032463845695593),(1449,604179122219459156237796286562),(1450,1098995421160833093),(1451,7047444454062500708488),(1452,743151119899574340),(1453,382843355748802580),(1454,1148557009710989502),(1455,9261373529272213880982),(1456,7382802473),(1457,2150158270771006118239079124811820),(1458,2028404386586195586889184733970438),(1459,139102919516317),(1460,968371786755506323),(1461,9335083936125573103778),(1462,136903627808925),(1463,53332421550148),(1464,572010485097168925),(1465,572010485097603104),(1466,140204712845502),(1467,1148557008100319422),(1468,77078171589914098054824056),(1469,5570543638),(1470,1139544861982875836),(1471,436895897461628957),(1472,140204712845505),(1473,57181181886505),(1474,57181383213097),(1475,9335025395928627847325),(1476,1117015317564457080),(1477,981897982156210240),(1478,27490542338055),(1479,139103590424733),(1480,1148524020469465248),(1481,604186074244249544311061151885),(1482,1134987380178149508),(1483,1098997070630109205),(1484,1026932878649893005),(1485,9187451444437791719571),(1486,564565040962561218607280554141),(1487,1139528917520556180),(1488,1139529467276443805),(1489,972895730905170070),(1490,1117010915222388856),(1491,69827176046639),(1492,1148554810553598153),(1493,69825296998447),(1494,238715522013962260),(1495,4021795574921199894572),(1496,4021795576570601553969),(1497,13466600604851732316226),(1498,4021809092317285990449),(1499,1062977070777794597),(1500,32038895664264827462058000),(1501,262473513614020486333089488900),(1502,16710631476),(1503,279250667976335397),(1504,941309501624598596),(1505,58830852235300),(1506,7379562373944026071057),(1507,57179302772777),(1508,7674750854406885081233),(1509,27491079413798),(1510,67076987961394),(1511,1139547610291798184),(1512,57181181501447),(1513,7084410015749225414812),(1514,73753182891143743202107565),(1515,262473817100029646078455365636),(1516,468428243692281929),(1517,468428243826499616),(1518,138553432137854),(1519,59380608049220),(1520,47834259308563),(1521,980480551227314684194674253890),(1522,468429892825489444),(1523,1139514071965794452),(1524,490934144717955118),(1525,8523702366),(1526,69826371149918),(1527,69825297104955),(1528,69825297129531),(1529,129757942775919),(1530,3431418694817707868166),(1531,851279296895164548),(1532,16443154516),(1533,57181382828039),(1534,8412724196295184293984),(1535,103908211408928),(1536,9335083938325132976273),(1537,3837251556495415623687),(1538,17114833125),(1539,468396903785209861),(1540,1026940575633997924),(1541,414377900465856589),(1542,1139503075641204841),(1543,105011884277854),(1544,972895727079120967),(1545,105565197238393),(1546,468429892288651341),(1547,58830852235332),(1548,69826370846779),(1549,9150242665829321703544),(1550,9334863215206496641044),(1551,140204712566957),(1552,9371972902526926135401),(1553,1139547061609234532),(1554,76471494859125663271723153),(1555,14905446628855839596585),(1556,571992890025566240),(1557,140204712566941),(1558,981902380337037398),(1559,436895898267099168),(1560,35737282355232),(1561,292768064599228445),(1562,21103644601263457654040081686669410348),(1563,69827176546369),(1564,46733271146525),(1565,74961370777932934717407352),(1566,7121289991447958012064),(1567,57181383196708),(1568,981897982156275784),(1569,77078097870495646589051078),(1570,454910296507981865),(1571,6778642473),(1573,86321663098964),(1574,66527232188501),(1575,1139536611953852444),(1576,1148538315932745878),(1577,1139534415213011077),(1578,60479918235721),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1581,69827243286566),(1582,436900846203641888),(1583,4161232934),(1584,468400752277233669),(1585,1004420928631717972),(1586,515041091276020755919761637440),(1587,76469022657601429519638569),(1588,1004420928095387712),(1589,6778568745),(1590,1918587496001439842308),(1591,722988418703555085364703068164),(1592,70125667467949770584162437),(1593,8560262138234951311495),(1594,1868003),(1595,8560262142083443769477),(1596,57177826205732),(1597,65289669010057028514799751),(1598,7564011834922329342097),(1599,140204712829133),(1600,936844940499099788),(1601,66523675041800),(1602,6493974569610130817159),(1603,604183655728356383366185123981),(1604,1148554810553598168),(1605,1918587497101152796676),(1606,3837359659931050475552),(1607,3837377666632240193568),(1608,6979723311),(1609,8523726907),(1610,1067478469435760772),(1611,468418347013840964),(1612,12027664488512367419431),(1613,4362485807),(1614,3355623431),(1615,57181181976655),(1616,1026899887998705680),(1617,1765480330611507246),(1618,15053115172981817532478),(1619,7674638256168252850309),(1620,1148538315999994054),(1621,131405062922374),(1622,436900846606229533),(1623,4219246330294658346999938901147780),(1624,1139529467276443844),(1625,9335173989971278880853),(1626,67102983767830900373586054),(1627,117661100007558),(1628,123709957996701),(1629,122604070322238),(1630,122604069830694),(1631,16980590821),(1632,16980418779),(1633,4990007617582793573218541529907348),(1634,1044961021591658672),(1635,7932856639454627004456),(1636,1067410293070250052),(1637,130299108040772),(1638,16980082861),(1639,7785431311700773118084),(1640,609131789255712102807176921222),(1641,74356907868128918799302790),(1642,55528894308372),(1643,58280894701609),(1644,9408979013654740901988),(1645,9334921799940239065116),(1646,468426044132106278),(1647,1098997070629601427),(1648,51682885673033),(1649,9076770979996407218326),(1650,130857722839121),(1651,4021795574921199894565),(1652,60480119423017),(1653,1148557009912316094),(1654,3837377684775725768740),(1655,436899747497435168),(1656,468426593351024681),(1657,1013431976379097248),(1658,123314344747336099095494722),(1659,1139547602976170069),(1660,1121515068766961797),(1661,3355779094),(1662,1108007568621101266),(1663,8560262142083443753129),(1664,139103590326429),(1665,1071986467646464175),(1666,140202632265903),(1667,1076482368477593750),(1668,15101313240),(1669,69823350931488),(1670,9003056068993060544676),(1671,1139544858761216162),(1672,1139544857821593757),(1673,140204713099439),(1674,17114521813),(1675,1139534415481462938),(1676,981901280825409620),(1677,123709958054089),(1678,972894630990553221),(1679,1044948926493753519),(1681,2150098845719152176459066099417092),(1682,1148557008569802909),(1683,314468809833471633322033012780),(1684,1148545462221480112),(1685,604186074354943536044875022504),(1687,6778429481),(1688,454892702778163205),(1689,140204712829116),(1690,544991084745760809),(1691,382841706011574301),(1692,46733606690845),(1693,1062977069301235887),(1695,436884902144081949),(1696,139104060186781),(1697,8449581680390569533588),(1698,292768063391268881),(1699,1139548161054351517),(1701,140203706294462),(1702,17114456254),(1703,1139548160517644476),(1704,972895727750643848),(1705,9335178535360133603501),(1706,15089819494550180372486),(1708,9335174021313602404500),(1710,9076798002144061571207),(1711,1121518367436087431),(1712,1139547610493419735),(1713,123709555318944),(1716,73753182904656193364926645),(1717,1139541011276013700),(1718,53332622811168),(1720,81917643235378),(1722,9335025395928628043977),(1723,1139528917520589001),(1725,139102651064477),(1726,119311306784854),(1727,1837537925454880826),(1729,1130537661184376980),(1731,572010484829167638),(1732,9076798001593970114583),(1735,1148557009576632508),(1736,1144044063294881966),(1737,454914145738465353),(1738,68917073599636132253114516),(1739,140204712845375),(1741,139102919237789),(1742,139101979844796),(1743,941309501624598536),(1744,55531176271913),(1745,60480119357478),(1746,16979435581),(1748,495453140192780361),(1750,4949435350481835827335046489514054),(1751,16980025517),(1756,67103426624814250410000526),(1757,2550317075),(1758,5838782483),(1761,14315123789751604518916),(1762,436899746758762513),(1763,13429698115552707969092),(1764,981897982155816976),(1766,9408852905719624155286),(1767,123709957972128),(1768,1139534415213011140),(1769,136903760986196),(1770,1116979029250982008),(1771,83019436843090),(1772,12876304794493026664514),(1773,1031448573777617060),(1775,144294679032498808326202026140991415001134),(1776,9335119966572329345156),(1777,8412679160296561352741),(1778,1135017066924613713),(1779,200118431686700),(1780,1071984268623061157),(1783,1148557009912447198),(1786,1008926177124515936),(1789,14905446628855973748768),(1790,60480119160854),(1791,454892702778335252),(1792,1148557009174233278),(1793,123709488234689),(1795,864795044384989340),(1798,119687567288493311217205314),(1799,8744770122914773704864),(1801,14295834757),(1803,55528894365737),(1804,292763115253374996),(1805,32038895677780574347837468),(1806,17114603721),(1807,9999654948),(1808,454899300049461268),(1811,4161183785),(1812,1026932878649893001),(1813,454896551270432809),(1814,1843401),(1815,549493036447842323),(1816,51682885648403),(1817,534850247008262334054359171206),(1819,1139548160517644349),(1820,6980034567),(1821,69825297104934),(1824,468426044132106281),(1826,572014333119701033),(1827,454910295165779973),(1829,10773132750418941878293),(1830,468429893160902701),(1831,15089914069593136472110),(1832,17614238568164229386743457245607403566),(1833,572008835561627710),(1834,8560257638483816398993),(1835,139102651064468),(1836,572014331978850345),(1837,212949263467218831024366600196),(1838,1139548161256030396),(1840,572023677827686441),(1842,3173137230899041058820),(1843,98964503035956),(1844,495453139924344905),(1847,103908211408944),(1848,454910297112125460),(1849,810742502202318997),(1850,69827176439887),(1852,122408203802946889442279428),(1853,1643872141999194156),(1855,3837377684775725506565),(1856,544991086087839751),(1857,3837359658831538552840),(1858,31435797993689342836023328),(1859,57181181829167),(1862,2109620692289712730232181590868017),(1863,3837377674879584247878),(1866,14905541226988472623148),(1867,51683154124873),(1869,67627347935270),(1870,4685972947613017325607),(1871,292768064666509353),(1873,14647106643978392584196),(1875,14610298723676822290476),(1876,136352328122421),(1878,7969952817074612125841),(1881,69825297096763),(1882,16980418621),(1891,9334921800490532733085),(1892,46732801286149),(1895,123158255108148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f861dd817d0769 0xdf450b836d13f9 0x220c0d781b5109e 0x10b42f349fd8dd6) (w 0x165409489fd0e12 0x257c67b8175183a 0x10b467b8466885b 0x168c441841a885b)) (q (w 0x33dc60e8595085a 0x180c3e78942885b 0x220c2168ce10b46 0x33dc60e85950e12) (w 0x16560b081a8885b 0x342a301ca330d49 0x107c26c47cf836a 0x27f652b895689b3))) (q (q (w 0x32cc49c81751146 0x1a4c24187b89467 0x1ee63798a5d0d22 0x63a60ec68716c1) (w 0x31e2615ca331856 0x31aa0b9c1730c76 0x6f40b987450842 0x13ac33d86ab056a)) (q (w 0x17ec6c9836d121e 0x13fc1d28739043e 0x1a4c14688f71292 0x3ec44189af0eb2) (w 0x213c2cc842d01ea 0x28cc0c789431856 0x54a0b9ccb31146 0x30140b9442180f6)))) (q (q (q (w 0xc9c49c41739466 0x2f9a0b9c18f02e6 0x22ba519c37d1b2a 0x2122615c84101fa) (w 0x31ae45b8c4981fa 0x28ca670c7dd121d 0x63c0b9842d01e2 0x220c3b281729a43)) (q (w 0x29e2696c18f1966 0x16bc14f4495892a 0xae426c8d92853f 0x213c47b894909fe) (w 0x17644cd8d2d12ae 0x250c2168d2102e6 0x72c55442b99966 0x32cc0b982b909b3))) (q (q (w 0x27440a384de8573 0x256a26fc1cb0b8e 0x255c20f8447053e 0x1364680884f09be) (w 0x10b427f818f0cea 0x1b9c44188f71292 0x5cc2ec84670572 0x13e45e441739966)) (q (w 0xa7e0db83b6831f 0x13e40e08087081d 0x103e36f8c888573 0x1ce220fc8831a21) (w 0x119e34983a5168a 0xdb43ed844f08c1 0x11dc20f8a170d7e 0x107e441870908ce))))) (q (q (q (q (w 0xad414f82b91059 0x14cc44185170bfa 0x6fc20f8957071e 0xc7c31a80fd109e) (w 0x5cc0ba80f11292 0x192a14fccf7085a 0x326c512829f0bfe 0x111c6aa874b0fda)) (q (w 0xc7c47b822b09fe 0x3fc07b890f1292 0x10b40b9817505c6 0x33dc45e893919ee) (w 0x5cc11589b6853f 0x54a14fc29f083f 0x16ac6c38129066e 0x113e31c8942866f))) (q (q (w 0x6fc19b8957180a 0x5cc18f817501e2 0x10bc2bc89391292 0x213c28b8533053e) (w 0xa7e67b842d01fa 0x33dc14f841f1179 0x3f4670884e853f 0xcde67b842d053e)) (q (w 0xc7c0ea8455089d 0xa7c07e884f1292 0xcdc67b842d02e6 0x5ce20f8cf7117a) (w 0x227214fc8e91129 0x288a18fc63f0c6e 0x5cc0048635096a 0x107e31f889a866f)))) (q (q (q (w 0x23a414f86431139 0x113e31f88a6885b 0x11560b9831f0011 0x16ac529861f13bd) (w 0x119e00484ff08c3 0x27ca25ac17302ea 0x107c27a84690c06 0xcc4602844f096a)) (q (w 0x1be422a8675047e 0x30340ba83a90c6a 0x251a22ac1730012 0x18dc45b44b58c6e) (w 0x328416d82b889bf 0x180e62681728573 0x9bc24380c10571 0xbec03783cb04ce))) (q (q (w 0x28943a9851b014e 0x1cfc67a87610fae 0x3fc6aa87450e96 0x38c64d80f101ee) (w 0x257405e82e31212 0x21e449985150c7a 0x145c2998603127e 0x1154115863509fe)) (q (w 0x5d400484df000e 0x32e4424406f82e6 0x2f4484817709ea 0x13fc2e386030c7a) (w 0x137c003806f096a 0x2a1a053c1730012 0x2422060ca530c42 0x24301863d1c5a)))))) (q (q (q (q (q (w 0x1f92037c06f02e6 0x288c28d8c0512a2 0x38e003806f09fe 0xbec07b80ff0fa5) (w 0x27ac05e81779936 0x1c27f895105c6 0x27441a78a6684df 0xf6c3b581ef04de)) (q (w 0x19d4373845501c6 0x1222071c17500de 0x34dc423426f8646 0xd3c13786cb0e2a) (w 0x38c49e89d105c6 0x1bc48086750dce 0x17fc733817508aa 0x7bc3b540e380de))) (q (q (w 0x147c1a783db0602 0x1b9c22a84ff066e 0x13fc060426f8cea 0x3060b981750012) (w 0x2f411187d31219 0x24d41c78a8705c6 0x9bc07b80ff0182 0x115411584ff000e)) (q (w 0x5d4071806f0bfe 0x30423088b48183 0x5d400484ff01c6 0x34e442940c182e6) (w 0x244c23482cb0922 0x3040ba863d1202 0x5cc004845500de 0x2432071c06f180a)))) (q (q (q (w 0xd3c1c782e3017a 0x1c13780f713e6 0x8ac0ba84ff01c6 0x38e03785ff08aa) (w 0x11a41658491096d 0x304071863d115e 0xea4004806f1202 0xc9422a817302ea)) (q (w 0x1d64104406f88aa 0x18dc43c40c18dd6 0x18dc31e890881c7 0x8262b686fc82eb) (w 0x224a137c35117d1 0x7f447642b983ee 0x1c4a191ce210602 0xec29443378e16))) (q (q (w 0x1c244b289728077 0xb341e344558dd2 0x12261bb8d1108c3 0x30a2248c359119d) (w 0x12ec06844b7856e 0x186a28ac0af0356 0x180e374868107fe 0xc8a30fc2a504c5)) (q (w 0xd6c3cd4323944a 0x1c042c3464b86a6 0x1e6a2d7c5af0a0a 0x2822340c35506ba) (w 0x1c560fe8d3107ca 0x2b1a3a9c2e505f9 0x1a7c180410f821e 0x13c29f469f86ae))))) (q (q (q (q (w 0x21ea027c12d0636 0xb0c11d453f8dd2 0x7401083d28477 0x1d8620283ff0906) (w 0x298c01083d70a5d 0x1dae241801d002e 0xf361e683cf0a71 0x66c049815d100d)) (q (w 0x142c53747d7832e 0x7c400247e58e16 0x142c3b0400583ee 0x1c17180048fdb) (w 0x21ee2ea8dee800b 0x32a449c3430701 0x23a62058039006a 0x12224aec5050a75))) (q (q (w 0x40a4b2cd11073a 0x266e003873f0ec6 0x16724dbc5071c61 0x2dc45f149df8382) (w 0xbea504cd6d0bd2 0x8645384a538d76 0x166c4fd4a6f872a 0x2b4426485ee9553)) (q (w 0xe420284e50ed6 0x14ac28585290802 0x3cc3a540398ad6 0x2b1e51c802289cb) (w 0x92a568c0a90195 0x92e3968ab30dfe 0x45c51e8359108d 0x4b45c64b4581e2)))) (q (q (q (w 0xf5c1e98cb0971b 0x7400b80210906 0x17dc419881f09de 0x72c5e4c56b13d2) (w 0x23740788b5497c7 0x30f25aac6e90572 0x1c5c38c870d0cfa 0x3cc07c874a9853)) (q (w 0x31362058cb0987b 0x346261ecc3d0d01 0x32ce1a783d11066 0x350a65cc32d11b1) (w 0x19d41fc864f107a 0x3e4698483d8dd2 0xc0417383ec99c3 0x27441a782fb19ef))) (q (q (w 0x29d47408671091e 0x3406037844d03ee 0x3486374850b0a4d 0x34b667487f719b9) (w 0x1ce269ec2e319f5 0x5542e6899d13fe 0xe846a68c7f0dd2 0x2a5441e8c0893ff)) (q (w 0x28f43c680f10b9a 0x3404699834f0cbe 0xe846a68c7f0dd2 0xb8c10f831b0252) (w 0x1e3420c8d2c8f1b 0x27fc1d0863f043e 0x215a3c6c1c90652 0x21e42268d018652))))))) (q (q (q (q (q (q (w 0x120c6908c0507b6 0x31fc1d08d4d0f1a 0x1c5c0b48380889b 0x2e2c366858f08aa) (w 0x14fc3748d4d0e6e 0x1c2463f8a6908fa 0x11f4599838190be 0x1ba4226885f14d2)) (q (w 0x113663f870905ea 0x6ac0d2858902d5 0x14ac08583d30166 0x6923c6c527161a) (w 0x70c6144d2d81da 0x13f45cb4d338dd2 0x14ee4b5853b05fa 0x1aaa6a1c6b70a71))) (q (q (w 0x2a526a4c83109ce 0x197c23e85a31c82 0x31fc374823f133a 0x356e2b78d5793fe) (w 0x267443c834f16a9 0x3034241850b180a 0x31fc3748d5b10ae 0x2d5619483a11a9a)) (q (w 0x1e7e347879f1001 0x6aa606c6411c81 0x2b428a81a50bae 0x98c2e6847c8baf) (w 0xdd41b3885b08c6 0x26741d08d4d06e2 0x23026adc6e918fe 0x106a6b2cd5b0642)))) (q (q (q (w 0x359e4418c7f06da 0x8a61ba839b0451 0x7b4241850b0db9 0xd0436e439b83d6) (w 0x19f413c86aa8683 0x98c1eb83409adf 0x120c0108017003a 0x33ac6a685cd18ea)) (q (w 0xd063798d130e12 0xe6c23d85d50f71 0x115438b83411666 0x31fc38486e9180a) (w 0x21ea1a0c6f31a26 0xe94599439b8d22 0x325429347b98e12 0x21ee374871319f2))) (q (q (w 0x1d12104c6550411 0xe4c3cb8bb900ca 0x36f45c68a6f04d6 0x18ec4d08a71046e) (w 0x1c171821f1c2e 0x161437e4c7583ee 0x351e3748d4699d7 0x1b2436686fb10f5)) (q (w 0x61438587608df7 0x76c5e44185997e 0x14bc1ed88ac90f7 0x1c5c38c86d30ce2) (w 0xea463a4d73869e 0x31d644d8933126a 0x29bc4f58b8d1879 0x339421d4d7985c6))))) (q (q (q (q (w 0x186c6fa83db0d2a 0x106453381ef0c06 0x1b44385864f120e 0x22d433a8cbf13c2) (w 0x197c1e18375069e 0x180e374841f10ea 0x26a40e48a61078d 0x24e444d88750c06)) (q (w 0x3c40b84603916a 0x14ba672c6e90a5e 0xa1a6c0c61b1ce6 0xa1e1b3865f14e6) (w 0x2f221b3c56b103d 0xf6c5ef41d983b2 0x19c4374811d0a5e 0x1b346894d8592e6))) (q (q (w 0x26bc43a87591b0a 0x344e49c893317fa 0x209a6c2c5d508f9 0xad416186ab09ce) (w 0x13662b584d89b0f 0x34ca687c65f1a1d 0xe846a64d3386ee 0x17ec2858b529b17)) (q (w 0x2d143dc8d4d1bea 0x19c463f88750dd2 0x24cc45a89d912e6 0x11625a9c325119a) (w 0x2d4c49e4d8d89c2 0x40469d826296a7 0x19d4368870d02b6 0x19ec3b5415b8ca2)))) (q (q (q (w 0x34ee40f86e912da 0x31363748b0d1899 0x2e662978b990329 0x35d20adc15b0309) (w 0x1b342974d938ade 0x2f3c3688d689b2b 0x193433a8cbf13e6 0x14ac1a78d709ad3)) (q (w 0x31326b8c6e90e2e 0x1c6438b867b0da6 0x32543698cb09b33 0xc1409287190e2e) (w 0x34ec2718572824b 0x4963748124860b 0x1ee2271c48307ad 0x171c52e87390d7e))) (q (q (w 0x13bc68c457390da 0x34ee6d780c09963 0x10643248aff13cd 0x87c4a049e7843e) (w 0x2bfe42b89fe9283 0x256c14c8bd90ff5 0xfb43a28c55163e 0xc0435d80d9005e)) (q (w 0x19c44e8834f1c56 0x3a0453b860b091e 0x1bc69a85fb03ee 0x21e46ab40d98e3e) (w 0x1ba411f8aff01b2 0x123e68988b487db 0x2af21f6c3ed1ab5 0x18243dc83db1b2a)))))) (q (q (q (q (q (w 0x3c44b986e90ce2 0x1fee42b834f147a 0x8c66a68d850461 0x315434387fb0e2d) (w 0x1ba42fd8999112a 0x1fda3fdc23f0e12 0x389c6748cdd070e 0x242444e8419043e)) (q (w 0x21223fbc23f0ff6 0x368444747fb836a 0xfb61f688cf118e 0x1fe43cc85a51d2d) (w 0x6d45ed8e850d1e 0x315411e8223106e 0x225444f888d163e 0xe8a4e8c5fb000e))) (q (q (w 0x2a54343873908fa 0x36845b08869115e 0x1c2438f863713a2 0x173420d49d198fe) (w 0x33646a68c091a27 0x34d643c8cd9916e 0x123c1f68c7f13a2 0xe7a1f6c6f90fee)) (q (w 0x33744b1895b062a 0x22544538acd0fef 0x2f0c4a049638a66 0x258c44d494183ee) (w 0x11ba4b1c6371282 0x16bc2f184d3099e 0x1d14504816f02f6 0x28f417d802d0e9e)))) (q (q (q (w 0xb8c02789b7000e 0x266c70d8c6082df 0x35e475989b70b5f 0x2e3400385ab14de) (w 0xfb44b149d185c6 0x38ac0788d7292c7 0x1ba44538c2119aa 0x279c44e4a0985c6)) (q (w 0xfb44b18909128e 0x30866b288d892c7 0x231a4c7c98f1119 0x31866d088af0642) (w 0x355e12882cf019d 0x263e4b18c61131d 0x394a630c4d71035 0x35ce2d58d65871e))) (q (q (w 0x2b346b24d799182 0x36562998d65914e 0x3046fd828d0c95 0x133c2c987c71b5e) (w 0x6d42f485e71ada 0x369e3258dfa8183 0x134c6d5c59b0bd5 0x30c66188da69b63)) (q (w 0x16a42d28db10f8e 0x222c42981b50182 0x8f46ca8d7312a2 0x244a060c0071af2) (w 0x30414f88951c8a 0x3061f68963131e 0x226a11dc0690475 0xe2c619429f9b42))))) (q (q (q (q (w 0x30414f8906931f 0xa7e19088b68183 0x309c146864b0779 0x2dc426787c71a76) (w 0x6d45f88d6d0bd2 0x16ac424829f119e 0x227445b8947047a 0x24fc43c88eb1212)) (q (w 0xfb44b180c11266 0x215c4ff88a68183 0x143466743ed911e 0x4a44b1c52b02a6) (w 0xd3c51e853b01e2 0x15bc3748e131852 0x16ac42b853b8392 0xc8444783ed111a))) (q (q (w 0x19144a043ed911e 0x2d565aa844c93ff 0x27fc6108d5b1151 0x29a420d49ff87da) (w 0x26c663f89b110be 0x3044ff82f51842 0x33544e88e2a93ff 0x19145f5806f05c6)) (q (w 0x258a4e8c1f70b56 0x33a4b1c56f1c26 0x4c41e940cf815e 0x15bc4b18529026a) (w 0x2cc6964a699c26 0x42c0a088650f1a 0x343c12d839d14d2 0x724709885b12ca)))) (q (q (q (w 0x1e36374856f0642 0x14a44b683db1995 0x22a4322856f023a 0x27fc1f689d10f1a) (w 0x2d546ad43ed8182 0x14ea3c6c8cf128e 0x1e3446785ab10f2 0x3041f688cf053e)) (q (w 0x1ba406c848e853f 0x2ff4499889b0df2 0x36463a893c81b3 0x2334767829f119a) (w 0x142c0aa429f853e 0x1ba43dc8d711a9a 0x15bc42b8c7f0e12 0xb8c50486371282))) (q (q (w 0x123e0df8a6887db 0xe8a1f6c3ed0181 0xe8e3848d4d1b0a 0x31fc1d18d1302a9) (w 0xe8e42b88a7111a 0x1fe45b08c470d1d 0x118c34384128a77 0x31fc3dc8d4d16c2)) (q (w 0x104e37488c110b6 0x2d84623879f0c11 0xe342fd8e81043e 0x29a23c6c645000e) (w 0x6bc0da8835023a 0x19c41a7878d076e 0x8f43748973135e 0xd3c56f478d8826)))))))) (q (q (q (q (q (q (q (w 0x8440e38be71062 0x1ba408e8e1314d2 0x1e3442981b51116 0xe8c209823d1b5e) (w 0x273411688848747 0x3041f683a2845b 0x3a7418b43a3853e 0xe3c1cf872f1566)) (q (w 0x29a2209c5ab07db 0x104c1d1478d822e 0x301c69143a3853e 0x28f410f8b8d0c7e) (w 0xd3c1de82bd05c6 0x23ac49f86e90e2e 0xa7c38483a3113a 0x6d43c688488f3f))) (q (q (w 0x23ae43c86e9035e 0x21e463f879f19b1 0x30414f83a311d6 0x30420989468183) (w 0x364060c29f0746 0x2ff4722889a81b3 0x30406c893d053e 0xa1c20c8bc08183)) (q (w 0x1d8431a889501b3 0x36044f083db07f2 0x1b4c385837506e2 0x1ba465f89f30da2) (w 0x30444788570cea 0x1d8406c8912850f 0x360422783db07f2 0x1b4c385837506e2)))) (q (q (q (w 0x32fc4f9888b0da2 0x1ba403789a7180a 0x2b3a06cc6750bfe 0xb8c5c689b70726) (w 0x27cc1a78beb0eba 0x16ac65f86ff0e5a 0x2d1c5e0429f81b2 0x193c1ed86ab115e)) (q (w 0x216c4f08d8114e6 0x19d4374837106ea 0x1c3436986d113e6 0x139c3b043a3997e) (w 0x474167852f0d56 0x206a227c1b31036 0x1a94167864f178a 0x113c2f484cd0d56))) (q (q (w 0x217c4548d3b123a 0x1ca4343829f0746 0x27cc36986ff0e16 0x16ac33a86e9197e) (w 0xdc469540d981b2 0x32fc4f986d106ea 0x18fc06c429f8cea 0x275206cc0c1050e)) (q (w 0x1bfc29989a5159a 0x256c1178a52850f 0xad406843a399ba 0x177c1de81c7015e) (w 0x20c4266805f0746 0x10643d2843b087e 0xad435543a39226 0x113e2f483bd099a))))) (q (q (q (q (w 0xa1c1d185ab13a9 0xf6c1fc8761047e 0x30142ff806f19ca 0x32fc38586ff0da6) (w 0x14ba143c9f3069e 0xc363748b31061a 0xef415a82c31a91 0x6d418687610d2a)) (q (w 0x23044458d3b189e 0x301433a85ff134a 0xd3c65f870b0da6 0x1a5422743a393e6) (w 0xc3441b8761036a 0x215c446823d1a76 0x32fc38586d30cea 0xe8c2d589f3069e))) (q (q (w 0x391211ec06f050e 0xa1c1d1844f8c7e 0x30406c823d00de 0x1be4190860281b3) (w 0x30211ec0d90182 0xb3c1314287980a 0x71c06882790747 0x17c0348827015e)) (q (w 0x106421d843f099a 0xf6c1fc8761120e 0x226c43a841f19ca 0x1c2c38686d301b2) (w 0x17f220fc0c1197e 0xc343b086951b0e 0x1c2c20f88b50eb2 0x30433a8cbf0da6)))) (q (q (q (w 0x8f4466889b10ea 0xd3c06c8287127a 0xf1a060c0c113e6 0x242206cc3a10392) (w 0x2474350423d91d6 0xc364db899a850f 0x375a1d0c08508a5 0x15bc293441f89fa)) (q (w 0x87c6fe460387f2 0x1a8608e852e8d2b 0x3152352c5d90181 0x3684467475d8d0e) (w 0x2e74643819a8f3f 0x16866ec85a0904f 0x15bc295841f12c5 0x38ac67b88dc883f))) (q (q (w 0x27e420f48dd83ee 0x102220fc88b1226 0x13a204c3cd136e 0xf343a7840912d6) (w 0x2b8c2f443cd936e 0x14bc286880c8813 0x24c06888e900e2 0xb3c64080ad012e)) (q (w 0x222c41881170b3a 0x1daa286c6e910a6 0x20c428684f309ce 0x6bc0db8a690a5f) (w 0x45c44586e90bd2 0x123c45748e990a6 0x2542247c83910b6 0x29a45cc48eb97d6)))))) (q (q (q (q (q (w 0x6bc23a850b02c2 0x222c37485e911d2 0x2e82474c853022e 0x1ba4297491d8ade) (w 0x355a297c853022e 0x141c29e4965815a 0x269620c8dac92d7 0x26be1ad82bd0779)) (q (w 0xfe42b781170a51 0x179a4e8c91310a6 0x20324f0c5a50b26 0x2b465380d100e2) (w 0x135c41889df059e 0x27fe0df888b099a 0x17ac2d0848d1671 0x294e20989129413))) (q (q (w 0x14146d4866314a9 0x33744ad82230d6e 0x2b3e19486a4959b 0x28f2571c3a916a9) (w 0x1c520bec17d02f6 0xb1452c471581f2 0x1e8c124824d11a2 0x26dc1e6874508de)) (q (w 0x17a426b84cf1ada 0x179c2c982e3009e 0x1c542488a3c8493 0x2b32124c24901f2) (w 0x35b40038491899e 0x270c22647158bd2 0x1e6a226c06f11b2 0xe243a5858b182e)))) (q (q (q (w 0x2fd4016829104ce 0x28f417d83bd076e 0x2474489458b85c6 0x1c5c369870910a6) (w 0x11342c5834f06b2 0x8ac37482e3009e 0x179c4db80070d4a 0x21a454a841a8b17)) (q (w 0x182445b491d915e 0x14e427e86b7133e 0x116c22c83db0822 0x24742b780890cb2) (w 0x299463f89730ce2 0x2b3c35287150b16 0xe022c5c5e9099a 0x266c0b681b517a6))) (q (q (w 0xd3c51e82fb005a 0x1ba403784550e2e 0xe0638482e305ea 0x13c567858b136e) (w 0x1334286471585c6 0x23640da81b711d2 0x2b3c38a850d835e 0x22a238ac42f0b16)) (q (w 0x134c24848e99362 0x6d44ee84191b5a 0x1ba4037850d11d2 0x10bc2c58acf000e) (w 0x63c2ce44918e2a 0x14344298831022e 0x6d40db83811116 0x26dc56786a5089a))))) (q (q (q (q (w 0x13c248858b035e 0xc94247418f85c6 0x1bc47481b513ba 0x63c20f86a50dd2) (w 0x1bc2c581af0922 0x16720c7cacf0dd2 0x20ec40d81170756 0x168438089d510be)) (q (w 0xeae003806f01ba 0x192a20fc22b13e9 0xedc71d872f0532 0x9243e3841f071e) (w 0x8ac26b83ab16e2 0x2fac56780070d4a 0x13346b685e70812 0x2ecc6e342498bd2))) (q (q (w 0xf6c20885390a0a 0x22432c845b08b2 0x104c46788c71386 0x17a46b684cd0492) (w 0x1c352806f0812 0x9260c78beb159e 0x1e32204c7f7031d 0x42c4b1448f8dd2)) (q (w 0x2a41fd83d30d2e 0x206c27c8ad508b6 0x1964247883b0366 0x217c46389c30112) (w 0x9240d784090826 0x1a94374806f031e 0x123c41d418f959e 0x1a02124c85f118e)))) (q (q (q (w 0x5bc07c824b072a 0xf3431989a71152 0x301447587c708de 0x1bc3288675064a) (w 0x13346b685ff000e 0x179c2c985e9099e 0x5be0c786a50dd2 0x92e1ac80f91479)) (q (w 0x2b540ee80af0d31 0xb6c35481c70106 0x11bc1e6824b1032 0x19d41928c0511d6) (w 0x164c0b780070ca2 0x35b426684cf09ae 0x63c35285e90bce 0x178c26686ae82df))) (q (q (w 0x206c45482db02fa 0x194433a8325159e 0x6cc0da818f0d4a 0x2b320b7c16f0497) (w 0x2b3c60288eb0756 0x35b40b780070d4a 0x135c26784cd031e 0x269a1d5c5e70bd2)) (q (w 0x17fc567806f0fee 0x13344d243cd831e 0x45c04189df03ba 0x1ba460288531062) (w 0xf340db87f71202 0x6bc0b7818f0d4a 0xfe467f416f8756 0x19d431988c71386))))))) (q (q (q (q (q (q (w 0x194c22d41dd8ca2 0xeae1fc856f0112 0x13340b7806f03b9 0xf36352818f0bd2) (w 0xf34204cc0514a5 0x1a942f484cd0756 0x92e125816f031e 0xeac037840903b9)) (q (w 0xeae2f484cd0d4a 0xf362098c0513a1 0xeac0d78acf0492 0x5be0c7816f0496) (w 0x18cc35384bd0309 0x63e33a865105b2 0x2952124c12b1d45 0x31542fd82231d0a))) (q (q (w 0xca446888cf163e 0x16942d485ab000e 0x163a125c6a502de 0x1dac36687e51126) (w 0xe1c0788d4d16ba 0x11541a783b7147a 0x1ba43848c7f133a 0xeda204c2f50752)) (q (w 0x36c41ac87c70c0e 0x16842fd8e848923 0x25442d285a90bd6 0x6fc18889ff0b56) (w 0x1c142488853022e 0x1bc2048951128e 0x16942d485ab0b46 0x5bc12582e3085e)))) (q (q (q (w 0x198c62a44bd800e 0x1a1c62a8d348a1b 0xd3c1db83870e72 0x162e63f86e9133a) (w 0x2c7c3cc82991945 0x22da286c50d18aa 0x162c532459d864a 0x5bc2d585a30d4a)) (q (w 0x269a125c4bd0496 0x12f62ff85ab00de 0x29641ac8b430921 0x16a4504449185c6) (w 0x162e2d589510b4a 0x6fc2c5831113fd 0x25442488853022e 0x1bc0c784bd180a))) (q (q (w 0x16ac2d180070d4a 0x92c0b785a50b52 0x10ec01583f0831f 0x301446044918882) (w 0x1a94125818f064a 0x38320c7c16f0b56 0x1432125c4910f6e 0x1fea248c4191d1e)) (q (w 0x124443c88cf0a7e 0x168c003847d15c6 0x177c2d285a90b56 0x14fe384816f031e) (w 0x38343a2824912d5 0x38e421d83e507be 0x1c24843df8832 0x177c2d285a90b56))))) (q (q (q (q (w 0x14fc2ce818f02de 0x141c5f043e58d4a 0x106471c899b0923 0x12f657184bc8a7f) (w 0x1ac3aa84910e85 0xf9425e816e8923 0x1ac3c48776897b 0x10ec220802b0a7e)) (q (w 0x6dc17184191c72 0x1bc25e806b836a 0x63c2ef86a50456 0xf961f285ff02de) (w 0x10ec220802b0921 0xae00384191c72 0x8ac1f2841f036e 0x5bc0c785df0d4a))) (q (q (w 0xf9433586a487cb 0x14ba20fc16f0b56 0x6d40db88530fca 0x6bc21785a3083e) (w 0x5bc2d583e5031e 0x17fc035841e8923 0x1a94115806f0922 0x29940b7818f0bbe)) (q (w 0x5bc2d586a507ca 0x16ac567844c80d7 0x8ac4fa806b02de 0x1b340ef418f8d4a) (w 0x15bc1a78d71076e 0x1c243748409133a 0x99c3ce41df85c6 0xbec237838d0712)))) (q (q (q (w 0x29641ac859b076e 0x19643ed43e585c6 0x168c60281de8813 0x3aa0efc18f02de) (w 0x3ae6ef879309aa 0x1f2c12787050479 0x14f41c486270d7a 0x4ac6de875b078a)) (q (w 0x16942d583810a0e 0xea40358c9b1c72 0x63c171816f03be 0xc9445741df980a) (w 0x10444c98e66847b 0x1a743668459133e 0xe1c39c8b5d0d0e 0x26744b9834f076e))) (q (q (w 0x22432c856f0dd2 0x123c41c4381847a 0x1a921e2c32510b6 0x5bc2d585a30702) (w 0xe060ef818f00d6 0x6bc0da83c50479 0x1a940c781df0702 0x99c075418f80d6)) (q (w 0xbec2f5838d0712 0x29641ac83e5076e 0x6fc24741df85c6 0x29940da81de847b) (w 0xca446c823d10a6 0x63c4a889131116 0x16ac00386a50456 0x1ac0b785a50b52)))))) (q (q (q (q (q (w 0x5be26a8daa80d7 0x20240c7cd210039 0xfe408d84e109d6 0x231c41e81dd10de) (w 0x1bc56789c3119e 0x1ac31e86370d4a 0x13c5b283bc83bb 0x26741a782e3136e)) (q (w 0x35c2027c637000e 0x15bc2048c090a16 0x18dc384817501c6 0x168c60282e318fe) (w 0x1a9411586e9009e 0x1c7c73381dd00d6 0x12d2027c06b0c6e 0x23bc41e41df8826))) (q (q (w 0x244c4e8856f06b2 0x7740ef83ab0b56 0x23020efc06b0c7a 0x13c0ee81df0826) (w 0x13c19286a4809f 0x77e31b88ce809f 0x2b5422c8057196d 0x32842b7808909f2)) (q (w 0xf321c0c63502ea 0x6dc1c081b50c7a 0x1a94035804f035e 0x231a027c1dd0a66) (w 0x18f4489406b8c7a 0xe0631e88ae83bb 0x3602060cbe30181 0x73c44743ab97aa)))) (q (q (q (w 0xf3608d8860878b 0x1e021f2c50b1559 0x10265f180c1009e 0x394c39085350d79) (w 0x238220fc5fb18aa 0x8f40a98847035e 0x107c48389bb0112 0x25d45a282e30252)) (q (w 0x13c43a806f071e 0x123e5bd8b18889b 0x2c7c2478313083d 0x113419288b48627) (w 0x24cc1d48b53009e 0x92464e404f809e 0xe2430387970e96 0x102402780c0883f))) (q (q (w 0x13ac00b404f97c6 0x56c65f440989c2 0x13c060815b9202 0x2bcc18a8630809f) (w 0x113606b899a8183 0x231a247c611061d 0x12f64878491865a 0x14be4a18da11145)) (q (w 0x1e7c4d14535809e 0x13c25e8535065a 0x37fc61e8e2a897b 0x14fe37d89b28a6b) (w 0x14be027852f121d 0x36844998a57128d 0x22544cc88ae8b17 0x14fc297459d9212))))) (q (q (q (q (w 0x14fc1a0865c8a7f 0x14cc6b2889a8683 0x14fe1a084bd0b16 0x16741c785ab1505) (w 0xd0429f89071226 0x2f8c1a0c4bd0dd2 0x27f40278d66897b 0x26d449c832111aa)) (q (w 0x12f4193804f097a 0x15a409283048a7f 0x49629f84bd0a5e 0xc1626b81b30bd1) (w 0x12f60da81b71021 0x1cb2297c38f114d 0x18aa29fc7030726 0x6dc56f458b8c7e))) (q (q (w 0x15c262842a8b3b 0x198c31f862c8c23 0xf8460b46278cca 0x199636285468c67) (w 0x37a2340ca4f0a39 0x94423884eb0d32 0x1a7601482348d2f 0xf3629483cd0a4d)) (q (w 0x1a9664f84a91a85 0x1bee1f0863917bd 0x232a38acd5d0855 0x32523aac8c9009e) (w 0x279c491476b997e 0x26ec1948afb135a 0x22c42af89150bb2 0x38ac4c447818ad6)))) (q (q (q (w 0x1c4c1a78329135a 0xb8c3c086bf0e2e 0x17644648a031162 0x1e06684856b0e16) (w 0x32fc2b9875d1231 0x157c48a85d91376 0x15ce3858d090ad6 0xe3c65f83131231)) (q (w 0x17644dd85731246 0x15ac2af89150f02 0xe9a189c70b1a12 0x7b436e4573855e) (w 0xdd466646dd83d6 0xdd61ba87188ebb 0x1e06458806f1165 0x5ce49681730ee5))) (q (q (w 0x1e26027806f100d 0x151a189c5bb0625 0x16f4258478d884a 0x1e7e1f08bde8963) (w 0x1aaa3e5ce9b0e55 0x156c3c647db8986 0xd74100478d8b7a 0x24b432289268fcb)) (q (w 0x1bc68c47fb9132 0x1bdc52e483d985a 0x12e400e842a90bf 0x20cc6588e0290c3) (w 0x76c2af85f10b6e 0x125c5988c6a9127 0x20dc3d98e2b0932 0x28f417d80fd03de))))))))) (q (q (q (q (q (q (q (q (w 0x1ece1a7837705c6 0x19d459383e11811 0xf4462081551b92 0x133441987b30e32) (w 0x380c1968aa1047e 0x157c2f885b71066 0x118a1e8c89303b6 0x20cc2db83d109de)) (q (w 0x157c0ed8e030be2 0x20cc701846309e2 0x76c2af85f10b6e 0x13c413083d089e3) (w 0x98628b855f03b6 0x76c1308bc91125 0x1afc4c542618642 0x13c62db8d0887a3))) (q (q (w 0x1992130c32904c1 0x170422246658d7e 0x9860ed8261088b 0x1ece2e081cf19e5) (w 0x1c4a449c6c916bd 0x238644983d1140a 0xb5c06948e98cf6 0x16fc5ae48ef89f2)) (q (w 0x2ef445e49018dee 0x206404288ae923b 0x25ae3b0852692c7 0x1b4c37f8cbb0a95) (w 0xaec3e849738d92 0xf541eb85468577 0x262e00488ca8fa3 0xd6469f499f8eaa)))) (q (q (q (w 0x1bc02789169347 0x173c2e48462934b 0x22cc0278780934f 0x6f60de8792935b) (w 0x26c62118a5f0f7e 0x7cc4e6826b0469 0xc6c174879284d7 0x26c43478bd10ff2)) (q (w 0x37c72d49b18012 0x320c18e83170092 0x26ce10f8c911d0e 0x2a1c43249b59362) (w 0x6c00a801f064e 0x273636289789387 0x15944e8c6551912 0x1ffc10f89c293cf))) (q (q (w 0x5400f89c3865e 0x20244f3888b0036 0x279e00d8015003e 0x1b4c3998cab0a91) (w 0x14cc4be89790ba6 0x6c00a85650dea 0xcbc42b49e793ce 0x222a4feca87043e)) (q (w 0x7c40489e71386 0x222a4e1c01b002a 0xc9c432880913fa 0x279e00f80150036) (w 0x29e2ff80a7110d 0x1b8c1048da11009 0xcbc3ff80a7100e 0x21c44f3871f0de6))))) (q (q (q (q (w 0x5400d83271386 0x221a053c883003e 0x1b8432686150cea 0x7b40f380a710f2) (w 0x157c2fa40a79106 0x1dee246877a8beb 0x217a4e1c789110d 0x25f44f749e78b7e)) (q (w 0x6c00f8015101e 0x7c00d89c293df 0x325a4e1c0a7002a 0x2e5c56349fd993e) (w 0x14244438d7b0dd2 0x5440788070ab2 0x54404801b003e 0x21a24ffc01b003e))) (q (q (w 0x79c31a863d1496 0x21dc42d4a0383da 0x7c407880713fe 0x32d24ffc01b002a) (w 0x25e426180ed03c2 0x1044730880d13ce 0x4dc2e081cb0a92 0x6c404825f0abe)) (q (w 0x20320f0c015003e 0xedc1c3838f16ea 0xe140f08875036a 0x202412f82530046) (w 0xd3c00f801b002a 0x7841be888683c3 0x7ac18783250ffe 0x29c4e1880f03ce)))) (q (q (q (w 0x7c00d801510b6 0x18bc1c38aaa83c3 0x27bc2e984110352 0x6c00f8015101e) (w 0x1bdc38486dd01da 0x7c443880f04be 0x38ea076c01b002a 0x87c1c78e611822)) (q (w 0x7ac076880c83d7 0x87c0a681410292 0x6c00a8809101e 0x3b642d8115003e) (w 0x3b40a0c32510ad 0x18fc0a040ed90b6 0x50418580ec8283 0x1bac44340ed90b6))) (q (q (w 0x216c4e180ed03c2 0x173c24140ed814e 0x1c2458b41418b92 0x7ae17a8c1283c3) (w 0x1e743e68bcd07dd 0xd5c01885910f76 0x147c28e8a2506a2 0x21d44f58c9b147a)) (q (w 0x10bc45080f1011e 0x15244bb842b09fa 0x11c4171887d0036 0x42047c71f090a) (w 0xc2e17180f701fe 0x28f41a7899d110d 0x1b1418b82250616 0x23c2b1842b0aa2)))))) (q (q (q (q (q (w 0x11c417189ff10c6 0x4dc37b838703d6 0x3b412f83a70ba6 0x29c4e1880f04b2) (w 0x6c00a801f1012 0x8c07e8ac6811f 0x7c404808f037e 0x3b44ff801b002a)) (q (w 0x16c4434408f9386 0xe160f3863d01c6 0x1b761a78a17110d 0x222418d47cd947a) (w 0x1e2c3a28201044a 0x222643e88630f2e 0x2a1c4bbc2250615 0x20243e68863071e))) (q (q (w 0x544e180ed13fe 0x29c24f7c01f0036 0x22241c4897792ee 0x7ac115886304ce) (w 0x3dc07f86dd14ce 0x20241718c9b0f9a 0x29c4e180ed13fe 0x281600f801b002a)) (q (w 0x194416d80830485 0x174c6dc88790172 0xe24444897d0e0a 0x27bc4068a05076a) (w 0x3dc07f86dd14ce 0x8ac0478c9b0f9a 0x79c238847503d6 0x203c12f825903d2)))) (q (q (q (w 0x270c17189ff1012 0x7c00d8015014e 0x132c409408f81da 0x10aa053c6f7098a) (w 0x120c21e8c510ac6 0x7a60a086f70036 0x7a423d80a71b71 0xe1c1c7880d0282)) (q (w 0x97c00d8015003e 0x29e05381aa8283 0x27fc43189771479 0x3b4047897d0282) (w 0x7c40489c3101e 0xcc20f5c01b002a 0x13c424144759142 0x12c60ea84b10abe))) (q (q (w 0x90236ec5030559 0x2d9c241424181ee 0x7ac4438359106a 0x270c407808f01da) (w 0x6c00a801f1012 0xc5eb87768f9b 0x29c411282ad0616 0x1e2c512874d1c4e)) (q (w 0x1e744318cf50f2e 0x326c3e684a510fa 0x20d4258887505c6 0x7ac1a8835706b2) (w 0x27fc407808f01da 0x5400f88091386 0x25f40a040ed8036 0x270c407808f01da))))) (q (q (q (q (w 0x6c00a801f1012 0x3fc20e8744811f 0xf74291843b01ee 0x1e7467a85e318ae) (w 0x21f443187970f36 0x89420e863081db 0x7ae281851c8283 0x9b417f44b181ee)) (q (w 0xddc0cd80f1147a 0x18f426b80ed110e 0x20540518563100a 0x5ac1c983950a92) (w 0x6a444584c5015e 0x11ec2e880a71b72 0x6c00a801f04a6 0x23c0e482e304be))) (q (q (w 0xf744fd40a3870e 0x28f4291880506ba 0x49c07e8599147e 0xe5405c81610046) (w 0x222c0d581a90726 0x120c0f4857b0b96 0x6c00a801f0146 0xbd443e886304b2)) (q (w 0xe1c28b808f0392 0x140474389fa8147 0x3b643e88630d6e 0x147467a87ad06bd) (w 0xccc13680ed1512 0x21f44318a3d05fe 0x216404740ed85c6 0x3b407e8835110e)))) (q (q (q (w 0x25f40518485070a 0x6c00f8015101e 0x10aa051c08f0752 0x152426280b909ee) (w 0x6c2af85c10356 0xcb444140ed84b2 0x3b443a80a3024f 0x203c04781c9070e)) (q (w 0x544be801b003e 0x28c7138d008147 0x280c07140a3811e 0x7b40f38dda81c7) (w 0x151426281aa81db 0x6c0768cd30856 0x17444b542538a12 0x94c2a482598b96))) (q (q (w 0xca43ff8e27070e 0x156428481c90dda 0x6c00f8015011e 0x200c4a08d0084a7) (w 0xcb447c80e304a6 0x6c00f8015011e 0x203c4be80a3100e 0x28e00d8015003e)) (q (w 0x221a071c329011d 0xcb40474253809e 0x94e05182531106 0x23c004863f1a01) (w 0x94c436812704bf 0x1542051c08f0146 0x1ce436986910856 0x216a093c6f70e6e))))))) (q (q (q (q (q (q (w 0x28e04780a30642 0x39d2129c25f10e1 0x12b45f6425f8d62 0x1a2410f8ce90c5a) (w 0xca43ff863f0146 0x54047832d11f2 0x21b21c2c01b003e 0x16c407681e904a6)) (q (w 0xc6c623812910f2 0x87c05184a503ce 0xcb447c83290ffe 0x23c190886505c6) (w 0x6c00f8385101a 0x1aaa129c869002a 0x7a416e84f30cee 0x14e4034880f102a))) (q (q (w 0x12ac25986b70882 0x18bc09488790d0e 0x105418d8c470c62 0xb8c1c2880d04a6) (w 0x1ffc432821f0c7e 0xcb4194832111f2 0x5400f80a3094a 0x17d200ac08f0036)) (q (w 0x3264315401b8b7e 0x4dc514401f8c5a 0x174c2a840a38abe 0xf544be855083d3) (w 0x14a2129c53307ae 0x1bc435043858ad6 0x17140e587a68907 0x13de2de8d5c898b)))) (q (q (q (w 0xeea2a2c5b71ab9 0x46c29645f58c0e 0xbf407f82008d43 0xb961a882e505f6) (w 0x15ac4de83e11229 0x15ac49b47cd8bb2 0x17ec7438c8e9027 0x1d603a8ad0906b)) (q (w 0x2302336c66d0a35 0x16a43e34863864e 0x9dc1418d9090d3 0x218c4ab427784a2) (w 0xee01f803a8507 0x83c109864d04ed 0x255c2b8803b05ea 0x9dc197895684ef))) (q (q (w 0x386213bc9230506 0x27ac4fc428381e2 0x14aa431c1ef01e2 0x1bb450348798ab2) (w 0x1522431c8631246 0x21e2261c4c3098e 0x84c17a86f113f2 0x131e49188630a12)) (q (w 0x248c26385590075 0x14ac37489588077 0x19aa263c5590a12 0x27e408b88530506) (w 0xec49184c703de 0xa0e1c3896e8077 0x17ac2f384a909b5 0x136e2b385ee898f))))) (q (q (q (q (w 0x66a188c1bf0621 0x25621c1c1950706 0xec2f7c931009e 0x54a01dc92304ee) (w 0x9de02f822f15b6 0x5c21f8c48707e1 0x10f20b8c51f07b6 0x172c3b0466b8b6e)) (q (w 0x1a861fd86a090c7 0xd644298ba112b1 0x21f63268cea90f3 0x1721c2c1170709) (w 0x2a452485d70546 0x158432a8d608baf 0x220e36f8c228ac3 0x222625b8c570f35))) (q (q (w 0x5a445c67f1561 0x25a2450ca81084a 0x72c2f885f709de 0x1a1c6a549378aea) (w 0x50c25c85489283 0x50e2de88330bda 0x342a4b4c11302a5 0x2e8441c81b510e6)) (q (w 0x82446086c90d9a 0x15c45de86e515de 0x24dc1978341116a 0x14cc45f87810bfe) (w 0x1be434d89848683 0x1bcc2078abd0e3e 0x1ee234dc571117e 0x1ee645f86e510b6)))) (q (q (q (w 0x24dc45a469b8d36 0x1e043dc8b7490e7 0x1e0234dc8bf0d36 0x22bc45f85170ac2) (w 0x22cc1a088b68f73 0x1b9445f856110fa 0x1be43dc8995115e 0x1be44e74341865e)) (q (w 0x15c443e47b98456 0x14cc3c081250dca 0x1ee41a0842f117e 0x1e0409b88b28f03) (w 0x36741a78d0a8f73 0x48429385cb08c6 0x1b9428487b90982 0x22a40da869b1182))) (q (q (w 0x1bd445f8565065a 0x1ee641c87811166 0x16641968ae11151 0x24de41c87b91162) (w 0x1b9443e8a6b116d 0x1ee44588599117e 0x13f41a0832f1072 0x168c09b86f50a96)) (q (w 0x1e044598565126e 0x22fc1978bce8dcb 0x1e042b288b28f73 0xeec746844290fb) (w 0x291a49bc5fb0c82 0x33d4291497785d6 0x22ac4bb874f18da 0x24dc03380631172)))))) (q (q (q (q (q (w 0x1a2410f88ab1456 0x297a49bc38f16c2 0x3c473885230b2e 0x17c033806302a6) (w 0x25de0d78b610d12 0x15242e888e908c5 0x4dc4bb8b1116ce 0x35ec4588aa7126e)) (q (w 0x1b940b6842f1172 0x2234320869b1182 0x1ee445b8341065e 0x22fc3c088b310fa) (w 0x118a1a0c6f9123a 0x1a6e2788b091ac6 0x32221a0c34110e5 0x22fa372c6e10c9a))) (q (q (w 0x22f42998781935a 0x21ce1d489f48f73 0xdca43ec0691905 0xcb445e43738ba6) (w 0x127c01a80d291d3 0x2a92203c407081a 0x19c45f9440d8822 0x24de2798462923b)) (q (w 0x162a4bbc06f117d 0x114445b84110bf6 0x2bc435786870cee 0x114627588e90a2e) (w 0xea445a8a1b0035 0x18bc62389b48037 0x17ec1358e7f16c2 0x1214228864f116e)))) (q (q (q (w 0x158c21788b91156 0x25dc459863f043e 0x1044621445191d2 0x1bdc5b088810d0e) (w 0x1044674458b843e 0x1a9c23186871952 0x22dc32786791a52 0x2944474863f0b16)) (q (w 0x25dc45986f7134e 0xb54528458b90b6 0x1bdc42d89a70b16 0x22da2c5c9771166) (w 0x1a1c0f788850b62 0x114415a87fd046a 0x158c10f863f0b16 0x22cc46086f710b6))) (q (q (w 0x2062228c8e912ee 0x23a415a82dd10fa 0x2642e98a508b17 0x20640eb84f301a6) (w 0x1bdc42d805f00d2 0x1cda04cc9771166 0x25e42e987fd8da6 0x1bdc1748317070e)) (q (w 0xf841f18c6e90fb 0x1e5c5dc878b0f4a 0x8dc648826710fa 0xea445c821f1906) (w 0x25dc45988e90c92 0x266457858b0132 0x6e45a84ef0035 0x20643d283e11ccd))))) (q (q (q (q (w 0x21f6474864909e6 0xce42c380d70b05 0x1d243ca873f19ea 0x1e1c3c88c9104ce) (w 0x10d46378c83046e 0x192445c88ab07c6 0x1d1219cc415043e 0x147c3e48c0701ae)) (q (w 0x105418b833916de 0x50435c86b10d6e 0x87c3168dfd0c62 0x22dc33b86ab0d0e) (w 0x121432488b91156 0x128432e86ae8673 0x20640eb815101a6 0xce42ff83e10f4a))) (q (q (w 0x8ac00d809910fa 0x19242c589771166 0x114445788e90df2 0x24743cf401b9182) (w 0x22bc115865d16c2 0x22bc32486f90bfe 0x21846c4831c8133 0x1b0c35583870e1e)) (q (w 0x75e37b87390e66 0x4a419cc41118a1 0x1a446fe863108c6 0x19e410f81d70d0e) (w 0x75e4d388af0c92 0x29440eb8099116d 0x22bc2c5801b134e 0x1bdc474885b08a2)))) (q (q (q (w 0x6e4bb88b31182 0x26a204cc4eb1989 0x25aa0ebc2cd0cbe 0x3c1c044158dda) (w 0x2804215445189be 0x2445845879952 0x162e2af856b1166 0x1aec281821b0635)) (q (w 0x159409b843c8c5b 0x14242a347c98dea 0xfba43ec6f50aae 0xd0445e47bb8f76) (w 0x23a62d18ae4910b 0x2ebc339868d1cf5 0x1a36304860d04e2 0x26b42c581cb0d35))) (q (q (w 0x247645f8341117a 0x2daa4b5cbd11939 0x137c45e465f8cbe 0x330423144df8682) (w 0x18d404c86af09c2 0x118a4bbc4df0cea 0x22324bec5cb0ba2 0x6dc1dd49858c7e)) (q (w 0x26a63868cbe932b 0x137c4c289b58202 0x25dc1a088bd10b6 0x25de42d89b489bf) (w 0x137c2a684111705 0xd0445e89ad0ac6 0x22f44d6888d026e 0x3c4d649858682)))))))) (q (q (q (q (q (q (w 0x2612007c341117a 0x219c36586d70bf2 0x193c33a86e712ee 0xeec1c788c090cf) (w 0x2d9c4504977980a 0x20e427c8e551802 0x216c0db81b51032 0x193c1a088bd135a)) (q (w 0x26164338469116a 0xa3435b8c0b1bbd 0x1aa43438a350c56 0x16b447484cd0822) (w 0x16644c78ab90bd6 0x2dcc21788b91156 0x26b42b188c109be 0x341a4dac341117a))) (q (q (w 0x1aa451a8137037e 0x17ac2f384cd0b46 0x270e1a088bd135a 0x219427583f515d5) (w 0x168c5b383111142 0x109c2b1864f10b6 0xc461a088bd135a 0x2eac6ef825f193d)) (q (w 0x165c1888bf10bd2 0x10bc45c88ab1386 0x26d441c88c116e6 0x26144bb84df180a) (w 0x22c44338469116a 0x97e33a864f001e 0x377c22c84d112c5 0x35b42f48bab099a)))) (q (q (q (w 0x158c12f88e917e2 0x10bc4d688b91156 0x30144608b7312ee 0x11a445a89850c9e) (w 0x22f400788b110ce 0xcdc231400f8682 0x22a432f80991a3e 0x19d43278867001e)) (q (w 0xdd2007c6e710b6 0x4dc383425f8d06 0xcde0408cce8623 0xdd61fb809d0945) (w 0x30d46ef8e4d0779 0x17a4460859117e2 0x32d42d185d30bce 0x264c5ed862f0532))) (q (q (w 0x22ac57488b5036e 0x104426f842f1172 0x3c45b85fb084a 0x35dc45884851032) (w 0x57409d88591152 0x13ac33d837510ca 0x109c42d8b671142 0x6fc1a088bd135a)) (q (w 0x22ac0b78c5686eb 0x22d20b7c1b11172 0xd0445e89ad1a36 0xedc0b7864a87ef) (w 0x168c1fb81b31172 0x28ba0b7c68b0e4e 0x35dc29388a1007a 0x216c45889f70a12))))) (q (q (q (q (w 0xd0445e89ad084e 0xca410f888c8cbf 0x17ec20884df0c5e 0x22a4341c00f116e) (w 0x23020b7c83902de 0x26b4343816f10be 0x264c2d18341117a 0x104400788b709be)) (q (w 0x155432f8b9e82df 0xfdc0d98ab91162 0xfde1a088bd135a 0x35dc45a87831161) (w 0x5bc1fb897d0b82 0x22f44d683751072 0x22320b7c8190682 0x1a1c42f88c11cb2))) (q (q (w 0x104400788b71326 0xd0445e89ad09be 0x90a1bac6831152 0xb6c04386a90176) (w 0x1a1c10b83750cb2 0x104426f89930c5e 0x13e400788b70bf6 0x2d6412140bb82de)) (q (w 0xdd604382db0cb2 0x17ec1ba8217165d 0x1964043845b07b6 0x104400788b709be) (w 0x2ec2a0816f09f2 0x21e1a088bd135a 0x17ec20884df1705 0x21c446800f116e)))) (q (q (q (w 0x21e33d897c801f 0x344438c87a10bc9 0x216c23b8a1708c6 0x5be6e3851e8177) (w 0x26b42a4808711c1 0x4dc0078341117a 0x158c1a088bd135a 0x3e1a088bd135a)) (q (w 0x21e34885cf10bd 0x80c1f1802d0a3d 0x85e1ee8ab48407 0x1c0c45483910f39) (w 0x20e439787291a82 0x178c21d8599095e 0x19cc2d684cf0fea 0x22bc45c88ab175e))) (q (q (w 0x33ea1bac671001e 0x1e3c3b681ff025e 0xb4024874b0e86 0x140c29184430876) (w 0x12042cb8c150d76 0x33b4304827106ea 0x2dbc4d685331156 0x22f400788af0c86)) (q (w 0x12bc21d43758682 0xfde2d684cf0e52 0x22dc55385fb06e9 0x1c45684375801e) (w 0x2dc40d781b31032 0x27f43068271175e 0x125c24f85fb17be 0xf6c2058865090a)))))) (q (q (q (q (w 0x149c586810b13ba 0x27dc28485590a56 0x190c45583751162 0x26b445b800f115e) (w 0x22d222dc341117a 0x22bc321845b123a 0xd0445e88b7001e 0x162c2df8d0888b7)) (q (w 0x12061a088bd135a 0x26b433d89cd0e25 0x22f422d88c10e12 0x269c2c344af8682) (w 0x1bdc00784af08c6 0x23041a088bd135a 0x2ebc53f44af88b6 0x6d42f584d3099e))) (q (q (w 0x19f438c82291152 0x28bc1a5826304ca 0x1bdc32188ab0af6 0x2ccc362800f115e) (w 0x217c349885b16ee 0xd0445e8709135a 0x2dbc5d8434b8b32 0x17ac2678a7f0772)) (q (w 0xd3c11488a9036a 0xd2c231867b0e32 0xe1c05d88390b32 0x22ac42f8b770d26) (w 0x26b437b864310b6 0xd0445e800f115e 0x15644588aa70ba6 0x120445a89ad095e)))) (q (q (w 0x22bc321845b1182 0xd0445e88b7001e 0x19b45b78ce68177 0x17ac25484d314fe) (w 0x133c2f1434b8bce 0x1bdc52843b98b5a 0x120608d8b3688b7 0x22bc257c00f117d)) (w 0xf6c588854c89bf 0x142429585290d7e 0x156422884df0296 0x14b80be))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150150837085292667578302660231172),(3,67),(4,66527433515093),(5,1139538264174731440),(6,1013430327178428571),(7,139101711269940),(8,25994340371182922812669956),(10,163),(11,119860593524869),(13,7121253929659750842409),(14,119860593524871),(15,98531513050716736928202824),(16,119860593524883),(17,702641815212294172),(21,3837314624484532355088),(25,2150173129678587115110931150110740),(27,98967322140813),(28,604182749107832680338456453253),(29,139649050722388),(30,7342691439533838475398),(35,3837364160231941636103),(39,139102516093015),(40,8191327264454791561351),(44,8191336262859966857351),(46,7305658333200229924999),(53,900825486711398464),(54,653661659850430338636724617220),(55,16979255381),(58,7674750846158937096327),(62,2587196816109333453424014647478282970144579720),(67,140204712845519),(70,1108005919353659542),(71,1573027),(72,7121298999747663904928),(76,1044961021390299312),(81,15101255878),(83,77077212323189069018562710),(93,1139536063876202548),(94,47834259169287),(95,7969898772232433639560),(96,495453139454443583),(97,16913014824),(103,515045625780947561594479673489),(108,140200686092464),(110,10804756496),(113,1384611),(117,9683530055974472675523178019271357606829696057384),(118,125908377215139),(119,118209647952019),(128,102266461036706),(130,140204712828989),(134,118209647976595),(135,959370085461631123),(136,118761551470739),(144,9076770979996205965462),(146,9335079439123485098071),(147,77077212323185220727783558),(158,999917878962151559),(160,60480119447559),(161,123709555400911),(165,64987621927992123903123508),(170,981897982156013608),(173,139103590588585),(183,110016086962608883194429460),(184,9335083872346448502804),(185,1139547061610004600),(186,125357748330601),(187,2150145887743429918674375569219590),(190,51130847731741),(191,16912916544),(194,1139536614101991593),(195,468426593351049284),(196,9408654724793481052317),(199,76472528043445121845854343),(206,1130525566757953671),(221,436899746289295377),(222,118780872928278789386240038),(230,106115624304785),(235,1139536612759576738),(236,139103322153105),(238,1144024264971591785),(239,1026926276277772352),(240,140204712960188),(241,1139534415213011092),(242,954875284611965093),(244,9408947481311798935702),(245,50583239294995),(255,10773132750418941878276),(256,10773348923201055662084),(257,722987209224468274106188791845),(260,1121531563521777865),(263,810742502202318980),(264,1026915284316102788),(265,1026919682362613892),(266,1026919682631049348),(267,436895898602676297),(269,262463237744544753136515039236),(275,11275657350),(276,9408979023550479835298),(278,4464607521177128542249),(280,140201625485474),(285,3837251565841264443409),(286,1139527817203302557),(287,109962438058089),(288,14647097636781151133702),(292,1787976885251268612),(293,1182081069604079713180101155827970467391127618),(295,1806001728584532012),(297,74357129229031411410845828),(299,11073396756),(300,73752924609699617221288146),(302,9371648620262064889941),(303,139103590424749),(304,139103322169537),(305,102266259734690),(309,468429889603969062),(311,32946032782365363303489582),(313,15101190304),(315,65287897883853797883944969),(317,999887088273965119),(318,130857454665901),(321,12818227222),(322,8191084038188673712276),(323,1139514613868953628),(324,67103352950438944727810182),(325,9334899274795613192332),(331,3355828239),(333,92369781587996),(335,9335151507164829851816),(341,936844940499099784),(342,1252047979570151442),(348,9334520931187173957652),(349,17614096561584327188257083269163917359),(351,1139536613296603300),(355,10805313564),(356,837766848812695697),(368,16912670852),(370,722987209224391705216009207848),(377,60755385385630143480086664),(386,436900845800628241),(389,25995041365478721703813126),(390,28412966872730374338822148),(392,972895730502107281),(393,1139534415480692820),(399,125355600846953),(401,8194355953691415560143200380420102),(410,4094124070),(411,950370033166598281),(412,1148538315932352583),(416,16711581748),(420,118211795779765),(421,2109620691987555080316468865810464),(432,418870503634346005),(433,138553096519884),(434,869298643609600157),(435,1139534415481446600),(438,1148554259388268664),(441,9408947481310657790109),(442,76472970616640665281011764),(444,851279847053607069),(448,900818889641631796),(449,623979814880775734392358338700),(450,123709353918621),(460,106115691282594),(461,140204713124047),(463,69825297276990),(464,7969930299079227113617),(465,837766849014022289),(469,40546241087151246078557398428865167528),(473,123708548612265),(476,572010485164662857),(482,1013402285940146216),(484,80273342496835),(485,30225949719762040749342724),(486,604184865318384903032535417000),(488,16980566252),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(495,2150192940044204465545072693813314),(498,140202431127709),(500,414377900129812485),(502,572010485298946113),(503,11953940561512800755716),(504,11953940565911451246596),(507,38387896246746154290192452),(515,564564738657319343602615451793),(516,119860794826885),(517,1026932878649892996),(518,8191327264448818167846),(519,1148557009912398040),(521,69825498636353),(522,8449590689239293116622),(525,1148557008100040866),(527,17614035677213385566056219530842226692),(528,7969714098256210960517),(529,12027664488512367419398),(532,139104932921559),(533,113263121064070),(534,1026930677478531177),(542,9076798003793396162710),(546,123709488177312),(547,5839142919),(550,3099179117818564100100),(551,572023678968537129),(552,7933059317379904643124),(554,140204712829101),(557,9408839394919600980130),(558,262470492295739760873408970758),(559,1031448024156020871),(560,869299194305044640),(561,981897982156111924),(562,123709958062273),(563,4686017983609291055169),(564,1139536614907257008),(565,81917978779677),(566,797227850733527078),(567,15053020595190753755202),(569,923326993851793540),(570,614083246664808810394586103956),(571,1139514621251829917),(572,932334193106534532),(574,17114579119),(575,986377388634980484),(576,9002984002601855557765),(577,117112082825397),(580,76473560971032458121445533),(581,123708548628649),(583,604186376475573839181181763732),(584,136902620020800),(586,76774980764686125607600270),(599,13490356276),(600,50583239565331),(602,1144039658134380649),(603,571992889958408224),(606,702640713217089569),(608,1121518367436087446),(609,1076479072627450006),(610,123708950937735),(611,101553347930352102320373776),(620,136354543083640),(621,8302034749398523125920),(623,12080185396),(625,65894242622850078675615876),(626,122406174444905658178387972),(632,123709756735703),(635,74357239914028594649227399),(646,311991418597666887982595514434),(650,62568921720526574835605640),(660,118761551593620),(663,1144006668691431464),(664,1130537661385842836),(666,2150185501824244315472405742198790),(667,138549807693961),(669,1765480329940156457),(671,8523595835),(673,123709555343517),(674,74357239927539943622721671),(676,999917878962077846),(679,1148536666665328775),(688,139104932782281),(697,1144045709878091962),(705,52232909922324),(706,9335174033409303806120),(707,631423777164791015699918733512),(714,8191340761509778399382),(718,436884902009708561),(719,131398619414569),(720,262471399174598936929398964252),(727,1182081066944954317904660119170084953718407174),(728,125907840344228),(729,720662261975318589),(730,311992929939422362203222278210),(747,42207532655818064186526375102639046791),(759,1144031967391498361),(762,14905446628855168466976),(766,69823350931504),(769,1099004217455689929),(771,1819512527936544812),(776,13423403151),(779,1062977070777794724),(780,4949482416688578074037550645952645),(782,2576128482901506729126833940480006),(783,860289795288826018),(787,66527634464806),(790,2150145892881401568039396918345732),(793,481942341511979081),(805,14905446628856040898589),(813,8301940149613870891156),(818,1103503968993730758),(820,441403896880578610),(821,9076811514592278274198),(823,32038895677780574146437148),(825,200118431744044),(832,414377898989232148),(834,73752924623204367514050724),(838,172881887584471195191372177407473497948218),(839,1648386740299874350),(842,60480119185430),(843,9371990937271434322085),(844,139654017433774),(845,8302007728898391146548),(846,3837138962656239099909),(847,292763115857379348),(848,9002984002601856082053),(849,1567305453124837404),(850,468422195438805062),(865,140203706269907),(878,10256777061285279285298),(882,140204444524760),(893,59380406591561),(898,454899300049502253),(899,972888030498160785),(906,609133602681357536394523246791),(908,16980476092),(910,57179302576150),(920,4685968447862150316094),(924,140203706269886),(925,1135032463845400645),(927,1751936540138848260),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,414377898519330836),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,1842008532686258180),(936,7748447747163028619411),(937,32989308690452),(938,9335016377178527531072),(939,3350793),(940,1139514621721690274),(941,5838979091),(942,16980123821),(943,9408965512753544028359),(944,1031444175731146949),(946,1148557008301367458),(947,140200551743650),(948,67076786634805),(949,9335178531509427019908),(951,3252503),(953,139104663568468),(954,3350807),(955,722987208486467894123423760388),(957,468425493705203782),(958,3318043),(959,14315123785353289572356),(960,117659824758836),(964,9334710100518767632471),(965,3252517),(966,9076811512392852299977),(968,3350821),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(975,486445941139349577),(978,3837359656632179826705),(979,999912927468421255),(980,761166618121920597),(982,3350845),(983,1148553159809269922),(985,123709488177345),(987,3252549),(988,136351522152500),(989,14942313101453748117508),(990,9371972865139436593193),(992,3318087),(994,14794766178158820032578),(995,14942340130748496445506),(996,136904097620183),(997,572017632795410470),(998,8302012231942960496709),(999,572010483352567837),(1000,609133602681357510002217107588),(1001,2150098845719558045365482201071620),(1002,3318097),(1003,524943402074188374230585884756),(1004,47830500802579),(1005,1062963875161890992),(1006,15101141149),(1007,3318109),(1008,418870503634501661),(1009,1148557007630278818),(1010,722987208338893936035987955716),(1011,1139529467276435661),(1012,80273342496875),(1013,468429892288659533),(1014,1031441426817859781),(1019,572014333589643337),(1021,9150611998933997396054),(1022,1148553159809589438),(1023,756685010740740136),(1025,1026900988382969956),(1026,900800198816596040),(1027,954843394345042004),(1028,864771401797632064),(1029,138548264091780),(1030,1143994578694602878),(1031,963850593599782998),(1033,140202833780893),(1034,657604719426961424),(1038,69823350849558),(1039,1139531116745236680),(1043,40546078788252476667766519494666854548),(1045,3837377681477190885412),(1049,123709555335328),(1050,468429890946195488),(1054,9335034403677772824780),(1055,1008886589873487968),(1062,31435797989182994966487072),(1066,16980475965),(1068,139101979811997),(1070,534854480019712092008292262036),(1071,1148557009174118615),(1072,981899631423717575),(1073,8449613206687674122437),(1074,810728206269186100),(1076,1002763471934474052089535889474),(1077,136903627808916),(1079,125908377215123),(1081,12952436776),(1083,14430150837),(1084,628938829810491170219801157685),(1085,139103322153153),(1086,1121518367436087494),(1087,54429382639636),(1088,66527232049190),(1089,139104663568484),(1090,12080578612),(1092,172881056634409852708412365055549723975712),(1093,1044947826982125741),(1097,1130522268155822230),(1104,8043748802220925706402),(1110,3984965149812410720297),(1117,139646432968744),(1122,3837377668281373466660),(1129,137997232881729),(1134,2109620688057955812204622354128902),(1136,9335115469570778382486),(1138,1134992872366907445),(1140,118761685827679),(1141,17046528094),(1142,2150098844208105591415719610859524),(1143,7416370328337436999816),(1144,9335115478367811158180),(1145,8449581680390435315848),(1146,1117012568181407864),(1148,1116972980930379896),(1150,125909182521477),(1152,1148557008301646014),(1158,16616688747296235092697038377055305734),(1173,1148539957750054953),(1179,8043721781721263382580),(1184,140202833592431),(1189,12684795957),(1191,257522056942888122233301475381),(1193,3837314625581896466439),(1197,51682885648457),(1198,51683154124822),(1199,51682885672982),(1200,108313439240333),(1202,7674764365205163180177),(1203,69826370846742),(1204,7969714102104635801733),(1205,57181181722631),(1206,1139540462594072724),(1207,4161183766),(1208,140204713124076),(1209,9261238420729274294334),(1210,69823350874134),(1212,140202229817554),(1213,6936791011218812985484),(1214,1004420928095289396),(1215,1013428127551529110),(1216,959382182841196677),(1217,8053588008),(1219,130304208306228),(1220,130306355789908),(1221,7896071221203576725568),(1222,138549270413376),(1223,571992890763640861),(1224,8560194581488607092818),(1225,60480119676998),(1226,436884902143983633),(1227,119305065365576),(1228,9335178535351072759849),(1229,3099179116718851145732),(1230,140204713083068),(1231,9335016377178527694912),(1232,59380406329385),(1233,436884902144024605),(1234,1139533859148005463),(1236,16980418747),(1237,3136216737647807332357),(1238,1139528365549494324),(1239,292758717542432797),(1240,772468305686193598762605980687801136721779345874678497284),(1241,164713947541568510643951979866616397897732),(1243,6308945939),(1244,1010191112170141293344006373442),(1245,119303454752840),(1246,119303454769224),(1247,9335178503470605254818),(1248,9335151505515361149124),(1250,73753182891143743537709225),(1251,135255031472338),(1252,7933005284632488460420),(1253,9002984002601856114889),(1256,1148554808674410697),(1257,999917878962102407),(1258,69827176415297),(1259,9408852905719019782279),(1260,1026943868463816800),(1261,855770251199168654),(1263,9334836216703174738065),(1264,436899197472735261),(1265,85766202261532),(1266,972894631259349140),(1267,1148557009174143191),(1268,15101141152),(1269,3557064724),(1270,136905774579798),(1272,1116974629257904180),(1273,16980418748),(1274,4295393320),(1277,262470492037476332793191841836),(1278,468428242618490948),(1285,69823350874153),(1286,117653515960360),(1287,846764701413154949),(1288,1139529467276443796),(1289,8560262140434176327816),(1290,140202632142911),(1291,16980222140),(1292,9076770979996205916295),(1294,954851638131720256),(1295,139105000005837),(1296,16980082797),(1297,47834460618772),(1298,14905446628856040955950),(1299,8302007697010540576904),(1301,69825498669118),(1302,1139541563179573456),(1303,1139532766213980314),(1304,46733808001044),(1305,76472970819332340091953300),(1307,292763116192899092),(1308,35737684910100),(1309,9335165024552190648361),(1310,4026966036),(1311,7933005263191206428817),(1312,88515048603696),(1313,136903425425460),(1314,122604070322241),(1315,69823350849574),(1318,8560262140434176311432),(1322,311994441502525245713119985710),(1323,572010484829003817),(1325,436900845800923153),(1326,1148557009711120606),(1327,32039670540121858879045636),(1328,12818227241),(1329,8412697195593711812805),(1331,4026966052),(1332,9002970485202682642580),(1333,454914145604223049),(1334,55529364168745),(1335,69822545518633),(1336,4161183782),(1337,106115355779234),(1338,66527702065188),(1339,55529901039657),(1340,76774980764684476340158606),(1341,81919790981188),(1342,125908377215157),(1343,3984965149814021595204),(1346,3837377660034230853670),(1347,69823350874150),(1348,436895898602479645),(1349,869299194305052829),(1350,8523227183),(1351,3726625148993387438100),(1352,8412616123095850721344),(1353,869299193499615293),(1355,98414814044198),(1356,140204713083085),(1357,1139538264443338948),(1358,619028357324096065914224771229),(1359,454914145604149268),(1361,3837377677628094857224),(1364,17614238568165740544017971682778382365),(1367,1139538264443338916),(1369,69825297104947),(1371,9297861628023502684180),(1372,436900846605959197),(1373,1139544861982810300),(1374,1148557009711120574),(1375,47834460635158),(1376,9371900798749305643046),(1377,3557081110),(1378,47833453846550),(1379,47153494017794983200202772),(1380,9408812373322977427551),(1381,1031443076219043973),(1384,7674566190327542120583),(1385,7563957791726800871560),(1387,986391683225854100),(1388,436884902143926289),(1389,10133848102),(1390,382838957232504861),(1394,122060287959238),(1395,262463237744553761985037221892),(1398,9002984003701568995476),(1399,1148554810553467081),(1400,130857454641328),(1402,626472924513729491602927689769),(1403,8302003217603390636168),(1404,9003042551046480740557),(1406,38387490355314592152240172),(1407,9408979005408537804840),(1408,2576140871672366123685496119312428),(1409,136902083084340),(1410,572010484292018208),(1411,1013431976446255264),(1412,1013428677844263072),(1413,1121524414547656776),(1414,1098997070630109317),(1415,9335183032362221281449),(1417,7969930299079226622021),(1418,846779545021554836),(1419,139105000005820),(1420,47834259333142),(1421,1121513419298078901),(1422,887266306565939208),(1424,1148541614534877392),(1425,8302021240249378193558),(1426,9408852906269715513494),(1428,549500182937878567),(1429,9408852906269715611798),(1430,6936718953624775065733),(1432,1139540463466348708),(1433,9335178535357113548962),(1434,16617074155171688346047988177509171206),(1437,9261364533069014925476),(1438,959359089606967336),(1439,76473561164678446676459677),(1440,1135017616814973060),(1444,9371972920119111884869),(1445,123709958062287),(1446,140202833805519),(1447,7969952806079831261316),(1448,1135032463845695593),(1451,7047444454062500708488),(1453,382843355748802580),(1454,1148557009710989502),(1456,7382802473),(1457,2150158270771006118239079124811820),(1459,139102919516317),(1460,968371786755506323),(1461,9335083936125573103778),(1462,136903627808925),(1463,53332421550148),(1464,572010485097168925),(1465,572010485097603104),(1466,140204712845502),(1467,1148557008100319422),(1468,77078171589914098054824056),(1470,1139544861982875836),(1471,436895897461628957),(1472,140204712845505),(1473,57181181886505),(1474,57181383213097),(1475,9335025395928627847325),(1476,1117015317564457080),(1477,981897982156210240),(1478,47832111587335),(1479,139103590424733),(1480,1148524020469465248),(1481,604186074244249544311061151885),(1482,1134987380178149508),(1483,1098997070630109205),(1485,9187451444437791719571),(1486,564565040962561218607280554141),(1487,1139528917520556180),(1488,1139529467276443805),(1489,972895730905170070),(1490,1117010915222388856),(1491,69827176046639),(1492,1148554810553598153),(1493,69825296998447),(1494,238715522013962260),(1495,4021795574921199894572),(1498,4021809092317285990449),(1499,1062977070777794597),(1500,32038895664264827462058000),(1501,262473513614020486333089488900),(1503,279250667976335397),(1505,58830852235300),(1507,57179302772777),(1508,139103322153120),(1509,27491079413798),(1512,57181181501447),(1516,468428243692281929),(1517,468428243826499616),(1518,138553432137854),(1519,59380608049220),(1521,16980386005),(1522,468429892825489444),(1524,490934144717955118),(1527,69825297104955),(1528,69825297129531),(1531,851279296895164548),(1532,16443154516),(1533,57181382828039),(1535,103908211408928),(1537,3837251556495415623687),(1538,17114833125),(1539,468396903785209861),(1542,51682885574697),(1543,105011884277854),(1546,468429892288651341),(1547,58830852235332),(1548,69826370846779),(1549,9150242665829321703544),(1550,16039845929),(1551,140204712566957),(1554,76471494859125663271723153),(1555,14905446628855839596585),(1557,7379508363184359145493),(1558,981902380337037398),(1559,436895898267099168),(1560,14905446628854698606621),(1562,21103644601263457654040081686669410348),(1563,69827176546369),(1564,46733271146525),(1565,74961370777932934717407352),(1566,262463237855265752723526688774),(1567,57181383196708),(1568,981897982156275784),(1570,454910296507981865),(1571,6778642473),(1572,8412417914134711410709),(1573,86321663098964),(1574,76472970778817538450620616),(1576,1148538315932745878),(1577,1139534415213011077),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1581,69827243286566),(1582,436900846203641888),(1583,4161232934),(1584,7084198295982559535168),(1585,1004420928631717972),(1586,515041091276020755919761637440),(1587,76469022657601429519638569),(1588,1004420928095387712),(1590,1918587496001439842308),(1592,70125667467949770584162437),(1593,8560262138234951311495),(1595,8560262142083443769477),(1596,57177826205732),(1597,65289669010057028514799751),(1598,7564011834922329342097),(1599,140204712829133),(1601,66523675041800),(1602,6493974569610130817159),(1605,1918587497101152796676),(1606,3837359659931050475552),(1608,6979723311),(1609,8523726907),(1611,468418347013840964),(1613,4362485807),(1618,15053115172981817532478),(1621,131405062922374),(1622,436900846606229533),(1623,4219246330294658346999938901147780),(1625,626465669999509052205881262141),(1626,67102983767830900373586054),(1628,139654687866944),(1630,122604069830694),(1631,16980590821),(1633,4990007617582793573218541529907348),(1635,7932856639454627004456),(1636,1067410293070250052),(1637,130299108040772),(1638,16980082861),(1640,609131789255712102807176921222),(1641,74356907868128918799302790),(1642,55528894308372),(1643,58280894701609),(1645,9334921799940239065116),(1646,468426044132106278),(1647,1098997070629601427),(1648,454892702778236933),(1649,9076770979996407218326),(1651,4021795574921199894565),(1652,60480119423017),(1654,3837377684775725768740),(1655,436899747497435168),(1656,468426593351024681),(1658,123314344747336099095494722),(1660,1121515068766961797),(1661,3355779094),(1662,1108007568621101266),(1665,1071986467646464175),(1666,140202632265903),(1668,15101313240),(1669,69823350931488),(1670,9003056068993060544676),(1671,1139544859096760482),(1672,1139544857821593757),(1674,17114521813),(1675,1139534415481462938),(1676,981901280825409620),(1677,123709958054089),(1678,972894630990553221),(1680,1139531116745236676),(1681,2150098845719152176459066099417092),(1682,1148557008569802909),(1683,314468809833471633322033012780),(1687,6778429481),(1688,454892702778163205),(1689,1139527816666431645),(1691,382841706011574301),(1692,46733606690845),(1694,3557105686),(1695,436884902144081949),(1696,139104060186781),(1698,292768063391268881),(1699,1139548158973976733),(1701,140203706294462),(1702,17114456254),(1703,1139548160517644476),(1704,972895727750643848),(1705,9335178535360133603501),(1706,15089819494550180372486),(1708,9335174021313602404500),(1711,1121518367436087431),(1712,1139547610493419735),(1713,123709555318944),(1716,1139547611298832552),(1717,1139541011276013700),(1718,53332622811168),(1719,1139541561568633005),(1721,572010484829069377),(1722,9335025395928628043977),(1723,1139528917520589001),(1725,139102651064477),(1726,119311306784854),(1727,1837537925454880826),(1729,1130537661184376980),(1733,17114456257),(1734,8560262141533687955592),(1735,1148557009576632508),(1736,1144044063294881966),(1737,1139527817807634633),(1739,140204712845375),(1740,76473561128672742153453756),(1741,139102919237789),(1743,941309501624598536),(1744,55531176271913),(1745,60480119357478),(1746,16979435581),(1750,4949435350481835827335046489514054),(1752,436891499951816733),(1757,2550317075),(1758,5838782483),(1761,14315123789751604518916),(1762,436899746758762513),(1763,13429698115552707969092),(1766,9408852905719624155286),(1767,123709957972128),(1768,1139534415213011140),(1769,136903760986196),(1770,1116979029250982008),(1775,144294679032498808326202026140991415001134),(1776,9335119966572329345156),(1777,8412679160296561352741),(1778,1135017066924613713),(1779,200118431686700),(1783,1148557009912447198),(1786,1008926177124515936),(1791,454892702778335252),(1792,1148557009174233278),(1793,123709488234689),(1795,864795044384989340),(1798,119687567288493311217205314),(1799,8744770122914773704864),(1801,14295834757),(1803,55528894365737),(1806,17114603721),(1807,9999654948),(1811,4161183785),(1812,1026932878649893001),(1814,1843401),(1815,549493036447842323),(1817,534850247008262334054359171206),(1819,1139548160517644349),(1820,6980034567),(1821,69825297104934),(1826,572014333119701033),(1827,454910295165779973),(1829,10773132750418941878293),(1831,15089914069593136472110),(1832,17614238568164229386743457245607403566),(1833,572008835561627710),(1835,139102651064468),(1836,572014331978850345),(1838,1139548161256030396),(1840,572023677827686441),(1842,3173137230899041058820),(1844,495453139924344905),(1847,103908211408944),(1848,454910297112125460),(1850,69827176439887),(1852,122408203802946889442279428),(1855,3837377684775725506565),(1857,3837359658831538552840),(1858,31435797993689342836023328),(1866,14905541226988472623148),(1869,67627347935270),(1871,292768064666509353),(1875,14610298723676822290476),(1876,136352328122421),(1878,7969952817074612125841),(1881,69825297096763),(1882,16980418621),(1891,9334921800490532733085),(1892,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c432810b10d5 0x1b8c37a84810a9a 0x1564284814b117a 0x2be405d414b826e) (w 0x25f42e888bf0dd2 0x9ea240c5590a12 0x1ae4432831700ae 0x54c317811b0216)) (q (w 0x22a44fa81c9043e 0x56c05d427b8822 0x46c0858865027a 0x398444688bf0a56) (w 0x3454460814b04f6 0x1afc2a4841108a2 0x156428484810a96 0x45c513414b826e))) (q (q (w 0x52e0a5888482b7 0x357c26080e507a9 0x5945b440e590fa 0x9ee136860e82cb) (w 0xf6293803d0b1d 0x114674a8bab0775 0x2b42134c2690775 0x1bdc1b9448189e6)) (q (w 0x2ccc1578a5c86e7 0x21aa157c7090e6e 0x14242ab8cf901ca 0x130637482ae81cb) (w 0x2864b083850141 0x187a2a0c38f15b1 0x35f4295458b868e 0x3440e880a48bcb)))) (q (q (q (w 0xcbc452462f819a 0x19b625386a48cbf 0x9e619f82790c3d 0x128a03ac4ed00e9) (w 0x24497433f9726 0x168c12944a39242 0x834201861a84a7 0xdec18744ed8dde)) (q (w 0x1a12341c6ef0416 0x2262342c6ef0416 0x24b2348c89700de 0xcfa352c91f00de) (w 0xcfe250849f0936 0x11e2250c3e114fd 0x27ea3c1c10b0236 0x23c23d0c98f1b62))) (q (q (w 0x79c432c6750c9e 0x1b7c0b941e783da 0x7b62e587c882e7 0x283a0b2c2f102c9) (w 0x1bb430142f183a2 0x1f262b389ca8c07 0x262287c50f0a89 0x157c3e640998c9e)) (q (w 0x82636f82088a8b 0x35a20adc56b02b5 0x190c55147cd8dc2 0x29e2ea80a690cf) (w 0x9aa43ec63f19d1 0x7043eb426b8c76 0xe670980388faf 0xaea1e6c6ed0799))))) (q (q (q (q (w 0x484661424d849a 0xeae37683aa8577 0x377a413c123104d 0x1c185424d849a) (w 0xf3e1e7862c8617 0x18b649885fd1195 0x2512442c63d1221 0x72c32d48f18c6e)) (q (w 0x288c55f80f10252 0x122c1d9841107b6 0x1bc004863f114a 0x122e31e88408767) (w 0x196e48886491149 0x2403783b31109 0x25860378918923b 0x9fc0204963924e))) (q (q (w 0x9fe24b83830336 0x2c5a4bbcbcb0469 0x25f637386751676 0x351203ac09700e9) (w 0x17042f849858362 0x151c274842a931f 0x1b2423885ed033a 0x13c44b442b8da6)) (q (w 0xfc421f49a7914a 0x341b143f18882 0x15ac0d48d4d1ac6 0x1652006c5c70396) (w 0x270e2e689b5837e 0x1640048549125d 0x44c08b880b1242 0x272e0d4815d02a6)))) (q (q (q (w 0x1bdc3fec7fd0aa1 0x16942d485a0939b 0x6dc2f485eb139f 0x56c2b7893b1bca) (w 0x273449787a91242 0x2d400e882f090a 0x23ec4a680a900b2 0x57c4e5816d0356)) (q (w 0x6a419488d7136a 0x6dc1ef85e880b3 0x298c057882f1bca 0x1042028401128a) (w 0x248447d809b040a 0x24ec46b894d0f52 0x2741c143df9222 0x98c4e6c0b706c6))) (q (q (w 0x24840ad856f07be 0x6ac443894d0f52 0xca44da815f1396 0x57402c880b064a) (w 0x9441c1415b8352 0x2e416480d287bf 0xd8c04e827f07be 0x202c0ad892f014e)) (q (w 0x5740d5888700b2 0xca44da81a902be 0xb242034059864a 0x100413f84030172) (w 0x814020801308e2 0xeda04ec2630136 0x20bc0db80b98b66 0x235c04e8363015e)))))) (q (q (q (q (q (w 0x56e44382630136 0x15bc49787a91241 0x128a13fc94d08ea 0x56c49d856b0abe) (w 0x6ac02c8959071e 0x25540a9815f136a 0xc9419488d7065e 0x56e0d4815d0a6e)) (q (w 0x2d4408086790d51 0x132c25f815b0c6a 0x26d40d5809d06c6 0xcbc4aa83250652) (w 0x221c131815d0a6e 0x9fa04ec1a902be 0x10404e83fd11e2 0x221c131809b040a))) (q (q (w 0xc94194815302be 0x57429b832f12aa 0x9444e6409d8352 0xca44da81ab013a) (w 0x2474497409d864a 0x56e2b5855f1242 0x1644ac838f0171 0x26d405a801d013e)) (q (w 0x57c44380b304c6 0x25540ad893b036e 0xca446b8153065e 0x202c054882f0a6e) (w 0x6ac0d4815d013a 0x27e442895480b3 0x221c179820711e1 0x98c02c809f12aa)))) (q (q (q (w 0x27440580b300aa 0x57c0d58887065e 0x1660d4815d0a6e 0x18d408082570485) (w 0x5344e5409d910e 0x1540788537013a 0x202c0af81ab136a 0x22fc0d4815d0226)) (q (w 0x255202ac059022a 0x15611580550cbe 0x17c202cc3270681 0x13bc1b1409d8b76) (w 0x2ce38a8664813f 0x22fc1c78e270cbd 0x34242e38959064e 0x2e619688d70aea))) (q (q (w 0x25a2080c34f1871 0x87c38e42078102 0xcec6bf427f8c7e 0xbce2b183108593) (w 0xc46064897b1729 0x57c28981310ea1 0x2a413183631016 0x45444380ad015e)) (q (w 0xd8a1efc097012a 0xf7c06884e715ae 0xc4608a8311012e 0xd8c2e58e45125d) (w 0xe944ac82ab09ce 0x63404b89db050a 0x63605681c7110e 0x10444888dad0af1))))) (q (q (q (q (w 0xd8c497805d00ea 0x5842d18bdd1016 0x133425d85fd02ba 0xad415181a50356) (w 0x6340648b570196 0xd3c1bc80ad060e 0x54c2ec86f9110e 0x1d60e3811505c2)) (q (w 0x66c03a83030081 0xd8a020c1c7092e 0x9e44ed418d89ce 0x1040c681610326) (w 0x229437c88870662 0x71c06580c90752 0x6640b083628083 0x28f41a784e709e6))) (q (q (w 0x32c0788115117e 0x66a020c041038e 0x1520c6c88706f2 0xcc40ca819f0342) (w 0x1be405681c7031a 0x254477418d8752 0x2e448e8954832b 0x25542338958833f)) (q (w 0x30a0d0c19f1276 0x235c4aa80090c7e 0x45455b40c38342 0x464084880a8343) (w 0x1cfc70689b6850b 0x14743c3878b0b2e 0x2f430280310eee 0x22fc4f58a2305c6)))) (q (q (q (w 0x3c4194832511ae 0x24ec27f88fb129a 0x8ac4aa8009033e 0x18142198b348547) (w 0x2427f89eb1446 0x25c1c1430785c6 0x17540db8363105e 0x99c4e18055077a)) (q (w 0x2434100838704ca 0x22fc17188d70456 0x23ec39f8787037e 0x9962ff88f080ab) (w 0x15645f82f900a9 0x1545338c9b1449 0xc1c07f874b04ca 0x14e44af89b70252))) (q (q (w 0x30c00488fb129a 0x214427f80bd0546 0x67c49d89551a6e 0x22fc171832911ae) (w 0x5dc4f54265864a 0x5de17188fb129a 0x1541ed89911221 0x11bc28e851b042e)) (q (w 0x23ec4a6874f19ea 0x214415180090c6a 0x16940bb82e31a6e 0x22fc05e82650b52) (w 0x30c19488d7064a 0x13fc0cf893b12aa 0x3fc0188a2280ab 0x36f43108abe8187))))))) (q (q (q (q (q (q (w 0x26e2151c0090256 0xa8c02a874f0c0a 0x9942d481770186 0xc9446b88bf017a) (w 0x13fc47d894d0652 0x2554004819f1276 0x2f631f88a480ab 0x1564aa800900aa)) (q (w 0x251448886e11751 0x229402a863b0c82 0x326c20f40c38c6a 0x67e19688d682ef) (w 0x7c44a68e270c0e 0x4ac47d81f50e96 0x13fc171844719f6 0x99645f88a500aa))) (q (q (w 0xcb446b83570c0d 0x3fc3a58a67129a 0x15471382ff11f6 0x22fc1718447114a) (w 0x87c6de826509fe 0x3c40d04265914a 0xa8e0408b408343 0xc1e132832700a9)) (q (w 0xde638785cd0e6d 0x154183822b0cbd 0x20bc6f28dc480ab 0x17ac74189ce860f) (w 0x20bc6f281b70bd2 0x196c48888fb129a 0x299c61e89ea8707 0x1ec038880a874b)))) (q (q (q (w 0x72c0a981110803 0xe3c00689588223 0x82c187400d870e 0x25540ad81108807) (w 0x282088c11d064e 0x66c41386db0806 0x21441c2885d006a 0xb0c1da8985069e)) (q (w 0x54c0068111105e 0xc94452832111ae 0x25540ad86f1023a 0x320a006c1cb064e) (w 0x28603480358586 0x2444452832111ae 0x446192832712aa 0xb840888039105d))) (q (q (w 0x72c378811d001a 0x72c4438a68801b 0x24ec378811d001a 0x10146d08944801b) (w 0x244409b892f05c2 0x13f458c4039914a 0x1bc408e80390a5a 0x24440948137125e)) (q (w 0x1bc466f4039864a 0x15f40c185a08223 0x17ac0628e83095a 0xb0c2ce85e90882) (w 0x10044178de5036e 0xe40a9805f0222 0x145c47d894d1222 0xc8446b88a5023a))))) (q (q (q (q (w 0xc9c4aa80bd001a 0x4441514039864a 0x31601c811d02a6 0x14f4208840908a5) (w 0x260449784fd0a16 0x514170813707f6 0xe601c80c50252 0x17a42be859b10d1)) (q (w 0x27844fd40c58bd6 0x31426a84d10223 0xd4c56c8c31071a 0x23ec4a683bd06b6) (w 0xb0c42881af001a 0x235c0df8325114a 0xe40e3882f0392 0xe443b892e8073))) (q (q (w 0xadc26781108073 0x36c41dd8353018a 0x6d469f89af1862 0x2f40c680408223) (w 0x19c15e8c828083 0x1a3c3fc87430f26 0x30466e8dbd0966 0xe2420c821f1c72)) (q (w 0x23ec4a6838f071a 0x244449788d7017a 0x1720a2c955114a 0x202c31782a90972) (w 0x5742c5826306c6 0x69c0d5834702c2 0x25c049809507be 0x44441788510082)))) (q (q (q (w 0x23ec4a6814515b2 0x5440a3811d110e 0x156449788d7029e 0x15bc488800d0642) (w 0x15c44aa8325114a 0x68c0cb405d8072 0x98c2ea85d6828b 0x5740af83631016)) (q (w 0x1d40a289db0b12 0x25c049809507be 0x44441788510082 0x221c47d894d15b2) (w 0x5440a385d9023a 0x24bc46b80bd029e 0x244400683210ab2 0x255419288a50ade))) (q (q (w 0x44602e80390ae2 0x27ea04bc0970081 0x26bc2f384cf0b26 0x3160da8c31018a) (w 0x25c41780690705 0xd8c24280c510a2 0xe244ac85d50b9a 0x168c088838f071a)) (q (w 0x54446b88a500ba 0x25341908325028e 0x3408e851711f6 0x15bc488857112aa) (w 0x3601c8559125e 0x100201cc34f1481 0x4dc497405d821a 0x25e006892100aa)))))) (q (q (q (q (q (w 0x1474280850308b9 0x104472c40c58a46 0x38ea0a2c0a30223 0x53e1c78147843e) (w 0x126c05280750621 0x29e406880c904a2 0x53c2d180a9092a 0x20bc20081391276)) (q (w 0x2f400989110142 0x1544978325114a 0x235c00c800d1242 0x22940a289590642) (w 0xc8446b8055125e 0x24844ac8325017a 0x168c0a34019801a 0x158c213854900eb))) (q (q (w 0xc8446b838f0032 0x229402a892f0272 0x2564192800d1242 0x29608885488033) (w 0x158c04b81470b46 0x229405e8055125e 0xe3c0068921064a 0x154052892e8223)) (q (w 0x248419280bd114a 0xc944528075001a 0x1e8203ac959071e 0x6d42d684b7135e) (w 0x24c02040a5995a 0x2144086880b0802 0x1504515882f014a 0x253403a855f1276)))) (q (q (q (w 0xa1402a892f11f6 0x248419288a50032 0x444488838f001a 0x154497813712b2) (w 0x660bf800d1242 0x214427e8ac91959 0x24bc08a814d0342 0x235c006892100aa)) (q (w 0x86c11b40758642 0x80c07a80fb0872 0x1e2c280858316de 0x2fa43cb87c70942) (w 0x30c41a984cf056e 0x17ac61783bb135e 0x32b42cc81b51a7e 0x6aa052c8fb129a))) (q (q (w 0x24c04a83df0ece 0x6419288870082 0x248402a892f17ba 0x10600c871f001a) (w 0x214403a8ad9105e 0x6419088d7014a 0x248419288a5017a 0x214402e82f5001a)) (q (w 0x235c56c882f014a 0x15449782f50642 0x248419280bd114a 0x1544978137001a) (w 0x10ea02ec00d1242 0x134c1ee83630672 0x24e02a892f090a 0x229425684b310f9))))) (q (q (q (q (w 0x10442840a5864a 0x20bc19088d7036a 0xc94452805f00d2 0x248402a892f026e) (w 0x6d40bf4041801a 0x1a14158818910a2 0x154436986d70e7a 0x17ac02084410822)) (q (w 0x2f400c86f7110e 0x24bc09b81ab064a 0xe1c006892100aa 0x2a4093411180ba) (w 0x1cec08881279bca 0x2dbc1b181a107b6 0x16d42bd85010b22 0x29c0d58093014a))) (q (q (w 0x23ec4a685a3026e 0x10bc02a892f0e3e 0x248419280bd0032 0x24ec02e8387001a) (w 0x6ac21781268127 0x2f7402e8387026e 0x248402a892f0e3e 0x622052c019001a)) (q (w 0x1b5c39e86850562 0x1cec20885510da6 0xd8c221844107b6 0x214408a89b50082) (w 0x2942f485e30b32 0x2f7409b80a70356 0x24bc37b871f110e 0x2f400c842f00aa)))) (q (q (q (w 0xe1c0068921064a 0x10649d809300ba 0x54c417805f0069 0x235c04b8075147e) (w 0x10448885630642 0x229402a892f1276 0x64192800d1242 0x4cc2888b2a806b)) (q (w 0xa140a940418abe 0x104151855f13ae 0x1544978019006a 0x17604b800d1242) (w 0x1b4c2df84c30e65 0x1bdc2af80971656 0x1544978019006a 0x251203ac00d1242))) (q (q (w 0x1004045886709da 0xc940a9805100be 0x1b5c02e89110082 0x383c59284111656) (w 0x25c335807506c6 0x157c00c85bf0dee 0x344908055125e 0xc2430d4041806a)) (q (w 0x39c428f894507b6 0x174488804101e2 0x2cac36b84fd0d8a 0x19ac03a83631c1e) (w 0x642df86f7012e 0x248402a892f0abe 0x255200cc035001a 0x6600c8035864e)))))))) (q (q (q (q (q (q (q (w 0x19402280f50795 0x10442c18b6f0e3a 0x15242da821f1906 0x134455c85a31112) (w 0xd6c217856309aa 0xef418385eb06a6 0x214441785990586 0x4dc0df81c71276)) (q (w 0x23ec4a685ff0396 0x6bc4528055125e 0x2f400689210032 0x10601a832511ae) (w 0x1524208821f1101 0x2ae418385a30ac6 0x6fc0e388510b32 0x6bc02a892f026e))) (q (q (w 0x344908019114a 0x1044a28035064a 0x340e5893a801b 0x3600c81c90032) (w 0x297a00cc63717bd 0xf842918e710926 0x1065d78608806b 0x11bc69387750559)) (q (w 0x14635d85010a06 0xe8a02ecac50631 0x17042f6406585ae 0x22e36280b280eb) (w 0x152421380851c65 0x25e2d48c5c8127 0x24a00dc71f0035 0x44c21040938ac6)))) (q (q (q (w 0x17a426b84de814b 0x1b1c38d40b3836e 0xa3c1498630817b 0x49e0a589ac8223) (w 0x146c22184d300a1 0x99c0f78b3107b6 0x87c3248c83046e 0x32419f8462828b)) (q (w 0x1a440c80ad0a2a 0x4dc1cc814500be 0x223445588b910b6 0x14cc1a088bd1162) (w 0x97c373800f115e 0x1bfc38585991cea 0x32fc68782870da2 0x1b9c33a81d713e6))) (q (q (w 0x23041d4885b06ea 0x72444688b10036 0x992007c8b5117e 0x22c400788b3135a) (w 0x1d22007c341117a 0xd04198401b871a 0x1aec36e400f801e 0xd0409388bc828b)) (q (w 0xca4007c00f117e 0x2f4422e41279152 0xbac22e414781ae 0x51c18e8319044a) (w 0x1b9c309863d0bf2 0x22dc4c383db0ca2 0x22e4535851d0a36 0xd0445e88b1001e))))) (q (q (q (q (w 0x9c52f4147917e 0x53621d843f09a6 0x53e1a083811179 0x3140a786290299) (w 0xc64395804b08ba 0x1aec3598503062e 0xee445888b9028e 0x52c51584af115e)) (q (w 0xe3c0934147916a 0x62c0d54127828e 0x1bfc09481ad0e36 0x1cbc39589670b46) (w 0x1c7c34385730562 0x51e12d88a9071e 0x2ca20a6c4e7126d 0x324c174833500a2))) (q (q (w 0x16b462b879b0e06 0x2cc4ca82c1076e 0x2d9c0a68819036e 0xa3416581470d52) (w 0x165c29988ab1172 0x1b9c6a088a9071e 0x22d445f85991072 0x3c093814b1162)) (q (w 0x2cfc587871a8167 0x216c37380b308ee 0x166441c88bf001e 0x22d40a588b1024e) (w 0x22d445888bf06ea 0x19d41ba40b38296 0x19441ba4127917e 0x22c445f81270166)))) (q (q (q (w 0x1e040a588b5001e 0x1ee2007c341117a 0x301405d40b38682 0x22cc00788c1010e) (w 0x72c007c8bf0166 0x26b42af869a8167 0x22fc0078341117a 0x103472c400f8166)) (q (w 0x2ce1c7821f0c7e 0x2ee2e381c509b5 0x1ca41ae84ab1a4d 0x14042438a3d073e) (w 0x3f454485230d66 0x232a093c5990bc6 0x24944228cad0642 0x52e10c8976828f))) (q (q (w 0x2620a6c321001d 0x245204cc5b108da 0x53e42280fd1792 0x27cc1a78377147a) (w 0x1ba46c18d4682b7 0xf843ee890482ff 0x22b41ed817f122a 0x3c40a78d410ce2)) (q (w 0x56c49387fb1bfe 0xca417186f91132 0x56e256862a829f 0x30b20bfc371001d) (w 0x1caa0c1c5b90b86 0x6261c7821f18b6 0x62e28784f70039 0x1c0c17483930679)))))) (q (q (q (q (q (w 0x65e2cc8920831b 0xcec392879d0591 0x54c04183308343 0x6b602789608347) (w 0x2de2101c15f00c9 0x15449042198b9e 0xf6c53b425f925e 0x156037805484cb)) (q (w 0xa1636386c11539 0xe641ce86791b21 0x324415042a38782 0xe5414b868b0446) (w 0x88c54682a08553 0x88e1ca82970d16 0x25bc18d829515cd 0x172421e429585c6))) (q (q (w 0x13240d242978dee 0xb9c71742a18352 0x24c448e89228563 0xb861ed8bb685af) (w 0x1972183c56713c9 0xc4635686ab0cee 0x2c52190c9bf001d 0x70c1668a7306ca)) (q (w 0xc9e4508550859b 0x2492198cd6d0b41 0x6b44934339934a 0xcf62e685948677) (w 0x24ea19fc55d09e1 0x1bc42240b98172 0x1c41eb43419086 0x25721b8c153014a)))) (q (q (q (w 0x155c29343758b4a 0x1d2a1c0c6e30a12 0x1c14303812d005a 0xc6c6de82fb05fa) (w 0xe0e171800714e2 0xbfc1cec04b0615 0xb8c1c78975150e 0xc641ce83168747)) (q (w 0x13bc5c5439d85c6 0x52c5c685348783 0xf2e0fb82e3000e 0x20aa1efc1371745) (w 0x49448c440383ee 0xf8444b440580de 0x5c2714407912a 0x1b6c292848e8813))) (q (q (w 0x232403788ca881b 0x102600e8408883f 0xf4a210ca371089 0x149c586858f01ce) (w 0x10ce1ee8d2681cf 0x1b04332875f0115 0x144409d854a8117 0x111e36f86fc8277)) (q (w 0x55200dc3890035 0xf429544538b6e 0x3a01ec70b0dd2 0x17240aa445d8fc6) (w 0x1be41d4898288c7 0x358c419815488cf 0xf161d483c5013a 0x11b62cc8cdb0e31))))) (q (q (q (q (w 0x121e4538aff1149 0x228c004806f0185 0x2e0445240c388ce 0x121c44b80c31132) (w 0x159c1e240c3914e 0x228c44c83b3112e 0x22621d9c7b308ce 0x119c45183c5934e)) (q (w 0x121c03788a4890f 0x31dc66344879132 0x158c212813d0a92 0x174431a84e1090e) (w 0x158c1ef4487890e 0x2444c848f884a 0x121e24384671146 0x15bc1e2842507bd))) (q (q (w 0x119c4518487112e 0xf7e5b38154878b 0x166423688370cf6 0x125642c83de890f) (w 0x125441b812713e9 0x30c1d4889f1122 0xecc44d83c5114a 0x1d0c07d83e8892f)) (q (w 0x140c0a2876d0f32 0xfa43b489f487d3 0x121c24a8837044a 0x227c4488625114a) (w 0x1a2429983c50752 0x1c9c1d9889b0b4e 0xfa606184970e42 0xfa41d48a7113e9)))) (q (q (q (w 0xfa606184970e4e 0x2272243c4951149 0xd3c4be8d2707ce 0x1cac1ed81ef04da) (w 0x148c3a382fd1cea 0x229435d86b30a02 0x22444398a8901fa 0x16641f480c3113e)) (q (w 0x121c41b83b31136 0x1a4445243b3878a 0x39a1d9c5170766 0x55438585cb13a6) (w 0x14242aa8d77173e 0x22944d386e91132 0xf141d9889710ae 0x192a073c4671146))) (q (q (w 0x44669f83bb0222 0xf1644b80091131 0x21c2608c7f08c5 0x4421f4c6f710ae) (w 0x1f1c2da81118e4e 0x244d344639b62 0x15bc1fc83cc890f 0x48e091800e879b)) (q (w 0x12565848d6302a9 0x1cd224bc4ef0bd9 0x1eba24dc6931a06 0x15444c44a38ba6) (w 0x45608a800e8957 0x2340aa88a11745 0x17242c344ad90ae 0x17440aa447b88f6))))))) (q (q (q (q (q (q (w 0xbbe177800e82ab 0xa4434f8b6305f9 0x246a148c3b7077a 0x3b1a257c94d009e) (w 0x368424382d90732 0x1d744c489e91206 0x21b429983411a82 0x28744f4448780de)) (q (w 0xea403785330672 0xdbe1b7800e8967 0x3a08ec11d001d 0x47c007430f861e) (w 0x426084800e823f 0x3a08cc119001d 0x1bac00743098612 0x12fe378800e8977))) (q (q (w 0x3a261c6ef001d 0xbb40074325864a 0xda61b4800e85db 0x3a1b5c36b001d) (w 0x834007420b8416 0x83e17a820e841b 0x852109c2f50425 0xc0c007421585ea)) (q (w 0xdf61be800e8607 0x3a1bdc37b001d 0x1d6400743498692 0x132e5c3800e8993) (w 0x3a086c10d001d 0x2fe400744db969e 0x138e60f800e89bf 0x3a276cb9d001d)))) (q (q (q (w 0x3bc00744f794fa 0x13fe692800e81df 0x3a287c877001d 0xbd470345139b36) (w 0x106e20d800e8a2b 0x3a28eca33001d 0xbd461545258eca 0x14de17a85848a6b)) (q (w 0x11d21d5c2f50755 0x120c007447585ea 0x14e658d800e8907 0xda29ec2f517ed) (w 0x1a0c007403785ea 0x36006800e8ae7 0x68a0a3c147001d 0x103400741a385ea))) (q (q (w 0xbd617a83cc801f 0xf361f58a311a61 0x5321f5c55f08f5 0x53e12f81cf029e) (w 0xc0607f89ab0601 0x24b2206c3930c39 0xda4187447b865a 0x142420a436985da)) (q (w 0x174c57244158aa6 0x86c601874a8af3 0x161608d8aca8b07 0x161e2138c7b19c5) (w 0x384c085801507a9 0x42c00a84728b17 0x1f2435f85871c26 0x156c27483f30a12))))) (q (q (q (q (w 0x2c8c00e4307860e 0xfce213855b12fe 0xf4c671813f15ed 0x14242ad818b0b16) (w 0x540858e13060e 0xf4c09c83f2827f 0x5409f86bf0a4e 0x14242ad8e130216)) (q (w 0x541e9413f860e 0x62c29483fb07e7 0x142409f852b0d7e 0x163a0c5c55b060e) (w 0x842db843d01d2 0x1afc360878d0316 0x156c183813f0a56 0x7146e740e98a12))) (q (q (w 0x240c5778ac0827f 0x232444b821f1b42 0x1dcc1978575065a 0x1934223418b923e) (w 0x25c449143078a6e 0x245413088c91416 0x24644d0818b0ce2 0xcbc44b8575060e)) (q (w 0x62e48f8059123e 0x106418b86b91705 0xc1e10f863f1206 0x187a1fdcc3f1231) (w 0x112c2248af104fa 0x1c3c388854b064e 0x1bdc39c87330d86 0x1c3c2e4873284fb)))) (q (q (q (w 0x35ac6e843278dee 0x10f6074871918a6 0x140c18d896b1cc9 0x191c41544478d76) (w 0x19dc32786128893 0x4e40a9444b87ea 0x11ca03cc0790ac6 0x24c2274c113020e)) (q (w 0xcb446545378dca 0xd3c38c892e8ab7 0x22644d0867114da 0x164496832f124e) (w 0xe3c3e54587925a 0x291c2ba85368b17 0x226410f805905c6 0x24b42c3847b1196))) (q (q (w 0x1dfa23dc92d065e 0xe7453385378036 0xcbc496457581fe 0x2af413c86a68b0f) (w 0x11dc56e884484f3 0x103c6e982790d26 0x2c5c3268675069e 0x249a2c7c70910e2)) (q (w 0x27b4384858f1332 0x161c44c892d1262 0x87c54382e302e6 0x16449785871132) (w 0x1adc2234587925a 0x24b42c3855a8b1f 0xa6414e8a708ab7 0x134175812e8533)))))) (q (q (q (q (q (w 0x18fc5e38a47063a 0xe3c3cb876f043e 0x24146cf83108b0f 0x17343438c2d0132) (w 0x114026892b19d2 0x28f460380d71cca 0x1be4471834f0786 0x249c10f8ac31b16)) (q (w 0x156c0a6863f1a5e 0x24ba188c3291132 0x34bc493831103c2 0x232c0a683291132) (w 0xcdc2b788f28623 0xbd21e1c86f01da 0x164c55442f58c9e 0x126425c84088b27))) (q (q (w 0x1bb432989c508ae 0x142c36b856f07f2 0xf0c43780ed066e 0x3b630184f705ea) (w 0x263a17ac055134d 0xfe62a983c38396 0x10261fc82f51131 0x1caa22bc0490e9d)) (q (w 0x172c0aa44998532 0x10fc1ed8aec82ab 0x54c20886bf00be 0x22646bd88a4887f) (w 0xfa445344f785ea 0xbd4287889887d3 0x28dc58282908a17 0x2e5c1ac81b516e2)))) (q (q (q (w 0x1424448889f0a16 0x22642ac88a50dd2 0x20dc0da8db105ea 0x102444d889509ee) (w 0x229417a889907d2 0x7241cc81a48523 0x4e609c854d00ae 0x4e4364876b07a1)) (q (w 0x96c59e810b02d6 0x343c2958527161a 0x1ba428488570eba 0x223c2ac881f09ee) (w 0x229417a88990522 0x5544e98b3c8273 0x4e42aa8d75173e 0xbd444c8509114a))) (q (q (w 0x127446987128273 0x174c0aa88a70a4e 0x119c44786e30b46 0x4e445185570a12) (w 0x1bd42ab850919fa 0x55645281391146 0x4920b5c6f3055d 0x1b8c10486fd0c9a)) (q (w 0x8243668ba0834b 0x96e3e681250ada 0xa4609c87cd1145 0x226c5e481491ab1) (w 0x96c41b80591346 0x82457786cd0a5e 0x1b8c14881250ada 0x55444c8467111e))))) (q (q (q (q (w 0x4e645281391146 0x22920aac3510ea5 0x1c7c297425b8f9a 0xdf41ce82fc8523) (w 0x2acc37f871b069e 0x32b441b82910e5a 0x4e444b8055114a 0xf4436989c68523)) (q (w 0x19d4148889b0e26 0x15445288990dce 0x114a148c139112e 0x380c2f88b0909de) (w 0x8fc1e281db0abe 0x228c09c88970766 0x8fe148888f08ce 0x27cc41b812702fd))) (q (q (w 0x224444f86751a82 0x22944478139112e 0x8fe148823f1136 0xa464538c051149) (w 0x4dc256423f847e 0x16fc15742f58ac6 0x99c53343c58dee 0x22943738d0e87d3)) (q (w 0x39ba204c28d10ae 0x1b9c33a871b051e 0x1cac45286ff1d36 0x1a2c204888f0722) (w 0x20dc17d837c8723 0x27ec1da8d3f04ce 0x1acc38d8217069e 0x227c39586b50dfe)))) (q (q (q (w 0x14bc09c88971122 0x10ea204c71f1926 0xa6a229c3dd09a6 0x224444f81af08c6) (w 0x6dc16083ba8537 0x9a613483b68583 0xa9456988610555 0x20dc02f81ab074e)) (q (w 0x9a42ef81b50882 0x27ec14d82c1102e 0x1544208861108a6 0x168c448889f026e) (w 0x18f4217871f0a66 0x16b42d38139112e 0x1b4c36487270752 0x2ca4523429b9146))) (q (q (w 0x1dbc14d82e9028a 0x1544208845318b2 0x1b4c385870d026e 0x168c448889f0d92) (w 0x225c451863d0a66 0x51639387210272 0x20dc1be839d0d01 0xd3c1db8d3f0bba)) (q (w 0x102439381450e36 0x169c09c88970a66 0x3f434041458b5a 0x20dc1a7817f0537) (w 0x223c6a089f308da 0x4e444b823f028a 0x96c451863d0722 0x5c20a2c6750dce))))))))) (q (q (q (q (q (q (q (q (w 0x5c607e8d370d76 0x151c2f6842b10c1 0xf44385855f0da6 0x19d40a2889b197e) (w 0x2294217823f0b46 0x1b4422582f4828b 0x225433a871b0d92 0x5fe45286e7028a)) (q (w 0x1e4c35887bf003d 0x3a6a12dcc190e56 0x5fa152cba7051e 0x14bc1db417f869e) (w 0x20dc09b80928583 0x215c0db81b5102e 0x223c68d889b0582 0x8fc2d1817f01ce))) (q (q (w 0xa440a288950e3e 0x24e09c88970956 0x516538804b12dd 0x1ffa0bfc2410189) (w 0x81c08a810d00f2 0x8fe09b81bf0ac6 0x3aa148c5611149 0xeec1ad8353151a)) (q (w 0x224444f852f0f9e 0x2ae42d68b710e3e 0x17ac0da8139112e 0xb0653d830e81d7) (w 0xbd609c8055112d 0xa440738ea9047d 0x7e347801e81cf 0x128a07fc0ff0799)))) (q (q (q (w 0x8fe37b885706fe 0x21c11f8a1707bd 0x12439f423f914a 0x305422987870886) (w 0xb42818baf03fe 0x20ac535827503ff 0xa465b78a7f0772 0x2ebc3c88e4b0c1d)) (q (w 0x1c6a1c8c59719ea 0xe9e37f86b11992 0x5ba13ac27504f5 0xfdc3ca83910fde) (w 0xd3c5b78597074e 0x148a0b7c4bb04ea 0xfda0b7c16f0522 0x183c3068baf0d62))) (q (q (w 0x1adc1fb804084f7 0x9ec17c851f0d66 0x9d40b7894f0b2e 0x2ebc3cf404196de) (w 0x9043f8416f8b2e 0x10ec30484170ce6 0x5bc1fb84cf0d62 0x63414a42758b2e)) (q (w 0x1de43b68157025e 0x110c02482410e86 0xee45d78c1508a6 0x23140fd827514fe) (w 0x227c07f8b5b01ee 0x22745b785331122 0x55e09c88970126 0xee429181ff14d5))))) (q (q (q (q (w 0xfda0c6cb6f14fe 0x2dbc0c6816f074e 0x1e7c61f82710976 0x10b4020815706fa) (w 0x101c0b68891113e 0x225c44a8093113a 0x8fc45388a50272 0x101c306415781ce)) (q (w 0x227431c85fb0272 0x5be07388950126 0x225c1be8a210f3d 0x227431c88a50272) (w 0x7fe07388950126 0x315c64d853f0e91 0xb8c33987ef0fe6 0x178c20888e884f7))) (q (q (w 0x9ec2cb84d308a6 0x225c448889f0aca 0x18e4233888f0272 0x1e7c4538093113a) (w 0x225c0b781ff03f6 0x24c44e86390272 0x55c45180e7112a 0x13c424a40e7847e)) (q (w 0x5be0ea855f02af 0x225404986391139 0x7fe2808bae83f7 0x16045d7423f8a3e) (w 0xbdc0ff851b0d7a 0x219a0ffc271047e 0x226a11fc443094e 0x225c25580e702de)))) (q (q (q (w 0x72c0ab40e78272 0x20dc51c805882af 0x5be233888f01ce 0x225c0b780fd00b1) (w 0x5be07388370272 0x5bc4518093063d 0x22642af815682df 0x7ec1a5415785ea)) (q (w 0x22744488895080e 0x4e444b85990126 0x9ee0738837036a 0x158c4bc80eb114d) (w 0xbd444c851b09fa 0x6d409c88970b32 0x9ec21780e7106e 0x229c62b811081d7))) (q (q (w 0x10444c9868704fa 0x158c0b781370a92 0x215c44f8cad0b46 0x2264049889d1122) (w 0x6d409c889705ea 0x226c13d80e7106e 0x227407583e702ae 0x226c09c88970126)) (q (w 0x3f40c640eb82ae 0x1e7c4158a9f04e2 0x30c44a840703f6 0x1664075888f0766) (w 0x225c44881571136 0x20dc049889d0272 0x1924601409381ce 0x145c037814e8187)))))) (q (q (q (q (q (w 0x62a073c06f08f6 0x21ec48a85d90966 0x9ca075c26101ce 0xca40494111839e) (w 0x1bc13089048273 0x55e075887b1206 0x61414f416f8c7a 0xa7a0c2c1730d4a)) (q (w 0x18d40c2832b0c6a 0xd9c47a418582e6 0xb64005832b0d4a 0x4440b782610c6a) (w 0x1014493418d81d6 0x6140c680930c8e 0x3ac0ab816f04c2 0x1bc0c541578222))) (q (q (w 0x1c2c3b083aa82df 0x27cc65f86d10da6 0x11ec0b781250cea 0x1a92088c11101d6) (w 0x4440ed832f1792 0x6162db88f48223 0x3462088c2610221 0x18cc49f418d8626)) (q (w 0x103416b41cf9216 0x4b44c48e01074a 0x1a1c14e83870256 0x21f45e3827f0796) (w 0x240c19484190126 0x39c0a784871236 0x3ac003826103b6 0x53443d811102ae)))) (q (q (q (w 0x1c2c1879a81cf 0x2f8c19786a481d7 0xe1407884208223 0xf842a289150a52) (w 0x1b4c508412b87b6 0x245408b8d4f0ad6 0xbf401a8845069e 0x4b63388929146e)) (q (w 0xe720a7c56b12d9 0x245412087970712 0x7f409680f1029e 0x6461f89fd0ce2) (w 0x17ec64d896b0256 0xc941718705000e 0xcec0738643133e 0x2c62095c1111252))) (q (q (w 0x1c0bb83150a0e 0x1e8c0d882c4825b 0xed43ad82491336 0x1064096805d076e) (w 0x7f40038c9b1c72 0x1c1451e8a670706 0x39c321899f05c6 0x632096c06f095e)) (q (w 0xd040e28273142e 0x13c096834f06b2 0x190c4cf812b00de 0x39c19281110676) (w 0x1ba46cc41118456 0x11ec092816e8257 0x1472092c111085e 0x3684049412d822a))))) (q (q (q (q (w 0x53e09281110676 0xd445f28be901d5 0x3fc456814b01ee 0x2a3c3828a6d129e) (w 0x24a404982e31bc6 0x134433415787c2 0x160c3a58233079e 0x604618882b14d6)) (q (w 0x1c1ad817906a6 0x13607d80f50c92 0x110c11f8c1509b9 0x19243ea874b00c6) (w 0x2efc415416f87c2 0x309c303817b05d2 0xaf4161816f1862 0x3ec07a8649000e))) (q (q (w 0x3d4292862c81eb 0x24a402681570bb2 0x24c324899f0676 0x13609280e70222) (w 0x1f841c6838901d5 0x2ed4119823e81d7 0x33b430481f301d6 0x1adc28185011cfe)) (q (w 0x21140268e710a46 0x24541f08157025a 0xcec003814f1252 0x4440498649133e) (w 0x136073808f024a 0x3ae16181d91049 0x15ac5e480390255 0x10bc026804f01d6)))) (q (q (q (w 0x4440498649133e 0x24aa01cc0e7024a 0xe3c16b85c70832 0x1bc3aa8649009e) (w 0x13c217830701ce 0x3ad41da404d80de 0x39c03787550072 0x3044a082d681d7)) (q (w 0x3ac07ac387071e 0x1bc3aa804f0832 0xb8c48640eb81ce 0x17fc71c8325000e) (w 0x3ac1d7875b0762 0xe402680930c7a 0x136073806f0eaa 0x1bc3aa804f01e9))) (q (q (w 0x3ad41db40eb81ce 0x18f4026841901d6 0x1bc01c80e70eaa 0x3ae37b84a2809b) (w 0x115a07ac3950931 0x9e221843b004e 0x214207dc15d16d1 0x1bc4984111832e)) (q (w 0x1bc41241259246 0x18ec4b1412b9046 0x13bc52285f2825b 0x1bfc3858273185a) (w 0x24c407388cb197e 0x24120a7c1cb180a 0x55e716814f0072 0x21020b7c3111261))))))) (q (q (q (q (q (q (w 0x179a0bcc9030b32 0x241a0bdcc2f0b6a 0x774004418181da 0x1dc049418d92ae) (w 0x65e32b809280ef 0x29da0e2c32f0125 0x2e6a0ecc9471692 0x24ca0fdc5650266)) (q (w 0xf5405f41fd94da 0xce449d40bf87a6 0x8fe63380928467 0x14246bb803d1141) (w 0xaf43ce403d884e 0x393c1db83bd0716 0x19f46a94273896e 0x9f6016844c84f7))) (q (q (w 0x8a148c96f028a 0x208a14ec83f036a 0xa7e412882d123a 0xb1627a864f1459) (w 0x33d44fd879105c9 0x200a16cc5910b2e 0xb964028a8f13e6 0x3c408a81071896)) (q (w 0x1ec04280710336 0x31217ac0830126 0x34a17bc39d028a 0x2a462542038406) (w 0x2aec3738212860f 0x2ac131867d184a 0x2ae0b180650192 0x1c405584810039)))) (q (q (q (w 0x66c08a819905e2 0xb92055c3a9011e 0x24c08a80f109f2 0x32608382f11896) (w 0x2ac06482f50405 0x66c1d4808f0332 0x2ae3288a9a811f 0x2fe0448563017d)) (q (w 0x203c2b1823f1009 0x3972064c8030f12 0x299c2a68893069e 0x268456186710252) (w 0x1e2440780c9043e 0x200c0fb83d707aa 0x387c29640c98126 0x32440386e90ab2))) (q (q (w 0xf5c3c4880f03ee 0x326049880307a6 0xe820b1c3d50145 0x15044d8419989f2) (w 0x311c22389b30fd6 0x9ac73f8b611706 0x20244038163107e 0x1fa4064814d0692)) (q (w 0x87c21785330792 0x66440a80930c7e 0x158447c83d30ac6 0x6661ea88030bf6) (w 0x24a0cdc6e71381 0xd437d40e381c6 0x5419480c88407 0x53419688f91016))))) (q (q (q (q (w 0x19d412b861a8427 0x156457680f10426 0xcb447c804f101e 0x1ba41f983d9029a) (w 0x11ac01142139016 0xfcc2ac8d7b15da 0x84c404880b0dd2 0x87c543880c847f)) (q (w 0x15c404981a50de6 0x203c02788f5065e 0x11cc23f8479047e 0x84c404880b002a) (w 0x203c02788f8834b 0xfcc0d283490a72 0x69600a83d71016 0x69441e80bf0331))) (q (q (w 0x5423c847308fe 0xf641f9880b0336 0x66632c8092817f 0x11cc23f80bf1881) (w 0x200a0cdc01508f2 0x192432180930156 0x303a109c3f307b2 0x1b2437f809104a6)) (q (w 0x69441e827b0392 0x11e4239880b08fe 0x205211fc255002a 0x8ec01180dd011e) (w 0x203411f880916fe 0x14f401b820f03c2 0x19d430d809303de 0xfcc1ec80ab0dce)))) (q (q (q (w 0x66c10981a5100e 0x8e00a84791016 0x8c00a80c91015 0x1241c7830a806f) (w 0x7fc60a84530886 0x180413882750772 0x1543cf88c516b6 0xf843f4804116de)) (q (w 0xdc11580231006 0x84c0d288070792 0x2022011c80b0336 0x8e01b80230652) (w 0x371c1db82f90a3d 0x2ebc3f986070c1e 0x2dbc6178c8d0f8e 0xde171870507c2))) (q (q (w 0x203437b813703d1 0x20f41eb83d50046 0x11cc23f880b034a 0x1f42011c01508f2) (w 0x20f437b85bf0abe 0x5423c847308fe 0x202c011883f034a 0x200c33886fa8083)) (q (w 0x4a44498cbf11c2 0x104406855f12ea 0x8c41f80e71012 0x69441e880707aa) (w 0x11e4239880b08fe 0x2b6a011c19b002a 0x24c2a6821f05c6 0xf5c1ea832f0aca)))))) (q (q (q (q (q (w 0x20f401188f50dea 0x11cc405847f034a 0x164011c01508f2 0x23e02a84ae8083) (w 0x60a055c7250591 0x174409e40c98b7e 0x66e0f38b6a8307 0x682052c1d10149)) (q (w 0x15bc35041a18cce 0x5ae36f816a83cf 0x3a0f4c6f707d5 0x190c250400f897e) (w 0x22e35f808a83ff 0xdc211dc2930549 0x70c142423f83a2 0x160fa800484ab))) (q (q (w 0x399201ac6610069 0xb4404941f5800e 0x9d6169809284af 0x24a102c2050125) (w 0xb6c049427b8ca2 0xa4e1658092850b 0x24a041c0830125 0x1fc04940898112)) (q (w 0x1ce039809280ff 0x24a152c3250125 0x8ac11340938486 0x8461158210844f) (w 0xb7a107c22b041d 0x8ac75442438456 0xb2660b868c8457 0x11e423f81631079)))) (q (q (q (w 0x202c0d2801508e6 0x1ac410b82c882c7 0x27541cf8bf10e5e 0xa7210bc38f07c2) (w 0x2ebc38d8c2f06fa 0x94c3648c3f04e2 0x1e7c3388217030e 0x37d422e880d16de)) (q (w 0x20141f0821302c6 0xf240a680bf1012 0x11fc41e80230976 0x202c00a847308f2) (w 0x23e40d288071006 0x8c0a640418082 0x291c1748586817f 0xaf4648845d101a))) (q (q (w 0x1bc3f4821f046a 0x11cc23c847f107a 0x202430d81ef002a 0x694403827b017e) (w 0x184c31a864d11f2 0x12ec1ec83f30cea 0x8e02080231016 0x2322020c39904a9)) (q (w 0x1be46788c701da 0x254a05fc04503e9 0x58e17d88dd0d76 0x696299804d0671) (w 0x98a109c4bf061d 0x80210bc2750526 0x1d2409787870006 0x28941a883570e9a))))) (q (q (q (q (w 0xc6411282fd05fe 0x94e1718317073a 0xa4e0a9822b0111 0xa76044819908b1) (w 0x8a0c2c5bd0309 0x5e010801d002e 0x2452010c55d0285 0x13c48142c98b82)) (q (w 0xb4601682008597 0x8a169c1991425 0x37d2098c1350262 0x3344671413598fe) (w 0x1aac60e819885b7 0x18440d542df8d5e 0x1a5c10742e58a92 0xfd43278a4c85e3))) (q (q (w 0x37d44508d8c85eb 0x8ac08c430b90ea 0x32f4059431382a6 0x33414082148167) (w 0xa1402b805b0126 0x4e00984f918e6 0x338a02bc50905b5 0x1bd42848cd300a6)) (q (w 0xcb452388cc80a7 0x71410f805905c6 0x24ec0b98aee80b7 0x14cc2bb805b127a) (w 0x3684483405b8df2 0x1b9202dc1c500b6 0x16e02d89330ae2 0x16e02d8055122d)))) (q (q (q (w 0x16c49e8a0b00b1 0x16e19688cd038a 0x16c49c85330465 0xc401789ea80b7) (w 0x309c3038c5e805f 0x1cc6424031857a 0x276431e818080e7 0xabc2e481348127)) (q (w 0x4d625c87da819b 0x2a1411b80611771 0xd541d280f30436 0x7dc6ff814b06ba) (w 0x1861718ce114da 0x11720b9c6f70451 0x60649d833910ea 0x2dda10ac4bb1531))) (q (q (w 0x8ce19c85c914c2 0x285c50f834f03f9 0x1c240c082331bea 0x60649d8339010e) (w 0x13ac33986fb120d 0x28f424d82410fe2 0x285c48b834f08ee 0x37d42428c7f0cf6)) (q (w 0xb8c4b5870516ce 0x1c2443a88e7108e 0x17ec46686f7010e 0x395a0fec93b0672) (w 0x34e451e891701e2 0x332119c3590672 0x1bdc04388750dd2 0x24cc11981fc819b)))))))) (q (q (q (q (q (q (w 0x11da0fec8cd1276 0x9ec13c88470d26 0x7f433a81e102e2 0x60437b88cd10ea) (w 0x24ec19c80cd122e 0x3f42cc8746819b 0xa0c5bb417183ee 0x339a0fec5d30252)) (q (w 0x17ec37d8c3f13fa 0x24ac2d18c0c8467 0x3b444242798832 0x2c74576428191e2) (w 0x30e4429428389ae 0x27cc16dc34f06ee 0x21543404315829a 0x166407e89470cea))) (q (q (w 0x87c6d1431f82e2 0x2abc00581e4864b 0xd1436882170c26 0x19d400a89f3197e) (w 0x1aaa005c27b0dce 0x79634c8d6f0486 0x83a121c0e71191 0x2d3404f403f807e)) (q (w 0x27e2af81e91642 0x7a45908b4d0781 0x117c011420f8abe 0x4fc1b1432991fa) (w 0x3f42af8b4b10a2 0x373209fc25f1242 0x104434381290d86 0x87c4958325063a)))) (q (q (q (w 0x19fc355432b8b7e 0x15ac232432f89de 0xd262a9898e868b 0xd2e04e85c5002d) (w 0x76c2b583451ac6 0x1dc03f802283b7 0x1fe4c588c880ef 0x80a1a2c05b1249)) (q (w 0x17ec1f080ff13fa 0xb8c64d820384a6 0x312c3eb4353873a 0x3dc28c802686c7) (w 0xe1c0a28352804f 0x674655854686cf 0x1bdc39b87390da6 0xdc6071845c833b))) (q (q (w 0x94a1c1cb6f0465 0x29c41dd8037051e 0x2d746028387039e 0x240038a5b0b46) (w 0xe165698016851f 0x2d9c142808303a2 0x73c01b88491052 0x30141478087000e)) (q (w 0x3aa147c6f71a72 0x5c1bfca1706fe 0x21c147884116ce 0x249a071cd3901c6) (w 0x1c0718905006e 0x38e60281cf0012 0x249c61783e10705 0x30140718371120a))))) (q (q (q (q (w 0x15d2071c009000e 0x299c51e83bd04ce 0x80443f428f8012 0x32345ed83e30a32) (w 0x20c1c2420185b2 0xcf405382d9850a 0x94c6f28387026e 0x8042f581bb01ba)) (q (w 0xd5c1a887970f16 0x214401b8c9b051e 0x34e44a6891104be 0xa94004800705c6) (w 0x365c129403781c6 0xe72071c2e31936 0xd3c51e82019b2e 0x165c119428f83c2))) (q (q (w 0x80454f438387c2 0x38c1f08b6f0706 0xa3c0e78009000e 0x301449340e38012) (w 0xd4c1208ea68403 0x1bec4b589fd006a 0xf8407f87050bf6 0x38c4948c9b0402)) (q (w 0xd61718009000e 0x21c071cb6705b1 0x3fe48288411042 0x2407f80350549) (w 0xdc0da81b7035e 0x29c19e8016806b 0x20c09b8ad306ce 0x24428882f050a)))) (q (q (q (w 0x6bc4a6891104be 0xd401b81b5036e 0x30140ba4035854a 0x19a201ac035110a) (w 0xd8419140378afe 0x27ec3e385a10712 0xde1718705006e 0x10c41a88be917bd)) (q (w 0xe1c4c983b70776 0x168c42f8b5d0d0e 0x25ac01b85eb0bce 0x24642fd8bdb1d0a) (w 0x1bdc46f891b180a 0x29e31e82e31936 0x6d441180e31085 0x21c05381af036e))) (q (q (w 0x248401a890306e2 0xdc67740a7806a 0x6b42fd8e850a1a 0x38e438f8c05012e) (w 0x25e31e82e31936 0x34423b80a906c5 0xa1404184cd0556 0x6d4411802b1086)) (q (w 0x21b404b81af036e 0x245431e88df1236 0x240c0538921054a 0x7f41b84035806a) (w 0x114c5c5841118a2 0x233c5b78233090a 0x230c0438c051522 0x231c464863d00fe)))))) (q (q (q (q (w 0xd601a88d7006a 0x14dc03fce790529 0x33204bc3890c0e 0xd448382a50c7a) (w 0x22c157813e806b 0x16fc00a855f03d2 0x29e01a8a3d0dee 0x29c071c15704bd)) (q (w 0x345a053c035123a 0x1a4c00b8263068e 0x279c0438a17199a 0xd3c04f80ff9202) (w 0x27e01a8015014e 0x97c01cc14f0071 0xd448e809f120a 0x29e22e800c813f))) (q (q (w 0x5a04fc09f0549 0xf14490413f815e 0x16fc436855f0116 0x2482045c09f006a) (w 0x302026c915009a 0x132060c3871282 0xd404f89030116 0x21446028848806b)) (q (w 0xd609c8034809b 0x22e00a817301fd 0xa5c45082751115 0x158c09b857901d6) (w 0x27e00a80350332 0x123c09b8297002d 0x1fc2ba40ff8ac6 0xe2407b80070c0e)))) (q (q (q (w 0x1c14100407f873a 0xb8c51e807f04be 0x1fe00489290602 0x393c3e08801003d) (w 0x17ec41a8bdb144a 0x13e4142807c803f 0x7c0d781b70256 0x97c0f08a17124e)) (q (w 0x1c7c044807f069e 0x24a401a8199085e 0x244928b7f108a 0x154100825e803f) (w 0x7e04f801f0c6e 0x27c00f891d01c5 0x7c20f825e803f 0x301448c401f813e))) (q (q (w 0xac203fc92100fb 0xa44186899b0342 0x4ae51e8a67005a 0x9243ec837502b1) (w 0x1df41718d310e96 0xfec6f38a7482b3 0x1e5c3fa815905f2 0x4ac1a88a251c9e)) (q (w 0x17ec2ff88df1236 0xb8c3828e391936 0x338427286068257 0x5661ac8d3f146e) (w 0xb8c71c87050256 0x245c46f891b00fe 0x7c04f88c9122a 0x13f))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,262469584605138265085242023954),(3,67),(4,66527433515093),(5,9335083949320987803688),(6,2064436),(7,71637304380335269904613428),(8,25994340371182922812669956),(9,4706083593994512175165444792426536),(10,163),(11,14631420108),(12,66527702065220),(13,1751958533525987372),(14,119860593524871),(15,77076843284677517350707240),(16,136904298913999),(17,9798992004),(19,8295763047532366175352370523185173),(21,3837314624484532355088),(23,4630945797),(24,14905446628855235551270),(25,2150173129678587115110931150110740),(26,1148534466634784808),(27,1182076985883288506096494777841573145881198598),(28,1139534415144861769),(29,139649050722388),(30,626464763231352861892042875042),(31,887303695665373225),(32,9039773894211399860381),(35,3837364160231941636103),(38,140198202343452),(39,139102516093015),(40,2576128488947132086508292533665836),(41,75263602232841539947774089),(42,712789),(43,74356907868130568066744454),(44,2039860),(45,15033172055),(46,47833453936662),(48,262474724126350174289821769757),(50,102266460979345),(53,900825486711398464),(54,653661659850430338636724617220),(55,864746109674258496),(57,6493974569610130808872),(58,123709555400912),(59,9799016488),(60,968384431541878919),(62,1148557007428288596),(63,140201960439892),(65,9731907624),(67,140204712845519),(68,13490004008),(69,1148557008301646017),(70,1108005919353659542),(71,8121049175),(72,7121298999747663904928),(73,1008923422640382048),(75,164714279199478351540243844839379034062852),(76,8449532134190483841062),(78,123709756735648),(79,631417127703726604341075157032),(80,544975691448655889),(81,15101255878),(82,972863841242325125),(83,140202162274356),(85,224308627234879),(89,534855081420106531089989050406),(92,16913473632),(93,9408852904619978334365),(94,1139548160517439667),(95,387322213545615364),(96,9408852844688473374783),(97,4464440855001540378631),(98,32039928803546089866297350),(100,1148541615004549206),(102,77077286006535287655366709),(103,515045625780947561594479673489),(108,140200686092464),(110,10804756496),(113,123709421158486),(114,1121518367436087458),(115,16980385985),(116,123709488275657),(117,140202162356386),(118,15369674953),(119,118207835955252),(122,69827176079407),(125,968371786956832915),(127,140202162618569),(128,103909553512477),(130,140204712828989),(132,10000425012),(134,118208037281844),(135,959370085461631123),(136,1135023664799686749),(138,10537312308),(140,10000310324),(142,14295408692),(143,86321663090740),(144,9076770979996205965462),(145,117108525670452),(146,1144053407936053374),(147,314468810091798112895806906397),(150,9335079439674045702185),(152,1237124),(154,129756265242800),(156,1581096),(157,1108007568621101203),(158,999917878962151559),(159,119860458823823),(160,60480119447559),(161,123709555400911),(162,4161183751),(163,67707741807496006159999028),(165,468401852191678500),(166,1581108),(167,1139536614907363414),(170,35738087759892),(171,139103322161238),(172,17614319707700421430391124786143272966),(173,495453140192845903),(177,17282012684000832248559776867069272100),(178,118210050556051),(181,1148557009912316066),(183,117656200593472),(184,3726679198785985650717),(186,125357748330601),(187,2150150839503587105231471976267780),(188,7822320292946741272648),(189,171519927166718675446301482841313359970336),(190,51130847731741),(191,8052379083746471807875246555832326),(192,1148541058402746409),(193,118761685901447),(194,9150598493086072537208),(195,468426593351049284),(196,69826370871337),(197,1139534415010922580),(198,9372062992111659311189),(199,76472528043445121845854343),(202,7416370328338242347144),(203,16712015912),(204,15638011944),(205,1139536613296578748),(206,9408839395470833418430),(207,16913473600),(208,553994985197125676),(209,614083548564078189043552231477),(210,1139477232621379657),(221,436899746289295377),(222,118780872928278789386240038),(226,2039848),(230,106115624304785),(231,1026930673384751189),(235,1139536612759576738),(236,76775202161615764560715817),(237,15101239489),(238,1144024264971591785),(239,1026926276277772352),(240,140204712960188),(241,1139534415213011092),(242,42208120900171373123555936700265005097),(243,1098995421161267333),(245,50583239294995),(246,16711901399),(250,387322213545590788),(253,136903627702419),(255,4464598510128979419209),(257,1182081067277687277165242925858255260814049286),(258,95118829854760),(259,7969898751339095310469),(260,1139547611432919241),(261,125905692565556),(262,125905155432500),(263,9408852905718953017408),(264,1026915284114505769),(265,7859159749997756579892),(266,140204712763444),(267,102266460979240),(268,9408956492909435781240),(269,262463237744544753136515039236),(273,8523235375),(275,11208278057),(276,9408979023550479835298),(277,136352327180329),(278,4464607521177128542249),(280,140201625485474),(285,69825968087087),(286,1139527817203302557),(287,534853873785721177942084698257),(288,14647097636781151133702),(289,1139534415010627648),(293,1182081069604079713180101155827970467391127618),(294,17614096561584327188257083269163991089),(295,1806001728584532012),(297,2150183031989975501968510537809960),(298,9039773895311985229981),(299,97318390079528),(300,73752924609699617221288146),(301,21103725760616664739096470952306130988),(302,9371648620262064889941),(303,16913187028),(304,139103322169537),(305,102266259734690),(306,108308673765417),(308,35738289020960),(309,55528357437478),(311,32946032782365363303489582),(313,123617351006007853526097952),(315,65287897883853797883944969),(316,1148475085423190057),(317,15638241320),(318,3099219652964123844614),(319,66525151436822),(320,138552760279145),(321,40545835404292920537690358665491652616),(322,11879456808),(323,1139514613868953628),(324,67103352950438944727810182),(325,9334899274795613192332),(328,3099332256699643035669),(329,614083548896263703056092397621),(330,262463237744585287181287964676),(332,7449518127),(333,414377898989232157),(334,972891882211819560),(335,9150598488138068394000),(336,932349587209011350),(337,9371990950465037131938),(338,426024),(340,69825968095279),(341,936844940499099784),(342,1252047979570151442),(344,549493036447866899),(348,9334520931187173957652),(349,609131789255712102804559675540),(351,1139536613296603300),(352,604171565252566992884712636468),(354,1139541562978214089),(355,10805313564),(356,1013432525932642388),(357,9334953287748799856712),(358,869292045734486164),(360,10773348923201055662101),(361,7969916788280344510504),(363,9371959417022582866041),(365,76776124467328890014703669),(367,1062963874759049317),(368,1062977070776754213),(370,67103352950435645521920150),(374,12550823988),(375,12013690932),(376,628943665218581212605473792041),(377,118210990080145),(378,1031443075682607240),(379,262471096795574584281854885941),(385,12684927028),(386,436900845800628241),(387,707147064845394004),(388,11074183220),(389,4706073691079214519542133214478432),(391,9002857882567748780084),(392,140202094542912),(393,614083548564078189042746826793),(394,9372085526057211379797),(399,628950009164080207415518502941),(400,9335178503470135394356),(401,8194355953691415560143200380420102),(402,60480119357481),(403,140203706245335),(404,1031448024156020882),(405,9408852905712509501481),(407,1071980420131061933),(408,17614238570642527759756376763237924892),(410,4094124070),(411,950370033166598281),(412,1139533865389334624),(413,1139536064412590180),(415,136904298946775),(416,1139528367697264668),(418,15034138720),(420,123709488275616),(421,1013432526202044576),(425,17614380527700294213969155041251360774),(434,869298643609600157),(436,9002853371271070253108),(437,139100906020916),(438,1148554259388268664),(439,106115557072948),(441,1148536115432800413),(444,140204243116222),(445,139100905906228),(446,139100905775156),(447,9408979006508854689949),(448,136903627808964),(460,106115691282594),(461,140204713124047),(462,387356301359226901),(463,69825297276990),(465,4685860351023786663972),(466,32038969428721474224758790),(467,76473560948477622452265028),(476,572010485164662857),(481,15101264087),(482,9408979022453115904162),(485,32040371597466399393783837),(488,16980566252),(498,140202431127709),(500,32988906004525),(502,572010485298946113),(503,11953940561512800755716),(504,802216581217963555740656402436),(508,15101255893),(512,138548264181897),(513,31435797966661147733434409),(517,1026932878649892996),(518,2576128482901691196567571035996166),(519,1148557009912398040),(521,69825498636353),(522,8449622215536330580174),(525,1148557008099885108),(527,1139528367697559616),(529,12027664488512367419398),(532,139104932921559),(537,21103644591358426182469012051460612140),(542,1139534415213011132),(543,41044295902712265871849412552695808073),(546,123709488177312),(547,257521150027162487874329559044),(548,3726656680789190975524),(549,1099004218328064201),(551,572023678968537129),(552,1000293939048493144323469443104),(554,140204712829101),(557,9408839394919600980130),(558,1148557007630123060),(560,869299194305044640),(564,1139536614907257008),(565,81917978779677),(567,15053020595190753755202),(570,614083246664808799398798721077),(571,1139514621251829917),(574,17114579119),(577,117112082825268),(580,76473560971032458121445533),(581,900805695502098460),(583,14430101705),(584,136902620020800),(587,123709958062285),(600,50583239565331),(602,1144039658134380649),(605,16980549684),(606,702640713217089569),(608,9408979023552426188962),(609,16443547700),(610,123708950937735),(611,101553347930352102320373776),(612,1139514621251829812),(613,9335025395928627650612),(620,136354543083640),(621,7969952795632591732788),(623,16442359860),(625,140204712501300),(628,923326994590113926),(630,564565040962561218605871243316),(632,123709756735703),(639,1148557008569606196),(646,311991418597666887982595514434),(647,14430150708),(649,139102919041076),(650,864795044049289269),(658,1148557008301211700),(660,118761551593620),(664,1130537661385842836),(666,7379400237759766896661),(667,262473513872351464558688509956),(669,1765480329940156457),(671,8523595835),(672,572010483352412177),(673,123709555343517),(676,999917878962077846),(679,1148536666665328775),(685,14362280022),(688,139104932782281),(697,9335083923479846879284),(706,125908578640005),(707,2576165633192976558402042377633833),(709,572017632795435046),(711,31435244532812639073779716),(713,2150175606465101724096830399414301),(718,436884902009708561),(719,131398619414569),(720,262471399174598936929398964252),(727,1182081066944954317904660119170084953718407174),(728,125907840344228),(730,311992929939422362203222278210),(754,9002970490149545115734),(759,1144031967391498361),(762,14905446628855168466976),(766,69823350931504),(776,13423403151),(779,1062977070777794724),(780,4949482416688578074037550645952645),(782,2576128482901506729126833940480006),(787,66527634464806),(822,57180443779151),(823,32038895677780574146437148),(832,414377898989232148),(839,1648386740299874350),(842,60480119185430),(844,139654017433774),(846,3837138962656239099909),(847,292763115857379348),(849,1567305453124837404),(850,1139547059529613432),(882,140204444524760),(898,454899300049502253),(899,972888030498160785),(908,16980476092),(920,4685968447862150316094),(925,1135032463845400645),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,414377898519330836),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,1842008532686258180),(938,9335016377178527531072),(939,3350793),(942,16980123821),(944,1031444175731146949),(947,140200551743650),(951,3252503),(953,139104663568468),(954,3350807),(955,722987208486467894123423760388),(957,468425493705203782),(961,959380530956247174),(965,3252517),(969,1769972931565568044),(971,1783483730447679532),(973,1819512527466643500),(974,1842030525603495980),(978,3837359656632179826705),(979,999912927468421255),(982,3350845),(985,123709488177345),(987,3252549),(989,14942313101453748117508),(990,9371972865139436593193),(992,3318087),(994,14794766178158820032578),(995,14942340130748496445506),(999,572010483352567837),(1001,2150098845719558045365482201071620),(1002,3318097),(1006,15101141149),(1007,3318109),(1010,722987208338893936035987955716),(1011,1139529467276435661),(1014,1031441426817859781),(1019,572014333589643337),(1022,77078097798434203052261526),(1030,1143994578694602878),(1033,140202833780893),(1038,69823350849558),(1039,1139531116745236680),(1062,31435797989182994966487072),(1068,139101979811997),(1070,534854480019712092008292262036),(1071,1148557009174118615),(1073,8449613206687674122437),(1074,1139536614974365860),(1077,136903627808916),(1084,628938829810491170219801157685),(1088,66527232049190),(1089,139104663568484),(1090,138551887863913),(1104,8043748802220925706402),(1110,3984965149812410720297),(1117,139646432968744),(1138,1134992872366907445),(1141,17046528094),(1142,2150098844208105591415719610859524),(1144,138553766912105),(1146,1117012568181407864),(1148,1116972980930379896),(1152,1148557008301646014),(1166,123703179010133),(1173,1148539957750054953),(1189,12684795957),(1197,51682885648457),(1201,1139536064413335652),(1202,7674764365205163180177),(1205,57181181722631),(1207,4161183766),(1209,9261238420729274294334),(1210,69823350874134),(1212,140202229817554),(1214,1139536612960993444),(1217,8053588008),(1220,130306355789908),(1222,138549270413376),(1223,123709555400864),(1227,119305065365576),(1228,9335178535351072759849),(1230,140204713083068),(1232,59380406329385),(1236,16980418747),(1240,772468305686193598762605980687801136721779345874678497284),(1242,999919526551462038),(1243,6308945939),(1245,119303454752840),(1246,119303454769224),(1249,1148538314254688406),(1251,135255031472338),(1252,7933005284632488460420),(1256,1148554808674410697),(1257,999917878962102407),(1258,69827176415297),(1260,1026943868463816800),(1261,855770251199168654),(1263,9334836216703174738065),(1265,85766202261532),(1269,3557064724),(1272,1116974629257904180),(1273,16980418748),(1274,4295393320),(1277,262470492037476332793191841836),(1285,69823350874153),(1286,117653515960360),(1288,1139529467276443796),(1289,8560262140434176327816),(1290,140202632142911),(1291,16980222140),(1292,9076770979996205916295),(1298,14905446628856040955950),(1301,69825498669118),(1303,1139532766213980314),(1304,46733808001044),(1307,292763116192899092),(1308,35737684910100),(1309,9335165024552190648361),(1310,4026966036),(1313,136903425425460),(1315,69823350849574),(1322,311994441502525245713119985710),(1323,572010484829003817),(1325,436900845800923153),(1328,12818227241),(1331,4026966052),(1333,454914145604223049),(1334,55529364168745),(1335,69822545518633),(1336,4161183782),(1339,55529901039657),(1343,3984965149814021595204),(1346,3837377660034230853670),(1347,69823350874150),(1348,436895898602479645),(1349,869299194305052829),(1350,8523227183),(1351,3726625148993387438100),(1352,8412616123095850721344),(1353,869299193499615293),(1355,98414814044198),(1359,454914145604149268),(1367,1139538264443338916),(1372,436900846605959197),(1373,1139544861982810300),(1376,9371900798749305643046),(1379,47153494017794983200202772),(1385,7563957791726800871560),(1388,436884902143926289),(1398,9002984003701568995476),(1399,1148554810553467081),(1402,626472924513729491602927689769),(1406,38387490355314592152240172),(1408,2576140871672366123685496119312428),(1409,136902083084340),(1411,1013431976446255264),(1413,1121524414547656776),(1414,1098997070630109317),(1417,7969930299079226622021),(1419,139105000005820),(1430,6936718953624775065733),(1433,9335178535357113548962),(1439,76473561164678446676459677),(1444,9371972920119111884869),(1456,7382802473),(1459,139102919516317),(1460,968371786755506323),(1462,136903627808925),(1463,53332421550148),(1464,572010485097168925),(1465,572010485097603104),(1466,140204712845502),(1467,1148557008100319422),(1470,1139544861982875836),(1471,436895897461628957),(1473,57181181886505),(1474,57181383213097),(1476,1117015317564457080),(1478,47832111587335),(1479,139103590424733),(1480,1148524020469465248),(1487,1139528917520556180),(1488,1139529467276443805),(1490,1117010915222388856),(1494,238715522013962260),(1495,4021795574921199894572),(1500,32038895664264827462058000),(1501,262473513614020486333089488900),(1505,58830852235300),(1512,57181181501447),(1516,468428243692281929),(1521,16980386005),(1527,69825297104955),(1528,69825297129531),(1533,57181382828039),(1535,103908211408928),(1538,17114833125),(1542,51682885574697),(1546,468429892288651341),(1549,9150242665829321703544),(1559,436895898267099168),(1560,14905446628854698606621),(1562,21103644601263457654040081686669410348),(1563,69827176546369),(1564,46733271146525),(1565,74961370777932934717407352),(1566,262463237855265752723526688774),(1570,454910296507981865),(1571,6778642473),(1572,8412417914134711410709),(1574,76472970778817538450620616),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1582,436900846203641888),(1584,7084198295982559535168),(1585,1004420928631717972),(1586,515041091276020755919761637440),(1587,76469022657601429519638569),(1588,1004420928095387712),(1590,1918587496001439842308),(1592,70125667467949770584162437),(1596,57177826205732),(1598,7564011834922329342097),(1599,140204712829133),(1601,66523675041800),(1605,1918587497101152796676),(1606,3837359659931050475552),(1609,8523726907),(1611,468418347013840964),(1613,4362485807),(1618,15053115172981817532478),(1622,436900846606229533),(1623,4219246330294658346999938901147780),(1625,626465669999509052205881262141),(1626,67102983767830900373586054),(1628,139654687866944),(1631,16980590821),(1637,130299108040772),(1642,55528894308372),(1643,58280894701609),(1648,454892702778236933),(1649,9076770979996407218326),(1656,468426593351024681),(1658,123314344747336099095494722),(1666,140202632265903),(1669,69823350931488),(1670,9003056068993060544676),(1671,1139544859096760482),(1672,1139544857821593757),(1674,17114521813),(1676,981901280825409620),(1677,123709958054089),(1678,972894630990553221),(1680,1139531116745236676),(1681,2150098845719152176459066099417092),(1683,314468809833471633322033012780),(1687,6778429481),(1689,1139527816666431645),(1691,382841706011574301),(1692,46733606690845),(1694,3557105686),(1695,436884902144081949),(1696,139104060186781),(1701,140203706294462),(1702,17114456254),(1703,1139548160517644476),(1704,972895727750643848),(1706,15089819494550180372486),(1712,1139547610493419735),(1713,123709555318944),(1718,53332622811168),(1721,572010484829069377),(1725,139102651064477),(1726,119311306784854),(1733,17114456257),(1735,1148557009576632508),(1737,1139527817807634633),(1744,55531176271913),(1746,16979435581),(1752,436891499951816733),(1757,2550317075),(1761,14315123789751604518916),(1769,136903760986196),(1770,1116979029250982008),(1776,9335119966572329345156),(1783,1148557009912447198),(1791,454892702778335252),(1798,119687567288493311217205314),(1803,55528894365737),(1806,17114603721),(1811,4161183785),(1812,1026932878649893001),(1819,1139548160517644349),(1820,6980034567),(1821,69825297104934),(1827,454910295165779973),(1831,15089914069593136472110),(1832,17614238568164229386743457245607403566),(1833,572008835561627710),(1836,572014331978850345),(1844,495453139924344905),(1855,3837377684775725506565),(1857,3837359658831538552840),(1866,14905541226988472623148),(1869,67627347935270),(1871,292768064666509353),(1878,7969952817074612125841),(1881,69825297096763),(1892,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd604f8e1d0069 0x7c01a863700fd 0xf6c36c82c0803f 0xd626186170c2a) (w 0x5a00fc01f0549 0x4e400f407f8b92 0x8541938016803f 0x95c069409f810e)) (q (w 0x1d8a04ac1c1012a 0xb408182910036 0x40e09c88c881a7 0xe1c09484110ff9) (w 0x1bdc7138d3d1256 0xbfc17085228257 0x6b60e88c7c82e7 0x36ea0f4c24111d9))) (q (q (w 0xc3a0fecc6d1916 0x1af208fc11f165a 0xe92100c2eb0a06 0x8e20a5c2e30296) (w 0x165c1f742338d3a 0x12c4173851f1bfe 0x92600180f70a06 0x17a212bc63f003d)) (q (w 0x33d421c843519e2 0x12c41d682490a3e 0x7d40f487b50a06 0x6c3cb879d1a46) (w 0x114313823503e2 0x1c6418d3d043e 0xb8c764838d0712 0x7a6299801f008b)))) (q (q (q (w 0x1c140fac0f70435 0x3b240038cd5150a 0x85403f424985c6 0x3403fcb77010e) (w 0xe1c12b81e9042b 0x6e00d8dc283d3 0x22041358e7f1361 0x87c5b08c470bf6)) (q (w 0x11631f804484eb 0xe243c9853b0035 0x13fc422401b871a 0x9ac1de8927036a) (w 0xa4022801b04da 0x18fc641821f046a 0x1c7c02a825f1252 0x235a00dc1e9003e))) (q (q (w 0x30e4026837316ea 0x1541888387002a 0x235c16a80d8808b 0x1141a78b7501d6) (w 0xe1c02a8311002a 0xccc5e181f4808b 0x29b40fb8cd5150a 0x6c12b8007008a)) (q (w 0xe5a026c01f1d92 0x3dc10e874b0f62 0x9140f889eb046a 0x1c764804d048e) (w 0x6c12b871f003e 0xe1c02a8311042a 0x35c18d401b8036 0x8a40f0404d85d6))))) (q (q (q (q (w 0x335c37b80cd1266 0x24ec492807f0c7e 0x24d400f801500aa 0x3200dc3870036) (w 0x24042df807f8256 0x53c12f40cd803e 0x352c3438b61124e 0x247400f8387019a)) (q (w 0x3200dc2570036 0x8a066c01f1c4e 0x1a1c19240d980e2 0x3342e9801f10be) (w 0x922075c01b019b 0x8c400b41e986a2 0x249c0f484e30a26 0x24a400a81e1142e))) (q (q (w 0x6c00f83b5069e 0x211412f80090622 0xc4449283bb036a 0x6e004801b01d6) (w 0x33600480cd0621 0x6c075800901c5 0x22c68d820e8037 0x18fc00d408b8b7e)) (q (w 0xea4115401b803e 0x27c34984c881c7 0x174c095409f83c2 0x8b449f40eb803e) (w 0x29a0f4c6610cc6 0x8aa053c01501d6 0x83e1d481f58df2 0x51c69f85a31429)))) (q (q (q (w 0x83c27f84c9108a 0x7c00a81e1069e 0x111c0de41e18012 0x17ec3478e7f0ff2) (w 0x7844938c4716c2 0x29c494825f043e 0x1c7c15b82bd0302 0x2400f80070036)) (q (w 0x3014022800c8303 0x6f60c080cd0bfe 0x85400f8cd70089 0x3341c381bd03d2) (w 0x604188801f0036 0x11600f863f0012 0x541e280eb0975 0x1142df807f008a))) (q (q (w 0x1fe00f863f003e 0x9d416f83e71995 0x4b44b184fb120a 0x97c14f814f0072) (w 0xb0c15b807f1252 0x6c15a871f0df2 0x1fe00f8045123a 0xe1c1b7898d078d)) (q (w 0x6c15a832b0256 0x22c46b845b0bb2 0x247403f83110b7e 0x18fc00f8045002a) (w 0x1674411401b803e 0x7c66b807c808b 0x5a03ec01b1236 0xbb41a68d8f02d2)))))) (q (q (q (q (q (w 0xc8426487670462 0x11f403e84e30976 0x17d203fc0150e12 0x1fc490408b8062) (w 0x194022407f8036 0x363c16f834f06d6 0x1f460284bb1232 0x245c00f80150cf6)) (q (w 0x240c49084eb0036 0x17342ea8c0d002e 0x29c48a807f0b46 0x58a022c01b003e) (w 0x1f4292407f83ee 0x11400d8921002a 0x4aa022c01f0c7e 0x1c7c31f814d18c6))) (q (q (w 0x6c02288c9003e 0x7bc686826280fb 0x1afc365814b02d2 0xde44218d050352) (w 0x72400b89c30b9a 0x4a404c864f1b16 0x335c69e83871232 0x246c00a814d1c4e)) (q (w 0x6c02288c911be 0x240c00f821f0c7e 0x1f448a82791c72 0x6e00d801f0c7e) (w 0x3c424e8e371479 0x116374852b0a4e 0x16d203ecd150035 0x46c0114099830e)))) (q (q (q (w 0x3360e88ad2814f 0xd6449d8d7b108d 0x248c5bf885281d7 0x974491412b91b2) (w 0x41c089880c825b 0xeec11d8e4e8227 0x52e34f8e95076e 0x2f620a7c6250401)) (q (w 0x9ec37386130bf2 0x5c1ed8b490cf6 0x16d45b384a5191a 0x14cc2f5857d12b2) (w 0x58e617807d12a2 0x5ec057857b002d 0x74414280cd01a2 0x133c2ed88310106))) (q (q (w 0x14cc0b184cd09ae 0x5a0b1c07d12a2 0x33406880af16ce 0x256404181d1050a) (w 0x17a426684d71062 0x1c03e892302c6 0x11bc013814a815f 0x52e2f58c2f16e6)) (q (w 0xcd4649814f0559 0x9b41af8d270e06 0x1c17189eb147a 0x1dbc62b87ab029f) (w 0x5b42d6800718b2 0x11bc013814b0a66 0x30bc5b9800718ae 0x23420b1c5eb0b5a))))) (q (q (q (q (w 0x198c61b81698272 0x58e0b181818cce 0x61e299838f05ed 0x58c2ed81bd8b5a) (w 0x98c083816483c3 0xa1404a8c650556 0x5b406e881b0106 0x78404ac139002a)) (q (w 0x6040b184d7099a 0x114461a40dd815e 0x107402341638f8e 0x146413382fb0d72) (w 0xd5c34f83bd1aaa 0x133c23785e702c6 0x11e6178b730bd2 0x5964f5866f1479))) (q (q (w 0x11c2f484cd0129 0x37447585e909ae 0x376057800700fa 0x7863a280d70eed) (w 0x640f08003025d 0x93c3cb87870ee2 0xedc54683510e92 0x20741c783bb04d2)) (q (w 0x3a0c249804905c6 0x14cc2d0848d0ef6 0x16b448d800702da 0x4fc06841e98b4e) (w 0x20c142813f819a 0x17ac0dd84cd1046 0x6fc4908b6703d2 0xaac4ef41e98206)))) (q (q (q (w 0x74406883071242 0x208c00a82850106 0x7a42f484cd09ae 0x4fa057c0af01ba) (w 0x2a3451240dd8382 0x231c1c783bb076e 0x17ac2cb8c570272 0x1f4489890b11b6)) (q (w 0xb8c1c782ac827f 0x236c2998c590ede 0x7a603e89131216 0x856041828501b9) (w 0x2d9c0f484d51042 0x176c25884cd1222 0x4e4463413f827e 0xef209fc13f03d3))) (q (q (w 0x35b40b1824d06ae 0x3320b1cbf10bd2 0x5c4108083050a 0x2d9c0b184a509a2) (w 0x17a44888139118e 0x2dcc48588db027e 0x2bc481807d1226 0x1f409c812a815f)) (q (w 0x52c2cc814e819b 0x1eac23785eb004e 0x16b43e287710f8e 0x4fe61780070b4e) (w 0x2a7c3a387e50d01 0x40de89e301fa 0x1e3c09f85db02fe 0x1c29987c718b2))))))) (q (q (q (q (q (q (w 0x3342d385ad185e 0x2bc0668181015e 0x2ae402389e28003 0x1c066800111d6) (w 0x1f3a000c0af00fa 0x248c421804786b2 0x409c88c900fa 0x28dc0f44001815e)) (q (w 0x210429a8a890d76 0x605780011206 0x374057c4e7002d 0x2d9c09fc28515a6) (w 0x20c404189590297 0x22ec03e81af036e 0x12c1a9414f80fa 0xb8c40e8a87071e))) (q (q (w 0x14cc2ee88eb0097 0x198c61b416380fa 0xee40c3417f8cce 0x40a7817f02c6) (w 0x27ac136835e82c7 0x9e3d68027147a 0x6061ca82990e5d 0x6040b28519192d)) (q (w 0x23ac29f802719ea 0x5b403e85e10bba 0x58c000814f000e 0x5060a08d54804f) (w 0x98c04d82050515 0x2d405b802308ee 0x5042378485002e 0x85c0b688d702ca)))) (q (q (q (w 0x57c0ae8139002a 0x4dc4da81a90356 0xe1c39383950726 0x14cc2d185a705ee) (w 0x26e1dc8007035e 0x178c26684d70129 0x9c0b4814f0136 0x52a013c1630002)) (q (w 0x208448880958106 0x1d0a04dc1af036e 0xe743b68523005e 0xb8c0038145055a) (w 0x26c0f440b58962 0x2482013c001004e 0x6bc0db8823012a 0x9e01380010206))) (q (q (w 0x4ac420884b0095 0x1f429983a9036a 0x278a025c0270002 0x4013804b02fa) (w 0x14041ae84328137 0x2a2461c82f70a46 0x20ec46883b901fa 0x14205bc007118e)) (q (w 0x4e405b412b87ba 0x9c02580cd0136 0x6d4081404b8a66 0x4013804b1086) (w 0x403e81dc8003 0x19d45be8aae804f 0x18d40ba88850dce 0xe8c51e81ef069e))))) (q (q (q (q (w 0x14cc013838f073a 0x4e4000806b0002 0x9c31e8902804f 0x9cc67a40018002) (w 0x8da013c5ad0bba 0x2562025c0630442 0x25f204dc853063e 0x2de1ed81ef069e)) (q (w 0x389a066c20f0001 0x40e53781650726 0x319c16d89f3128d 0x12220a5c95911b2) (w 0x6fc115837704aa 0x12c3a7414f802a 0x16446938cf503e2 0x9043c241638b2e))) (q (q (w 0x323422181b900c6 0x14643d28163099e 0x3b2408180f7073a 0x23445c7894c80c7) (w 0x3340a58063039e 0x4003807d0a66 0xc544ac40cd82da 0x100c03e894711b2)) (q (w 0x31410e833481ef 0x11ba0a5ca3d02ca 0x178c2d387270282 0x1e9426b83dd0772) (w 0x57420080dc8283 0x31c06e416182c2 0x2b42e583650326 0x4dc0b089db0352)))) (q (q (q (w 0x26d2063c01505ba 0x13cc2f180170b46 0x4dc06384cd09ce 0x53c46b882f0386) (w 0x3c41ce83870282 0xee429986f90296 0x31e0b680f714de 0x75c1bb83871515)) (q (w 0x73c4a688d10e56 0x3dc06386670cc6 0x400380cd041e 0x1eec28f40c7802a) (w 0xe741cf8a2519aa 0x3b241c780271d3e 0x2422013c59714de 0x35043388675115a))) (q (q (w 0x9c46381030a32 0x5b400385331222 0x9e03e89131216 0xe3c74f81450fa5) (w 0x29bc0b240cd94de 0x3de76484b1019a 0x24400b815f0541 0x70c1bb8b6710b2)) (q (w 0x4dc4888091802a 0x242c06688c7070e 0x1f448980270962 0x31c71380071d92) (w 0x282c03140278002 0x14cc09685991096 0x9c000800700fa 0x31e0bf80cc80c7)))))) (q (q (q (q (q (w 0x2eb4544812b0a45 0x30a066c3b901fa 0x87c0f8840d1772 0x29bc0e6834f14ce) (w 0x20441c983871076 0x3341c980f70282 0xbdc76484b1018e 0x2dc29140c38772)) (q (w 0x253407e8c3913d6 0x26c061884b039e 0x1c03e853300c6 0x2422031c0270002) (w 0x30e44f58523016e 0x5e429a891102e2 0x401380631082 0xe3c2d6872e804f))) (q (q (w 0x26e0e0813e80c7 0x326a05bc1970851 0x25441640c385c6 0x18a04ac1af036e) (w 0x23dc4a489fb15fa 0x342c1a880c306ae 0x16442cb80b7012a 0x2d9c1bf88f480c7)) (q (w 0x2dc0318957010e 0x1b5405e4063802a 0x135c10a882c810f 0x31fc10c40bd899a) (w 0x30e00a86f70982 0x31e0318d7b123d 0x14cc0cb8dd30df9 0x31c37a80630ee6)))) (q (q (q (w 0x1564235852a80c7 0x247c3b9884f0a12 0x18e031884f0b32 0x31e00a85d302d5) (w 0x3582031c0b700c5 0x1afc15d40b7832e 0x45c09b81bf0a56 0x33628485331afa)) (q (w 0x18e0e2806312a9 0x255a07bc5d110c5 0x81c01141039416 0x38c031412b80f2) (w 0x7442008d50827f 0x24440fd87a5105e 0x9ba0a0c56501e2 0x268470b8a6d0926))) (q (q (w 0x248436f8d11051a 0x52e00a80f110d6 0x1b44557803f0c25 0x24644c4864d197e) (w 0x1b7c68882510296 0x54078886b1242 0x52e1328380807f 0x4fc01f82b91242)) (q (w 0xe0201fc0630c76 0x24844a280e501ee 0x24643268d60829f 0xfc2b28b6d1242) (w 0x19343de403f827e 0x53c2b280c71ac2 0xd64536414f802a 0xfc0a7814b1086))))) (q (q (q (q (w 0x37fa01fc13f00c6 0x282c0ec414b9462 0x15840638d610c9a 0x282c4ac414f8aca) (w 0x53c2b286e502bf 0x1cec0a0814a82c3 0x25644e889450c76 0x15940a781611416)) (q (w 0x31c505812c8283 0xfc28b81410222 0x24ca01fc063027e 0x13bc2a1406381ee) (w 0x282c05b40f7802e 0x446063893d0aca 0x1574010833f01ed 0xfc05c803f0222))) (q (q (w 0x1a64032832e81ef 0x14540f2870d04c6 0x19ec2778a170e26 0x31c36f8021002e) (w 0x18a063c015067e 0xe040e283db14ee 0x18e00a891701ca 0xcfc00b84ef00e9)) (q (w 0x8603185650042 0x241c3268a8f1265 0x3f42b285611ac2 0x211c05c80b70172) (w 0x31c05c40638aca 0x840e280630752 0xd22010c03f01ee 0x18e0f1843d0322)))) (q (q (q (w 0x17dc2f884ef0309 0x13c40a1801680eb 0x157c1e140b7892e 0xfc0108939018f) (w 0x70c1cc84888043 0x29b201fc0150eba 0x1542072c9a11b4a 0x10401f40f7826a)) (q (w 0xfe00a875d06ee 0x1052020c01506e5 0x482088c5b70b7a 0x2c342938761174a) (w 0x213c2cc891f1afa 0xddc1e886d30e16 0x1b9c4f98675197e 0x335209ac8d50a66))) (q (q (w 0x1dcc28485e501e2 0x23d209fc533123e 0x506090854b0b12 0x4fc2cc803f109d) (w 0x255409c81351286 0xfe49c802111aa 0x255209ac0211305 0xfc01088d504c2)) (q (w 0x193407288ce807f 0x4d409fc8d71ac2 0x8401f832d0aca 0xfe69c891e8043) (w 0x5a09acbb90471 0x54131408d811a 0x52e00a83988287 0x11720a7c0150991)))))))) (q (q (q (q (q (q (q (w 0x544504161802a 0x5a600a8b3282c7 0x106a0b5c015167d 0x546874171802a) (w 0x5f600a89de82f3 0x34ca0c0c0150479 0x5419b4185802a 0x64600a84c0830f)) (q (w 0x1e0a0c9c01503ad 0x540324197802a 0x6e600a82a280cb 0x8fa0dec0150599) (w 0x5426d41c1802a 0x73e00a84e8839b 0x8c20ebc0151391 0x5401e41e9802a))) (q (q (w 0x5600a809e807b 0x27e2a98111016d 0x2eea005c0630015 0xbfc07a835d06aa) (w 0x18e17180fd1872 0x2c5a05bc13911a9 0x29b40d58943077e 0x15242a586110d92)) (q (w 0x4dc2998d7d0a12 0xffc4a140f58392 0x38a2088c0e50a4e 0xd3c5768153162e) (w 0x3d43d381970d92 0x4dc0e48b890a96 0x23d42998d7d0a12 0x1dcc40f80b70222)))) (q (q (q (w 0x247c6be850911aa 0x255207ac9550a66 0x250c14d834f13e6 0x8407a80b7188a) (w 0x4205bc90f109e 0x4617180f301f2 0xd6406187cf12ad 0xfc061c955109e)) (q (w 0x24e207ac84f016e 0x213c01f80f507f2 0x29b44a1403f816e 0x3b40728942816f) (w 0x4040cd40e5807e 0x247c07e8cd51286 0x235401f884f01ca 0x213a072c9551306))) (q (q (w 0xbc207ac957008e 0x193c17a85b10102 0x13ac63888f88103 0x174c2a780ff0276) (w 0x2240cc86f70ac6 0x24e407280f5007e 0x4ec0c382f48223 0x250c2e9897901fe)) (q (w 0x30c48f80fd19aa 0x1bdc01f8563109e 0x24e407280f50222 0x1b4c07b403f818e) (w 0x2c5c5c488f50d92 0x21645b381930cea 0x250c09b895506ee 0x260c066891f188a))))) (q (q (q (q (w 0x30e48788d5007e 0x33615d85110381 0x2545b380bd0bd5 0xfc061890f0042) (w 0x24e406180e312aa 0x30ec04089428043 0x3c408381d719aa 0x74c4c18137040e)) (q (w 0x842b1803f11aa 0x7dc31d8236812b 0x1b645c4844b1286 0x5745b48cb50d8e) (w 0x1e40a988f900be 0x123c10380950e0e 0x235410f81d3026e 0x842b18983007e))) (q (q (w 0x10601f88d50082 0x41c0eb8a131875 0x6fc09b8475040e 0x2aea04ac563007e) (w 0x109414e40bd8cea 0x2f2061c56309c2 0x25205ec9431106 0x40c1d481990112)) (q (w 0x11d204ac0210082 0x6fc09b854f1baa 0x1041d48563007e 0x1d2010c0950042) (w 0xfc010855f03aa 0x17041c382e48043 0x1062fc8b82807f 0xcb40e28565027d)))) (q (q (q (w 0x145406581e480eb 0x5242938719093e 0x45c196867b0fce 0x214204ac6e30a56) (w 0x45c04a80cb9472 0x184400e852b01e2 0x338c02b80530242 0x159437a85090dc6)) (q (w 0x7b409b81c500ea 0x282c0ec892280a7 0x14c0e280750c9a 0x14c6b0815e80a7) (w 0x14e03a81c50aca 0x7142e98a610339 0x233a029c56500a6 0x7b400b80811a5e))) (q (q (w 0xcb40e28565091e 0x15840af405780a6 0x27440e2805700a6 0x86010856500a6) (w 0x2ea029c6c10a61 0x3b405b405789ea 0x2562d58c0c80eb 0x84496890f12ae)) (q (w 0xdb423e8178816f 0x23544c180b718fe 0x1544aa87730d4a 0x1a9403a8021125a) (w 0x1d6010898312aa 0x1d740bc814b08c1 0x1d41a78773016f 0x8449681c900aa)))))) (q (q (q (q (q (w 0x2e4203ac95511aa 0x35cc48740bb837a 0x255c03a8021125a 0x11c0c0884e81c7) (w 0x1d44aa86a501c6 0x29a03ac02112ae 0x1ec60d40a78216 0x38e02a891e80f7)) (q (w 0x50c47a8343145d 0x5a422a86cd1a9a 0x145c3b9899d0322 0x39623e8c7f0e12) (w 0x392067c4e7019d 0x247c4aa8c7f06da 0x84496807500aa 0x26e041809a80eb))) (q (q (w 0x38c03a84d91271 0xbfa03ac021125a 0x2512072c2fb187a 0x5dc69f40f581da) (w 0x1edc1f840f781e6 0x40e19885e681ff 0x2741a58b07002d 0x251a04ec5691ac6)) (q (w 0x8a088c91301da 0x71403a40438086 0x1d404a8cb88243 0x25609080210ab6) (w 0x4840108a570ab5 0x1b2c37e4095812a 0x251c32686750c2a 0x842ad89591b42)))) (q (q (q (w 0x248c37185710076 0x176c125403b80ea 0x48404a803a8277 0x2561cd80168077) (w 0x4fe2d285a90a19 0x251463f881f0129 0x1d42b886e5085e 0x842ad8da10076)) (q (w 0x167c6f740958242 0xec2d1825f00ea 0x25409084190c82 0x48460680210ab6) (w 0x244201dc0210ab6 0x195457a409581ea 0xcb4248819f00de 0x4420a4c99700ea))) (q (q (w 0x842ad803b14ae 0x28ec10441118242 0x5240888a0b1226 0xec09080750dc6) (w 0x2144756882e8223 0x25d402382c30252 0x24444ac80f51c2e 0x1d437181490222)) (q (w 0x44601d89970242 0x242448887091331 0x1b8c08886e515de 0x48401d899700ea) (w 0x52610f8ac08223 0x2c2c0a4840f04bd 0x265c09081111192 0x8403a803b065a))))) (q (q (q (q (w 0x1d40e5809c8077 0x276010803b068a 0xd1404e818b0171 0x15401080750076) (w 0x210a010c0210ab6 0x248a01dc021004e 0x211203ac021004e 0x232a04ec851009e)) (q (w 0x90c49040b981ce 0x2e605c892e8223 0x4864ac807d125d 0x52601080271241) (w 0x52e46c807d1195 0x576492807d1279 0x57e494807d12a1 0x1f1a09ac21b0269))) (q (q (w 0x36c45b88c5718ba 0x28f413689ea82d3 0x61e0da816882f3 0x62e1ab83e90bf9) (w 0x154c62689730089 0x27e284838f013e 0x64653382d11479 0x24f205cc0b91249)) (q (w 0x48405c807d01ce 0x251c03e892681cf 0x840138902832f 0x241402a89028337) (w 0x23e0478928833b 0x4420cfc01b0249 0xce405c891d009e 0x39e073814a8173)))) (q (q (q (w 0x96c39786b102b5 0x4461c7817f186e 0x2412049c093122d 0x3a4491415b8596) (w 0x6ae03e8913127a 0x13d42f68c7f0191 0x56c02785671262 0x840d5819f0672)) (q (w 0x2a605480228193 0x5c1a7848500fd 0x3b46c580bb128a 0x6c1f280551222) (w 0x244a03fc1c30042 0x211205dc90500fa 0x248a0dec85300fa 0x62c08841c18036))) (q (q (w 0xd140ab892e8387 0x1c0088a3682af 0x461c7814505c6 0x32e07881170195) (w 0x71617d827d05f9 0x23204dc3e50135 0x2362b18137091e 0x299c1de82670321)) (q (w 0x3834237878b1c9e 0x1c2ef84d3027e 0x16942d482e31936 0x4ec2fd8036827f) (w 0xac21d81bb091a 0x38e400385a9027e 0xde20c82e31936 0xac33684d314a9))))))) (q (q (q (q (q (q (w 0x256c7348a5b0a0a 0x235c4888c9b006e 0x145c003894d110a 0xae010804f05c6) (w 0x20ba01bc81311c9 0x4a413e81b10346 0x235c37c8319076e 0x8453382e305fa)) (q (w 0x72c01b80c10277 0x24440658e390832 0x145c44288d712b2 0xd142b58021009e) (w 0x2092015c1390056 0x414498409b8136 0x68452d809a8183 0x14dc06d85fb0d7a))) (q (q (w 0x145c04e829101a6 0xb464d89291262 0x30417182fd14ce 0xac01080bb125e) (w 0x34fc079809681a7 0xbf4533802d01a6 0x24a417180070182 0x25e015892f0042)) (q (w 0x6d40db809b0139 0xd5c5338267077a 0x840158931012e 0x25e01588cb02ae) (w 0x25c04dc3a902dd 0x2ac158402b8056 0xe240bb879d136e 0x4a4098896f004a)))) (q (q (q (w 0x961718c9b000e 0x239451b8ce101ed 0x9414981bf10a2 0x1c142fd80070df2) (w 0x9646b802105c6 0x3384079817712dd 0xa4c4288a3d0252 0xd140e58057006e)) (q (w 0x3d40658705004a 0x1be404788d712b2 0xac2b782e3000e 0xde09c8021009e) (w 0xb8c382800702b1 0x15c0c0809c80af 0x145c465892f0192 0x17ec4b58929085e))) (q (q (w 0xac07681970c6e 0x26c010803705c6 0x43c03b402b806e 0x4ec0a9834f11ca) (w 0x4a41a2856b0396 0x29c402e85ab044a 0x32c1c784191ca6 0xac28b88d71222)) (q (w 0x1fda01bc021009e 0x4e401b40578b56 0xd140e58292806f 0x32c4ba80250252) (w 0x23c2b786f911ae 0x4e4010804f01ea 0x1c5a012c02b006e 0x7842fd86bd0dfe))))) (q (q (q (q (w 0x1c097800301c2 0x5144ba82e30dd2 0x94497802b071e 0x28943cb874d0f16) (w 0x5140e2834f06a2 0xe3c008818b12ea 0x88c49485171196 0x96012802b05c6)) (q (w 0x92015c1b302d1 0x63449140258272 0x69431e8056806f 0xdc010825f033a) (w 0x84012801f0df2 0x7c02a8922806f 0xd0202bc021004a 0xa4c0788a370fba))) (q (q (w 0xb8c37c89750252 0xce40e5842f1376 0x15420f80210826 0x15c01b802504be) (w 0x329439840378272 0x165c7278afd18ae 0x2d451e81550646 0x1c515839d04a6)) (q (w 0x88c0c58929122a 0x24c41c7814505c6 0x84012801f006e 0x94a02bc03702ae) (w 0x245411180570c6e 0x24c41c782e31252 0x84012801f006e 0x97c09c841e803f)))) (q (q (q (w 0x1d2a00fc025003e 0x1e6c14a853717f6 0x3cc1de838904ce 0x35ec0de81b51a7e) (w 0x326c4a880070242 0x299c51e802d05c6 0x14242ac814b10f2 0x8400f853300fa)) (q (w 0x72c21f89c6804b 0x5740d580a3026e 0x28f40788517004a 0x14242ac814b10f2) (w 0x8400f807d0a66 0x42c141881a804b 0x156402f80770106 0x318421d402d803e))) (q (q (w 0x2bb40a983db038e 0x1c6a01bc1370ab2 0x741a78d211bc2 0x46c0538a3d027a) (w 0x1044022803701e2 0x15642a585490d92 0x10bc09b86e90a12 0x71c24f8072803b)) (q (w 0x206c29380a7050a 0x168c63483050a56 0x14242ac802d003a 0x235c6bd883b0dd2) (w 0xf42a4401d803e 0x744638d9318d2 0x7c2848559026e 0x1b3c07d401d91ae)))))) (q (q (q (q (q (w 0x54c23a82bb00ee 0x1be40658851037e 0x14cc00885090ab2 0x8400f89750252) (w 0x60c0c7402d804a 0x14ac08d80a70816 0x1ba42848559085e 0x2b1c00984bc806f)) (q (w 0x1c840f381990206 0xdc0e188410d12 0x7842ff85fb0d7a 0xc06b80e100ee) (w 0x1d343c582ad01aa 0x1141118a250f2e 0xd4401686e91af6 0x28ac09481c512e6))) (q (q (w 0x440c58975028a 0x156428b82e3071e 0x740bf80070a12 0xe00f8533004a) (w 0x3c451e834f0879 0x4e46688d703c6 0x3a44ba8129013d 0x21440ea885c803b)) (q (w 0x3ac074801d0196 0x25d40a281c5069e 0x145c171838f0022 0x7c29985090ab2) (w 0x9400f80030026 0x70c0aa8b008007 0x24841ce80b50446 0x42178533000e)))) (q (q (q (w 0xe3c515818b05c6 0x2bf2009c021003e 0xd442478d19090a 0x1c42181c516ce) (w 0x2d47288a3c803b 0x70c344801d073a 0x421780070446 0x14cc00882e302fe)) (q (w 0x28ac0a289750316 0x4c010801f071e 0x109c16940138006 0x2d9c23a80170226) (w 0x6f409b81bf091e 0x4c49181211a72 0x158c03e85330df2 0xc00f80010112))) (q (q (w 0x168c75940138042 0x73c51e816513a6 0x2d9c23a801701e2 0x158c37c883b037e) (w 0x236417182a911a2 0x123c09b88d700fa 0xc00f80010026 0xf9c031401d8042)) (q (w 0x148c3598051005e 0x166454481790b5a 0x1c00e80fd024e 0x1f446c88d10a66) (w 0xc00988c9003e 0x41c0eb40138042 0x13d423a8207053a 0x8437c885103aa))))) (q (q (q (q (w 0x1f74421401d803e 0x7142788cb2804b 0x960128916805b 0x245c2af81d50059) (w 0x62016c2e31086 0x27ec1f385210926 0x1d2c28182010e02 0x5541298a251c8e)) (q (w 0x1a243128025147a 0x10bc23a811101e2 0x5fc00180070df2 0xb8c1548a870316) (w 0x25d4094838f028a 0x840088013058e 0x80a00cc01f0a66 0x14cc4908911073a))) (q (q (w 0xca012c01f028a 0x80438080b50d46 0xc8c3a587df0a06 0xe7412985fb1c8e) (w 0x51400c8025005a 0xe3c00889750552 0x4c001800705c6 0x4600f853302fe)) (q (w 0x4400cc0c71199 0x263a008c01f0026 0x34e42af81bd03aa 0x44491814b02ba) (w 0x4c001802100fa 0x2122001c01f0a66 0x142414080ed1742 0x2442008c01f0042)))) (q (q (q (w 0x84000848b1af6 0xbd468c4001803e 0x210c48c8b67091e 0x94a009c5631242) (w 0x44009822302fe 0x18f400085630112 0xe3c17180210c6e 0xc00f8533008e)) (q (w 0x7409983288003 0x18f44de893b11e2 0x7c29980210006 0xbd45b3830a8023) (w 0x111431a89d9108e 0x18f44de80890022 0x7c29980210006 0x2c4834011858e))) (q (q (w 0x440ba848b1222 0x84001801f0c7a 0x8469c80928017 0x14cc1648d1a8023) (w 0x7c0088c3901d2 0xf0c483401186b2 0x18f44de800b0022 0x7c29980210002)) (q (w 0x3f40b940018006 0x18d45b3883b0b32 0x18dc037867505c6 0x22417a80170c7a) (w 0x1ac06181df0ac6 0x2332005c01f0042 0xbd400b800b09e2 0x1ac2b180890186))))))))) (q (q (q (q (q (q (q (w 0x7c00088d703be 0x6f2000c0030042 0x14cc0908d3716ce 0x5c1718021003e) (w 0x22449182f50186 0x12d40ee80ed0ac6 0x14cc00180010296 0x4e4010801f00fa)) (q (w 0x211c13088508003 0x840fa80008007 0x37fc02280f48017 0x1b242e580f1002e) (w 0x450c89d300f2 0x123c00581c90ac6 0x2512008c50905c6 0x2e7c009c0011a5e))) (q (q (w 0x460768011014e 0x274c0d481670045 0x1afc36585cb0c32 0x193c1c3808d002e) (w 0x40098e270102 0x4dc2b1802100fa 0x76247800b0392 0x20433a83d10119)) (q (w 0x158c010807d0002 0x2d9c42c8016803f 0x163a012c48f0016 0x212462487411d92) (w 0x1c10f8d2f1232 0x7c012802d8002 0x6e40d4401f8a66 0x18644e9802302ce)))) (q (q (q (w 0x5c35f86cb0b96 0x4040864f011a 0x4dc2b1802100fa 0x96247800b0392) (w 0x46008801f0039 0x940088d2f1265 0x4600587b30002 0x44010863f0001)) (q (w 0xe1c12c82e48023 0x40098e270dda 0x2c0e481370022 0x252c05b401d8a12) (w 0x7437481c90a56 0x389a00ec00b0a12 0x40a4893b007e 0x2c0e481370022))) (q (q (w 0x7c413b8134803f 0x299c07880f301f2 0xc141e3834f147a 0x66c016803b0326) (w 0x441d48533000e 0x87c313800b05c6 0x40108e27070e 0x64c5498c38804b)) (q (w 0x9449989170006 0xe4c17280910b46 0x447138d2f070e 0x9840e4813714de) (w 0x2c000801d003e 0x440a4893a803f 0x3fa012c5590abe 0x18743cb80bf083a))))) (q (q (q (q (w 0x299c07980f903e2 0xf1c01d834f147a 0xe1c1c981930122 0x389c697891b1232) (w 0x1c0cd80271a7a 0x453780110a66 0x2c0e481370042 0xf1c0808002804f)) (q (w 0x24cc1c381930122 0x26f448b8c451c4e 0x157c2ac8025004e 0x14cc09b81c9003e) (w 0x72001c0010016 0xc07380750ab2 0x4400583a90a66 0x431f802100fa))) (q (q (w 0x34bc19d40038042 0xc01080010026 0x27ac07285ae8023 0x14fc4db800514ce) (w 0x23c0038b8d0b56 0x29bc17180210006 0xd3c05b40058002 0xac09a40138392)) (q (w 0x389c05f83930f36 0x3cc07c81f11a7a 0x24140098a3d14ce 0x2114030833b01da) (w 0x29bc0478007030a 0xea4002892f0dd2 0xc01080010a2e 0x413c807e8027)))) (q (q (q (w 0x45c497801312b2 0x760108003013a 0xc49782790001 0x741e5809512b2) (w 0x4c0478001125e 0x7600180210016 0x4c00e804f02dd 0x2c1d480210006)) (q (w 0x4c0ed83448027 0x2005c0030016 0x8400d81251416 0x30e442240138006) (w 0xe1c1e3834f06ee 0x107c0e481931c4e 0x245412f80010026 0x4600580110006))) (q (q (w 0x440048a0b0009 0x6c000825f024a 0x84001800b068a 0x97c50580b8800b) (w 0x1416b85d90002 0xc010800b0036 0x14a43f68a108007 0x2e2c985e6800b)) (q (w 0x4010863f0005 0x2ca001c2a50003 0x162008c38f043e 0x428740138002) (w 0xaf41198742803b 0x37c09785870eda 0x291c18e841d05d2 0x62410f8e590d16)))))) (q (q (q (q (q (w 0x7e1c78649000e 0x56c0a68755011e 0x13c15280ed0a2e 0x86000801d001a) (w 0x13c0108c051261 0x86000801d001a 0x96000837d1a9d 0x4012837d001d)) (q (w 0x4c6028956801f 0x1312013c55b0826 0x14c2c281cd001e 0x15ac00285291422) (w 0x408e8027068a 0x1458188d4800b 0x534006801d0042 0x1b6c10940058002))) (q (q (w 0x4091837d0996 0x48c0298024801f 0x18fc63c40218002 0x246c00f8902804f) (w 0x2a5c187402b9246 0xbe000800c805b 0x232019c5630021 0xde43285b10d96)) (q (w 0x9c16182f31061 0xcc01b81ef0612 0x43409540338002 0x4dc2b18115037e) (w 0x14015403b8002 0x4bc3ba87c28057 0x188c1758bd10846 0x3964523831d0d12)))) (q (q (q (w 0xe3c10f8189003e 0x21c187403d82fe 0x11608a837d007f 0x11e0da81871861) (w 0x5f40d680af0555 0x41be8115038e 0x15e31f803c80a7 0x1426180450259)) (q (w 0x130c02240598002 0x186a022c0010cea 0x2dbc1ed84310082 0x32b42f584a902f6) (w 0x1640228853036a 0x19244a886750986 0x14a020c0010176 0x1340f5812d1576))) (q (q (w 0xc402f80670e96 0xc0c013804b046e 0x284418804103de 0x1433a84c3043e) (w 0x405d864912a2 0x1c019802b00ae 0x153407781d68057 0x1b5c1fe8ba50282)) (q (w 0x21942d882bf0d96 0x20b2018c0010ac6 0x2aec0b140338a82 0x21427c82f508b2) (w 0x193c2b186750986 0xc418180330002 0xb2018c00112ae 0x4261811506fa))))) (q (q (q (q (w 0xce023884e805b 0x243c10f8949005a 0x3340a880d0805b 0xb3c05886c909ce) (w 0x6b40b5871b002e 0x130c2ff80bd03a2 0xc0c184820b0cea 0x1c016820d174a)) (q (w 0x255c1c78ad9105a 0xc448780330002 0xbc015894912ae 0x32015c003000e) (w 0xae000802b002a 0xda415a81ef004d 0x65455d814301ba 0x53c33a84c3022a))) (q (q (w 0x71c04284f90556 0x1214657402d8002 0x315c105820d056a 0x6d461880350776) (w 0xb41a081470b32 0xaac0178675029e 0xe3c327808509f2 0x24c42a08825038e)) (q (w 0x176400189290036 0x1c4968005122a 0x2412016c0010056 0x6c498802d003e) (w 0x14015892d1252 0x44fa402b8006 0x40a6814a805b 0x8c0b380ee8063)))) (q (q (q (w 0xbd400b8c6913a6 0x7bc106823700be 0x18fc10f848f006e 0xbc000814d0ac6) (w 0x1a4029881a8047 0x7bc10f823700be 0x21c08a8abb061e 0x130c2cc82871076)) (q (w 0x231c00288c90cea 0xfa019c001029a 0xa1c33a80358986 0x40a6883b022a) (w 0x31403381fc806f 0x410f804b046e 0x14464803703de 0xcc0a688d1118e))) (q (q (w 0x1c8c18b40378002 0x31201fc6b51d36 0x3c408c81090086 0x401a40418002) (w 0x206c0e38964806b 0x40a684cd09ae 0x5c2c687128087 0x19405680cf034e)) (q (w 0x17ac0d781b31036 0x40b6814d0086 0x1c40a882888087 0x206c0e380458556) (w 0x53446384cd09ae 0x112023c001026e 0x6bc0d9881b09e6 0x10c23880470bd6))))))) (q (q (q (q (q (q (w 0x409b814d118e 0xacc03882268087 0x206c03280ad0556 0xe1c0d78687099a) (w 0x2ae439485e3060a 0x53410f803f1c76 0x10a01fc0010c92 0x53c1b5803f0b46)) (q (w 0x19d4261803506f6 0x192401983b90082 0x53446488c711a2 0x178a01ac001000a) (w 0xc7413f8727086e 0x1d0c3b6812f0d2a 0x8dc0628067009a 0xee4324821f0096))) (q (q (w 0xee401b803503de 0x231c46886490066 0x8c017814d1192 0x1c00280310006) (w 0x53446540238002 0x8e01580230002 0xac011814d11a9 0x67c00640238002)) (q (w 0x14299800314ae 0x38a015c0010046 0xae0158023000a 0x140a680551191) (w 0x8e01580230002 0xae00080051485 0x42011c0130045 0x240c0d280390abe)))) (q (q (q (w 0x624343800d058a 0x8c48b81c10006 0x4002814d1192 0x16002802b123e) (w 0x462006c0010211 0x4177402b8002 0xce000837c8063 0x283201ac00113e1)) (q (w 0x452140378002 0xfe000810c8073 0x138a020c00109bd 0x40b040438002) (w 0x11e00084ec808b 0x120a025c00102e1 0x42b9404d8002 0x166000811480af))) (q (q (w 0x84a02ec0010299 0x400a405f8002 0x6000811e802b 0x50a008c0111271) (w 0xa9c018800d00ae 0x11a416283291352 0x4600985630022 0x24d449c801f120d)) (q (w 0x55c0098011018e 0xbc011800500aa 0x1740ab80190006 0x4600280550046) (w 0x55c00a80c71279 0x14017802300aa 0x29406c40058022 0xfc008c05902a6))))) (q (q (q (q (w 0x70448f4015826e 0x7e0ae89388033 0x8e496801b1261 0x2464018c6450079) (w 0x15e00e8003000a 0x15e02b801d123d 0x156c4938031006d 0x232a01bc057000a)) (q (w 0xde01b88c9003a 0x11e0028033008d 0x4dc01f80590255 0xf400140578ac6) (w 0xf431f8002807b 0x1662cb884c807b 0x344189800d0151 0x71c04282f309f2))) (q (q (w 0xeec2a082b5105a 0x24e409b8563071e 0x15c42740618006 0x24e403081af036a) (w 0x14e5b3805280af 0x186017803f00f6 0x2eba031c541105a 0x112453f81f31b62)) (q (w 0x179c2d6859907c2 0x28ac031884f0b32 0xc4a1838f000e 0x1844274063800a) (w 0x15044168063036a 0x191c00140618006 0x243c002894300c2 0xf449c803700ae)))) (q (q (q (w 0x544029802e807b 0x1e9440d801100a7 0xec01f88c71522 0xb432281bf026e) (w 0xdc46a88cd119e 0x2c4a008c005007a 0x34015852303ae 0x206c179808501e2)) (q (w 0x179c2f181b3099a 0x2e12006c5630b32 0x342d185490822 0x1409b88cf0ac6) (w 0x110c1178446801b 0x7e43008051182a 0x112453583b904e2 0x344638a9103fe))) (q (q (w 0x20ec2cc802d0c8a 0x234446780070022 0xdc01e88d5119a 0xc4493400d800a) (w 0x24b44658003000a 0x36009805d001a 0x107a008c21f0b15 0x342d5853307da)) (q (w 0xb633e82108057 0x1468e8021001e 0x1a241ad800a801f 0x445f78d0b0d16) (w 0x213c0da838f0c76 0x250c4a4856f001e 0x4016400b800a 0x1b4c36d802500be)))))) (q (q (q (q (q (w 0x60028033008e 0x182c36d81ef00bd 0x1c6c1ed8671009a 0x3e37f86b1074e) (w 0x3a000c1bf0001 0x6d4323838f17fe 0x243c000884f13aa 0x250c02085ab0016)) (q (w 0x340278055006a 0xbc02788d5000a 0x60068003000e 0x4299802b04bd) (w 0x602e8013001a 0x6000805b0019 0x42ec8157018e 0x176405c802e800f))) (q (q (w 0x113c003400b8a66 0x2c000400d8006 0x1a92005c00d000e 0xbc299800117c6) (w 0x6009800b000e 0x7a400b85cd0095 0x6f2003cc7f0086 0x1c017400b8076)) (q (w 0x401c8018800f 0x400e85ee801b 0x3c0098956801f 0x34003c0070002) (w 0x1d5c036808a801b 0x12421187c30f82 0x320c5c28c470052 0x57c10f802704d6)))) (q (q (q (w 0x140008003032e 0x1914004800a801f 0x340018001128e 0xb0c007400b800a) (w 0x30c402c87d5098e 0x19140048599036a 0x2c001800d085e 0x14000894712a2)) (q (w 0x3e0e880148017 0x2d243d280531061 0x2c48989470c8a 0xc006800111b2) (w 0x1e94418800f000a 0x2c4898b490c8a 0x14000894711b2 0x262007c003001a))) (q (q (w 0x6f465681b51b62 0x244c47f8951001e 0x23640058b4916de 0x44a386450012) (w 0x7c0028003001a 0x251c32280090046 0x4003800d12ae 0x8a005c0050006)) (q (w 0x251c3228009018e 0x34001800112ae 0x60058005000e 0x400d804512a9) (w 0x400d892d000e 0x4c0068055000e 0xba 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z906,Z1756,Z2548⟩,⟨⟨(R u76 Z182 76),Z4011,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1108 85),(R u101 Z1901 101),Z2796⟩,⟨⟨(R Z480 u12 12),Z4102,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨Z690,Z1547,(R u37 Z2284 37),Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u51 Z946 51),(R u51 Z1785 51),(R u51 Z2604 51)⟩,⟨⟨(R Z294 u69 69),Z4029,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1154 u151 151),(R u101 Z1941 101),(R u120 Z2892 120)⟩,⟨⟨Z503,(R Z4122 u62 62),Z503,Z503⟩,(R u92 (R u76 Z1432 76) 92),(R (R Z2142 u58 58) u170 170),Z3225⟩,⟨(R u79 Z765 79),(R u79 Z1589 79),(R Z2354 u62 62),Z3546⟩⟩,⟨⟨⟨Z87,Z3949,Z87,Z87⟩,(R u92 Z1033 92),(R (R Z1843 u44 44) u164 164),(R u51 Z2657 51)⟩,⟨⟨(R Z376 u136 136),Z4049,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1196,(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4143,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u85 Z1478 85),Z2201,Z3318⟩,⟨(R u79 Z805 79),(R u92 Z1637 92),(R u79 Z2415 79),Z3649⟩⟩,⟨⟨⟨Z147,Z3989,Z147,Z147⟩,(R u85 Z1073 85),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z421 1),Z4082,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u120 Z2043 120),(R u121 Z2974 121)⟩,⟨(R u79 Z648 79),(R Z1525 u62 62),Z2257,Z3385⟩,⟨(R u21 (R u1 Z842 1) 21),Z1726,Z2450,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,Z1760,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u76 Z187 76),Z4015,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1112 85),(R u37 Z1907 37),(R u51 Z2823 51)⟩,⟨⟨(R u76 Z488 76),Z4106,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1328 92),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨(R Z695 u142 142),(R u27 Z1554 27),(R u101 Z2317 101),Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z988 u91 91) u115 115),Z1809,(R u51 Z2613 51)⟩,⟨⟨(R u79 Z331 79),Z4035,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u120 Z2908 120)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,(R u92 (R u76 Z1437 76) 92),(R Z2165 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z773 79),Z1606,Z2387,Z3602⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3953,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1048 21),Z1849,Z2667⟩,⟨⟨Z400,Z4068,Z400,Z400⟩,Z1214,(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4156,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u85 Z1490 85),Z2218,Z3323⟩,⟨(R u79 (R u76 Z809 76) 79),Z1659,Z2420,Z3665⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R u21 Z1078 21),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2048,(R u121 Z2978 121)⟩,⟨(R u79 Z660 79),Z1532,Z2261,Z3418⟩,⟨(R u85 (R u65 Z868 65) 85),Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,Z1765,Z2586⟩,⟨⟨(R Z272 u5 5),Z4020,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1912 37),(R u120 Z2840 120)⟩,⟨⟨Z495,(R Z4112 u62 62),Z495,Z495⟩,(R u27 Z1353 27),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z709,Z1562,Z2330,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,Z1819,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z336,Z4039,Z336,Z336⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4132,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u92 (R Z1442 u91 91) 92),(R Z2169 u110 110),(R (R Z3237 u59 59) u191 191)⟩,⟨Z791,Z1620,Z2399,Z3611⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3959 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1865,(R u120 Z2686 120)⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,Z1220,Z2020,(R u121 Z2939 121)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4160,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1501,Z2222,Z3328⟩,⟨(R u76 Z814 76),(R u37 (R u1 Z1678 1) 37),(R u79 Z2426 79),Z3689⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3998,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2753⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,(R u121 Z1280 121),Z2052,(R u121 Z2982 121)⟩,⟨Z676,Z1539,(R u76 Z2265 76),Z3427⟩,⟨Z894,Z1737,(R (R Z2484 u110 110) u128 128),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z941 27),(R u51 Z1773 51),Z2591⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R Z2858 u115 115)⟩,⟨⟨(R u76 Z499 76),Z4116,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2135,(R (R Z3208 u110 110) u128 128)⟩,⟨(R Z721 u110 110),(R u79 Z1582 79),Z2342,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1014 u28 28) u148 148),Z1831,(R u51 Z2650 51)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1188,(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z547 76),Z4138,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1461 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3261 u128 128)⟩,⟨(R (R Z798 u12 12) u15 15),(R (R Z1630 u64 64) u160 160),Z2411,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),Z1869,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z414 1),Z4078,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1226 120),(R Z2032 u56 56),(R u121 Z2943 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4167 u62 62),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1512,(R u76 Z2253 76),Z3372⟩,⟨(R u76 Z821 76),(R u101 (R u65 Z1704 65) 101),Z2435,Z3742⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4002,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1104 85),(R u101 Z1894 101),(R u120 Z2792 120)⟩,⟨⟨Z476,Z4098,Z476,Z476⟩,Z1305,(R u120 Z2056 120),Z3052⟩,⟨Z683,Z1543,Z2270,Z3445⟩,⟨Z899,Z1752,Z2488,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,Z908,Z1757,Z2551⟩,⟨⟨(R u76 Z184 76),Z4012,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨(R Z481 u12 12),Z4103,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 Z1325 92),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨Z691,Z1548,(R u37 Z2287 37),Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u51 (R u27 Z954 27) 51),Z1787,(R u51 Z2606 51)⟩,⟨⟨(R Z296 u69 69),Z4031,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R Z1957 u110 110),(R u120 Z2904 120)⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,(R u92 Z1433 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3226⟩,⟨(R u79 Z766 79),(R u79 Z1595 79),Z2382,Z3547⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1038,(R (R Z1844 u44 44) u164 164),Z2661⟩,⟨⟨(R Z377 u136 136),Z4065,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1199,(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4145,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u85 Z1481 85),Z2204,Z3319⟩,⟨(R u79 Z806 79),(R u92 Z1643 92),Z2416,Z3651⟩⟩,⟨⟨⟨Z151,Z3991,Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z429 u137 137),Z4083,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 (R u27 Z1239 27) 57),(R u120 Z2045 120),(R u121 Z2975 121)⟩,⟨Z654,Z1527,(R u76 Z2258 76),Z3412⟩,⟨(R u21 (R u1 Z847 1) 21),Z1727,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3870,(R u1 Z10 1),(R u1 Z10 1)⟩,Z927,Z1761,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z190,Z4016,Z190,Z190⟩,Z1128,(R u37 Z1908 37),(R u51 Z2824 51)⟩,⟨⟨(R u76 Z489 76),Z4108,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1330 92),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨Z700,Z1557,(R u101 Z2320 101),Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R Z1814 u115 115),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z332,Z4036,Z332,Z332⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u27 Z528 27),Z4128,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u92 Z1438 92),(R Z2166 u110 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z775 79),Z1608,Z2388,Z3603⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),Z1852,(R Z2673 u56 56)⟩,⟨⟨Z401,Z4069,Z401,Z401⟩,(R u120 Z1215 120),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4157,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u85 Z1493 85),Z2219,Z3325⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R u1 Z1666 1) 37),(R u79 Z2421 79),Z3666⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3995,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1080 21),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z449 65),Z4087,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u120 Z2049 120),(R u121 Z2979 121)⟩,⟨(R Z669 u69 69),Z1533,(R u76 Z2262 76),Z3420⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z933,Z1770,Z2588⟩,⟨⟨Z284,Z4021,Z284,Z284⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z496 76),Z4113,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u27 Z1355 27),(R u121 Z2109 121),(R (R Z3205 u110 110) u128 128)⟩,⟨Z718,(R u27 Z1566 27),Z2333,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3941,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,Z1821,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1180,(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z542 76),Z4133,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1449 21),Z2170,(R Z3258 u128 128)⟩,⟨Z792,(R (R Z1627 u28 28) u160 160),(R Z2406 u15 15),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),Z1866,Z2689⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,(R u120 Z1221 120),Z2022,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z613 76),Z4161,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1503,Z2250,Z3351⟩,⟨(R u76 Z815 76),(R u101 (R u65 Z1692 65) 101),(R u79 Z2427 79),Z3690⟩⟩,⟨⟨⟨Z173,Z3999,Z173,Z173⟩,(R u21 Z1084 21),(R u101 Z1890 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z465,Z4093,Z465,Z465⟩,(R Z1282 u91 91),(R u120 Z2053 120),(R u121 Z3026 121)⟩,⟨Z677,Z1540,(R u76 Z2267 76),Z3428⟩,⟨Z896,Z1749,(R (R Z2485 u110 110) u128 128),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u51 Z943 51),Z1774,Z2592⟩,⟨⟨Z290,Z4025,Z290,Z290⟩,(R u21 Z1143 21),(R u101 Z1935 101),(R u120 Z2886 120)⟩,⟨⟨(R u76 Z500 76),Z4118,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3209 u110 110)⟩,⟨(R Z723 u110 110),Z1583,Z2344,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R u51 Z2651 51)⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,Z1190,(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z551 79),(R Z4139 u62 62),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1462 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3262 u128 128)⟩,⟨(R (R Z799 u12 12) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z1870,Z2693⟩,⟨⟨(R u1 Z415 1),Z4079,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1227 120),(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1514,Z2254,Z3375⟩,⟨(R u76 Z822 76),Z1712,Z2437,Z3745⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4006,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1105 85),(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨Z477,(R Z4099 u62 62),Z477,Z477⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2057 120),(R u92 Z3088 92)⟩,⟨Z684,Z1544,Z2276,Z3446⟩,⟨Z901,Z1753,(R u57 (R u51 Z2490 51) 57),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3865,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,Z1758,Z2557⟩,⟨⟨(R u76 Z185 76),(R Z4013 u62 62),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1110 85),Z1905,Z2798⟩,⟨⟨(R Z483 u12 12),Z4104,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u92 Z1326 92),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨(R Z692 u142 142),Z1550,(R u37 Z2290 37),Z3471⟩⟩,⟨⟨⟨Z35,Z3908,Z35,Z35⟩,(R u51 (R u27 Z956 27) 51),Z1796,(R u51 Z2607 51)⟩,⟨⟨(R Z298 u69 69),(R Z4032 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z1958,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z505,Z4124,Z505,Z505⟩,(R u92 (R u76 Z1434 76) 92),Z2152,Z3227⟩,⟨(R u79 Z771 79),(R u79 Z1599 79),Z2383,Z3598⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3951,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),Z1847,Z2662⟩,⟨⟨(R Z379 u136 136),Z4066,(R Z379 u136 136),(R Z379 u136 136)⟩,(R Z1205 u56 56),(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4146 u62 62),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u85 Z1482 85),Z2213,Z3321⟩,⟨(R u79 Z807 79),(R u92 Z1649 92),(R u79 Z2417 79),Z3661⟩⟩,⟨⟨⟨Z153,Z3992,Z153,Z153⟩,Z1076,(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),Z2046,(R u121 Z2976 121)⟩,⟨(R u79 Z656 79),Z1529,(R u76 Z2259 76),Z3415⟩,⟨(R u21 (R u1 Z849 1) 21),Z1728,(R (R Z2457 u44 44) u176 176),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3871,(R u1 Z11 1),(R u1 Z11 1)⟩,Z929,Z1762,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z261,Z4017,Z261,Z261⟩,Z1129,(R u37 Z1910 37),Z2826⟩,⟨⟨Z491,Z4109,Z491,Z491⟩,Z1331,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨Z705,(R u27 Z1558 27),(R u101 Z2322 101),Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R Z1817 u115 115),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u79 Z334 79),Z4037,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u27 Z532 27),Z4130,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u92 (R u76 Z1439 76) 92),Z2167,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z776 79),Z1609,Z2390,Z3604⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3956,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),Z1855,(R u120 Z2684 120)⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,(R u120 Z1217 120),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4158 u62 62),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1496,Z2220,Z3326⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1672 1) 37),(R u79 Z2424 79),Z3668⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3996,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1081 21),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2050,(R u121 Z2980 121)⟩,⟨Z671,Z1536,Z2263,Z3424⟩,⟨(R u85 (R u65 Z875 65) 85),Z1734,(R (R Z2482 u110 110) u128 128),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z934,(R u51 Z1771 51),Z2589⟩,⟨⟨Z287,Z4022,Z287,Z287⟩,(R u21 Z1140 21),(R u37 Z1914 37),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z497 76),Z4114,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u27 Z1358 27),Z2112,(R Z3206 u128 128)⟩,⟨(R Z719 u110 110),(R u27 Z1571 27),Z2336,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3942,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1011 u28 28) u148 148),Z1822,Z2647⟩,⟨⟨(R u79 Z344 79),Z4041,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1182,(R u37 Z1973 37),(R u57 Z2925 57)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4135,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u21 Z1452 21),Z2183,(R Z3259 u128 128)⟩,⟨Z793,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2408 u15 15),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3981,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),Z1867,(R u120 Z2690 120)⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,(R u120 Z1223 120),Z2026,(R u121 Z2941 121)⟩,⟨⟨Z618,(R Z4165 u62 62),Z618,Z618⟩,Z1506,Z2251,Z3352⟩,⟨(R u76 Z816 76),(R u101 (R u65 Z1698 65) 101),(R u79 Z2428 79),Z3694⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u21 Z1085 21),(R u101 Z1891 101),(R u120 Z2790 120)⟩,⟨⟨Z466,Z4094,Z466,Z466⟩,Z1288,(R u120 Z2054 120),(R u121 Z3028 121)⟩,⟨Z678,Z1541,(R u76 Z2268 76),Z3430⟩,⟨Z897,Z1750,(R Z2486 u128 128),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z944 27),(R u51 Z1775 51),Z2593⟩,⟨⟨Z291,Z4026,Z291,Z291⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z501 76),Z4119,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3210 u110 110) u128 128)⟩,⟨(R u79 Z753 79),(R u79 Z1587 79),Z2347,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1026 92),(R (R Z1840 u44 44) u164 164),(R u51 Z2655 51)⟩,⟨⟨Z370,Z4047,Z370,Z370⟩,Z1193,(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z556 79),Z4140,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1470 u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263⟩,⟨(R (R Z800 u12 12) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2413,Z3641⟩⟩,⟨⟨⟨Z139,Z3987,Z139,Z139⟩,(R u85 Z1068 85),(R u37 Z1873 37),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1228 120),(R Z2035 u56 56),(R u121 Z2945 121)⟩,⟨(R u79 Z645 79),Z1517,Z2255,Z3378⟩,⟨Z830,Z1723,Z2439,Z3746⟩⟩,⟨⟨⟨Z180,Z4007,Z180,Z180⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z478,(R Z4100 u62 62),Z478,Z478⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2064,(R Z3099 u128 128)⟩,⟨Z687,Z1545,(R u37 Z2278 37),Z3447⟩,⟨Z903,Z1754,(R Z2537 u115 115),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,Z922,Z1759,Z2560⟩,⟨⟨Z186,(R Z4014 u62 62),Z186,Z186⟩,(R u85 Z1111 85),(R u37 Z1906 37),Z2806⟩,⟨⟨(R u76 Z486 76),Z4105,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 Z1327 92),(R u57 Z2080 57),(R Z3129 u62 62)⟩,⟨(R Z693 u142 142),Z1553,(R Z2299 u173 173),Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z986 u91 91) u115 115),Z1800,(R u51 Z2610 51)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4033,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z510,Z4125,Z510,Z510⟩,(R u92 (R u76 Z1436 76) 92),(R Z2164 u110 110),Z3231⟩,⟨(R u79 Z772 79),(R Z1601 u91 91),Z2385,Z3601⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),Z1848,Z2663⟩,⟨⟨Z380,Z4067,Z380,Z380⟩,(R Z1206 u56 56),(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4147,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u85 Z1487 85),Z2217,Z3322⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1656 u128 128),(R u79 Z2418 79),Z3663⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4085,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u121 Z2977 121)⟩,⟨(R u79 Z657 79),Z1530,Z2260,Z3417⟩,⟨(R u85 (R u65 Z862 65) 85),Z1729,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3872,(R u1 Z16 1),(R u1 Z16 1)⟩,Z930,Z1763,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z270 u5 5),Z4019,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u37 Z1911 37),(R Z2830 u56 56)⟩,⟨⟨Z492,Z4111,Z492,Z492⟩,Z1339,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z708,(R u27 Z1560 27),(R Z2325 u110 110),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3916 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1818,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u79 Z335 79),Z4038,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4131 u62 62),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2168 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1614,Z2394,Z3609⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1857,(R u120 Z2685 120)⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,(R u120 Z1218 120),Z2016,(R u121 Z2938 121)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4159 u62 62),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1500,Z2221,Z3327⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1677 1) 37),Z2425,Z3670⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3997,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1082 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,(R u121 Z1271 121),(R u120 Z2051 120),(R u121 Z2981 121)⟩,⟨Z672,Z1537,(R u76 Z2264 76),Z3425⟩,⟨Z883,Z1735,(R Z2483 u110 110),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,Z1772,Z2590⟩,⟨⟨Z288,Z4023,Z288,Z288⟩,(R u21 Z1141 21),(R u101 Z1932 101),Z2852⟩,⟨⟨(R u76 Z498 76),Z4115,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2117,(R (R Z3207 u110 110) u128 128)⟩,⟨(R Z720 u110 110),(R Z1577 u15 15),Z2340,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1013 u28 28) u148 148),Z1825,(R u51 Z2649 51)⟩,⟨⟨(R u79 Z346 79),Z4042,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1187,(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4136,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u21 Z1456 21),Z2188,(R Z3260 u128 128)⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2409,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),Z1868,(R u120 Z2691 120)⟩,⟨⟨(R u1 Z408 1),(R Z4077 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1224 120),Z2029,(R u121 Z2942 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4166,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1511,Z2252,Z3359⟩,⟨(R u76 Z820 76),(R u101 (R u65 Z1703 65) 101),Z2429,Z3696⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4001,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1103 85),(R u101 Z1892 101),(R u120 Z2791 120)⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,Z1296,Z2055,(R u121 Z3037 121)⟩,⟨Z681,Z1542,(R u76 Z2269 76),Z3441⟩,⟨Z898,Z1751,(R (R Z2487 u110 110) u128 128),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u51 (R u27 Z945 27) 51),(R u51 Z1782 51),(R u51 Z2600 51)⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,(R u21 Z1145 21),(R u101 Z1938 101),(R u120 Z2889 120)⟩,⟨⟨Z502,Z4121,Z502,Z502⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u79 Z764 79),Z1588,(R Z2353 u62 62),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1030 92),(R (R Z1842 u44 44) u164 164),(R u51 Z2656 51)⟩,⟨⟨(R Z375 u136 136),(R Z4048 u62 62),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1194,(R u101 Z1988 101),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z593 76),Z4142,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u85 Z1475 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u79 (R u76 Z804 76) 79),(R u92 Z1633 92),Z2414,Z3644⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,(R u85 Z1069 85),(R u37 Z1874 37),Z2700⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1229,Z2042,(R u121 Z2973 121)⟩,⟨(R u79 Z647 79),(R Z1524 u62 62),(R u76 Z2256 76),Z3384⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,Z2444,Z3747⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4008,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1107 85),(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z479,Z4101,Z479,Z479⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z3105⟩,⟨Z689,Z1546,(R u37 Z2281 37),Z3449⟩,⟨Z904,Z1755,Z2541,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
