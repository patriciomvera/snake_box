import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (lf 7315234853) (lf 16040730831) (lf 9445818463007429755056)) (node (node (lf 110511187435657) (lf 15302156388) (lf 110511187435657) (lf 110511187435657)) (lf 3959857203) (lf 15101141145) (lf 141304224768189)) (node (node (lf 12416458905) (lf 1925315) (lf 12416458905) (lf 12416458905)) (lf 106115557187765) (lf 1876069) (lf 3309863)) (node (lf 125906229436549) (lf 98530627489893313900199942) (lf 1925347) (lf 3293521))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (lf 11142328842871013425166) (lf 62127843385361) (lf 2056419)) (node (node (lf 26939175854089) (lf 109962437656616) (lf 26939175854089) (lf 26939175854089)) (lf 101716973740197) (lf 1810525) (lf 141304224751841)) (node (node (lf 6375612443) (lf 123159664394326) (lf 6375612443) (lf 6375612443)) (lf 12819316910) (lf 1892455) (lf 3244337)) (node (lf 127004935774343) (lf 1477224663142137864) (lf 132507057823949) (lf 3375457))) (node (node (node (lf 4764803079) (lf 1335448) (lf 4764803079) (lf 4764803079)) (lf 62125695672361) (lf 712787) (lf 2039929)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 136902151184565) (lf 1826911) (lf 3219847)) (node (node (lf 15100813457) (lf 15772450916) (lf 15100813457) (lf 15100813457)) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 3178813)) (node (lf 101716705222823) (lf 1794243) (lf 7584210991) (lf 3539301))) (node (node (node (lf 40133315338247) (lf 11274616867) (lf 40133315338247) (lf 40133315338247)) (lf 97318390276241) (lf 52232641372183) (lf 1007675)) (node (node (lf 99516071190661) (lf 131954281152576) (lf 99516071190661) (lf 99516071190661)) (lf 16845873339) (lf 1843297) (lf 3358995)) (node (node (lf 55528357437477) (lf 138554572243056) (lf 55528357437477) (lf 55528357437477)) (lf 4899512325) (lf 128108474212521) (lf 3375433)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 62129722499121) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 13893165199) (lf 811091)) (node (node (lf 1155085) (lf 1335403) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 123159665246360) (lf 9445872513900345131196)) (node (node (lf 1270064576834265106) (lf 16644595832) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100906021045) (lf 59930162274341) (lf 3424553)) (node (lf 1368103) (lf 127008023109831) (lf 62129722662989) (lf 3473749))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 101553901350691461298487312) (lf 1859763)) (node (node (lf 82209907429036952849072140) (lf 126455112319016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9002857885867424759972) (lf 6510321741) (lf 141304224555201)) (node (node (lf 1288081172622163990) (lf 15772336214) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 175926223011872) (lf 1612349146651181126) (lf 3473717)) (node (lf 1384489) (lf 15638012101) (lf 139104127590605) (lf 3490145))) (node (node (node (lf 4765048839) (lf 1245251) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 14698602707) (lf 3080313)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 106115288604825) (lf 6510338135) (lf 3326211)) (node (node (lf 123708011454617) (lf 15435915366) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 128108608659625) (lf 3375425)) (node (lf 128104984289417) (lf 5436448837) (lf 110620845065368920025317422) (lf 3457383))) (node (node (node (lf 9740061023700435124228) (lf 12885426211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030833297) (lf 12617996332616565440534) (lf 16846119099)) (node (node (lf 5838659603) (lf 13423370312) (lf 5838659603) (lf 5838659603)) (lf 16845856923) (lf 53332555735073) (lf 3244315)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 136904835670185) (lf 3490121)) (node (lf 1925293) (lf 1695823) (lf 1657386792527724592) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 53331750412361) (lf 2023669)) (node (node (lf 918828891648401540) (lf 16643981347) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 6241869907) (lf 9445872510601273245884)) (node (node (lf 119859250946194) (lf 123158724870216) (lf 119859250946194) (lf 119859250946194)) (lf 139101174472885) (lf 1603340847750348836) (lf 3162411)) (node (lf 6912548903) (lf 1646665) (lf 62129722466349) (lf 3408215))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 132505178595473) (lf 16712114405)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424645268) (lf 12839492374438441861196) (lf 141303419248833)) (node (node (lf 4362346513) (lf 125359358771296) (lf 4362346513) (lf 4362346513)) (lf 141300197744801) (lf 128108608413863) (lf 3408183)) (node (lf 26940786647049) (lf 12175328519692063703106) (lf 8855504637150434525356) (lf 3228003))) (node (node (node (lf 13355786375) (lf 15033630816) (lf 13355786375) (lf 13355786375)) (lf 91882494649641645491191824) (lf 6241804309) (lf 17249018089)) (node (node (lf 3556941843) (lf 13087801408) (lf 3556941843) (lf 3556941843)) (lf 864792845361676440) (lf 6376087639) (lf 3482023)) (node (node (lf 417827) (lf 138553901154406) (lf 417827) (lf 417827)) (lf 1614019) (lf 136904835915977) (lf 3506497)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 131407143362735) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 1597603) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607889) (lf 9076798001593970114710) (lf 68727731888189)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 1585320401323032608) (lf 3490079)) (node (lf 88255274414894044026257412) (lf 918844288368394372) (lf 9150666052578913616040) (lf 3244363)) (node (lf 1532067) (lf 6375989319) (lf 132507057856721) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 3288719375) (lf 62127843418185) (lf 2007219)) (node (node (lf 113809185431687) (lf 98967321215016) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125476) (lf 14832853147) (lf 25636585566)) (node (node (lf 990895282853200012) (lf 15772221512) (lf 990895282853200012) (lf 990895282853200012)) (lf 12685058221) (lf 8707908163813707907236) (lf 3326251)) (node (lf 6912532487) (lf 44535120437257) (lf 110016382146554406048989228) (lf 3277149))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 132506252353681) (lf 16443547829)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 20804059158) (lf 15101305037) (lf 1157561459784024256)) (node (node (lf 10805780625) (lf 131956428636256) (lf 10805780625) (lf 10805780625)) (lf 141300197630113) (lf 9076870068535266394278) (lf 3522871)) (node (lf 1333091880732491784) (lf 1925325) (lf 7584211047) (lf 3391845))) (node (node (node (lf 11208417415) (lf 1925272) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 186922480205844) (lf 1024123)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 4094124083) (lf 778319) (lf 3211529)) (node (node (lf 1466531) (lf 16644923512) (lf 1466531) (lf 1466531)) (lf 1613893) (lf 132506789388489) (lf 3227973)) (node (lf 368675) (lf 14832771277) (lf 1974385) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 14362632278) (lf 92919001325701) (lf 92919001325701)) (lf 8855301943827497320592) (lf 16711868617) (lf 1711436586065559612)) (node (node (lf 10268893321) (lf 15436636262) (lf 10268893321) (lf 10268893321)) (lf 68723570810925) (lf 1859683) (lf 3227941)) (node (lf 125906229469349) (lf 56630151028807) (lf 876643) (lf 3359055)) (node (lf 3288703013) (lf 7449731087) (lf 9445818464107210014896) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (lf 7315365933) (lf 14027448463) (lf 1007715)) (node (node (lf 110512261177481) (lf 15435874339) (lf 110512261177481) (lf 110512261177481)) (lf 3557187603) (lf 16711950489) (lf 141304224653533)) (node (node (lf 12416393353) (lf 16107044931) (lf 12416393353) (lf 12416393353)) (lf 12953559227) (lf 59930162520133) (lf 3326247)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 2056427) (lf 3375445))) (node (node (node (lf 4630585349) (lf 10201726992) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 62128917192721) (lf 2056403)) (node (node (lf 44533509398543) (lf 117659019165736) (lf 44533509398543) (lf 44533509398543)) (lf 103916265447589) (lf 6510321755) (lf 141304224751809)) (node (node (lf 6375612439) (lf 125358687682646) (lf 6375612439) (lf 6375612439)) (lf 1581121) (lf 61029808365639) (lf 3375413)) (node (lf 127005338427527) (lf 114912455614661) (lf 132507057823917) (lf 3408225))) (node (node (node (lf 1543626759) (lf 11275534376) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 745555) (lf 3080313)) (node (node (lf 3422740499) (lf 126455917625396) (lf 3422740499) (lf 3422740499)) (lf 101716973658265) (lf 6510338139) (lf 3227907)) (node (node (lf 15101075617) (lf 131956697071716) (lf 15101075617) (lf 15101075617)) (lf 9445602264933327044768) (lf 132506789404901) (lf 3309885)) (node (lf 128104984289447) (lf 1925339) (lf 7449927759) (lf 3359079))) (node (node (node (lf 40134925950983) (lf 11275624488) (lf 40134925950983) (lf 40134925950983)) (lf 132503030833321) (lf 1540282755446358086) (lf 8255135803)) (node (node (lf 12147925125) (lf 136352327729216) (lf 12147925125) (lf 12147925125)) (lf 12819325083) (lf 53332690051153) (lf 3178773)) (node (node (lf 29139809902597) (lf 138555109113976) (lf 29139809902597) (lf 29139809902597)) (lf 55530236715013) (lf 136905372803273) (lf 3408201)) (node (lf 1433773) (lf 13758931085) (lf 1657386792662171728) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 16040845519) (lf 811059)) (node (node (lf 9731940485) (lf 1925283) (lf 9731940485) (lf 9731940485)) (lf 12148170899) (lf 136353804779672) (lf 9445872513900345000124)) (node (node (lf 12550627475) (lf 16912449603) (lf 12550627475) (lf 12550627475)) (lf 16980091067) (lf 1603340847750594628) (lf 3457321)) (node (lf 3154452519) (lf 127007486173319) (lf 62129722662957) (lf 3490133))) (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 132505178595529) (lf 1728691)) (node (node (lf 82209907429036952849055752) (lf 11275165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9002857885867424759956) (lf 8389402717) (lf 141303956250849)) (node (node (lf 1288081172622163982) (lf 131955757547606) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 1441187618913386528) (lf 1612349146651181094) (lf 3506485)) (node (lf 26940786663461) (lf 647245) (lf 139104127590573) (lf 3514795))) (node (node (node (lf 9597689991) (lf 1597592) (lf 9597689991) (lf 9597689991)) (lf 62126769446929) (lf 14430134419) (lf 3080313)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (lf 136902151184553) (lf 6510338127) (lf 3350935)) (node (node (lf 123708011454609) (lf 15772467302) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 136905372803303) (lf 3408193)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 132507192058063) (lf 3506535))) (node (node (node (lf 9740205138888510980100) (lf 12886237248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751733905) (lf 14430134471) (lf 1135045110511911098)) (node (node (lf 188423) (lf 14362001475) (lf 188423) (lf 188423)) (lf 1548349) (lf 1585320401457348688) (lf 3293467)) (node (lf 55528894275589) (lf 125907840344261) (lf 9150666052579048063176) (lf 3539273)) (node (lf 1433763) (lf 5436465223) (lf 141303419363565) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 62127843434569) (lf 2056437)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 33538661834773) (lf 8255152219) (lf 8255299679)) (node (node (lf 10805797005) (lf 125357748158536) (lf 10805797005) (lf 10805797005)) (lf 12953559213) (lf 130307766132901) (lf 3195179)) (node (lf 56627600613383) (lf 44535120453701) (lf 68726792429645) (lf 3424599))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 132506252353741) (lf 16712114357)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 20804157478) (lf 139103322218715) (lf 1157563659344281824)) (node (node (lf 6509830161) (lf 126458870415456) (lf 6509830161) (lf 6509830161)) (lf 106115557171377) (lf 127008828350631) (lf 3424567)) (node (lf 1333091880732508196) (lf 1695949) (lf 9298240007368015970476) (lf 3309923))) (node (node (node (lf 10134610055) (lf 15302066276) (lf 10134610055) (lf 10134610055)) (lf 106114751783081) (lf 6241689621) (lf 17249018041)) (node (node (lf 3556941829) (lf 109964048269376) (lf 3556941829) (lf 3556941829)) (lf 1116998273120764056) (lf 778331) (lf 3514795)) (node (node (lf 811043) (lf 16107044971) (lf 811043) (lf 811043)) (lf 1630403) (lf 136904835915945) (lf 3522881)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 1080995317913796814) (lf 3309933))) (node (node (node (lf 110512261111943) (lf 13422362659) (lf 110512261111943) (lf 110512261111943)) (lf 7084346957107568115856) (lf 15101255881) (lf 68726792364093)) (node (node (lf 83573018345606) (lf 15301640259) (lf 83573018345606) (lf 83573018345606)) (lf 35738221977645) (lf 15101321377) (lf 3522847)) (node (lf 99517413531813) (lf 1026930679425286276) (lf 1925227) (lf 3260747)) (node (lf 1925307) (lf 7449731143) (lf 141303419347121) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 62128917192781) (lf 2056439)) (node (node (lf 113811198713999) (lf 105564391079976) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136125460) (lf 14967070875) (lf 25636487262)) (node (node (lf 990895282450497676) (lf 131954818023496) (lf 990895282450497676) (lf 990895282450497676)) (lf 139100905971885) (lf 9003056068993060733092) (lf 3457327)) (node (lf 88859811084653856798556166) (lf 1477224663142154308) (lf 110016824881924623630434348) (lf 3293533))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 8855446076609906966728) (lf 16712130791)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 170427658059798) (lf 16980386013) (lf 3162371)) (node (node (lf 12953329817) (lf 136354475212896) (lf 12953329817) (lf 12953329817)) (lf 7121298999747529801888) (lf 8781695141208057757862) (lf 3359035)) (node (lf 97318121824421) (lf 1695939) (lf 62129856897103) (lf 3424613))) (node (node (node (lf 13356032135) (lf 16107372656) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 1531274456344330260) (lf 8389615707)) (node (node (lf 12147925139) (lf 126456722931776) (lf 12147925139) (lf 12147925139)) (lf 8254890043) (lf 123710025195735) (lf 3211535)) (node (node (lf 1859747) (lf 16912449643) (lf 1859747) (lf 1859747)) (lf 5167980613) (lf 132506789388457) (lf 3211591)) (node (lf 483373) (lf 15906513101) (lf 62129856946257) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 15033172003) (lf 110511187370117) (lf 110511187370117)) (lf 8855301943827497287824) (lf 14430052505) (lf 14020088513050138345532)) (node (node (lf 12416393367) (lf 876611) (lf 12416393367) (lf 12416393367)) (lf 11658630518499585720364) (lf 6913040483) (lf 3309861)) (node (lf 125905424130181) (lf 43435608825863) (lf 1007723) (lf 3490127)) (node (lf 4094042157) (lf 100949364644900102929432590) (lf 8892402629997261095088) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (lf 11879686309) (lf 14966972615) (lf 1007699)) (node (node (lf 110512261243017) (lf 15436374118) (lf 110512261243017) (lf 110512261243017)) (lf 483379) (lf 16711753881) (lf 141304224653501)) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472891) (lf 59930162520101) (lf 3375401)) (node (lf 8412490009117514285188) (lf 127007486189767) (lf 1941613) (lf 3391829))) (node (node (node (lf 2483200005) (lf 9663963152) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 101553310987325458780586000) (lf 2056371)) (node (node (lf 26940249612297) (lf 123156577386536) (lf 26940249612297) (lf 26940249612297)) (lf 101716973625493) (lf 68725987057755) (lf 141304224686305)) (node (node (lf 6375563287) (lf 126458199326806) (lf 6375563287) (lf 6375563287)) (lf 35738221944865) (lf 56631493189671) (lf 3391797)) (node (lf 783718705347707014) (lf 13490512069) (lf 139104396091597) (lf 3440993))) (node (node (node (lf 2617434119) (lf 12080840756) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 679955) (lf 3080313)) (node (node (lf 82814444134824463330082835) (lf 12080472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136901614280873) (lf 6510338139) (lf 3252619)) (node (node (lf 106113677861009) (lf 136354743648356) (lf 106113677861009) (lf 106113677861009)) (lf 9445602263833815416992) (lf 136904835916005) (lf 3326269)) (node (lf 128104984289445) (lf 1053962173398220994) (lf 7449927727) (lf 3408231))) (node (node (node (lf 40134925950981) (lf 12080021539) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766673) (lf 1540282755446358038) (lf 16980599003)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 53332690051105) (lf 3227925)) (node (lf 55528894308389) (lf 6778626117) (lf 136905372803241) (lf 3424585)) (node (lf 1417379) (lf 15906611405) (lf 1657386792662171696) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 16040714383) (lf 679987)) (node (node (lf 11611021453) (lf 16107044899) (lf 11611021453) (lf 11611021453)) (lf 12550824083) (lf 1794139) (lf 9445872513899808129212)) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (lf 106115557138605) (lf 1603340847750594596) (lf 3506473)) (node (lf 56628003282983) (lf 127008023044231) (lf 68727060930637) (lf 3539285))) (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 132506252353743) (lf 9224480056518695862450)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002839869819446395028) (lf 68725987057741) (lf 141303956250817)) (node (node (lf 1288081172622131214) (lf 136353804124246) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 175926222913568) (lf 1612345298024710182) (lf 3522869)) (node (lf 22542605918217) (lf 647235) (lf 130307497500845) (lf 3539297))) (node (node (node (lf 10134560903) (lf 13423018056) (lf 10134560903) (lf 10134560903)) (lf 91880723694654925561987088) (lf 14698569875) (lf 3080313)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184537) (lf 6510338127) (lf 3416479)) (node (node (lf 303139) (lf 131956831289446) (lf 303139) (lf 303139)) (lf 680003) (lf 132506789404873) (lf 3440961)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 132507192058031) (lf 3539303))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607913) (lf 14967038151) (lf 2072701)) (node (node (lf 712727) (lf 14362894422) (lf 712727) (lf 712727)) (lf 35738222026805) (lf 1585320401457348640) (lf 3326235)) (node (lf 88253503491431971867082756) (lf 125907571875973) (lf 9150634525732254580904) (lf 3162443)) (node (lf 1532079) (lf 6376005711) (lf 132507192107185) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 62128917192783) (lf 2007267)) (node (node (lf 5301739535) (lf 16912449571) (lf 5301739535) (lf 5301739535)) (lf 29140480991253) (lf 6376087635) (lf 210014909087838)) (node (node (lf 846764701211852940) (lf 126457259802696) (lf 846764701211852940) (lf 846764701211852940)) (lf 139101174472877) (lf 9003074085041039229124) (lf 3244331)) (node (lf 3154436103) (lf 40136939708425) (lf 68726792429613) (lf 3473751))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 132506252353737) (lf 16980549861)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 20804157462) (lf 16980353243) (lf 1157563659344281792)) (node (node (lf 6510092321) (lf 15033262176) (lf 6510092321) (lf 6510092321)) (lf 106115557105825) (lf 131407143297191) (lf 3473719)) (node (lf 1333088032240467976) (lf 1679555) (lf 9298226494919463764140) (lf 3342691))) (node (node (node (lf 11208351879) (lf 15436284006) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 186923151409220) (lf 9445854497302812360888)) (node (node (lf 1243022085866012676) (lf 117660629778496) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 1116994424494424216) (lf 6376054863) (lf 3547567)) (node (node (lf 1351843) (lf 16108052592) (lf 1351843) (lf 1351843)) (lf 1728707) (lf 128108608430249) (lf 3547567)) (node (lf 8560118009301034107016) (lf 7315496973) (lf 1080995317913600174) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 13423108168) (lf 84122371432581) (lf 84122371432581)) (lf 8855301943827497320616) (lf 16711950551) (lf 1711436586065690716)) (node (node (lf 117657878806662) (lf 15302418532) (lf 117657878806662) (lf 117657878806662)) (lf 68723839311925) (lf 15101305041) (lf 3178789)) (node (lf 125905692598437) (lf 1630279) (lf 893035) (lf 3293515)) (node (lf 1053944579064430754) (lf 5302181903) (lf 141303419314353) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (lf 3154436111) (lf 62128917192777) (lf 2023651)) (node (node (lf 113261375774854) (lf 11274838056) (lf 113261375774854) (lf 113261375774854)) (lf 1387137825643986964) (lf 16846119067) (lf 210014909087838)) (node (node (lf 990895282853150860) (lf 136352864600136) (lf 990895282853150860) (lf 990895282853150860)) (lf 16980091061) (lf 9003074083391570215076) (lf 3178801)) (node (lf 96218610196615) (lf 1477220814650114056) (lf 110016824868412175078228012) (lf 3342685))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (lf 62126769446959) (lf 8265082710607389065360) (lf 16712130775)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 106115288703145) (lf 16980353229) (lf 3187075)) (node (node (lf 15100813465) (lf 138553498501216) (lf 15100813465) (lf 15100813465)) (lf 9445602264933595545776) (lf 9076843046387410583718) (lf 3391803)) (node (lf 101716168335525) (lf 1794255) (lf 62129856897071) (lf 3457381))) (node (node (node (lf 7305658333200028598407) (lf 16644243576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 186923151294484) (lf 8389615675)) (node (node (lf 10268876933) (lf 12885778496) (lf 10268876933) (lf 10268876933)) (lf 11585104750433446281242) (lf 123710025162959) (lf 3490065)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 136904835899593) (lf 3227975)) (node (lf 483375) (lf 14027432077) (lf 62129856946225) (lf 3309935))) (node (node (node (lf 110512261111941) (lf 15033720928) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 16711868569) (lf 1711436585126035516)) (node (node (lf 10268876937) (lf 1925187) (lf 10268876937) (lf 10268876937)) (lf 11658900736126696767532) (lf 106993846205060452603936802) (lf 3326245)) (node (lf 99517413499013) (lf 56630687899719) (lf 1941739) (lf 3178833)) (node (lf 7315267629) (lf 14027448519) (lf 9445818464107209818288) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 16040714439) (lf 1007667)) (node (node (lf 7379382255801213173892) (lf 876579) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 417811) (lf 136354475983048) (lf 9445872513900345131228)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 12685107381) (lf 55531981545509) (lf 3408169)) (node (lf 8412526040113556504708) (lf 127008023060679) (lf 68727060930661) (lf 3424597))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 101553901283135817486237712) (lf 1859795)) (node (node (lf 82209907356971112272592904) (lf 125355600674856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 6936804533563976614036) (lf 8389369947) (lf 141304224686273)) (node (node (lf 6375530511) (lf 14362173526) (lf 6375530511) (lf 6375530511)) (lf 175926223011888) (lf 61029808136231) (lf 3424565)) (node (lf 1035923583015338118) (lf 14027399365) (lf 139104396091565) (lf 3473761))) (node (node (node (lf 4764917767) (lf 12886147136) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 5839151123) (lf 3080313)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 6510338135) (lf 3293443)) (node (node (lf 123705863905425) (lf 138553766936676) (lf 123705863905425) (lf 123705863905425)) (lf 1597507) (lf 128108608659657) (lf 3350935)) (node (lf 128105521225897) (lf 1679437) (lf 7449731119) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607917) (lf 1540278906820018198) (lf 16980598971)) (node (node (lf 188435) (lf 13422362691) (lf 188435) (lf 188435)) (lf 12550824091) (lf 53332689952801) (lf 3326229)) (node (lf 55528088969221) (lf 6778560517) (lf 132506789159081) (lf 3457353)) (node (lf 1532077) (lf 15906480269) (lf 1657386792661942320) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 1712209) (lf 1666398938913718322)) (node (node (lf 13758505101) (lf 16107462768) (lf 13758505101) (lf 13758505101)) (lf 837768498751226002) (lf 6376104027) (lf 9335178535360133824700)) (node (node (lf 14698373275) (lf 117661166649416) (lf 14698373275) (lf 14698373275)) (lf 12953559221) (lf 1603336999258325028) (lf 3522857)) (node (lf 2751782919) (lf 7896134315035445444742) (lf 68727060930605) (lf 3359063))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 123709085573265) (lf 16980582645)) (node (node (lf 7674566190327676371080) (lf 131952670539816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857884217955877012) (lf 8389369933) (lf 141303956119745)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 1441187618913386528) (lf 1612349146650951718) (lf 3359031)) (node (lf 26940786663433) (lf 745551) (lf 139104127393965) (lf 3162467))) (node (node (node (lf 11208302727) (lf 14362542166) (lf 11208302727) (lf 11208302727)) (lf 91882494582086001678942224) (lf 981902380672499858) (lf 16712130745)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 794719) (lf 3449251)) (node (node (lf 319523) (lf 136354877866086) (lf 319523) (lf 319523)) (lf 811075) (lf 132506789404841) (lf 3473729)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 132507191861423) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 132503030800529) (lf 14430036119) (lf 68727732019293)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311931) (lf 1585320401457250336) (lf 3359007)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 9150666052579047833768) (lf 3195211)) (node (lf 1925295) (lf 7449747535) (lf 141303419363561) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 53331750395977) (lf 2007251)) (node (node (lf 9961593105863934074886) (lf 16912769148) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 33538661720085) (lf 8255168603) (lf 25636585582)) (node (node (lf 990895282853200020) (lf 13422649416) (lf 990895282853200020) (lf 990895282853200020)) (lf 16980123837) (lf 9003074085041039229092) (lf 3309867)) (node (lf 6912598055) (lf 44535120453641) (lf 110016824881924623630630988) (lf 3490135))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 35737416622121) (lf 132505178546321) (lf 16980549813)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 170427658059798) (lf 139103322218701) (lf 1157563658807279808)) (node (node (lf 53330676293649) (lf 15772418144) (lf 53330676293649) (lf 53330676293649)) (lf 141300197695665) (lf 9076870068535266394310) (lf 3506487)) (node (lf 1333091880732508168) (lf 1794253) (lf 1957999) (lf 3375461))) (node (node (node (lf 13355835527) (lf 1245291) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 186923151409172) (lf 2056315)) (node (node (lf 10268876947) (lf 123158187999296) (lf 10268876947) (lf 10268876947)) (lf 1531963) (lf 778327) (lf 3383707)) (node (node (lf 1368227) (lf 16643981419) (lf 1368227) (lf 1368227)) (lf 1859779) (lf 136905372803301) (lf 3178821)) (node (lf 385069) (lf 14027432133) (lf 1076488969238724782) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 14362001443) (lf 110510650499205) (lf 110510650499205)) (lf 8855234388183685070992) (lf 15101255833) (lf 1711436586065690684)) (node (node (lf 10268893333) (lf 15435874371) (lf 10268893333) (lf 10268893333)) (lf 68723839311917) (lf 9445746397716005126304) (lf 3195173)) (node (lf 99517145063557) (lf 47834058006599) (lf 909419) (lf 3342667)) (node (lf 1417261) (lf 7449862223) (lf 9445818464107210014928) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 53331750363153) (lf 2023603)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 141304224751857)) (node (node (lf 2214813719) (lf 138551887888456) (lf 2214813719) (lf 2214813719)) (lf 16980091053) (lf 9003074085041038983332) (lf 3211569)) (node (lf 127005338443943) (lf 1477224663142154248) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 2617319431) (lf 1245219) (lf 2617319431) (lf 2617319431)) (lf 35737416605737) (lf 1728595) (lf 16577781975)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 106115288703129) (lf 1135030266232520908) (lf 3195139)) (node (node (lf 12953329809) (lf 15301697636) (lf 12953329809) (lf 12953329809)) (lf 9445602264933595545760) (lf 9076870068535266164902) (lf 3440955)) (node (lf 92919941079177) (lf 1925327) (lf 7584211023) (lf 3506533))) (node (node (node (lf 1122313) (lf 16912679036) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 1761367) (lf 1007707)) (node (node (lf 12147957909) (lf 15772155968) (lf 12147957909) (lf 12147957909)) (lf 12819341499) (lf 123160269373646) (lf 3522833)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 6778593349) (lf 136904835899561) (lf 3342663)) (node (lf 483363) (lf 14832738501) (lf 62129856716849) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 434227) (lf 16711950537) (lf 141304224768237)) (node (node (lf 12416393365) (lf 1597547) (lf 12416393365) (lf 12416393365)) (lf 11658900734477227950124) (lf 15504023779) (lf 3211559)) (node (lf 125906229502117) (lf 56629748359175) (lf 1958123) (lf 3211601)) (node (lf 4094009381) (lf 14966989007) (lf 9445818464106941382832) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e924b2c37d08c5 0x186415849678ffa 0x38c0bb82a7854e 0x25ae32c869892d3) (w 0x11524b6c44108c9 0x1e244b7c6750c0a 0x1ef436786d1101e 0x161c1af85110f76)) (q (w 0x25ce302869892e3 0x1ee24bac1ed0221 0x25e63f18977901a 0x1a3634886130d19) (w 0x1a4618782bf0555 0x1d844bdc8170f1d 0x14b430582b692fb 0x260640b872e92ff))) (q (q (w 0x202a4c1c4cf12d5 0x19d43d18985901a 0x146430a851e930f 0x7840c582b28a33) (w 0x1b1437a871502de 0x1c35d86c30d7a 0x187c31485388a3f 0x262e2dc86969313)) (q (w 0x263634c86070569 0x1b3c369881b0e6e 0xad24c7c7930f2e 0x264e076899184fe) (w 0x265606c80e10035 0x20244cbc8171029 0x266e07684669333 0x263c232499d8882)))) (q (q (q (w 0x267e22080ed09ae 0x178c33a89850fc5 0x238c167889a9343 0x1b5c40a869a9347) (w 0x23342cf88c0934b 0x18dc4b149a79192 0x186c34349a98c66 0xb0c15f889a9357)) (q (w 0x205440b87f6935b 0x1fec32449af8c8e 0x26ce3d289b18d9e 0x268a4dac80d0e95) (w 0x201c3b749b7859a 0x26dc16488b09373 0x205c3d049a39346 0x13bc4dec8151377))) (q (q (w 0x1b5c3f6860e937f 0x1b5c40a86988fdb 0x1ff439349c18e92 0x244423d89208e4f) (w 0x11dc240890e9387 0x260439149c39386 0x271e304850e938b 0x1e8c4e4c80d0f09)) (q (w 0x27362cf85149397 0x26ee23189bb0f1d 0x14f24e7c9a50f41 0x1eac3d449d1870e) (w 0x13bc4e9c7510f53 0x1c92195c32b13ab 0xb2c42e49b5936a 0x275e4d18843108e))))) (q (q (q (q (w 0x1e1a4ecc6590d29 0x1cac14e49db8ffa 0x1a524eec78b0da6 0x278623189df8c0a) (w 0x13c24f1c1790a35 0x1e1436689e58f46 0x27a64df869893cf 0x26b442182bd108d)) (q (w 0x27ae3fc8648935b 0x27be3c289ed8d9a 0x1a5a4f8c44108b2 0x205c3a449f38cb2) (w 0x26c64d8874c93eb 0x1d2419649f7865a 0x1d224fcc8150dae 0xcb415989fb9302))) (q (q (w 0x27fe30f82aa93fb 0x7d2500c0df0209 0x27b43924a0384be 0xaca4f6c27f053a) (w 0x9b41a2421d843a 0x281e1f3868e940b 0xa72504c72f0565 0x16143474a0b84fe)) (q (w 0x205c3f04a0d8942 0x2332508c7c3141f 0x1a5a509c6330c5e 0x167c3464a158c0e) (w 0x18643128688942f 0x286e4d984ee9433 0xec438b879f0ee9 0xa2c1554a1d83c2)))) (q (q (q (w 0xfd41fc89e0943f 0xfe6188868a87eb 0x1b2c38c49e18c6e 0x20343fc471983c2) (w 0x25cc2314a218e4a 0x2896305850e9447 0x289e18e86370d15 0x13ba514c66703e9)) (q (w 0x27541964a2b898e 0x28b64de896a93ab 0x7d2517c5b90d35 0x20343924a31840a) (w 0x224c484801a9467 0x28d630b868a9213 0x28de25e85a50d19 0x24b24eec9dd08b1))) (q (q (w 0x243a51cc47b090a 0x28ee51c891d08fa 0x28f63de87e90f11 0x205251fc50f08b2) (w 0x27e434d49f593ea 0x279e4f3845c93f3 0x217a3c5c7ab0f15 0xb1432a4a418956)) (q (w 0x5540ab81d09487 0x291e2c2868c948b 0x1d34524c7fd0ff5 0x293640b87c29497) (w 0x197c34c4a4f8f6e 0x294e303869894a3 0x6a52ac665093d 0x12d41e24a5781ae)))))) (q (q (q (q (q (w 0x296e306845894b3 0x205238bc71703c1 0x29762f38a0f941e 0x283c34b4a5f8d36) (w 0x191436887fe94c3 0x29962f38a638fce 0x17fa533c4bb144d 0x43424f4a698d62)) (q (w 0x16dc34d410d889a 0x1a64303829c889b 0x1b5c36688150e4a 0x29b64b9846494d7) (w 0x29be2b3826d03a5 0x29c609d83170689 0xe161c48385121d 0x203a539c9fb0651))) (q (q (w 0x1ff440747278e4e 0x1b343a5832894eb 0x9fc53bc29b0e4a 0x295e06e8a5694f3) (w 0x19da53dc6590cf1 0x16d42fd4a7d8cb2 0x2a064c0880894ff 0x2a0e36b88151305)) (q (w 0x196433c8a810565 0x2822542c2f51503 0x88c19d4a098dae 0x29cc1594a878452) (w 0x161c28b885294e7 0x20343834a898b0a 0xf842d94a8b8e4a 0x19a6334862c951b)))) (q (q (q (w 0x1e3c547c4c708c5 0x5745444a918dae 0x107412381b30bd2 0xec44dc87d69527) (w 0xe6a54ac5c91373 0x1e5c5114a9786b2 0x1cdc36786d31036 0x288e26382b30e66)) (q (w 0x1b4438487e71525 0x1b463a6874f0d9e 0x206c549c7fd0f25 0x183434c84631533) (w 0x288e2638a230c0e 0x1d9254dc1350659 0x2a7e3d28a9d8ffa 0x288a550c4ef073e))) (q (q (w 0x1ff43994aa38312 0x1a641598aa59036 0x2aa607682b6954f 0x1b0a555c0671045) (w 0x1c38a8aad8fea 0x55c0d481a4955f 0x2ace28a88529563 0xe6c2c2858706b2)) (q (w 0x1b3c40587650cea 0x83c2d94ab58d9a 0x75255bc5150a36 0x2ae62d98209041e) (w 0x213c551c3751545 0x2af618d81f49577 0x6cc3f287fd0e11 0x146c2c2815d0bd2))))) (q (q (q (q (w 0xc2455e4abf8a2a 0x1c5568770957b 0x261c2754aad8762 0x2b0613f8298930f) (w 0x1e0a561c7f50ee1 0x2a461af84551522 0xd641af85851565 0x13c44e584549567)) (q (w 0x1a3c42984a106be 0x6ec10382090a2e 0x208c13d8279026e 0x88c42d841d108e) (w 0xb9c25a849e84f7 0x21640ab826103ea 0x18ec31786650c5a 0x69411185330892))) (q (q (w 0x16c0ab822304f6 0x199434f86a30a62 0x14cc551884f0c5e 0x17c09780b484c3) (w 0x1c143a481b7065a 0x91c159872f0dae 0x6a13dc27d0312 0x14540bd8683021a)) (q (w 0xd641af88530a36 0x19941ba83530736 0x4345048760821b 0x6240ab827b1086) (w 0x1074299853100b6 0x6244fe410d84fa 0x208c125813704fa 0x1a8c4238261021a)))) (q (q (q (w 0x1994316869f10b6 0xf14224863b0c5e 0x213c1a988590712 0x17a2086c5331546) (w 0x986123839b1566 0xd7c42985a90a29 0x16a428b427b86b2 0xa34333862c893f)) (q (w 0xdbc0ba801b03ea 0xdbe2d485150a2e 0x143c341c60b0565 0xaca4fec18902ba) (w 0xc741584ab384fe 0x33c4fe8ab3108a 0x1cbc3c287b908b2 0x1d843b186d70d9a))) (q (q (w 0x194c1b788530736 0x18ec1ba8353033e 0x216402d818902ae 0x9ec34f885b083a) (w 0xdbe29885330c5e 0x17c411808f015d 0xcb40db812f026e 0x1b3c369874d0e1a)) (q (w 0x91c1cd87650ed2 0x9ec235836f1086 0x14c40c48375021a 0x18bc551884f0a66) (w 0x216c20e86a3108e 0x133c27740af8d3e 0x21121b7c12f021b 0xdbc08e831d1566))))))) (q (q (q (q (q (q (w 0x1e143d28459019e 0x1b5c36686cf0e5e 0xe6c3b087630eca 0x10ec1ec83dd04f6) (w 0x6242708375015e 0xe241c885330a62 0x10743178aa3109e 0x7d2057c69f10b6)) (q (w 0x29621b7c30b063e 0x8ac04e43dd897a 0xe2402d80af0da7 0x143a057caa3109e) (w 0x133c4f449fd82ca 0x107442389e9826a 0x1b2252cc60510b6 0x1a8c52c46c98d96))) (q (q (w 0x214a057c0af0d3e 0x1b2e1ac835f13c6 0x146c10485f31519 0xb140bc851703aa) (w 0x2ae416586b68be7 0x1ab4542884693c7 0x4bc4f34a5984fe 0x1adc066833b019e)) (q (w 0x18b417282e905c2 0x6c235846f051a 0x6f40dd817b13cf 0x16b41f081f50a36) (w 0x55c270835313c6 0x279c0fa45ad80b6 0x6f40dd817502f6 0x211452c85ad0a2e)))) (q (q (q (w 0x55c27083530be6 0x12ac42c805b0312 0x4bc4f245ad90be 0x1adc405833b0d9a) (w 0x195c17282e10cea 0x6c235828d0c5a 0x5d40bd858503ea 0x146c28a81bd0376)) (q (w 0xd4c1ac835f10a6 0x216402d815709c2 0x214a0dec85f0956 0x2a242c381bf0b5a) (w 0x202c22a86050cea 0xe6c3b186cd0f0a 0x12ac1ba885b037a 0x183415941bd90be))) (q (q (w 0x1cbc3c2845505cb 0x1d843b186d70d9a 0x296442286cb0736 0x12ac0c48375037a) (w 0x182428541bd90be 0x1e143dc84550b5b 0x161c3b186cb8d9a 0x29641af885b0736)) (q (w 0x18cc318884510a6 0x12ac0c48375037a 0x2a0c40441bd90be 0x16144f1c6750f73) (w 0x208c13785fb0cb2 0x103c20e841f10b6 0x14c431d819f037a 0x12ac42785330a6a))))) (q (q (q (q (w 0x55c0d241bd90be 0x6f44f3c05b13cb 0x260a542c0af1546 0x172434b4a899032) (w 0x132c39986cf1036 0x352399caa70566 0xa1c22a845706c2 0x1b8c3eb87330c1a)) (q (w 0x1c4438986bd0d82 0x19e410182ef03c2 0x12ac3c2880b0cea 0x1b3454446c18cb2) (w 0x2a1410a8a590d82 0x14842ec86ad108e 0x12ac42b883f0312 0x13aa360c0af10be))) (q (q (w 0x260c267881f0f52 0x1e8c55a87a48e67 0xdd432c84cf09d6 0x216c20e885f0956) (w 0x1d8c3f1826094b3 0x14c43608a5884c3 0x13b2360c0af0a66 0x4d426786cd0f46)) (q (w 0x211c17a8a7b1016 0x5944b8885b0d5a 0x18cc318884510a6 0x12ac0de88430d82) (w 0x2be55180af10be 0x1cdc0dec7ab0f2d 0x287e06d8a1e8d83 0x6ca52cc6570d31)))) (q (q (q (w 0xe1c55d4a8582ca 0x2be0578a8d909a 0x1e4c367881b12d5 0x19d23c9c44108c6) (w 0x11b41c74ab58cb2 0x101402d83530722 0x214a057ca8d015e 0x199431644058a36)) (q (w 0xf142d781f488db 0x1a3434586650cce 0x2aca1eec3dd06de 0x1b4454d45af8312) (w 0x16142fc885b048e 0x12ac32c89e3109a 0x278e2678aa68da3 0x2a36332862d04fa))) (q (q (w 0x205455cc4cf0d31 0x183422a87830dae 0x2a341e2827b13c6 0xd7c2024a8d90b2) (w 0x1b5c3c1845506b2 0xacc316872f0542 0x2a3430286070cae 0x142c4bb82608543)) (q (w 0x1694429885b083a 0xf14305827b0b52 0x195c332858513c6 0x128418e8a270d1a) (w 0x21641ba83530542 0x69411186d110be 0xb0416288471086 0x16c0c48157108a)))))) (q (q (q (q (q (w 0x21341c485330a6a 0x2a8c427846b070e 0x2bc298863b0caa 0xbd41ee885e84c3) (w 0x12ac540427b90b2 0x67c13d83dd10be 0x6240ab832305a2 0x9ee13f829110b2)) (q (w 0x217c40484ab14f5 0xacc39783170dae 0xa86097834105d6 0x217c1eec65913c5) (w 0x1b4613f8189080b 0xd7c4f1c1650a21 0x17e42c2859f10a6 0x216c20e84ee951b))) (q (q (w 0x1b5c3d087b7151a 0x1b4426782b30e5e 0x69411482230542 0x9ec42389d70596) (w 0x55c1a9864104fe 0xe2429a805b0312 0x2a8c4278387109a 0x2bc298863b0caa)) (q (w 0x624540426184c2 0x1e1c22a860d05ea 0xbd433c880f0d9e 0x1ee442f427b8cb2) (w 0x692150c2610c5e 0x216c2fc822304da 0x55c33a85850b0e 0x14d4298805b0542)))) (q (q (q (w 0x9ec4238659015e 0x213c1c3884d06be 0x18c442984ab1546 0x18bc42f8633108a) (w 0x26ec27640af84c2 0x9ee306845484c3 0xa8646c835f11a5 0x118a367c0b51055)) (q (w 0x8242fb46d18882 0x1e1e2fb85b50bfe 0x1da2360c6c1056d 0x2a3638689bb8f56) (w 0x91c20e81b7073e 0x2b162ee86769577 0x13ba563c27f07b9 0xd7c22a4ac98846))) (q (q (w 0x290e3198a429597 0x1174566c9db101d 0x146c2c283590cea 0x1b0c0034acf8a2e) (w 0x18c456746c38d8a 0x2b3e31885148d8b 0x5740b286c51245 0x2b4621e85f68d8b)) (q (w 0x2b4e14e860d08ad 0x2b5611482230681 0x16d256bc40f0e65 0x2b662fc85ff07b6) (w 0x19e256dc35f0739 0x11243344add85d6 0x22ec1af88c08cd3 0x2b861e8867495bf))))) (q (q (q (q (w 0x1c22571c0cf08b9 0x1b54387470992ce 0x1ce636a87388e1f 0xa2c00d49678566) (w 0x7d2572c2ab12d2 0x10741cf4ae7833e 0x2bae20e873295d3 0x78236ac6d50e59)) (q (w 0x10741cd472d955e 0x1c5638a81e0955f 0x2bb622b86050ce9 0xec2577c6030a15) (w 0xc040fa4af18ee2 0xc6418381f495e7 0x2bde302867895eb 0x1b343c2880b08aa))) (q (q (w 0x1f9e3f487e695f3 0xd7c2788a9f0735 0xd7c1cd4a9f883a 0x2bf631282ae95f7) (w 0x25dc3b14aff944e 0x2c0e1238a849603 0x1c943c28a5b0539 0x26ec1cd46cd8d9a)) (q (w 0x1e1650487a08e4b 0x1d9a582c6050d2d 0x32c1474b078fd2 0xa3e52982b28197) (w 0x1b5e36b872f102a 0x205620e84231061 0x145a584c08b0239 0x12a422a4b0b8b56)))) (q (q (q (w 0x1af435d8006961b 0x1af654381a48d77 0x2a3a587c7e90e15 0x1b042334b118882) (w 0x1e4e26387928d83 0x2c4e567835908a9 0xdd458aca231179 0x131c1304b178312)) (q (w 0x2c66263898e84c3 0x2b9258dc41d1255 0x55c0cf82c5157a 0x288c4514abd8c5e) (w 0x1adc0c08a7e963b 0xaac153828b0036 0x6d253fc6330caa 0x2c6c1c24b1f82ca))) (q (q (w 0x79c2da43858712 0x16d62c185fb0cd6 0x161433dc6590cf5 0x2d4047843a9637) (w 0x2c8e09c8b21815a 0x2c5a4e9c9d309e1 0x2d258bc0af08fa 0x19c4198b258272)) (q (w 0x228c4958abb00be 0x11f43208a231476 0x4bc3674b278d3e 0x2ba4277805f00ce) (w 0x1e3c40b87610f42 0x238458884c7083a 0x2c9c44d88d511a6 0x1a8c55e89e50446)))))))) (q (q (q (q (q (q (q (w 0xefc1ba81890d3e 0x11f41c7840907fa 0x16c0ab8995090a 0x24ba367c353015e) (w 0x11f458b86cf1546 0xb1c58a46cf815e 0x1b3c32a847d157b 0x14c41ba863b0312)) (q (w 0x2ba2367ca13015e 0x234c4708b1112fa 0x25f6351869f11aa 0x1d9c3f487951621) (w 0x113c31647678736 0x20cc0338aba9427 0x228c51d892b11aa 0x2a7e09a8a9e962b))) (q (q (w 0x1c2c3f487351565 0x205c382470b9606 0x2c9e23e80ae9607 0x2d2594ca231255) (w 0x8d4125883300fe 0x20ca595c135065a 0xcb41258b2d8272 0x205c3a48b2b025e)) (q (w 0xff45518ab30e5e 0x16c1a9838f0812 0x1cbe0c483751652 0x18ec16786550d3e) (w 0x2c9c36780af0a62 0x2afc01983709547 0x1c2c41989230162 0xe1455d805f00ce)))) (q (q (q (w 0x2ca41238a23121e 0xff41d9835306ea 0x1a7c2ff4abb8812 0x2c741118abb157f) (w 0x55c0c48aa3034a 0x14d4299853106ea 0x2c9c1c783fd0d9e 0x60a551c05b06a6)) (q (w 0xa84058851b0062 0x19c3b3882b06b2 0xa440ab897d00be 0x1a8c46988d50352) (w 0x1a8c46988e1083a 0xe3c20483fd06ea 0x69411181e306a6 0x102602d81570352))) (q (q (w 0xb343b3c99f11a9 0x88c55f84090caa 0xff40ab81a9034a 0x102602d8353071e) (w 0x7d4173810b1425 0x183c32b868f0b56 0x1dc43fa87b109fa 0xdbc52b81170762)) (q (w 0x128425184a9025e 0x2bec27584ef11b2 0x1eac3b087a10fe2 0x2c443c78797102e) (w 0x67c20e827f0882 0x233c46e88e1098e 0x235444d88d310d2 0x26dc32a869f0d46))))) (q (q (q (q (w 0x14840ab8aa30812 0x14c41ba863b0c82 0x1b3c05785350a66 0xe3c1f483bd077e) (w 0x121402d8353164e 0x11f44974409815e 0x2bc1ba81891446 0x3b436044098812)) (q (w 0x9fc1ba81890d83 0x24bc22086cf125e 0x2bc23e84090c5e 0x10240c483dc8813) (w 0x161c33a46cf84fe 0xba4173862c8ee3 0x163c17c867685d3 0xdd40c48abc8b1f))) (q (q (w 0x1e5e59386cf015e 0x2c5a3f8c8130ee1 0x1af415046cf8d9e 0x16141ac8ae5159e) (w 0x19e433a845505d6 0x4bc40b88090f06 0x196454782610f1e 0x55c4ca83750882)) (q (w 0x1214319835300b6 0xc3457942618956 0x1ab41c287328d7b 0x1e5c299826111aa) (w 0x14c43678485071e 0x16c5938353015e 0x29fa130c4090956 0x6c0d2817d0446)))) (q (q (q (w 0x2b9415382ab0516 0x2a023c1c63302ae 0x248a3c7c2eb04fa 0x204e51d892b12e2) (w 0x202c40687911622 0x60432b85b50cf2 0x190400d844f0c5a 0xab40ae84ab0cda)) (q (w 0x19f2227c633132a 0x61456785850f72 0xab4227800b06e2 0x78c111819f0f1e) (w 0x18cc29983750312 0x1e0c25582eb077a 0xecc1fe82610646 0x2c9c242838f077e))) (q (q (w 0x1b3c0578157132a 0x14d4270866d0f2e 0x18ec1a9805b0a62 0xc8c3c18af50812) (w 0xefc1d983fd04c2 0x1b3c4ca8485071e 0x18ec0ab8b270f2e 0x14d4298805b06a6)) (q (w 0x102433680af09c2 0x1e4c39788bc84c3 0x16c0ab81a506ea 0x113c3c988d4889f) (w 0x2bec491444f86ea 0x1e445888a3b070a 0x19e4405880d0ec6 0xe1625583750cb2)))))) (q (q (q (q (q (w 0xc0e181831303e9 0xb8c1904313877e 0x295c09d8117067e 0x12fc3c3844f0626) (w 0xefc1d983bd07fa 0x18c423e8485071e 0x6941678a430caa 0x16c1a9863b02ae)) (q (w 0x2bc27085350a62 0x69613084090cda 0x204c45182970d89 0x19641c28793117a) (w 0x12ac23e83750c82 0x2d43c98b148627 0x190416681010206 0x18cc189410188fa))) (q (q (w 0x17fc08086550c62 0x11f4242838f07fa 0x6241a983750c76 0x88c0cf805b0456) (w 0x14d40578261034a 0x2be20485310a66 0x40619689fb0571 0x1a620d2c70f0365)) (q (w 0x182c286422b89ae 0x29842f24261853a 0x189410282a88627 0x1a521c2c2090d12) (w 0x297434a44098b72 0x14c63fe881a889f 0x18ec2a284ff0a79 0xd7c4e384588a67)))) (q (q (q (w 0x13ce27984708a6b 0x1af22dac6030ce9 0x147235ec31112ba 0x61415446c586b2) (w 0xa9a367c1e70512 0x101c2ea472f82ba 0x1e1e106811c8f07 0x1e3e2e185c51439)) (q (w 0x1f923c8c4ff0a71 0x1f1c2f287978ffa 0x1ff440d86968f73 0x644297880b8f8e) (w 0x14aa409c5b90cb2 0x13ec2dc85870f72 0x25f626b896a8f73 0x17924cac5b90a51))) (q (q (w 0x180c29449b78b72 0x1eee3fe87ba93f7 0x284e48c856312a9 0x142a52bc39308a9) (w 0x14c43e34a3d947a 0x113e32c844e8a63 0x1f0a3e4c7e90f91 0x161c33b47c39606)) (q (w 0x1ef63f487bc94bb 0x1d9253fc0df054d 0x10841d085e90f2e 0x29d43fd476580ce) (w 0x19643cbc6430cf2 0x29d64bd87f68ff7 0x25b2540c4bb0d15 0x26bc4b54a999532))))) (q (q (q (q (w 0xac01682a69547 0x1cbe067872e9577 0x14aa55ec59f0d11 0x1aa45334ae58b72) (w 0x28c61128a3094cf 0x3b426b8a9912f9 0x2bce028853c9533 0xaac15882891461)) (q (w 0x200432142b1868a 0xe7c3b4c7690f56 0x29d653a86429607 0x19d2588c8190d2d) (w 0xaa258ac455159a 0xe8258bc6150c52 0x18fc2a04b1d8842 0x1b263648006964f))) (q (q (w 0x13fc2a1863f0a79 0x2cae03383a09653 0x190a597c4fb0a55 0x91441c4b318fee) (w 0x1d543a94b33848e 0x2cd627d852c8ea7 0x195c3474b3786fa 0x1a3259dc5851673)) (q (w 0x9244b04b3d841e 0x14c434d4b3f907a 0x1f1e3fe87c68a63 0x7d23fec4211045) (w 0x14da182c315060a 0x13fc4a24b4189fe 0x2d162db85409687 0x1d62379c7550de5)))) (q (q (q (w 0x16341b483b11586 0x188428e47598b0e 0x18942be86889587 0xc4419f82ab0562) (w 0x247c1af89468563 0xc41068184968f 0x1b4e02a86d29693 0x19aa5a4c1551691)) (q (w 0x15fc2eb466b8b06 0x174e2bf85d28baf 0xdc21c7c353071d 0xd441b9437186a2) (w 0x69e0ab81a686e7 0x16c22eac57f0ba9 0x15f42d945b18afa 0x6160aa81848b67))) (q (q (w 0x61a0c1c1550305 0xb9c065418782aa 0xb9e0aa8a308197 0x1a423c1c57f0f05) (w 0x15d42cb469181be 0x16762ba859c8b2f 0x16622cdc5750b35 0x53c0cd45998aea)) (q (w 0xda61a483688337 0xe0a1c0c34b0701 0x5340b643838696 0x17262bb85c882db) (w 0x5ba27ec57909f9 0x5340b8416f829a 0x127e31a849e82e3 0xae2518c6351615))))))) (q (q (q (q (q (q (w 0xc6c1c24b0b81da 0x1b3e0f886ce870b 0x1d921fac4d507e9 0x15d43ac47658492) (w 0x1e3e2bb878e8eb3 0x147a2f9c6330be5 0x1b1c003451f829a 0x1e35f80068d8f)) (q (w 0x782062c6e10189 0x1c4c0f046bf8e22 0x88638d822083c3 0xb72370c73b05b9) (w 0x1cfc16e47118e7a 0x1c4e3b683b085bb 0xec238dc76f0761 0x1dd41d8473b8ee6))) (q (q (w 0xec63bb83b08e7b 0xfea39fc77907f5 0x1ec427e43fb8ef6 0x1dbe3da84fc8edb) (w 0x13f23b9c7b309f9 0x1fbc30744fd8f5e 0x183e3f9860e8eeb 0x312377c8170ddd)) (q (w 0x205c37040c5902e 0x1cfe40b873e8dc3 0x1dd2388c80d0e21 0x1fa41104775901a) (w 0x1b763d586dc8443 0xfea378c7ab0de1 0x1d5436f43fb8f56 0x1afe40286be8dbf)))) (q (q (q (w 0x13f2389c8050e25 0x201c37b44fd900a 0x1e40380068def 0x1c6a0f0c80703c1) (w 0x1fd4372471b900e 0x1be63fa86f88dcb 0x1db23aac7f50eb9 0x1f6c39d475d8fea)) (q (w 0x1bae3cf86ea8e77 0x1e6a3b6c79f0f01 0x1e7c36347778f3e 0x1cf63cf873c8d8f) (w 0x1bb237ec7470df9 0x1d1c38146ed8e8e 0x1b9e3a386e68e07 0x6a3a2c7470e89))) (q (q (w 0xeec00d47479202 0xd561aa801a8777 0x6a1a8c3510035 0xd1c00d477991fe) (w 0xd4e1a9801a868f 0x6a1abc3570035 0xf0400d43b5876a 0x1dee44f801a8783)) (q (w 0x6a3c0c8f50035 0x234400d479b91d2 0x1eae486801a8f3f 0x6a3d7c9050035) (w 0x23e400d47b191da 0x1ed6425801a8f67 0x6a3edc8f10035 0x20bc00d47e99172))))) (q (q (q (q (w 0x6600c83c48037 0xf123f7c8710789 0x541e2400f801e 0xf1644587ee802b) (w 0x32a3a3c88b0e8d 0x22243bc40cb82b2 0xd1e43783468ef3 0x1dba1abc15b06ad)) (q (w 0x54c3b9476f82a6 0x13f60a984fc8ee7 0x1dea3aec1530eb9 0x22043c0477b90c6) (w 0x1e6e43a879a8f03 0x1eaa3cfc86b0f3d 0x223c3d747ab912e 0x1ec643c87b08f5f))) (q (q (w 0x1ed23d9c8850f65 0x21f43ed47b59082 0x1fa643387e88fb7 0xe1200dc8270035) (w 0xd243ac43858c6e 0x1fbe00889748eb3 0x9822f9c55f0be5 0x26c4197426182ca)) (q (w 0x1fd651282988fe7 0xa04396480582ca 0x25dc40242838506 0x6448448059466) (w 0x201e4ac800f002a 0xa6a406c0ed0569 0x205e13f86451442 0x209e3238a4b0651)))) (q (q (q (w 0x15d40fe83d11439 0x230a417c50d0a1e 0x13b2425c8c90b72 0x16dc34b48718942) (w 0x89411780ac9103 0xa2401a82a8913f 0x2d2408e46cf8d9e 0x16d428648b9854e)) (q (w 0x2ab22dac977130a 0xe82468c4450886 0x57428748e9883a 0x11540678609054e) (w 0x27244bb88ed88ba 0x23d6260847091e3 0x28cc4e48a5b0535 0x1a2c1048a2891f3))) (q (q (w 0x64c39648ff8d1a 0x83c0c2418d831a 0x189415482ab006a 0xaaa396c68d0d16) (w 0x7d2367c2890d9e 0x14aa12cc26504b2 0x99627d85b90322 0xec2480c4c314a1)) (q (w 0x178a482c4150836 0x644597490d8b12 0x131626284ec92eb 0x288635f874105fd) (w 0x28962ba85770bc9 0x28a60a7814d0365 0x20ea525c4a30761 0x2ab6449895904b2)))))) (q (q (q (q (q (w 0x16725a5c3870a81 0x115a5a6c73d0fa6 0x26f42764b4f8886 0x128c261890116a3) (w 0x2d5614382b496a7 0x19345abcb0f0ffd 0x2d6606784588c9b 0x13125adc4a308a9)) (q (w 0x128452344c58946 0xf961f285b0948f 0x27244cb897308ad 0x2d7627687a30f42) (w 0x1a6a5afc6670d15 0x3944c64b61899e 0x265627d899496c7 0x3c00a80190f3d))) (q (q (w 0x2cee59d869496cb 0x181c1594b678bc6 0x19842548a1c96d3 0x1a6c34c84eb0b7e) (w 0x1dc05b4b6b9202 0x128422b40778116 0x2dbe20d84f096db 0xaca55cc6611571)) (q (w 0x1ce45b8c14f02a2 0x54c286887e96e7 0x16e42f14b75829a 0x2de64cb898c96ef) (w 0x2dee3d687a10e72 0x15d42bd867712b5 0x297632c8a5c96fb 0x1c4c17dc74105f5)))) (q (q (q (w 0x20043d4810c96ff 0xa143ba4b818c96 0x2e1632e86789707 0x2ad25c3c9851569) (w 0x86c34b4b898b0e 0xd341a484549717 0x2e3e10d869a971b 0x2e4638987cf0b35)) (q (w 0x2e4e2ba81fd079a 0x6d25c8c5751721 0x2da45c54b9582ba 0x1afc38e4b97842e) (w 0x1442128c2511733 0x1c4c3be4b9b804e 0x2e760fe859a8efb 0x14325cfc2850565))) (q (q (w 0x182c2964ba18af2 0x2e960fd867c9747 0x2e9e2c983650d95 0x14b25c2c2ef1709) (w 0x85c5974ba9808e 0x1ef43ff4b2f8436 0x2eb61fb85289757 0x1c825d4c0451751)) (q (w 0xf345ce47218d86 0x2ec627d850a975f 0x2e6a5d9c1090255 0xf4c2884b9b82ce) (w 0x1a9c4674bb5879e 0x2bfa5dbc90b1206 0x1f525dcc6370622 0x2eee2ba8b9d0e32))))) (q (q (q (q (w 0x2ef62bd85770d29 0x1a625dfc2eb0651 0xf4c2854bc18cc2 0x128c25483b09787) (w 0x2bfe31b8afe978b 0x2ea25e3c3870a6d 0xfbc34a4bc989f6 0x2e825e5c4cb09de)) (q (w 0x14143f64ba18aea 0x2bbc33b466f8cde 0x2f3e01c8350979b 0xca25e8c6730a21) (w 0x8645d94bd385de 0x2f560c881b49767 0x1e025ebc0250369 0x2f660078019002a))) (q (q (w 0x2a8a5d2c1fd1749 0x19340db4bdb899e 0x192c5ab81b88c9b 0xc4444b86bc96af) (w 0x2a0e54187f68d7b 0x192a5e7c155179d 0x237c5b24bdd9006 0xf241e686ca96cb)) (q (w 0x2f86265869897bf 0x2f8e2ba85790a15 0x1ffa5f2c6610d2d 0xf344b74be78f92) (w 0x1f4c2cc43c98792 0x1f7c2e44be98e7a 0x2fae3aa8af08fbf 0x8fc38b4bed8706)))) (q (q (q (w 0x543d84bef846e 0x2fc64948019001e 0x1a625f9c7530651 0x27041944b5196a2) (w 0x2fd65e08a1c9383 0x201a5fbc44308a9 0x1a3a5fcc4bd096a 0x14c44ba4bfb8cce)) (q (w 0x2de64c08b7897fb 0x13b23e1c7c3036d 0x1f742e44bff945a 0x25d41f9852c8fbb) (w 0x2d2600c19109f6 0x8b40fa4c038136 0x1884333853d0a6e 0x3016346868b0b4e))) (q (q (w 0x1a22603c3b309bd 0x545e74c098cce 0xacc39c87cc9817 0x132c261873c981b) (w 0x132c2618af0981f 0x19841428aa69823 0x2d6e2218b5a9827 0xa3a504ca090e09)) (q (w 0x208434d428f932e 0x6443e1852c982b 0x96c0fa47c389f6 0x554154426784ce) (w 0xdd42384c1782b2 0x14f260dc0e51833 0x2be2313c4710c4e 0x1b2a60ec8f105d6))))))))) (q (q (q (q (q (q (q (q (w 0x142a60fc4ab0b0e 0x9c41a24c2192ee 0x309613888369847 0xad2613c30f182d) (w 0xf12614c7491302 0xd5c1a9815908da 0x14dc11689e49857 0x272c22e4c2d8a7a)) (q (w 0x1c2638481b6985f 0x6ca618c4cf13f1 0x26f434a4c338322 0x23c08e4c3589da) (w 0x25c62558970986f 0x30e61cd83f109dd 0x30e261dc6fd02d9 0x8ec1964c398822))) (q (q (w 0x2eb61bc8bac8477 0x30f61ae85930a15 0x93a61fc0490701 0x65c1594b999732) (w 0x310e0cc82b69883 0x31161f783eb0a51 0x74a623c3750735 0x13ba624c189046a)) (q (w 0x8040b64c4b899a 0x313e4f78b8c989b 0x13b2628c6050f2d 0xbd433b4c539366) (w 0x326064811098ab 0xaaa62bc7a91001 0x19644d04c5981be 0x19641894c5b8b72)))) (q (q (q (w 0x18dc15843138b0e 0x317635286868563 0x1a6a62fc59f0d0d 0x30744f54c61903e) (w 0x1f9c2f34c1d86be 0x2bce0278af298c7 0x286a632c5850a15 0x37408e4a1b883a)) (q (w 0x31a621185e898cf 0x31ae2dd83790a51 0x265c636c4cf145d 0x31c6076896c98df) (w 0xda635d875706d1 0x1d5e3218c5709d5 0x31ce2d1817f0a2d 0x14e263ac63b0ca9))) (q (q (w 0x318263bc537015e 0x31864b285b9037a 0x145a515c1351455 0x1b9c1d84c7989fe) (w 0x155c32a46e78822 0x151427f8ace98f7 0x31ea63fc58518fb 0x13fc63b4c7b8d3e)) (q (w 0x1952640c63b0a8a 0x1cfa641c63b0a8a 0x25ec2df837707ea 0x26ac63d43f5932e) (w 0xd1239fc6310b3e 0x1162642c13f04b2 0xd7c22e4c878b5a 0x322e27d850c9913))))) (q (q (q (q (w 0x323632c89af0d2d 0x1256247849508ad 0xb9a502c2bd1409 0x323e1a2833f05c6) (w 0x191c648c9810fed 0x18b264ac2b51927 0xa6a64bc63109fe 0x19643ba4c9984fe)) (q (w 0x327623e88489937 0x2e3264fcb070739 0xc5c3454ca18956 0x326e13f8c9a9947) (w 0xd2c26b898f08d1 0x2b1434b4469869a 0x120c424498f864e 0xfe635183f8958b))) (q (q (w 0x2b22547ca8f11d5 0x27bc6504ac98266 0x32963f68b3093df 0x2abe1a4834b155d) (w 0x23ca5dfcbbf0d1d 0xd242c2859f0a16 0x2eac2854ca7869e 0xd2c4cd4ca98c8a)) (q (w 0x11dc424499b869a 0x1fdc4bd899b11d6 0x10e427b499b8c8e 0x26744754cab8d4a) (w 0x23ba4cec34b08ee 0x5e415349ef93de 0x44c05a4cad8586 0x28c416807f0162)))) (q (q (q (w 0x20043d484ef081e 0x4ac04982350c8e 0x1d4c19681070de6 0xa1465240a3826a) (w 0x25c36d81e105b6 0x864051889d048a 0xca4196812b03f6 0xd341d687530de6)) (q (w 0xd3c00288fb10da 0x133c5ee8135020e 0x2e0a002c8cf11de 0x25e1a7834d05b6) (w 0x2f1a051c05f0739 0x4c44fb40b18c7e 0x3b42344113848a 0x22dc64d890a875b))) (q (q (w 0x29d44ce800488d3 0x1b6e2508c4e800b 0x4124cec1bb0a71 0x2eac28740a38146) (w 0x29d42334b838c92 0x2a3e54788ee94eb 0x13dc15f86a908d1 0x118c07284c1020a)) (q (w 0xd2c475848708ce 0x1fdc4bd8641069e 0x27241a48459019e 0x1a32234c34d0ff2) (w 0x2edc6538bab862e 0x3284557890b1206 0x514234847711de 0x103c02f8067105a)))))) (q (q (q (q (q (w 0xd2c1c8839b073a 0x26ec4bb83230692 0x11a63fc89c91002 0x20b6240847b151d) (w 0xd341a5846911ce 0x20b2234c7f712f6 0x1fdc4bd834d0696 0x52407280a2905b)) (q (w 0xd2c475848708ce 0x25ec3208349069a 0x239c40089bb0fee 0xd2e1368a708147) (w 0x2abc4858bb71206 0x28c23b88ef1942 0x1164067882d11ce 0x27241918349069a))) (q (q (w 0xb2440089bb0ff2 0xad2051c469113a 0x1b6c051446781ca 0xa9a002c647000a) (w 0xaf415340a3991e 0xd245c1446982f2 0x14424482d869e 0x25c0fd8a20800b)) (q (w 0x1f0204bc329172e 0x195c3f641a5834a 0x2752547c34f069a 0x1b543e049d5899e) (w 0x2f7616382aa9707 0x313e64e83ad11d5 0x241a647c7391325 0xca2002c005189e)))) (q (q (q (w 0x9141964c299852 0x32760c88ab29937 0x1dd25eec63317b9 0x50c27b4ca784fe) (w 0x32c62cf8516995f 0x142c4bcc9790bc5 0x32d615185169967 0x2aba65bc1911445)) (q (w 0x181c64a4aaf8ed2 0x2abc23d88e6992b 0xd3413f8ca4955f 0x188c51a4ca5869e) (w 0x32e620784ea946b 0x317a65dc9af0d31 0x25c1964c5f8c6a 0x323204bc8fb10da))) (q (q (w 0x33c4f84cbd8b72 0xa2c22580cc93e3 0xd0a65fc0ef01b2 0x3022660c1cd0452) (w 0x13fc28d4c098b3e 0x295626d8a549987 0x14fa55ec6351579 0x16ca662c63f070e)) (q (w 0x2b144834cc78422 0x91c2f3499b9336 0x305639c8c14958b 0xdc43428037054d) (w 0x5e428d8517093e 0x1a6a342c62f058a 0xb0432a49bf937e 0xc7450b4cc98c66))))) (q (q (q (q (w 0x1284255890b1997 0x1ce44cb8096999b 0x200c3fc87f70ea6 0x10042fc4ccf8c8e) (w 0x191c4834cd18c02 0x21b45cc4cd3989e 0x266c4f748fb91f6 0x17e24f7cc4f120e)) (q (w 0x1b6c4834b998b9e 0x37c08b46db989e 0x27bc4854cd58276 0xd3c1a48c2093df) (w 0x1fe46694cd78b0a 0xa5c4164cd399ae 0x4d44e4882708b2 0xd241a686470ff2))) (q (q (w 0x313c483899b11de 0x335e0fc88fa905b 0x20b44678bb71755 0x27bc33686db0bb2) (w 0x2abc481482d99a6 0x21244cd88ef105a 0x313c48383ad11d6 0x45c0978cce905b)) (q (w 0x2124002831d01be 0x22dc4f7866d0db6 0x333e6278907105a 0xc746678cd5119d) (w 0x27bc36d8849000a 0x20b6479882d116e 0x45c5db812f012d 0x1164067831d199a)))) (q (q (q (w 0xd241a68291171a 0x1b6c4cd88ef000a 0x240c4f7882d0cda 0x272440187390ea6) (w 0x191c3fb89970ff2 0x335a002cc4f120e 0x4dc19382170356 0x2edc14c8bbf1566)) (q (w 0x1a3c343866105d6 0x22dc13f8ca5151e 0x1d4c39c86d5000a 0x23bc32388030fee) (w 0x1b6c62789071336 0x240c2cf86350cda 0x23ac55789ef105a 0x313c4838849075a))) (q (q (w 0x31ea002c99b11de 0xedc60340978c62 0x1a3c2c285e8875b 0x130420784f68db7) (w 0x212631a89cc905b 0x1952467c6a5142d 0x8aa479c62f0d3e 0x196432187f7132e)) (q (w 0x240e2a588f28457 0xab24cdc4a10d1d 0x273631c817901b2 0x60a4f7c13d0209) (w 0xbd4194420d841a 0x2abe11385d4951f 0x2e360bc82890551 0x29d2501c2531405))))))) (q (q (q (q (q (q (w 0x18fc1c74a758882 0xec25dbc5390a76 0x60a5dfc3d3091e 0x2b3c1058c078072) (w 0x285c34386210a2e 0x30d2627c69f0b3e 0x1a3261ac4ab0cb2 0x2fea63dc3170d4e)) (q (w 0x1b22652c1f506de 0x2be2666c0d101a6 0x643da4ccf8956 0x334e42c800f002a) (w 0x2956259844914a9 0x19dc01286c9177d 0x335e14c86790536 0xae01a802b0395))) (q (q (w 0xac2141c2830535 0xbe433c4cd98d46 0x107c09984ee99b7 0x414040848699bb) (w 0x338618b868899bf 0x18ec441837d1445 0x120c41f4a23829e 0x288e511887b19c7)) (q (w 0x6f639b81bd12d9 0x33960a8814f07b9 0x1abc351887b112a 0x5440a7878499cf) (w 0x21cc43b841d1456 0x2234434848508fa 0x339c67288950d3e 0x28ac241887a9457)))) (q (q (q (w 0x26043a483269457 0x33960a8814f0566 0x14b23ebc7d70b91 0x339e0a9814f06fa) (w 0x534674c35f0a1d 0x2f9c2954ceb82a6 0x51c05a4be78c8a 0x277c2324ced8872)) (q (w 0x33be64982b293bf 0x33c64488151029e 0x2232679c2471451 0x339c2dc88730ac6) (w 0x33d60a9814f0a56 0x53c3248c91056d 0x1a2267bc0ed02a2 0x224267cc4b70b62))) (q (q (w 0x21dc2418cf799ee 0x288c4394cfb88ee 0x33ee67d883e9447 0x10743e589bb15f5) (w 0x220c4468b3706fa 0x154c2b2887310fe 0x21ec0a785690abe 0x11f443b87cb99f6)) (q (w 0x1f246734cfd907e 0x131c1be86d10f2a 0x121444188730da3 0x21dc67e8a430c76) (w 0x33ec43d883f08fa 0x21cc242883e8f2b 0x18ec43b88830da2 0x20fa368c6550c7a))))) (q (q (q (q (w 0x33ec43d86d1058e 0x5fc51846d18c6e 0x1324050812c99fb 0x4bc0a2882501da) (w 0x33ec43d8311068a 0x339c43940a1846a 0x22342a585631106 0x28a40508869048e)) (q (w 0x2c3c3e486f1036a 0x5340a787350e6e 0xb1c368879510c2 0x5440a78aa9107e) (w 0x132623e883e8143 0x33c405086d190ee 0x1bc627f8bc68143 0x16e4448869f1119))) (q (q (w 0x1f243fb852b0c96 0x53c15987351302 0xe6a3cac15302a2 0x131c368482587a2) (w 0xacc39c88210d36 0x33ec43d8151029e 0x1cf43a182fe9453 0x339439c88211202)) (q (w 0x7640a8814f0566 0xa44443886d03be 0x162467d887b0cda 0x1a8c4348b750bba) (w 0x28434f888d0b7e 0x28a42db8c8110fe 0x1f020ecccfb10f6 0x220c67881d916e6)))) (q (q (q (w 0x14aa050c0a10f2a 0x2a9434b41d98a62 0x14c61f0837083bf 0x1f323a1c4ab0e65) (w 0x1e564418ce716e6 0x21b60a9814f15c9 0x221e32c84c70d29 0x53c32c84c7154d)) (q (w 0x21ec264887702a2 0x33c4050889519c6 0x132620f84f08143 0xaf431c83011719) (w 0x21de03781048603 0x21ee136854f03a5 0x220c59b8a4f19d5 0x155c2a5887310fe))) (q (q (w 0x16c22b1c14f0ac6 0x2dba514c3e70426 0x33ac43f4a4f8952 0x220c2a8854510e6) (w 0x1fb43e287b710da 0x54c0a886570eea 0x2b2c2508ca290db 0x2a9e67587bf0f16)) (q (w 0x2a9c43f85450f29 0x158c446886d0c5e 0x2a6444a844119ee 0x2dcc3e68cf48ac7) (w 0x158c43985511106 0xdf4360456399ee 0x18ec441848510e6 0x5440a785630caa)))))) (q (q (q (q (q (w 0x225467b862f0882 0x20fc166883f1532 0x33cc446456399ee 0x1284565887f157a) (w 0x2c3c14c82eb0d16 0x1cc439a8a331392 0x21940a6815116e2 0x1cc4559414d8142)) (q (w 0x5440a786570eea 0x546050886502a6 0x54467b862f0299 0x2254220856310d2) (w 0x1214439414d9532 0x53641f8cf7029a 0x20fc67b82cf10c2 0x19542428a2282a3))) (q (q (w 0x5440a688610f96 0x225467b862f107e 0x28ac41f414d9532 0x17a20a6ccf7029a) (w 0x16c20a8c3d30796 0x53436841538412 0x82639c8ab2829b 0x19142b1cc911565)) (q (w 0x1b461758a468d83 0x534448814f0d81 0xdc2050c0a110ca 0x174429b414d8072) (w 0x10cc300414f8712 0x8d453847958b4a 0x20fe18b8a368f97 0x1d723b9c34f0ee5)))) (q (q (q (w 0xd3c3b7475d869e 0xd3e1a784fc8edf 0x20fa27ec5e1175d 0x18ec63b483f8d4e) (w 0x219631a8c0890c3 0x1cfa434c63b192d 0x18cc1fc473f8d3e 0x21b61878cd487f3)) (q (w 0x2732439c575177d 0x17845c9487f8586 0x220e2578ba68bc3 0x336211dc1310475) (w 0xef43f7488d8582 0x22462ba8b4c8fdf 0x30c2396c6370e59 0x94c6604895826a))) (q (q (w 0x288e3188c4e939b 0x1a121fac4d507e9 0x187429f46858abe 0xa2c43f453b8a76) (w 0x21fe1e58bde8a7f 0xf22511c5571445 0x131c63043c9895e 0xfd620983f49457)) (q (w 0x1152523c16513d9 0x18c4688ccd1496 0xe6c1ce84170822 0x27f2525c0a101a6) (w 0x12ec6654aa789f6 0x2b9600c8c0a9553 0x278a555caab1099 0x25dc4028acb0da2))))) (q (q (q (q (w 0x1b4632487f91392 0x1a34514ca290239 0x2d360c88208966f 0x6445978a090365) (w 0x2ea405d86c6965f 0xa7428782b7004e 0x1c1451989771302 0x13ec002827f0e0e)) (q (w 0x2dbe050819102ca 0x1b1c32d84450c1d 0x8c1e885dd173a 0x1f04287850d105e) (w 0x6d40d98041169a 0x1c5c35f87cf16de 0x6442968c01000a 0x59413f8b2f09f6))) (q (q (w 0x20be05089750aee 0x2e4432e88d10c1d 0x183a597c0a107a2 0x20bc59786630886) (w 0x143c28685dd03fa 0x30040028b4d0f82 0x1040d989750aee 0x13ec0c8852d036a)) (q (w 0x198e0b5829c8c1f 0x180c30485071629 0xda605083688a0f 0x289a417c5cb10c1) (w 0x23ca58ac665096a 0xf843464b2f8aca 0x2dc61ef814c96df 0x167c39f85150a2e)))) (q (q (q (w 0xa745c1850e96e7 0x13dc21a848a96eb 0x93c47d87209707 0xb6415947218142) (w 0x1a0e341852a91f7 0xdf42944b8d8436 0x2f625cec4fb1727 0xc6c3464ba79282)) (q (w 0xb0c62c431b8b4e 0x190c62b84f0975f 0xd742c4850a977f 0x129c22a435d8c12) (w 0x28436483690762 0x2f1e14382b686d3 0x27242578ae108a9 0x1b8c06a4bd9930a))) (q (q (w 0x5c25efc0a10d76 0x107c3994c0983f2 0x30c609d8a049817 0x29b607684d714d9) (w 0x313e3fb897b132e 0x9644184c578c86 0x20c620e84231232 0x3186211841f1235)) (q (w 0x143c28582010b35 0x6400d4c778c12 0x324641b8015001e 0x115c22e836111a1) (w 0x325e05086730b1a 0x13da651c4bb0d1d 0x224225cc4330972 0x33062f185e703fa)))))))) (q (q (q (q (q (q (q (w 0x14341e8858b1439 0x1a52665c0a10a1e 0x287266ac65f09a2 0x336605084d109aa) (w 0x1c9632387251001 0x338e27783cb09d9 0x1e3a672c6cb0ff1 0x2845b5478f8142)) (q (w 0x636050818c96d7 0x1a35dc0a10d75 0x28446840078142 0x1b2605086c891a3) (w 0x1b1a361c0a10d85 0x28438b46c78142 0x1c6605087188e2f 0x1afa38ac0a10e29))) (q (q (w 0x2840f046bf8142 0x2fd60508bf483c3 0x2fba50ec0a11439 0x2841284bef8142) (w 0x28860508a2084a3 0xa0a5ddc0a11775 0x28466b42838142 0x2860508ccc99af)) (q (w 0x33362df85c31299 0x339e06b80dd1211 0x133c529813514ed 0x1b1c380819a99d7) (w 0x4a4021812a8e03 0x1bb406880a10212 0x13bc67183ef0762 0x1ea43a486ef0aee)))) (q (q (q (w 0x151c37840438ea2 0x1bbe36387168253 0x33ac19480050085 0x4d448086990cc2) (w 0x228a021c4cf0d36 0x72a378c92302ca 0x107c41e4ceb80fe 0x2841d84cf1923e)) (q (w 0x10c5f9882099e7 0x44408d4043826a 0x46e00580350062 0x2fce10782050bf5) (w 0x33d627d85b903b1 0x1bee0b786c70df5 0x1b0c38b86e91765 0x107452f46e98d8e))) (q (q (w 0x33de20e85e69767 0x6400780150fb5 0xa4c5ef4cfb926e 0x140c05d80470eea) (w 0x19d4231896d004e 0x2a4c22b84550cf2 0x206440d89c9130a 0x11040028659110e)) (q (w 0x1b241d84293898e 0x12f425a8cd28a07 0x2aec14587b499ff 0x182c2954d018552) (w 0x1fdc39c8a4d056e 0x77c5594d039006 0x2dba0efc1970b8a 0x59414e4b6f87be))))) (q (q (q (q (w 0x732683c27f1a0b 0x2132016c1d3005a 0x4723fec85b0ffa 0x2b9a109c2130422) (w 0x9437d4ae782ae 0x2aca37dc2990536 0x129c50e8c8d043e 0x342617c82f1095e)) (q (w 0x16fc34a83ed0bc5 0x1ffc3f387f7132e 0x13541bb84629a17 0x6841c6853c86ef) (w 0x2ec5ef4d0d8c7e 0x344610d85c89a1f 0x334a689c35b0a05 0x182c4fe4d1588fa))) (q (q (w 0x346625d868c9a2f 0x1fe436a89c915a5 0x24408a4ad39006 0x15fc21a85f69a37) (w 0x18d43444d1d8afa 0x145a68fc57d0b06 0x15f41dc8515029a 0x7bc1904d218b02)) (q (w 0x62429c4d2383e6 0xe8454681b89a4b 0x20dc13889549a4f 0x34ae028838e9a53) (w 0x14dc0dd83a50a31 0x16042be857f0a72 0x6ec1d2853a9a5b 0x34b430885170a2a)))) (q (q (q (w 0xe962c0857d0afe 0x1442696c5191281 0x25dc2da826108a6 0x192c40187f90daa) (w 0x311a130c1650b0e 0x33c50545b586b2 0x2acc07281ad020a 0x311e02f827f056a)) (q (w 0x2672697c1650371 0x26762c0857f038a 0x16e29c805b0a6d 0x2562698c5810afe) (w 0x18bc3444d338c92 0x24a42208a2a9a6b 0x120c23e891919f6 0xf0c1df83b9090a))) (q (q (w 0x34e63c786969a6f 0x265c69dc6591315 0x34fe2678cfa9a7b 0x34d2189c5b90625) (w 0x1e3a69ac57d0b06 0x350634b896b09a6 0x2b3c2fb83a71a41 0x15fc35686310aae)) (q (w 0x349a6a1c5810afa 0x324411a891900ce 0xee41e183bf04e2 0x145c0ae851506b2) (w 0x15f42fb840f0b02 0x14542fb83a70afe 0x22b42c0857d0afe 0x349e0c881b6874f)))))) (q (q (q (q (q (w 0x19c32488030e1e 0x8d41d385591232 0xefc1388c91115a 0x350c4ac83b90786) (w 0x200c3878c32874f 0x17d428b815d0c86 0x16042be8235074e 0xe9e6a18959115a)) (q (w 0x13aa619c0671a4d 0x33ec2558d45899e 0x15642fb8d1d081e 0xf0c1df83b90afe) (w 0x30cc48c4d1d8afa 0x200438787a91a3a 0x1172619c6451006 0x57414b851906b2))) (q (q (w 0x27243fd81910366 0x200c3fc84ab0e1e 0x1ac42fa864519f6 0x18d4463895d1866) (w 0x350c4ac83a70c72 0xee411a82711922 0x22b42be83c3077e 0x1dfc24a871a874f)) (q (w 0x18241b4842501a2 0x16341f68041072e 0x179c297852b0d2a 0x13842dc89b70cb2) (w 0x255447e85730d66 0x29344cb87e712ba 0x1fe43fb87ff1392 0x6cc0db864502c6)))) (q (q (q (w 0x18d40c888c712b2 0x22b411a86390c62 0x25041d38277013e 0x15ba1b4c1ef03d2) (w 0xea629086410752 0x14741d4865112b1 0x15f40d9815d0a2e 0x10921d4c8ad0b02)) (q (w 0x131c26a83cd0efa 0x26dc4ef85e719aa 0x109647e85730b72 0xea226ac4cf089d) (w 0xe9c11a83690322 0x20c21b4c8ad1282 0x179c4438bf108f2 0x1abc4ae8cfb0b72))) (q (q (w 0x1fac32589590d46 0x2c3c38789970ffe 0x222c11a83690e0a 0xf0c1df83b903e6) (w 0xda64a083a712aa 0x16e432c84cf0d29 0x256432187f7132e 0x257418b8d1e8753)) (q (w 0x29ea1d4c3a913bf 0x257419f82eb0942 0x179c41686949867 0x1f9c61985b90cb2) (w 0x1fdc3ff8985132e 0xc5c4ae86490ff2 0xea449b814b067e 0x32f44ae414b92b2))))) (q (q (q (q (w 0x8d40a583331a3e 0x7bc0f482771a46 0xda44a083a712aa 0x2b7419f414b92b2) (w 0x30d440c812f130a 0x12ac32c84c7110e 0xea2416c9290753 0x2b3c28b8c070582)) (q (w 0x131c22788310aba 0x7cc44581e9046a 0x18c469185810afa 0x11e441884d48753) (w 0x113e0f9888b046a 0x2b7638289811939 0xee41d4844f17e1 0x52c1b483c3077e))) (q (q (w 0x25041d389550b72 0x24641be88128753 0x24dc23a892908fe 0x25540a588ad0752) (w 0xda44ef8941074e 0x19c612414b9282 0x24641328d2712aa 0x1fdc3878a4d08f6)) (q (w 0x22b411a86431006 0xf0c5f88cd30296 0x2162132c3b9077e 0xe9e49b836988ee) (w 0x14321d4c6a31a69 0x1ee44ae41a5834a 0x113e35686a312aa 0xefc1e18d1517e1)))) (q (q (q (w 0x9944ac87b98772 0x204e30f869084cb 0x7bc4ae86bd1a69 0x8d40c8844f1532) (w 0x113e132814b115a 0x191440187391615 0x256413286bd8322 0xea2132c8ad089e)) (q (w 0x113e4ae83a9862e 0x5940c88add0365 0x52c11a8265118e 0xb24669414b915a) (w 0x52c1dc83c3077e 0x19144d287f684cb 0x120448c49a58b72 0x108c210893713bf))) (q (q (w 0x9ac648823514ca 0x16e41dc83c3077e 0x21640a5826d12aa 0x30941d48958984b) (w 0x123c50e4c2592ba 0x108453085e69867 0x33ea66ac6590b72 0x246423f8479105a)) (q (w 0xf0c1df83b919aa 0x1204669482d8b72 0x1f9c2f38423126e 0xefc1dc86430ffe) (w 0x20b44ac85b90786 0x3244136895504ca 0xee41e183bf04d6 0x309411a8d230296))))))) (q (q (q (q (q (q (w 0x24642108a6499ab 0x8d4416895919aa 0xefc1358c911a46 0x16e413283b90786) (w 0x52c1368955184a 0x33ec21184d484cb 0xf0c1df8c910d5e 0x13564aa85b90772)) (q (w 0x1f9c2f3842113bd 0x256435986430ffe 0xf0c1df8c9109aa 0x255433685b90772) (w 0x52c136826b046a 0xee46698265184a 0xa620a5c3c3077e 0x59413f81b91516))) (q (q (w 0x20c420f8d2884cb 0x135648c81f31116 0x2792416c03706e1 0xee466948319a62) (w 0x33ea4efc3c3077e 0x2672532c48310c2 0x15f428c85150c22 0xe944a54a8b8b02)) (q (w 0x18bc34343a58296 0x261a612c57d0b06 0x2e9c2c386590956 0x113c1df83b90786) (w 0x120c67d84d5098e 0x152c2a2855112aa 0x15fc323895914ca 0x16041e183bf0772)))) (q (q (q (w 0x113e4ef814b1296 0x34ca4c3c47d13bd 0x34ba227c44f0f72 0x150c48c8ba700ce) (w 0xf0c1df83b90a9a 0x3456308851699ab 0x5740b285391282 0x34760db81b90312)) (q (w 0x32442be823500ce 0x252c13688ad04e2 0xefc1e185810296 0x3472694c57f0772) (w 0x34762c0857d0afe 0x34d628b8c070a29 0x350e2c0857d03d2 0x24640588c4f1251))) (q (q (w 0x1c3c2bf85811a52 0x52c4a5844f1006 0x145c30888309a53 0x6cc0ae81651282) (w 0x6ec68a4d478312 0xe6c1ba853b0a6e 0xd641d289190842 0x16042be857f1516)) (q (w 0x20044dd814b1296 0xefc1358c91089e 0x24a20ddc3b90786 0x1ce415b863f01da) (w 0x1ce42d743a584fe 0x113c68ac8031517 0x240c381d09a93 0x352429d8bb700a2))))) (q (q (q (q (w 0x16041df857f03d2 0x277c164814b1296 0x34a44aa82910376 0x2ede53689288377) (w 0x6ec2bf85810162 0x113c3fb899712f6 0x351a0ddc14b1296 0x1604456857d03de)) (q (w 0x1a24130895c9a8f 0xa641758c47066e 0x350c5d3827f02ca 0x34746a385390c22) (w 0x6ec4568277028a 0x29944ac8d2912aa 0x15fc2c181e9046a 0xf0c1df83b903de))) (q (q (w 0x52c4a585810afa 0x1b54387873913be 0x6ee148844f1006 0x1ac36c80d1000d) (w 0x15c40dc801f0722 0x23f42808165148e 0x1ae2ec8959115a 0x1dbc36384470ee9)) (q (w 0xbe417887190e2e 0x1fe40d680650532 0xad2130c8030daa 0x335c4b54d1d8176) (w 0x23f42b982971a3a 0x347632c827f132e 0x1c54223875d0ee9 0x347414d82f10a3e)))) (q (q (q (w 0x9840dc815f02c6 0x24644ae83f50cb2 0x1ac4a085471a3e 0x23f42b9818b031e) (w 0x1c3c39c87f71296 0x1fe44c288030daa 0x1ce4159827f115a 0x24da035c27f1006)) (q (w 0x1dd2130cae908ee 0x1c54363875d017e 0xa6417c82f10e2e 0x9840d680651416) (w 0x19642b1818b031e 0x15c42808d1f12ba 0x15041ba83871232 0x27c0358bf10c7e))) (q (q (w 0x7a411a85d904ee 0xefc1dc81ef0afe 0x23f42c085730786 0x200c36a87f91296) (w 0x9fc45688011376 0x9c466a8c9080d7 0xb34035895504c3 0xee411a83370666)) (q (w 0x52c4a583c3077e 0x113c401870f13be 0x982035c8ad0376 0xf0c1df83b9046a) (w 0x311a130c14b1296 0x22b41308277028a 0x7bc0f4870f0376 0x200c39c86d513be)))))) (q (q (q (q (q (w 0x2ba2035c06b089e 0x11dc2a08cfb06ea 0x15fc5368bf10c7e 0x16041e183bf0772) (w 0x246440089bb132e 0x5944a589410a8e 0x1c3c13089550372 0x1fdc4bd82350376)) (q (w 0x52c4ef844f1006 0x412035c8ad00d6 0x3454035426181ba 0x142414e406b889e) (w 0xdd4082839b019e 0xe9415b854101ca 0x1b5439c85810afe 0x119c082433384fe))) (q (q (w 0x9fc50580cf074b 0x1344074846487eb 0x1c38d8929088e 0x66c2a086ff0c7e) (w 0xe84392806106ea 0xccc1fa816b0a12 0x15cc2bf85c10b7e 0x1ce44a588fd0b02)) (q (w 0x1862c484210daa 0x33ec34684a1177d 0x4bc0a48339066a 0x200c4ef857d00c2) (w 0x20044dd87f712f6 0x7240e181c70352 0x25742f3855312b2 0x246421085e90b0e)))) (q (q (q (w 0x8d41358c910aaa 0x255422787ff0fce 0x1ac2a48ba704da 0xefc1dc83c30376) (w 0x113a030c14b1296 0x11dc035c929189e 0x364082414993be 0x9dc1a9814501de)) (q (w 0x150c28e85490302 0xd7c4a086391a42 0xe7c1cd805f06b2 0x7a40a4893709aa) (w 0x16042be81ef1116 0x18446382bf06ea 0x113c40089bb13be 0x252c03583871232))) (q (q (w 0xe3403541498296 0x1ae0a5894b0292 0x231a0a4c6111025 0x6ee4ef806101be) (w 0x6ec0828335054d 0x13c45681b302ba 0x6240e189e500b2 0x1c3c0a485410a6e)) (q (w 0x113c4638803057e 0x16040f7857f00c2 0x52c4a589df046a 0x155413a406180d6) (w 0x1840f781e90a9a 0xc9c17582ae80d7 0x1aac21c85f68293 0x15fc430814b926e))))) (q (q (q (w 0x14e20ddc5810afa 0x18fc5db42779062 0x25ec4cb82770667 0x16042bf86470fee) (w 0x9cc13a81bb12b2 0x6ee03081ef03d2 0x15f41ac835f1a59 0x200c3a98a9a84ef)) (q (w 0xce611a83358c96 0x2d521fac8fd17bd 0xbd44ae40e981d2 0xfd4223c8050da2) (w 0x1ce4220845901d2 0x19143fc89c91006 0x3a6032806306be 0x257423b84ab126d))) (q (q (w 0x17d42c184a1144e 0x1840f482750376 0xb9456543f583de 0x6cc0b288c707ea) (w 0x24a431f85410312 0x16042bf885901d2 0x1ac48c85f5046a 0x200c387873911be)) (w 0x256432287f91392 0x6ec2a189410a96 0x7bc03081e904ea 0xe9915a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,6789194545579406041221),(22,8560118009301034123397),(33,53330676514869),(45,9076870068535266394247),(48,15772164273),(53,1058474021040496817),(59,7674750854956036792453),(75,9335174032860353700024),(80,1842008535035191302),(81,5192876272810820787438569567510676),(87,1121523314164293729),(88,8781695141208057897161),(98,124824616366432827151122451),(100,119859250946199),(101,12081062043),(116,8671010155020942639113),(128,292760366608547862),(134,193520556703776),(137,66524815892497),(141,8117549280517546090629),(148,9076870067985376272585),(164,792355376296162953901512335408),(165,616566986126464316113532624992),(166,112163609419941),(167,74357498236005668643004591),(168,1657386791521067056),(169,1080994217999302833),(182,10773132750418941878276),(183,10773348923201055662084),(184,10773348927599370608644),(193,810742502202318980),(194,1026915284316102788),(195,1026919682631049348),(198,2150190453584585897409895756611588),(205,10847144907794660253702),(210,32644723813277031559643172),(211,126455515504774),(221,1058473471284486312),(222,170980367065110),(236,495452590437023782),(239,67077121941551),(240,1769972931565568044),(260,29058572326),(262,810740302977540228),(265,1067474069577007252),(270,170427658133519),(272,15680227885003563122702),(277,8389599319),(285,175926222905361),(296,277330607695589446404865884176),(300,8633945523490613641361),(304,6789122479188201242757),(306,3726512548007251353608),(307,8892384591956164354210),(315,1058473466787340357),(317,186923151294515),(321,51177427936563469212387987540404125700),(327,227069955653670),(329,4612181469918246174807),(336,1026930679088717888),(339,846777897163456660),(344,633901771793477300343650123924),(366,15495814494059871223834),(371,1053947328648847525),(372,9076897086833086128283),(381,14314961665113761153068),(384,1031430430090764457),(385,1053948428361777314),(386,9335106449725394895010),(393,563012082741321776),(397,9445872508950931742893),(405,29319919473864323226796064),(409,1720563090721693927),(410,66526963572784),(412,97314900025409),(419,80273342496835),(421,77380587593311189632098457),(423,213861857525859),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,13134590742770001485897),(436,15772426455),(439,1139539361270186146),(440,112163609419908),(441,125357748953220),(443,1540278906820091977),(448,12027664488512367419398),(449,12027736550504854511622),(450,9445872477612233072813),(455,963883583378350214),(466,93698540142612949106753586),(467,15772344416),(468,139104932946113),(470,15034212557),(472,15053020595190753755202),(474,923326993851793540),(477,932334193106534532),(480,986377388634980484),(482,119860593524899),(484,1711554783766782029),(494,68725986705446),(498,1080994217999442092),(508,9335178538107838931125),(509,129661352860747545828704270),(514,1134990675491045414),(516,1720442135448969310),(530,520012608080166028725480214244888825479184),(547,567633528086656343240893918773883571707945),(550,25637544030),(563,20804984882),(564,8449478083853298245780),(566,76473634987712128990462130),(586,186923352809492),(591,9335097462319832735908),(604,9445818456959444689056),(610,193520556793888),(612,12986944727637813362705),(633,74357239909522245437104278),(638,1639378441399312433),(641,262470492037476332790507159556),(643,4612172462719125651493),(652,1062977070777794724),(655,421967749281312230811522458248172875595780),(664,130305551278212),(665,1121523316177813670),(666,13135613059884743163924),(669,1071984270166769830),(671,1031423831812808851),(711,14020088513050473570349),(715,13429788193594314358860),(716,13429734148748914294828),(717,13429788193594314162220),(718,13429788191944442740780),(726,1603340847750471748),(727,20805115957),(728,1080994217999302828),(729,1135039063399170220),(730,1477290092405588041),(740,13503521126143398363182),(745,131957436235982),(746,131957436039342),(747,131407076245678),(752,37480722203630075017445425),(761,5213203265182545509298726564601992),(775,7261835529744121292993717613133828),(787,609136625549340423124380074134),(806,544961945942671368),(817,11363649242107861958661),(820,74357940935341591244529842),(821,138555311210682),(823,1022576255403432186992226877477),(829,1711436585126035516),(833,1612459098283761702),(834,636377653938286083873711759529),(838,1153060608667254972),(840,1098984424098644121),(861,1751936540138848260),(862,66527366406185),(863,1751958533056086060),(864,8120606758),(865,1787965337157812228),(866,9003074083391569952837),(867,1823994134176776196),(868,1842008532686258180),(869,1878060425020145732),(870,1878038431565905940),(871,73752887558569537844977832),(872,5192923292768438685930323332997161),(873,13825794191),(874,3547445),(875,27716730918),(877,7464553207370559846349260808912944),(878,3514641),(879,3547409),(880,15237560077027937501210),(882,3252501),(883,685850821877394178768682688578),(884,3189150858733708117910822758813858586238697476),(885,3318043),(886,3350811),(887,262463237744553761983627837444),(888,8412679160296561352741),(889,3547423),(891,3219749),(892,3252517),(893,51177306242105847302383458256748167174),(894,3350821),(896,252559716987521837668862312452),(897,3350823),(900,1589797059492626440),(901,4169419059958408093734),(903,3547433),(904,15385134029617613914138),(905,14352044320389790793794),(906,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,14499618272979467206722),(912,18610368442077862137924355328336510980),(914,544979540276461636),(915,3121461),(918,633901773084911518939671339176),(919,846777897162416149),(921,68725987049552),(924,3547447),(925,14794766178158820032578),(926,14942340130748496445506),(927,9335174030110769250488),(929,8389402704),(930,3350845),(931,129202415255684),(937,3547457),(938,3252551),(939,544988887534764112),(940,309519165997544756919897989124),(942,218259904036963),(946,4169450589554852831249),(947,14362869824),(948,2695289),(950,3318097),(951,224307217989731),(952,14020088513050473963612),(953,222108194734179),(954,1878068121400131634),(955,3318109),(956,80273342496875),(957,756685010740740136),(958,12433582936723997425730),(960,1026900988382969956),(961,131957435981998),(962,23689838630),(963,8117414164280978440340),(965,3514709),(967,33551491928950896100589612),(968,9076870068535266418854),(969,68725987008582),(970,77380587593332632860598448),(971,563017031751532604),(973,900800198816596040),(975,864771401797632064),(980,3514721),(981,1134987379439861884),(983,1080944183911415920),(984,963850593599782998),(985,1035908187637710950),(986,83572682702980),(988,16712032342),(989,3449189),(990,3481957),(993,3800484181232660586504),(995,3449191),(996,3481959),(997,9445872482560236527665),(1003,14462751817976295047214),(1005,1008886589873487968),(1006,14905473675745324285998),(1007,15053047628335000698926),(1011,3481969),(1012,810728206269186100),(1014,1860053722890649650),(1015,113811198795911),(1016,15790975944126590918748),(1017,544971293066657824),(1018,107605761594952351419375652),(1021,68727597662268),(1022,1080973871933423697),(1026,15385039458423552778281),(1027,1117012568181407864),(1029,24093081710),(1030,20804460594),(1034,900799097895395409),(1035,66524480446484),(1042,12101555048698482335814),(1043,66524816048160),(1046,112163609419925),(1047,75264524646616316440600673),(1055,139104395829441),(1060,9335137996365948010692),(1061,1080990366486618164),(1072,9187550532977523703905),(1074,9445872508951535780027),(1076,9224493560170953719986),(1078,990898033041555609),(1080,1585388571379613728),(1081,15053034108739421585474),(1083,55616823422429918951276679),(1085,72846303896839356083912840),(1087,229254953050189),(1088,25637544058),(1089,229256563826765),(1091,1720443784515035223),(1094,76473745438468247414636692),(1096,307042076661112988414421516332),(1098,60479649620016),(1103,7047444454062500708488),(1116,564567155771016743521914978452),(1127,9335137994716412084412),(1128,32039596730626465721270276),(1140,12101573072442572177416),(1142,881516073602662532766835114052),(1144,126037453499358650271760452),(1145,9335174032860353724600),(1146,9076766473646993752159),(1148,1878038432035807252),(1149,170428396429350),(1151,5192923329947815094563755007525026),(1152,25636380763),(1153,9335174032860353716408),(1154,123314603042287727034376258),(1156,1116972980930379896),(1158,13577312605488041033805),(1202,12618036868861838114889),(1203,29058547750),(1204,846777897163497605),(1205,25636610142),(1206,188022797295638),(1207,14021056788619290443844),(1208,4612194980717128130596),(1209,25636356179),(1210,1612349146651205673),(1211,3416421),(1212,1607847196761096272),(1213,3383639),(1214,25636610135),(1215,13209264929290070573078),(1216,3383607),(1217,25636610145),(1218,3416445),(1219,16712032471),(1220,1071984270166614182),(1221,210014909112423),(1222,210027525423126),(1223,945901049773373143999855468604),(1224,20804182038),(1225,20804460597),(1226,1612350795918647366),(1227,3383679),(1228,3137917),(1229,9335178535360133562461),(1230,9076856557183004123301),(1231,87),(1232,37783433377478385121067088),(1233,833250051756654632),(1234,66528037625950),(1235,8744567407048492089396),(1236,134702322122872),(1237,9445872512251077689564),(1238,101716972797992),(1239,3137657),(1240,2629753),(1241,2891897),(1242,2629941),(1243,1657386792527913008),(1244,13540387581146570522690),(1245,3514697),(1246,3137889),(1247,495449291633590304),(1248,549490835948273696),(1249,84119082680392),(1250,2548021),(1251,1603336998251692068),(1252,3416405),(1253,2892117),(1254,633895424932924320242417828000),(1255,23690330206),(1256,74357498236005668642955430),(1257,1445708812874547232),(1258,436893148682518560),(1259,101712879157288),(1260,210015110414430),(1261,3449173),(1262,3025572302003441532948),(1264,9445872513898734166197),(1265,13134568224770857803817),(1267,109413085282471),(1268,67076719509569),(1269,3407993),(1270,66524010545172),(1271,8301863579623441465480),(1272,81921737154628),(1273,25636610158),(1274,3137857),(1275,66524815949856),(1276,495447640419729440),(1277,1612356293946564678),(1278,13134536697924198768681),(1279,9113790554088039424148),(1280,6789217058628868161672),(1281,8633945523490613698722),(1282,77380144655277889508679840),(1283,76473782561661419192287373),(1284,19931742246),(1285,169328347742228),(1286,9335178535356911689821),(1287,3137905),(1288,3023207),(1289,1121525515468800072),(1290,25636487219),(1291,9445872508951536042172),(1292,1153060608666992819),(1293,4464621025928227135520),(1294,262470492037476332793191841836),(1295,1098981675520925843),(1296,37480611392548597437677612),(1297,76473745654667421699965096),(1298,202317723689008),(1299,1153060609606779061),(1300,72544293960510362747142292),(1301,4169428084752130916425),(1302,23690453086),(1303,210014305050718),(1304,9335097462319832473764),(1305,3416373),(1306,1153060607593439420),(1307,1153060609002676412),(1308,110511187230806),(1309,84120693293128),(1310,1535786853340037188),(1311,3726683700737352171540),(1312,138548666441821),(1313,9445854497302006636713),(1314,1044936279962443912),(1315,544991083806138388),(1316,3449209),(1317,462838519510479092281156009326779205754901),(1318,3383655),(1319,1585329197751574560),(1320,25636356187),(1321,25636356147),(1322,1139534415481462938),(1323,12544200346373626339399),(1324,25637642334),(1325,186921540542484),(1326,1711436585461653564),(1327,508967237341282352),(1328,24764170350),(1329,3022969),(1330,5050909320894186727917639878410393),(1331,1139548159779283125),(1332,72846562326919316090921136),(1333,15386444595800473632788),(1335,72845197092194933510815880),(1336,9445872482560236716185),(1337,292766964483670048),(1338,66526292525078),(1339,2398346974700297781268),(1340,292766964684947476),(1341,208915598639164),(1342,208915598770236),(1343,846777897163456665),(1344,9445872513900345041084),(1345,25301065825),(1346,10920927384338698674214),(1347,7121289990348647751840),(1348,27918311521),(1349,29059506229),(1350,2695465),(1351,1441220604597805088),(1352,30528956027998686291763270),(1353,3449175),(1354,2271904730338006202848682145497134),(1355,1477288985042165830),(1356,1024087),(1357,175928370536496),(1358,3449161),(1359,34155881083315909804212289),(1360,29319919473868721944264712),(1361,8389599326),(1362,3137847),(1363,13134545706772720951337),(1364,9445872508951536083125),(1365,900803498021822473),(1366,9150454357554480742416),(1367,131957436039345),(1368,95668719894569),(1369,20804182054),(1370,208915598770268),(1371,5111771407403575510474127448834244),(1372,25636380731),(1373,846777897163235461),(1374,9445872513900143747260),(1375,76473745654672370307825840),(1376,169328817643556),(1377,9261364533069014925476),(1378,13577312605486631624745),(1379,68725986730022),(1380,1585329197751713809),(1381,1531279404817858633),(1382,3121493),(1383,9187541525778134745284),(1384,42540184515162581868990440970974199952),(1385,1697907640610619412),(1386,9445602263833211363488),(1387,114907354505308),(1388,5192920853161189796119410466226348),(1389,1477236208014245896),(1390,163284389371945),(1391,1026930678283411508),(1392,14020088513049064480837),(1393,186926976696388),(1394,8634058124478226407589),(1395,8634116660276118233255),(1396,12101573072442572193800),(1397,563012082338594889),(1398,14021056788619290443796),(1399,1603349094557589572),(1400,14610298737421724516418),(1401,9076843046387410083975),(1402,1053946228801650850),(1403,1711436584052219964),(1404,1878069770264805436),(1405,1477236208484032582),(1406,9261364506677514371220),(1407,77380587498732848476881044),(1408,2924873),(1409,544979540276461576),(1410,25636487251),(1411,3481929),(1412,8117414157133011886213),(1413,20804460582),(1414,1531277205123473476),(1415,3481897),(1416,27918286958),(1417,841874491054237761411236986962),(1418,140754468692149),(1419,1022420481855627428),(1420,188572754436118),(1421,1711498158918041660),(1422,12101573059248096681992),(1423,10920927384338228887560),(1424,4868332964281059952614886513688712),(1425,4868332964281059952611038222991496),(1426,7674638252319962153096),(1427,8781690634858913120422),(1428,8892371100950437871782),(1429,12101424440460393652241),(1430,963858841211682832),(1431,9335174032860353331369),(1432,3375225),(1433,1080943079768596521),(1434,1612345298226036774),(1435,633901773527669423098173849748),(1436,9335151509363249086587),(1437,945862663575123158567989649502),(1438,9445872497403912102053),(1439,9298239956233342033961),(1440,9076870068535266418886),(1441,1117019716415586404),(1442,9076838540037124833391),(1443,1135032463845720133),(1444,125355601207437),(1445,74357719596934553157574822),(1446,238051180060713),(1447,186923151482900),(1448,549492487162134560),(1449,6510305312),(1450,20803928083),(1451,544961945942654984),(1452,186926976614468),(1453,186923487027268),(1454,436900847075721236),(1455,9445872510600199241915),(1456,25636487265),(1457,210027525890142),(1458,981897982156210240),(1459,63478101351935289216685842487411720272),(1460,20804755494),(1461,63477776486716707310953479010691432492),(1462,186931808452628),(1463,1153060606586691772),(1464,121509458256037),(1465,5132066197616804108732484799758520),(1466,30528992813381748808515604),(1467,1657386792527913040),(1468,27716730902),(1469,23690199062),(1470,208924121587772),(1471,17614096554156082120664081284723015724),(1472,66526963695648),(1473,5192910949640395843681501287022744),(1474,1711436584052072507),(1475,229256563884124),(1476,1711436585461653596),(1477,210014908588079),(1478,13209264929288661360678),(1479,210013029539887),(1480,307042983687519092713074475052),(1481,13208364209366475923529),(1482,1333156202162733064),(1483,210027525054511),(1484,77380144848956864486310063),(1485,13134568224769045602309),(1486,13208364209366677250121),(1487,20804231206),(1488,195720251220004),(1489,1612345296145506342),(1490,1711436584051941421),(1491,1026940575633997924),(1492,1612345298024325127),(1493,1153060608667254977),(1494,13208332681420103868489),(1495,9002857884217955917977),(1496,1603340847884836932),(1497,4169459609949992198192),(1498,1603336998922854436),(1500,77380587498735597255950484),(1501,307042983687456031321362907180),(1502,25636462686),(1503,544988887400448032),(1504,25636356155),(1505,13134536697925876686916),(1506,15053020599040051101762),(1507,170426852622355),(1508,1612345298225651719),(1509,14094897806459651350560),(1510,114861087508179586625601596),(1511,108312969494662),(1512,107599010086635118155767844),(1513,1441220604597854240),(1514,1333122117302255624),(1515,10920657160112907026437),(1516,1878069772278186061),(1517,8389599329),(1518,9187325324955051303060),(1519,2435204416456364179460),(1520,210014908981327),(1521,195720251220036),(1522,25636487227),(1523,544996034964373542),(1524,2271899778577775274351287710793772),(1525,12064648055249806393410),(1526,2150187984959095415146879673450502),(1527,14905446628855839596585),(1528,981902380337037398),(1529,8892402627796626940069),(1530,7748142940296344128765738736795692),(1531,186923151482948),(1532,1139547059999326328),(1533,9335151509363249086651),(1534,495452590638350377),(1535,563003286044246048),(1536,1612345298226110505),(1537,62871780364736985262334088),(1538,2854839792045954126928880629707672437950742690),(1539,887308094182588581),(1540,10773348927599706152964),(1541,563003285909872657),(1542,24092491814),(1543,14942340134597927993410),(1544,14610298741271156064322),(1545,6308716582),(1546,20871757918),(1547,1098981675520925859),(1548,9076798001593969721415),(1549,9076798001593969074199),(1550,55617265986644105547710537),(1551,15385147569556373119044),(1552,1878060425020194884),(1553,77380144655277889709932689),(1554,1153060609539793116),(1555,1098984424299995299),(1556,292766964483620886),(1557,42041825443638678169279933591151755396),(1558,74357498236005667501834374),(1559,194069976875028),(1560,77380144655277889508679833),(1561,2150170654704944627616125928456236),(1562,563010433071169568),(1563,8117490733720645304465),(1564,106397573627092320303743008),(1565,15089670863666976956420),(1566,13134644785966536564809),(1567,12027664488512367419431),(1568,170431214927919),(1569,1396172512689307655),(1570,1612345298024800335),(1572,8560118005450527875111),(1573,1585320400517718048),(1574,10773389459995748507652),(1576,563016480049487932),(1577,544988887534764064),(1578,14020088513050138124341),(1579,991319),(1580,9002857885867424759961),(1581,4612194984565821636688),(1582,76473782561672966145056988),(1583,9445872513900143747292),(1584,1080973868241920017),(1585,1914091971422060592),(1586,1603411766250586180),(1587,8117414157133347389573),(1588,13577312604388260708369),(1589,13208377720165357969481),(1590,210014305050721),(1591,227056735281249),(1592,22952001623),(1593,73753367372096930460377261),(1594,9445854496202495418552),(1595,901327947572999531092253442116),(1596,9003074085041173471396),(1597,1139543212715376833),(1598,1121526065091354820),(1599,1121523316177797229),(1600,1121527164602982497),(1601,9445854496202428293304),(1602,633896029395852148003835232401),(1603,13135613063734913171476),(1604,1531279404817784852),(1605,1603340847884836900),(1606,8389599342),(1607,29058850869),(1609,2547833),(1610,8255381526),(1611,462804790492092637801318799560721647697926),(1612,169328817643540),(1613,1441187617638187025),(1614,170431214952489),(1615,1914069978505052168),(1616,186925366124611),(1617,9335178535360133865660),(1618,626471413061316077540284399778),(1619,1878068121400131637),(1620,544994935318528068),(1621,76473450434700800018350225),(1622,8449455562006065258644),(1623,9445746397716005126337),(1624,76473561187228334476247204),(1625,34156213174253781957345348),(1626,604186074354943536045479108789),(1627,463924093772152873),(1628,1585381974309847132),(1629,8188272734),(1630,68727597834343),(1631,968373436022988947),(1632,61147003104704680988997221355635703874),(1633,9003056070092773687460),(1634,8781695141207319584934),(1635,1135039063399170237),(1636,9445854497302006735029),(1637,484580867991042345405566264820243863289892),(1638,131956831281231),(1639,1878069770600349756),(1640,9445818463007429746864),(1641,119860593524888),(1643,34714098371530974360876913147404806476809793323014),(1644,262472003526792244406432153644),(1645,14020088513049064284205),(1646,1585320401457192977),(1647,5030592243527534587363922174705809),(1648,9445872513900345131201),(1649,1585320401457225760),(1650,1697916439925325892),(1651,1116976830227726456),(1652,1603336999258365988),(1653,55617081717386495296479377),(1654,72846082459332233862955144),(1655,8120582182),(1656,9298059812248247607377),(1657,262470492037476332792856092678),(1658,508963389520461862),(1659,13577312605487772540976),(1660,42540427933790804778689814218281549996),(1661,1008926177124515936),(1662,9335097462319832539309),(1663,139103053660312),(1664,604171565474004522549808013446),(1665,1697917539570728982),(1666,11363649242107862130708),(1667,1387164214124421140),(1668,6287856498715756348456182368149557),(1669,1697924137312157775),(1670,8560329705974398263431),(1671,2435204417556077133828),(1672,13503521126143398363185),(1673,2150158270770895451292580360273924),(1675,13134536681430517702697),(1676,1153060608667295932),(1677,505136361888357661698847539332),(1681,1925311),(1682,9076870068535266394151),(1683,1333122117772058632),(1685,963883583378350217),(1687,10920927384338698674184),(1688,1108014716520554631),(1689,25234964715),(1690,604186074354943536044875022504),(1691,1121525510100099175),(1692,945823066051963421149261938732),(1693,210015110439015),(1694,227057540669543),(1695,1008926177124515935),(1696,945823973447362953717261746220),(1698,193520556802128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c22c80cf0291 0x150446388d10c22 0x59c0b283eb10fe 0xe840c4818f02ba) (w 0x3a40db81b9073a 0x23f42c085730afe 0x1c3c3a988df046a 0x26ec3fc89c91006)) (q (w 0x152c4ac86451002 0x1ac48c835f115a 0x9d40dd85431282 0x3a60f7806103d2) (w 0x11645ef8d0f16a9 0x194401873911fa 0x26ec1af839d00c6 0x19143fc89c91002))) (q (q (w 0x25640748375115a 0x9d42a189410a96 0x24640f7806103d2 0xaca0a4c1bb00d6) (w 0x1834304850f035a 0x111c0a442e586be 0x3a41ba839d05ca 0x1ac48c85f506be)) (q (w 0x25dc401873911be 0x191440089bb0ff2 0x150c4a0854b12b2 0x1840f482750376) (w 0x34ca074c8ad03de 0x8d44fb41498aa6 0x15fc43089590377 0xb9603088df0b02)))) (q (q (q (w 0x24641ba82770e49 0x18fc058899d0a6e 0xb9427384c71252 0x16042bf886112b2) (w 0xdd457d42e581d2 0x18fc40085411376 0x15fc26389290c86 0x25044aa841d0b02)) (q (w 0x153c0e1891912b2 0xb9403585530a92 0x2f120e1c93701d2 0x16fc2e0858b0e32) (w 0x2f042758cf70bd2 0x1ffc4cb87a90fce 0x107432187f71002 0x24644ac894112aa))) (q (q (w 0x1ac2a985490a9e 0x3a411a88fd0ae6 0x25620e1c1c3126e 0x15fc0e18861066a) (w 0x237c49b82350b02 0x1ce414741c380c2 0x191c147c8030fee 0xcb409182b885cb)) (q (w 0x237c11a8189051e 0x200c39c875300c2 0xcd41998538866b 0x265c4bd85810afe) (w 0x24a2199c6470fee 0x216423b810513e2 0x9fc15a80e506be 0x37c42c4335825e))))) (q (q (q (q (w 0xcd446382a707eb 0x71c0e481c3133a 0x27dc39c806b1232 0xc9c17585491282) (w 0xccc0a488030ea6 0x18446f823501d2 0xbd4651895c80d7 0x184430f82a9118e)) (q (w 0xc9c175806b038a 0x71c0a488030ea6 0x8d42be85830666 0x18446f81c301d2) (w 0x11d423f838e80d7 0x18ec2a98d310a6e 0xefc2bf806b12b2 0x1ae0e180e90b02))) (q (q (w 0x80c6228c411439 0x181c301865f079a 0x262c4db85e717ca 0x8d447e85730b72) (w 0x29344c0806b1296 0x118421240e9932e 0x1a6c3018b930a52 0x9bc4aa85b91316)) (q (w 0x1ac4a58235106e 0x5264cb8a4d12f6 0x5220e1c29708b9 0x1a343528279013e) (w 0xbac17a895d0976 0x15f40f781e9064e 0x200c3a987f7046a 0x237c32387ff0fce)))) (q (q (q (w 0x4dc0a441c580c2 0x200c3a98235065a 0x191c3ff87e70fee 0x71449b806111be) (w 0x18dc4be895c838b 0x190c3fb8997118e 0xcce012816c8393 0xcd60ff82030a19)) (q (w 0x25541378131106d 0x237c11a89f701d2 0x1ffc3f387f700c2 0x237c11a83270c86) (w 0x190c401875300c2 0x1096241885881d3 0x2b42223c0e912b2 0x25544ae826f0d3e))) (q (q (w 0x11041be8a2b0f26 0x11f424289291232 0x15f41df83b90afe 0x216449b806b1296) (w 0xbb41798718889f 0x2564223844e88cb 0x26d419340e981d2 0x113e612895c888f)) (q (w 0x32e226ac5b91129 0x30942fb84e78942 0x25ec4ae87a10d3e 0x11041be89650f26) (w 0x12144948919098e 0x252c2be857f08fa 0x7a413a885900d6 0x52c07481ef00c2)))))) (q (q (q (q (q (w 0x9d4139857d0afe 0x7bc03081e901d2 0xa7431c88c68297 0x57405d80c30a2a) (w 0xd7c13b86c31282 0xe6c031806506b2 0x1c6c3bf8429073e 0x118c5ec84d115e2)) (q (w 0xdf42208a7506ee 0x23f42c0857d0ae6 0x200c36a87f90cb2 0x20044dd87f712f6) (w 0x30e035894b0c8a 0x24dc06183691251 0x17dc352895d1232 0x24dc2bf857d0872))) (q (q (w 0x9d42ec814b12b2 0x7a40308273013e 0x30e07488ad03de 0x1ce40c88ba30565) (w 0x9de3fb8a4d1006 0xfcc1c086c90ebd 0xf4010828708c2 0x9dc0d982b90d2e)) (q (w 0x6444b58d270566 0x200c38787390cb2 0xe4432287f7132e 0x17dc352895d0186) (w 0x15fc2be82730872 0x24dc0f781e904ea 0x3a4456814b12b2 0x8d4030806b1296)))) (q (q (q (w 0xce44ac40c391fa 0x30c03088df0296 0x3a61af8aa68187 0x52e25084ab089d) (w 0x9ce32d84a70ce9 0x24da19cc1910565 0x252c1be8425196e 0x176450988ad00d6)) (q (w 0x7bc03081e904ea 0x11f449443698186 0x24da1b4c85906d2 0x237c11a8475112a) (w 0x15944aa85b900c2 0x1ac4a580c306d2 0x113e2208aca86ef 0x25743508c250942))) (q (q (w 0x33dc2f289370b0e 0x1f1452689c90fc2 0x15a448c82351726 0x16e42af894109f6) (w 0x30c1b4856512aa 0x24a21b4c06b1296 0x19121b4c36906ee 0x324c15c437784ee)) (q (w 0x1d4c54d83a688c3 0x18446f82351006 0xe9e1b489590c96 0x8d419382eb18b1) (w 0x1fda231c06111be 0xe9c494864b0292 0x7bc13c809f04ea 0x25640308a6303d2))))) (q (q (q (q (w 0x724231409f86d2 0x200c463875310b2 0x30c0e38647038a 0xe9c1b4892912b2) (w 0x71635e88ac8293 0x2564035894b0292 0x5261d3892906d2 0x256403581c51295)) (q (w 0x7161d3892906d2 0x237c11a81310fe5 0x714137883700c2 0x25aa0e3c36912b2) (w 0x25741778c3d19b2 0x71c17583350d12 0x250427d8b9d0b8a 0x17d42b3855b1232))) (q (q (w 0x23f42be85730b06 0xe9c494806b1296 0x25dc0e281490c32 0x1fdc4cb8a4d0ff2) (w 0xda44ac80c30c96 0x18604f806111be 0x1a3a035c5bd1439 0xcba04fc95d0c6e)) (q (w 0x34dc4a540c3852e 0xf0c1df83b914ca 0x1842fc89550b02 0x52642c857d0afe) (w 0x20644a089c91625 0x15f422088870526 0x15fc430894b0b72 0x12ac35689550b02)))) (q (q (q (w 0x1a8c4ae86af126e 0x216423e89290292 0x71e69e8808838b 0x1a6c40d8a9318e1) (w 0x15fc430894b0b72 0x131c34f89550b02 0x1a8449b847d1252 0x13aa0e4c8590292)) (q (w 0x103c4ae84ab145a 0x13840e486b70bf6 0x15fc03081c50292 0x11f449484c70afa) (w 0x71617a80428293 0x21640a48483126d 0x2b2c2838a3c8293 0x52c220897106be))) (q (q (w 0x25542c3847d1252 0x5242a889190a96 0x19441d4895d10b2 0x110454841c98292) (w 0x24a448c837d0296 0x252c42c847d090a 0x34f43db414b8392 0x524328814a8393)) (q (w 0x7a621289368297 0x724285414b8296 0x207469d41c986be 0x34dc42c42758f92) (w 0x155c4aa85451296 0x52e0a4814b1282 0x113a13cc4cf1869 0x12845ce87c51392))))))) (q (q (q (q (q (q (w 0x18bc34387b90b72 0x154c4a5857d0b06 0x15a448c855f1282 0xa4e0a4856512aa) (w 0xa4c4ae85870391 0x15944aa85691232 0x252c2af894109f6 0xe6a0e4c1490aa6)) (q (w 0x26fa149c50b1602 0xe9e2dc8369899e 0x237c09a83a9883a 0x72435089370296) (w 0x15a448c856512aa 0x52445685531296 0x142c1c985e28393 0x206440e89770fce))) (q (q (w 0x161c13a89951a76 0x13ec2dc81c912ba 0x252c4a0891912aa 0x154c2af85690aca) (w 0x32dc0e4c149115a 0x252c509892906fa 0x9d60a489550a96 0x20dc03382450f85)) (q (w 0xdf413a89370872 0x7240a588df1252 0x25042a5894b1426 0x15fc2fe81490aae) (w 0x261c030857d12aa 0x9d4328814884eb 0x16e42638bfc84eb 0x15444a582750392)))) (q (q (q (w 0x24a40a4855d1282 0x46c0c2414988f2 0x246420e89d48237 0x9d40e482470292) (w 0x28720a4c14b11be 0x5220e4c58b0b12 0x5260a588df026a 0x52e33a8acd1595)) (q (w 0xa620a4c14903d1 0x27d419341e982ca 0xd7c22c42759a76 0xe4e2558c1c86fb) (w 0xee62878c4d0a15 0x1a521dfc2810531 0x2fda1e1c4cb0b86 0x1f3a212c35f094e))) (q (q (w 0x1b1c5f744418d7e 0x10a63be8428889f 0x118e0b383670a1d 0x160c31b831d1945) (w 0x176c64644d18afa 0xb5614882d48a0f 0x179a2a8c4af0ce9 0x28722aec3ed0b7e)) (q (w 0x63c361456397ca 0x1152328c7150ad3 0x91c19346bd960a 0x196c24786748efb) (w 0x197417886768eff 0x170438a4793943a 0x1f0e4d883268f73 0xc9a3f9c6590811))))) (q (q (q (q (w 0x7f42f148138486 0x1e6425848318bce 0x1e661e7873b8e76 0x1bfa443c4a909e1) (w 0xfc41cd46ff83c2 0x1bfc0cd488b87da 0x25964fd898a8dff 0x256411584d112b9)) (q (w 0x11dc494422b8292 0x8ae42c822b09a3 0x21624b8c30f0675 0x323c401497b81ae) (w 0x231c0a489590c8a 0x216426889370456 0x25ec3a3422b926e 0x12ec5d544d180de))) (q (q (w 0x10e42fe47478d52 0x52462b8958926f 0x261e301852a92f7 0x28724cac5b90812) (w 0x1d0417e499d87de 0x1a9c4ae47418d7e 0x1d4c09a832892bb 0x277e3258803136b)) (q (w 0x237c115814912b2 0x2acc0d5829893cb 0x1d4c39c86d5064e 0x184097897093e3) (w 0x25724fdc859057e 0x108c4aa85fd0956 0x27ec27684ef081e 0x8ac030857d0afe)))) (q (q (q (w 0x20dc0a2897092bb 0x192c40087a912ba 0xafc0a4895900c2 0x337441b495d90b2) (w 0x25c648c883780fe 0x25024fdc95d13c9 0x2ba41af89550a86 0x150429c8375073a)) (q (w 0x6240c8894b0c7e 0x24a411585810afe 0x348c4fd4a1392f6 0x28ae09d885893f7) (w 0x150c48c8ae912a9 0x14e44a08375070e 0x5940d6863f0a82 0x327414c81891296))) (q (q (w 0x1ce436a89bb1566 0x9fc32288031002 0x24a411585810afe 0x22b40a4895912f6) (w 0x72a4aac9fb118e 0x6240ae847b12e2 0x1ea413f8ab30532 0x200c40087390daa)) (q (w 0x25ec494822b00c2 0x255416489fb118e 0x34ca4aac9e510b2 0x255432249718292) (w 0x2d2a4aac14912b2 0x6240c8894b0c7e 0x28824f2c5810afe 0x13b40fd82370956)))))) (q (q (q (q (q (w 0x22b41158573065a 0x298e23d885893f7 0x8ac50981af1535 0x26ec4018753115a) (w 0x4d44fd4a659002 0x25541158a6511f6 0x1ea440187390ea6 0x24a453189191002)) (q (w 0x5244ac864b12f6 0xe4c250809e93f7 0x160c48c835f11da 0x8ac0a489590afa) (w 0xfd4656847b1282 0x24a43fc89c912ee 0xb0c4aa82eb12f6 0x25c442c88c713f6))) (q (q (w 0xe4e13f8466813f 0x28721fac36108b9 0xcb42518411042e 0x15cc27684ef19c6) (w 0x2acc09a822b11fa 0x25ec4948a631232 0x1ce43a982ed05e6 0x192c40087a91006)) (q (w 0x256404f822b12aa 0x257204fc8df0292 0x27c0f981ef0642 0x24a44f28ab283df) (w 0x190c401873912f6 0x7bc463814912b2 0x15f610185e883e7 0x292c229839909d5)))) (q (q (q (w 0x18fc2a089ed06ea 0x624509894b035a 0x7cc48c8ab3193a 0x23f42c085730afe) (w 0x200c39c897b1252 0x1ea44dd87f91392 0x256411586431002 0x22b40f788c70292)) (q (w 0x119e649846683e7 0x27b40ae84d10395 0x216403080cf0056 0x412015c14912b2) (w 0x11ec48c802b106e 0x24a45158ab30312 0x1ea411588590592 0x190c40188010e72))) (q (q (w 0x25640f788c712f6 0xae04f81f30292 0x9fc0a4846712b1 0xae0f788c70056) (w 0x8aa030c35f11e1 0x271a015c02b099e 0x526565809f86be 0x145a0f7c1371935)) (q (w 0x34c36141f38c6a 0x13460ae89ec8457 0x15ce39e81610e2d 0x15fe352831d1501) (w 0xd961b28bc308a9 0x27622c0c4930fd9 0xebc258458387e6 0x160e1f88582875f))))) (q (q (q (q (w 0x19da41bc65b0f2d 0x195c34a48598b2a 0x1a9455448ad8d1e 0x237e32e8676918f) (w 0x6d247ec5e312a5 0x24660c88d271812 0x15d42bd8c5511b9 0xbcc0b4829e9253)) (q (w 0x216617b88589283 0x22e24a5c2850e2d 0x255615f80df061e 0x237a226c44d0a75) (w 0x1aa41a248df85de 0x91c51249598622 0x255609d895492bb 0x2f5a4b8c13b0675))) (q (q (w 0x940dc497b803e 0x15e43f649c7803e 0xfcc2f149e58af6 0x2ad44ad49fb87d6) (w 0xbcc14f4a138aea 0x87c38a4a2b82be 0x298e0028d0e9497 0x1b42532c5c10d35)) (q (w 0x57c28f46d186be 0x2bc228fc16504fe 0x1cf43b94a6d8cbe 0x1dce3b987ec94eb) (w 0x2a4612082390e29 0x2bc22cec3d30b39 0xefa549c4af094e 0xeac1d743bf85e2)))) (q (q (q (w 0x1b8608f86e0875f 0x31ea554c2bf054d 0x138c39d4acd8b3e 0x5460a8873a95a3) (w 0x542106c0310419 0xc9a0a8c55d091e 0x6442974b0185e6 0x1a4c2dc8772960b)) (q (w 0x1dce2a185148d27 0x60a589c01f0741 0x13fc3b94b4b8b56 0x269c46486350ee7) (w 0x7d25aac8c11186 0xac2f941f58056 0x2b660158ad88be7 0x2bd21b7c02b06dd))) (q (q (w 0xac55b4af58056 0xc0e0158302956f 0xc12173c02b05cd 0xac00743058056) (w 0x23fe01588fe801f 0x5212cc02b04b1 0xac00c40158056 0x2e4e0158c048033)) (q (w 0x28a133c02b04cd 0xac64240a38056 0x280e0158a02973b 0x2b925d1c02b1949) (w 0xac5734ae58056 0x2b9e14287ec8057 0x5c25d5c00517bd 0x2b9a0b8c1b30402)))))))) (q (q (q (q (q (q (q (w 0x18e43484ae78cba 0x2f0e00787e8976f 0x235a5ebc2470bd1 0x2f7e42888bf12aa) (w 0xbea5fec5df0741 0x545e142fb8d7e 0x1bc0d34bc38032 0x3c00c877a834f)) (q (w 0xc043338cf8980b 0x94c1c28a0311fe 0x18dc1888959140a 0xe1630889fe8603) (w 0x330a33ec2f50cf9 0x7e419349598a92 0x1c5a4ffc2990df6 0xab2502c2ed05e6))) (q (q (w 0x143a604c15902aa 0x23c2d84c2589f6 0x30d608e868f011a 0x1442623c36f0d19) (w 0x5e44ac4c4d8b0e 0x3743ed4c4f8c72 0x98c0fa4c5981ae 0x5e461a4c7184ae)) (q (w 0xc7415582a70c4a 0xf9c0484c858c6e 0x5cc2bf8c350d1e 0x32b408e82a70c4a) (w 0xc7406f8969175e 0x1a321f3c6370586 0x38c3da4c358416 0x5a414c4c8f81b6)))) (q (q (q (w 0x546024c9185e6 0x324e11e89f6980b 0x5cc0488625140d 0xa9c08e82ab190a) (w 0x3132503c9690c6e 0x1aa41804c8588a6 0x344a180c637182e 0xd243cc4ca586c2)) (q (w 0x32e62e08696996f 0x25dc4e484fb06c9 0x1a5c68883269987 0x1a9421684f699ab) (w 0x33e62e085e499b3 0x1bbe06880d30ddd 0xe6a1a5c6a70695 0x1e0c29c43cb8796))) (q (q (w 0x344627c853c9a1f 0x31d2540c6a11501 0x5d45184c758aa6 0x34562e685389a27) (w 0x25b2264c1370991 0x281a4b6c4c71632 0x2c6618e80df0272 0x317a68ec0df1959)) (q (w 0x156c28b4d1f8d4a 0xc7453f4d218b3e 0x348e2d581f494ff 0x1eaa693c5cd10c1) (w 0x145a694c07900de 0x2bd41534d2d8a62 0x1d4c3f54d3181be 0x1a5c2db85388fd7))))) (q (q (q (q (w 0x34de11381d29a67 0xe1269ec9cb1595 0x7321c2c0df063a 0x33e26a1c19f04aa) (w 0xdc2984d479716 0xab401bc51b0a2e 0xad2298c61d0c3e 0x5cc0fa4a15942a)) (q (w 0x2bd415582a70512 0x352666183b095eb 0x1a8c1fc861b0ca9 0x65c29543f98c66) (w 0x28f422a4d4b8b7a 0x1e2c30187f0947b 0x1fc62c38455147a 0x332a3f5c7eb0659))) (q (q (w 0xc5c45a4ccb8c06 0x353e10f86969a9b 0x2ada6a8c42f0121 0x1e2c5654ab786e2) (w 0x11a458b80369aa7 0x28f61af8a3c9aab 0x14ea67cc23d19f1 0x1b544ff4d578b6e)) (q (w 0xa447c49ff8ea6 0xa64284867c9ab3 0xbd45198985199e 0x287233ec27f0956) (w 0x129c50e4d5b8b7e 0xd7c3f84d5d895e 0x357e22085988fe3 0x13aa63fc35918fd)))) (q (q (q (w 0x19524e5c4571396 0x12ac3f84d618c62 0x4ec18183448fe3 0x5540ab81cc9ac7) (w 0x359e01681869acb 0x20326b4c6211a25 0x92c19641bd837a 0xbcc0b7424b826e)) (q (w 0x115a6b5c29b053a 0x2cda3ccc4590f32 0x2845e24d6d84da 0xdbc6388b989adf) (w 0x31c46684b998616 0x156c2cf8b9910ca 0x33460ff87409733 0x1cea6b8c0690741))) (q (q (w 0x34844474d738832 0x29343074d2182aa 0x2dd439183671aeb 0x59427d8add053a) (w 0x58c28f4d7784fe 0x35e656e81b68a3f 0x6e247fc22511fd 0x17446694d7b846a)) (q (w 0x34f42754d7d83ea 0x35fe20f8b2a9a7b 0x1f043db870f1ae9 0x9fc27d81650a1a) (w 0x2ba60338ae89aeb 0x28fa5cfc981173d 0xd246524d818c16 0x2a063178a808693)))))) (q (q (q (q (q (w 0x46a0dec4d70379 0x2bfc3468667041e 0x2bf65a48afc8237 0x2dca652c6650d15) (w 0x3b40de4b738c5e 0x1ec13041bd84fe 0x9862e08a1c80f7 0x1a642e085bf1995)) (q (w 0x146a665cbc10d36 0x2d2e31a85151696 0xdb61b681810a35 0x18026c1c0a10ebd) (w 0x99c1b58ae50856 0x10ae28b85150cca 0x74a572c6351961 0x10aa501ca451406))) (q (q (w 0x18d455e88650c42 0xac501442b8b3e 0x29163d184ea9407 0x280e16480851405) (w 0x2c3c3e484630c1d 0x13ec398873512ee 0x2652658c27f02ca 0x14f24caca4d132e)) (q (w 0x6a416a4d0f9a1e 0x361e31a89449b0b 0x99a215c5590855 0x5e46aa4d8990ca) (w 0x18844174d55857a 0x7d2417c68919fe 0xbac0214d8b8b4e 0x363e11185f89b1b)))) (q (q (q (w 0x363a658ccb11939 0x27d45294d8f845a 0x3646539832913eb 0x145a076c0ed12d9) (w 0x1a3a4b6cd35040a 0x2b026c9c665096a 0xdd41494d958daa 0x5326cbc40f0b0a)) (q (w 0x1884567851716de 0x167c34f862f157a 0x150c63c4acf8aae 0x135612384d498f3) (w 0x36665a68821145d 0x1c2a6cdc6c71409 0x17046ad470b8316 0x348e3338d229ab7))) (q (q (w 0x367634386211a69 0x764410860b12cd 0x1a2c691868c83b3 0x16145eb4d2386de) (w 0x368612388949b3f 0x245a5c3711695 0x16ac61a8a309b47 0x30d611e8a049463)) (q (w 0x348a546ca8d11d1 0x16ec0354d238976 0x16ee0af829880d7 0x29da584c0dd1611) (w 0x126c08849f593ea 0x6de03181b69b4b 0x369e13f84470535 0x1e52094c63f0251))))) (q (q (q (q (w 0x18dc2bf47958d4a 0xfe616083f88aff 0xdb2690c15b1a41 0xd34468436d8c72) (w 0x23460fe8bba869b 0x2d52313c63f0c4d 0xaf41804b558cda 0xf9e09e83e68603)) (q (w 0x280a57acc0915e9 0x133c5644a038aaa 0x2eee31a8d229593 0x722298c6110a61) (w 0x155c5b941c98aea 0x302631c8d5496e7 0x2e32035c57700d5 0xc745034b8d832e))) (q (q (w 0x183e0b2860e940f 0x287a0a8ca2502a1 0x3482512c637063a 0xc441804d218c6a) (w 0xf9e25d83e68603 0x240a64bc575192d 0x18745b949038c76 0x32d455e4097812e)) (q (w 0x7645174b738b3e 0x19428141d98b72 0x199c6c545038832 0xdbc691c68b0d1a) (w 0x1a240a983449aab 0xe6c281839c82a7 0x1c1c53587048a07 0x27d64fa83288e0b)))) (q (q (q (w 0x762535c65f1439 0x2f0451041d98322 0x18dc18486ce9b17 0x2a3654681b89b53) (w 0x4dc21189d30495 0x46e58a811a8497 0x13da281c3490a05 0x27e24e9c11d1aa2)) (q (w 0x46c5134d518b82 0x328a08dc31d0976 0x18dc514811d15fa 0x46c352831d0976) (w 0x289e0e4850a8237 0x310257ec9871315 0x1c6260ac5c5182a 0xdc26d5c243047a))) (q (q (w 0x34d21d1c3a307ae 0x36b627f8c790416 0x2bd26d7c0d31b35 0x2d7c0fa4af581be) (w 0x1a2a5afc637063a 0x1bea6d8c6210c2a 0x1c5a37dc1db05da 0x30d417682f31aa2)) (q (w 0x36ce11b8a1c9aa3 0x30d61948c350659 0x23fe19f88ff0689 0x734016820f030d) (w 0x89611281f49b6b 0x31d616586a318e9 0x1b6e17583250db5 0x369a6dbc2810535))))))) (q (q (q (q (q (q (w 0x36726dcc2f30486 0x195c6994d9d9462 0x32aa699c61b0c42 0x50c47f4cab8282) (w 0x6e26ddc3170d52 0x12ec6dd40c38186 0x1d4c38780c29b77 0x179c2c887b88187)) (q (w 0x2bc454884190bd2 0x1ee630682988b23 0xcaa548c18b1565 0x1b1a195c41d048e) (w 0x103402e4dbd80c6 0x1a4a6dfc38b0a82 0x1c643ef46938d8e 0x1b162c286c48fbf))) (q (q (w 0x7a26e0c63518f1 0x9fc0f44447888e 0xd14114830483d3 0x21453742298686) (w 0x150c6d64dc38592 0x340c3244dad8b3e 0x78c0f383209a07 0x1b544bd8d0483cf)) (q (w 0x35d464587c10e1e 0x35d60c8827f02ca 0x17f26e2c6211579 0x10b466c8dc78816) (w 0x348e1828d229b93 0x17440d1838b0a81 0x288c3108cb48347 0x167c62f873f142e)))) (q (q (q (w 0xc6c5af438b8aae 0x1cfe12d83048637 0x1cb265ac2370659 0x296462f472d8622) (w 0x296632587f7132e 0x35326e5c25d03e9 0x6444ca4d4d863a 0x305e60b8866932b)) (q (w 0x37362dc81911a05 0xd8e032836311d1 0x254a6e7c1670365 0x13fc2b7495d92ba) (w 0x16140ae851d0a32 0x2cac2f481b906b2 0x15be1c8824900ce 0x374644d86a7115d))) (q (q (w 0x370e0ab8dc310e9 0x6a1a5c2c90695 0x4c0aa815719d6 0x23f2675c017001a) (w 0x145247ec5750aee 0xb921ebc3db07ae 0x4bc41343db8322 0x1bee14086fa9ba7)) (q (w 0x2cf618e8b3d16bd 0x73a5afc2eb1ba5 0x1a9c47141cf844e 0x1afc38e4dd38d3e) (w 0x14240dc424f849e 0x107412388e917ae 0x1c763f38b07161e 0x307a528ca511995))))) (q (q (q (q (w 0x126425f4c1f86be 0x4541ec84f5097f 0x23f2665c0b7023a 0x28fa47ec953083a) (w 0x5941af8b750c1a 0x3c00c8778947f 0x15dc5f34dd5802a 0xd7c5f145798af2)) (q (w 0x2d062e58b4097c7 0x27625f3c6b1195d 0x10fc2384caf935e 0x19460c586509baf) (w 0x16626ecc0450e01 0x4dc27743d187a2 0x14e44f385369bb7 0x58c1b089dc93cf))) (q (q (w 0x377e31a85b09bbb 0x23026f0cc5711a9 0x1a32643cadf190e 0x22f218ac5a7062a) (w 0x267c49645a7933e 0x379662b88789bc7 0x1d1a6f3c99f10f1 0x25dc5d84de98b0a)) (q (w 0xb404381d29bd7 0x37b61af8bb0810f 0x2fc26f7c4070bf9 0x18444d54df1933e) (w 0x132c2df869a9357 0x37d635c868c9be7 0xec22ddc2f90b75 0x11dc3ed4df7894a)))) (q (q (q (w 0x10842b74df98956 0x243620d890c8adf 0x2ba26fdc5450a35 0x18241be4ae9953a) (w 0x14f26ffca3f1bfb 0xe1c700c15702b6 0x22f2701c8790c7e 0x11d46f34e0598ae)) (q (w 0x35862ab8d609c0f 0x1eca6b2c26d1ac9 0x370c501888f0b72 0x4c006801703ca) (w 0x2c9a0f2c39103e2 0x379a0f8c15b02ae 0x21044498a0388fa 0x37062cf8dc0964f))) (q (q (w 0xd94392888b15a1 0x180c302835f1596 0x26ec34d8881092e 0x20044e48977132e) (w 0x1e0432287f90fee 0x7ac0aa87831b82 0xdd43cd888910de 0x18fc29c85b70a7a)) (q (w 0x3444b8c570f62 0x55c0ad8013002e 0x14e42db8c8c83d7 0x7ac0ab815b0c7e) (w 0xf2a0f5cde5110a 0x1b141cd43cb879e 0x223c123841d0bd2 0x15242a186350ef6)))))) (q (q (q (q (q (w 0x554009800d002e 0x7ec5fa449782b6 0x138c41389f7196a 0x1dec63b8acb09d2) (w 0x1ebc39e854f0fa6 0xe6c20e841110fe 0x240424b878106be 0x21bc009800d002e)) (q (w 0x272440187531112 0x1fdc4cb87f912ee 0x1ffc3f388011376 0x21f224bc8970c8e) (w 0x22064c186c588ee 0x265c44084970d89 0xdd43cf86470fee 0x7ac6f2888503e2))) (q (q (w 0x5c009800d0f36 0x11dc5b0887c83d7 0x16dc32587f7132e 0x28520f5cde503d6) (w 0x1ec224bc739132e 0x3400b8c5708f6 0x7c20f5c1eb0026 0x261453e4a15870e)) (q (w 0x2c9a568c6430ff2 0xde41cd4dc398ae 0xa1450e4c45988a 0x123c2578237047e) (w 0xc9c1598c8d07ee 0x26144cb896b14f6 0x1fe43fb87530e72 0xc7444b86451006)))) (q (q (q (w 0xbac161877b0322 0x5540ac82af055a 0x1e7c0f5888910de 0x344338b271082) (w 0x219a0acc0170026 0x37e460e4de581be 0x5c44b847b0f36 0xaca6f3c013001a)) (q (w 0x1b0c1be8df9817a 0x30f41bf8af1069a 0x13ec444886f084a 0x25dc4e488030e72) (w 0x1fdc5268b350ff2 0x11ec43a4e098c8a 0x6442318c011c12 0x29346f382c30ef6))) (q (q (w 0x19143fc87f712ee 0x18e444b878109f6 0x1ec46f281590c6e 0x370c009800d002e) (w 0x210459381eb10ce 0xf1622483c482b3 0x55431a859f0a39 0x2f2415b477b82b6)) (q (w 0x1be4361816f0332 0x3006444886f0e2a 0x1ec419481350d89 0x344208dc30f3e) (w 0x2c9c4d880170026 0x293c19285e68d8b 0x222443785b9120a 0x21fc30289e89bcb))))) (q (q (q (q (w 0x379469087811986 0x240464e8a1d10c6 0x1fdc4cb87f910de 0x1ffc3f388010f52) (w 0x310417682f30e32 0x21f432388030e72 0x7ac17a889708ee 0x1ec4362888904fe)) (q (w 0x1e7c4208b271b86 0x564009800d002e 0x8ae068822a82b3 0x265c0ac85c316c1) (w 0x11dc43e86470fee 0x5c6e187b103d6 0x2c9c4208013001a 0x6641bf852e82b3))) (q (q (w 0x14be222845683d7 0x2c7400d46c581a2 0x3400b805f00fe 0x280c4204dc38026) (w 0x379623e88409407 0x379e3d8847b1081 0x34501890918ae 0x166a704c013002e)) (q (w 0x1b1c1a687d315ce 0xf340b4816b1802 0xd7c6f68ce90742 0x72c3c0805f09f6) (w 0xb246b2826d0ab6 0x218c07380eb032e 0x176464e82b51566 0x2224437815702aa)))) (q (q (q (w 0x1ce413f81591082 0x29343fc89771006 0x192440089bb0fee 0x280c4848e090f36) (w 0x21be0098017001a 0x14941a6865f194d 0x2c0c1b0835b0692 0x72c210805f1b86)) (q (w 0x22240ab815519d6 0x223c40089bb0ff2 0x3ac0738ab310de 0x218c164827f056a) (w 0x19244018739193a 0x280c4848e090f36 0x5640098017001a 0x2b2443e45259082))) (q (q (w 0x9ac00d884108ee 0x56464e88630a4a 0x200c39c8c570f62 0x242432488010f52) (w 0x4c00b800d1406 0x2d8200dc86f111e 0xa3c0c8886303ca 0x265c0ac8841099e)) (q (w 0x22043d841e58fee 0x4c006884118ae 0x149644b89af002e 0x219c1888637182d) (w 0x224c3198c2690df 0x219c15f886f0a4a 0x6e0ac88410036 0x149643a84851081))))))))) (q (q (q (q (q (q (q (q (w 0x149448481e50c89 0x21d4009800d002e 0x14a430183c283cb 0x190c3fb8a4d132e) (w 0x6c2e181e506f2 0x381c43e401b964e 0x1ec2440c01b03cb 0x242462b89af88ee)) (q (w 0x5c00d887d1102 0x6e4208013001a 0x5623f5c7eb19ed 0xf1461548818646) (w 0x3400b85410712 0xf160ad81570026 0x2422581c99712e5 0x307c5224b2798ae))) (q (q (w 0x2a5c28e4c018956 0xf140f885a906ea 0x16e42db88850c7e 0x225c31a831716ce) (w 0x1f9c27584a10956 0x1ffc4cb89bb0f52 0x55432487f71002 0x2204435841d02b6)) (q (w 0x5c006899f0f62 0x7c444243c58026 0x7c65b385b90b6e 0x15043d985271565) (w 0x4c00680170b6e 0x2a5e1ba815b02ae 0x180c38f89fd0499 0x2f0434a8b9703c2)))) (q (q (q (w 0x178c67b858b014a 0x184431b87e9152e 0x225c1ba831703e2 0xd7c60f8afb11d2) (w 0x1ec4440886b1112 0x200c39c8a1b133e 0x1fdc4cb87f912ee 0x12843ff87e71376)) (q (w 0x191440087a909d6 0x3400b83c50f02 0x3002052c41d0026 0x30bc27541f1883a) (w 0x2946f28892849b 0x3400b899f0f62 0x25ba052c4cf0026 0x2d821e2c35b0b1a))) (q (q (w 0x1c7e32187f7132e 0x2fac1c0486b8b72 0x14ac61f85289103 0x219c15f886e9113) (w 0x28542db871e952f 0x315c3d8886b110a 0x3448480a510ea 0x380a38fc013002e)) (q (w 0x1fe243ac54718ae 0x2bb250ac64b170e 0x191c3fc89c9130a 0x1c7c052852495db) (w 0xa44160886e814b 0x79605281e48a4b 0x2c9a38fc659131d 0x3400b801303ca))))) (q (q (q (q (w 0x3400989ae83cb 0x342c684486f802e 0x21f44378840931f 0x263a052c1e5014a) (w 0x11dc3da41e58ce6 0x19cc09a8cfa8ce7 0x2941da83bb0782 0x263e253867890df)) (q (w 0x11c24d7ca1b0f35 0x2e1e2608b2781e6 0x24221e2c4af0789 0x11f423d8cfb135e) (w 0xed4669886f08ee 0x21be05283c10776 0xeec1e084771a7d 0x334c43789af876a))) (q (q (w 0x2941e083bb076a 0x14dc11685d490df 0x11d426f4beb8a7a 0x137e05283c10776) (w 0x137c238847d01e5 0x29431e835506a6 0x18fc4d78b2689bf 0x1fdc4cb8d3b0f66)) (q (w 0x1eac55186430982 0x2424052835506a6 0x2e1c34c49af89be 0xd541a9861b0cae) (w 0x1fdc4cb8a67014a 0x21bc5b284770c92 0x2941da83c10776 0x34fc4d784df1212)))) (q (q (q (w 0x2941e083bb076a 0x15040c4828e935f 0x1a6c3d985b70c7e 0xd5c32389af145e) (w 0x29426f890906a6 0x18fc43587b2935f 0x33ea435c4df1212 0xeec4358a678ce6)) (q (w 0x21ae05283b50782 0x28bc34d8b450f65 0x62407284710982 0x1fa413f8ab3056a) (w 0x1fdc39c8997135e 0xd4c1ab86451006 0x137c48480a506aa 0x12ac275435590d6))) (q (q (w 0xf041aa8df089bf 0xd5605283bb076a 0x84c28e820b0f0d 0x84e53287168417) (w 0x1e1e30286031479 0x1045f647b38cea 0x107457d88e913f6 0x1fa61af84a90946)) (q (w 0x21ae06c80e10f61 0x1ec24d7c0df13dd 0x1ec24f7c07500da 0x28824fdc06f00f2) (w 0xcba16dc2db0cb2 0xaaa51ec2450262 0x1a0631b86250d02 0x27244bb809f08a9)))))) (q (q (q (q (q (w 0x2d061c48b40964f 0x6925a2c24719ed 0x2b20d2c19109f6 0x3582056c0b70806) (w 0x91c0d944038d5a 0x2e1e12387ea96cb 0x442600c1e30ba9 0xbc432844998932)) (q (w 0x13b41f68426982f 0x104c6b943ed89e2 0x18c427f8dfa884f 0x30ae1888cc6984f) (w 0xd4a617c62f1b0d 0x326a01ac035018e 0xf245df40c78262 0x71c33b43538956))) (q (q (w 0xc4c11a834505d6 0x20a20e3c6590b0e 0x2a9458543138eca 0x8cc04e497d92fa) (w 0x8ce4058974813b 0x202e40787bb1bd9 0x52a0e3c6af038d 0x203c3dd850b0c12)) (q (w 0xbdc6ae414b8ee2 0x3572407c5bf05de 0x180c6104b0b8b7e 0x161c2f189a10fc6) (w 0x30fe11881f49843 0x1c6c608865f0811 0x8ca204c75b0eaa 0x1f3439c819116d2)))) (q (q (q (w 0x117c2d3423392ea 0x22f423e88448f9b 0x212c5a249758f9a 0x25cc5654c9b9192) (w 0x23a4031838299d7 0x1a0a684c41d15f6 0x308a341c7390f8e 0x31dc1be47c7827e)) (q (w 0xc4a611c9c912ee 0x1a3459b85850282 0x84461f41419192 0x84616f86010bfe) (w 0x322a189c1231545 0x26de2c589b703f2 0x152c32a861510c1 0xa143284c3f8c76))) (q (q (w 0x78c2c28d349917 0x1a0c40d4d3f9342 0x178a341c6971042 0x10244444d61883a) (w 0x35ce52689970813 0x9e2405c80b0f65 0x25d44654279825e 0x370e12085e89b0f)) (q (w 0x19aa641c6311905 0x1276174862d093a 0x96e12d83051b11 0x2d02066c28d0199) (w 0x16843b943058c7e 0x2d062678a1a8cd7 0x381204ec40d0139 0x133c3ab4d8988ee))))) (q (q (q (q (w 0x3796250840f0eaf 0x361c6f284f5117d 0x29344cb896489eb 0x171c22049658b72) (w 0x722220cb910b36 0x8042208df30b82 0x21126f2c50b0a1e 0x142c56f8dfb88f6)) (q (w 0x22dc2e085bf0392 0x197c301869b1782 0x1fe44bb8e050d32 0x14044ba88cb0c86) (w 0x232c6fd8e049c0f 0x140456f8dfb92ea 0x143c10084409c13 0x231445b8e090a16))) (q (q (w 0x197c301869b1782 0x190c3fc89770d32 0x381c4b589751196 0x1a64301897306ca) (w 0x190c3fc89771392 0x310a220c9751196 0x17ac3454c439752 0x1a9c12d45eb8d1e)) (q (w 0x151c116853c84b7 0x175431f838709fe 0x265c220422d8ba6 0x110626786450fee) (w 0x35122e9cc7708b1 0x381e2548c7790fe 0x2c32577caef0d31 0x150c1824b0d86b6)))) (q (q (q (w 0xe6c1f9869a860b 0x22dc5c884cb0822 0x19b46fd88bb0bb2 0x33a428582011c0e) (w 0x26ec3fb899712ee 0x27245ad88010f52 0x37ec45d86430ff2 0x1a62703c9751196)) (q (w 0xe0c1cd8e0989c6 0x1b8c3aa80d50006 0xe6a001c71315e2 0x104434a8e0b87e6) (w 0xe0c1ce4e0d8996 0x1d54000801f1c1f 0xdf47068af10006 0x182427d8b0d1596))) (q (q (w 0x2b7c5ad8e070c06 0x381422f88c5116e 0x1fdc4cb87f91392 0x230432188011376) (w 0x25d44658dfb1176 0xe8402083828007 0x10442754adf8736 0x15246864e078996)) (q (w 0x24342b14e1189fe 0x16e427d89b71a96 0x9c43588936921b 0x352e6f587e2926f) (w 0x37ae0a28271016d 0x1442508ca110bc5 0x7ec1964e1383fe 0x37cc4868cc09c2b))))))) (q (q (q (q (q (q (w 0x2324425841d1a76 0x240446188c5116e 0x385e2088c4a921b 0x2f364bb89851799) (w 0x179270cc2310ba9 0x344a6a5c5b91a96 0xdc2689c4ff0a92 0xdf2019c03307c6)) (q (w 0xd7c2c383e38b5a 0x8922d6c9771392 0x24ba103c2df040e 0x18245ba422598ae) (w 0x2dd622c860d05bf 0x5540528dc1111d 0x18e46394897912e 0x1ebe1aa87ae98e7))) (q (q (w 0x11b270dc0a5111d 0x315c4af446d8892 0x38c3d74e1d9256 0x267c42740db81b6) (w 0x387e4cf88a281c7 0x232a710cd891195 0x1dfc50e4e239c0a 0x192a3bfc96b19f2)) (q (w 0x2a52672c35f19ca 0x86c2ee83f7091e 0x1d4c19386990d2e 0x2df43fb89971006) (w 0x196462a83d30cda 0x1fe44c282f514f6 0x1dcc5b88dc08437 0x181c6774a7b8b3e)))) (q (q (q (w 0x33541e989b896e3 0x123c32c87fb0cee 0x200c3a986590cf2 0x1fdc4cb87f9130a) (w 0x323455183f70c8a 0xaac14583549373 0x2df615386390302 0x5542cf855903e5)) (q (w 0x56e052888f02b6 0xbdc19381fd0ced 0x2ad41e6882483e7 0x26ec3fc89850796) (w 0x34821e6c6431002 0x1dec70d40a5814a 0x19de3178de28ab3 0x386a3bdc62f18e9))) (q (q (w 0x55401a48259aca 0x1496292888c806b 0x32aa446c1391611 0x55459e488f8976) (w 0x2cf62418e209613 0x10aa052c0a51731 0x18d46d6442b8d4e 0x31d63538d229733)) (q (w 0xe2a0abc1570451 0x81c10842298c62 0x8462bb87de840f 0x37221c5c27f0c1d) (w 0xd7c593460f8d4a 0x2c9e31a8b728fbf 0x2e4a5b9c6351b39 0x34c6ee4b939c02))))) (q (q (q (q (w 0x29465d08a509957 0x23522b7c1a90add 0xdac3354ba1864e 0x14e411189e686d7) (w 0x2be43fc42238bf6 0x19ae00787ae8bf7 0x1dd64f28a750ee9 0x18e462781791a59)) (q (w 0x80456049e589fe 0x200c36a82f914fa 0x33224f3c7f9130a 0x33562b28a758d5a) (w 0x221a677c99f1245 0xc7408e4887882e 0x37844714cf98976 0x3bc07887da9a43))) (q (q (w 0x34b616c82b49a47 0x18fc27f854713a1 0x35960708aa893a3 0x1a9c2cf8ac31579) (w 0xbbc6ae4d9d8c6a 0x5e41d182229b5b 0x13fc31f85370302 0x18e42a1877318f2)) (q (w 0x249423b88548447 0x267c49243a3933e 0x279e4f386469b93 0x34b4101858d16fd) (w 0x8925bfc6790cea 0x267c497422588ee 0xe82700c4751bbb 0x16e41194e1b968e)))) (q (q (q (w 0x6442dc86829c43 0x27244bb85349c4b 0x36066c089dc8a6b 0x1fdc39c8a4d12fd) (w 0xb241a1497f9006 0x3643d54e2784da 0x2455b4e2981c2 0x13fc5f58c2d0766)) (q (w 0x38ae3858a04956f 0x37fa1c7c38f1859 0x34f26b7cacb1ade 0x5840d24d3d883a) (w 0x38b62db8bb2834b 0x1d603a806d0f55 0x1eaa717ccf712c1 0x24ba718c0f101de))) (q (q (w 0x66a719c99f08f6 0x23ec0ae80eb184a 0xbfc15381dd1a5a 0x2f14381874501be) (w 0x251c5a388f11872 0x1ce4148890b12b6 0x26ec3fc89771006 0x6a432388010f52)) (q (w 0xbac68e82eb0722 0x4d44fb832903f6 0x66e32388030ea6 0x8dc4ef89971b15) (w 0x27dc45987f7047e 0xa444ad819b0c8e 0x66e26788e5026a 0x66a0eec1fb1441)))))) (q (q (q (q (q (w 0xc3c719891f0586 0x33c429f8e1a85ff 0x247c02f807f1a52 0xbfc15347039c66) (w 0x24bc23b893d0586 0x4ec0cd42ff933e 0x66e719891f0586 0x66c08287690e05)) (q (w 0x267c4978e310586 0x24f20cdc2ff02ee 0x24bc0cd82ff88ee 0x11f44b1419b933e) (w 0x267c497819b0e07 0x110c22283488337 0x66e06f819a8ed3 0x1da622e876908ad))) (q (q (w 0x41403a8cf11a89 0x1ea47038769019e 0x19243fc88011392 0x3c401d801112b6) (w 0xbfc48f899f125e 0x38ba68ec99f125e 0xfcc4a88b29167e 0x24641c14b3f86f2)) (q (w 0x2f1457886fd0eaa 0x2d1c1af8361167e 0x26ec3f38d7f073e 0x200c40087ff0e1e) (w 0x192425184a919e2 0x267c497890b12b6 0x13c17f883d123e 0x280402f807500a2)))) (q (q (q (w 0x22cc148847b1a3a 0x3c401d80110336 0x24ba008c99f125e 0x2d1a48cc99f08ee) (w 0x25441cd838d1652 0x25840c4819107e6 0x10446f9828f0d36 0x24bc48c893d0996)) (q (w 0x1fdc4cb88b3133e 0x66c32288011376 0x8fc54d4919923e 0x25cc0c58b0d143a) (w 0x242c4ad8bc1051e 0x1fe44e488030ea6 0x133c3fb89971202 0x22cc48f8645127a))) (q (q (w 0xafc47289190336 0x267c49784770022 0x464cf892f08f6 0x258403a84211079) (w 0x251c1a485430172 0xe7c56d839d07de 0x251a03ac95b00be 0x1d456d853909fe)) (q (w 0x267c497863f0b6e 0x77454d407580be 0x1914401875313be 0x2f04147818b03bb) (w 0x256c23b893d099e 0x265c4cf892f0522 0xe7e45986450fee 0x133c49e44218336))))) (q (q (q (q (w 0x24664cf892f08ee 0x254403a83f317d9 0x6240c8818f161a 0x2d84480828f12e6) (w 0x27244cf890b12b6 0x26ec3fb89970ff2 0x11ec48f86451002 0x2d8c1128105127a)) (q (w 0x108447282bf1232 0x200c3fb8739132e 0x38a44cf892f0c8a 0x1c0c0cd88b30022) (w 0x24ba008c99f125e 0x239203ac99f0e06 0x4ec03a819b073e 0x13ec65440118022))) (q (q (w 0xdf41e9834c80eb 0xd320cdc35f08ba 0x12bc214422588c6 0x30f4112439f894e) (w 0x265c52842258c12 0x1e8c3d089770843 0xcd453e44299592 0x1c0e4c289770b2a)) (q (w 0x383248cc47b1175 0x251e1be819b0c0a 0x16f43f682db064d 0x1d5405e8d0909f6) (w 0xec4578834d0d92 0x2bec5ad83f30336 0x18c2c4858b06be 0x1c741b18bd7158a)))) (q (q (q (w 0x1d4c4e489bb0fce 0x1fe43fb88010ffe 0x231420e864b1006 0x117c6fd88bb116e) (w 0x25d446582471c0a 0x12846a68140817b 0x140464386cb019e 0x25dc4e4835f0bb2)) (q (w 0x37ec45d86490ff2 0x23344ba88cb0d52 0x22d44668de9116a 0xd7c46289468283) (w 0x344216dcdfb1176 0x6b4461850f0c7e 0xada0d6c1890322 0xd7c287860b14c6))) (q (q (w 0x1ac68445bd92ee 0xfcc5788755173e 0xb6c2de81b119ee 0x22dc46285890b16) (w 0x265c401873908be 0x2d6c3ff87e70fee 0x6b403183631392 0x23a420e872506ea)) (q (w 0x20044dd8141117e 0xd7c32487f912ee 0x15c44658e051176 0x25d42ec85011bf6) (w 0x37b43f4406b8352 0x50445f806b0d96 0x381422f88b7118a 0x26ec3fc897706be)))))))) (q (q (q (q (q (q (q (w 0x19243ff87e71002 0x25d44658dfb1176 0x21146c488be80d7 0x25d4465806b017a) (w 0x2f63248d8680d7 0x22fa0a0cc1f1231 0x2f43fc8141167a 0x211403587cd117a)) (q (w 0x2f61348dca80d7 0x50609a84cf16a1 0x3ac36341ad8cb2 0x34ac5798c2c8363) (w 0xec42cc827284d3 0x123c34c42db8faa 0x91c4fb43638cbe 0x7dc54a85628b33))) (q (q (w 0x37041ac8c071872 0x13142cc88c916aa 0x22dc4628cb5110e 0x200c3a981a90a42) (w 0x1ea44dd87f7132e 0x25d446586471002 0x158e2808dfb1176 0x1d6c0c486f702e1)) (q (w 0x18c1ba83830a82 0x1484474839b00ca 0x18643474171883a 0x16f638c82da8b33) (w 0xc8c0018d4d142d 0x133c66e46198d4e 0x1ea442281451052 0x25d446586471002)))) (q (q (q (w 0x340c4bd8a628e3b 0x230c0f581910ed2 0x381c2fe8a7b0b6e 0x13d431a859f04b6) (w 0x22ec30c80030942 0x23144338dfb0d4e 0x1fe44e488030e1e 0x20043d487f7149a)) (q (w 0x25d446588990c8e 0x25d45ed88ca89eb 0x13d44c188cc8c33 0x22fc32387f7132e) (w 0x14b227ac9751196 0x10fc30482b71836 0x150c3c8452d8c1a 0x6442db88c30c7e))) (q (q (w 0x181415986970312 0xa1c15947918c1a 0x1b8c5aa80d50322 0x1154389835906c2) (w 0x14043c88b0d08ae 0x200c39c85d90006 0x231445b87f91392 0x381c3fb89971202)) (q (w 0x20043d48dfb1176 0x1b8e4ba88cb0c8e 0x230c510819111f5 0x27dc4138563047e) (w 0x200c39c8753196a 0x25d44658647119a 0x2e643474563918a 0x1a641ed86571186))))) (q (q (q (q (w 0x167c250856309ca 0x265c00186e30c6a 0x23342d386470fee 0x186444c89751196) (w 0xf6e45f84f5116a 0x13944488b851439 0x80c0b88b6b06b6 0x18fc27f85b70b82)) (q (w 0x107464d8cf717ae 0x240419688451232 0x22d412383271be6 0x315c71188b7118a) (w 0x1c3c3a9806b1182 0x265c3fc89851006 0x20043d489bb0fee 0x232432587ff0fce))) (q (q (w 0x232c44c88bf07b6 0x186445f44f592ea 0x25d43ab88ca8ac7 0x319c4224619883a) (w 0xd6428e820d0306 0x9046e181710b0a 0x18fc27f8a1d03ee 0x230c2db85c10b7e)) (q (w 0x13944ca8bc116ce 0x186425084a90946 0x158c46686351a9a 0x315c71188b7118a) (w 0x200c387806b1182 0x20044dd87f7132e 0x232c32587ff0fce 0x232420e832312ea)))) (q (q (q (w 0x226427a871d07b6 0xf6c4648b41117e 0x1ae4ba88cb117e 0x1ae0358dfb1175) (w 0x8e011802916ad 0x13fc29b85b50a29 0x5c62db884b0c7e 0x330434b86051619)) (q (w 0x22dc280863502e2 0x232420e88cd1202 0x90620e8d4482e3 0x20043d488bb1192) (w 0x37ec4ba88cb0c8e 0xc46643db917e 0x265c267897289eb 0x25d446586470fee))) (q (q (w 0x1f3c2cb45b5917e 0x14042da8b0d0e26 0x23141ed85d909ea 0x381c3fc89c9116e) (w 0x37ec45d88010f52 0x191c3fb89971202 0x158c4ba88cb117e 0x2ec5d4834887b7)) (q (w 0x664143834889eb 0x13e427a82b9056a 0x156c31a8b550a2a 0x115446089a706b2) (w 0x1ac4628acb08ae 0xd3227ac5d9119a 0xe6c1ce8417003e 0x149c59488c28b2f)))))) (q (q (q (q (q (w 0x165c460818906ea 0x1141a4876919ca 0x111415982b50d2e 0x231427a860d0c0a) (w 0x1fe44e488030e72 0x1ea470389bb149a 0x24046fd88bb1002 0x22fc32387f7132e)) (q (w 0xf6c2b189751196 0xacc13e846c89eb 0x16a41c481891786 0x18d40b885370a72) (w 0x230431f84ff0a92 0x178c67285b71096 0xf6c27a88c9083a 0x1ce40358563119a))) (q (q (w 0x265c3fc89c91006 0x1ffc3f389bb0fee 0x191c40087a91c0e 0x25d44658dfb1176) (w 0x16dc5b043db917e 0x133c5e081dc89eb 0x190c3fb8997118a 0x22d410a89751196)) (q (w 0x22fc25588cd18f6 0x1a3a0eec3db0942 0x7741b78ba31ad2 0x128403588670c6a) (w 0x22fc1ed84ab119a 0xf6c25588cd0006 0x167c00141dd917e 0xa2b1c4ab119a)))) (q (q (q (w 0x23342b181dd0ab6 0x22fc03583db0956 0x25d422088ca8007 0x110645f81dd9182) (w 0x12a422085491219 0x265c52687f912ee 0x190c3ff87e70fee 0x25d4465806b07b6)) (q (w 0x37ec45d88bf0006 0x158e290890c8883 0x256401a812f022d 0xd64236810d021e) (w 0xac1cd8bc306de 0x14e41ba8389033e 0x33042d485b70a6e 0x13fc6898df302e2))) (q (q (w 0x158c461863f1c22 0x22dc43385010c6a 0x272446684a30952 0x265c52687f912ee) (w 0x20043d489bb0fee 0x12ac32187ff0fce 0x232c03583db0942 0xc464841d12ea)) (q (w 0x11046fd88bb117e 0xe2d388bf03ba 0x2bec1be83751bad 0x20044dd87f91392) (w 0x211459e8002806b 0x1ae1a684588007 0x18dc12d86cf04cd 0x29c4086c26d0622))))) (q (q (q (q (w 0x5c615f88790d4e 0x24b20eec30f1861 0x5c400886ad17b6 0x7760ee86b11242) (w 0x11741e48b130d8d 0x2e2c6ae8a1d0e2e 0x48c1a48bd313ee 0x26ec4e480e701d6)) (q (w 0x200c3a981f31002 0x13643fc89850cb2 0x1fdc4cb896b09a6 0x2f6450e43db8c8e) (w 0xae43068285043e 0x1ce464683db056a 0x1964401875303e6 0x134c26c87f9130a))) (q (q (w 0x191c3fb899712d6 0x13bc0fd899c87b7 0x2e3c4808bc119c6 0x265c3d4832916c2) (w 0x200c3fb88010ea6 0x259a220c13513ee 0x120442745638316 0xfc61f885288b2f)) (q (w 0x1a0a1e7c3cf15c1 0x31a22d3c19116e2 0x150c63945b58fce 0xa14388461989fe) (w 0x32e45f446cf8cc2 0x25ac34b83f7143a 0x287411e8be88dc7 0x1c7670387688e23)))) (q (q (q (w 0x28ea3abc2871915 0xa3c8c641133e 0x4341a247cd861e 0x2a6442747e98622) (w 0x12ac22b48299bba 0x17b62f6896c908b 0x336a425c317159d 0x38a393c5bb0e4e)) (q (w 0x2266426886788f2 0x2e3411047918f22 0x22d610e85c5032e 0x17140cb8b970441) (w 0x19743cb48b7843a 0x654559465d85e2 0x22f63c88e1c9177 0x246c45e847b10b5))) (q (q (w 0x22fe62b884e917b 0x2492460c54d1c05 0x110c5f448c398ae 0x59422b845d079e) (w 0x2b4c10189c9130a 0x191c57687970ff2 0x2fa43c948c58cb2 0x29f4100829e9193)) (q (w 0x4442f48cb85f2 0x5f60be8d64919b 0x10ea486cc571245 0x380449e49198802) (w 0x25664cf8920928f 0x21ba4b3c9cf09d9 0xb14512831d12d2 0x25a66078c3490df))))))) (q (q (q (q (q (w 0x4dc6bf80c30ed5 0x19c546413780ce 0x25d617b871892db 0x1caa3b2c7651045) (w 0x12ac0a4499d9aa6 0x1cac3c587290f7a 0x1cae09a89d48293 0xbb4223478b848e)) (q (w 0x18246c049a78502 0x1f7c52249cf947e 0x126624c811493ab 0x1ef41d080630449) (w 0x36c2112c35f160e 0x5944e749df8942 0x36346d849cf86be 0x172c1c4853a9403))) (q (q (w 0x29160e2892e947f 0x29f631d854b14e9 0x368a08ac4bf0229 0x1e0c2ea8c2d0766) (w 0x67c68a44bf89fe 0x36e06d8b7c8bab 0x313c342802f0be5 0x13fc31d8a4313ca)) (q (w 0x320456c45f38a8a 0x1a162a581e30b9a 0x67c6a182551acd 0x163c3c9425583c6) (w 0x20a63bd88288f27 0x12ac57586411475 0x2a643bd89e59bba 0x290e414877b1bba)))) (q (q (q (w 0x1ab413686851ac5 0x20a45218a991256 0xb2c412877b1bba 0x120c49046858aa6) (w 0x2a646ee4829909e 0x1a1634288290ef6 0x25644cf8483109d 0x2a640d688d49053)) (q (w 0x290e41486850956 0x2b4e4cf8a2513f5 0x2ebc0cf8d371311 0x2626569831d15ea) (w 0x2aca569c4a11631 0x1d4c39c832d1892 0x1fc09a84f10f5a 0x24ac20e824b1066))) (q (q (w 0x190451d89890006 0x1a1446a89030aa6 0x20a44cf82cf0c5e 0x356a125ca431bba) (w 0xda41768ae185e6 0x12a425181350086 0x10744c480030496 0x249c46a8a3b1256)) (q (w 0x3774317899f1206 0x1432082cf1486 0x38c41486850aa6 0x1a1625581ac8497) (w 0x92c23e847510a2 0x11d40a088509053 0x34f24c4c24b08fa 0x21444c48605099e))))) (w 0x217c481885b08ea 0x17cc42982c51052 0x92c23e8479109a 0x1313)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(2,67),(3,1769950938648330244),(7,119860593524869),(8,138550613057660),(10,119860593524871),(12,119860593524883),(13,1335399),(17,544973491284549637),(21,1040433780048076967),(22,8560118009301034123397),(25,13423386765),(26,7647077554179323921082453219418132),(27,73753035317191153793925269),(33,53330676514869),(45,9076870068535266394247),(48,126037453499358650271760457),(53,841831266126312761059641966596),(58,544994935452770372),(59,7674750854956036792453),(61,7416419867933875028101),(67,4706014259679983407852216439144582),(75,9335174030110769086648),(78,16040190086),(79,1603336998251733028),(80,1842008535035191302),(81,633883637721715640168799756436),(82,9445872508951535935657),(86,7637744768020833730696),(87,1121523314164293729),(88,8781695141208057897161),(94,1085469776657268881),(97,1072075721021279122924192833544),(98,124824616366432827151122451),(99,175926222856209),(100,119859250946199),(101,12081062043),(102,7748474768760792842387),(109,72543998632441406620221553),(113,1753240),(116,13134545706773056495657),(118,794711),(128,292760366608547862),(134,76473450290564718604460194),(137,66524815892497),(138,623989487800109796051379191948),(141,76472970819332340091977876),(148,1071983720276877513),(155,1967574491354084945538468139933713),(160,67076719607873),(164,11400650843037771571236),(165,309521886228293919864236089412),(166,112163609419941),(167,74357498236005668643004591),(168,911161349783844494285801537584),(169,348491185633614272747026863485177120096416),(171,77380587377133459179102368),(172,1573027),(173,139103590490275),(182,10773132750418941878276),(183,10773348923201055662084),(184,76473450385145258581368918),(190,7121289988699245977733),(193,810742502202318980),(194,1026915284316102788),(195,1026919682631049348),(198,2150190453584585897409895756611588),(205,6896289168210392970453460357005316),(209,9076838540037728886919),(210,3984960646211441106985),(211,8486285993161497190537),(214,68725987049537),(216,1823994134512418820),(219,10920801280799883444231),(221,97314899763232),(222,712757),(225,12544200338675702603813),(226,68725986828341),(227,5050877122664404275556220410847333),(228,279807395833728110513388732462),(231,72241877799447149084442760),(236,62129319952425),(238,72845676707539200691609686),(239,67077121941551),(240,1769972931565568044),(242,513197319437215162793063851247057238466613),(243,1564845),(244,1387164214594281513),(245,1612349146650976263),(247,1441205211434917905),(248,4612194980717128302665),(249,14020966716627682336813),(250,102266259734690),(259,77380144830929270763659426),(260,29058572326),(261,604183958513357732669514055828),(262,98967322140813),(264,33854018585804027250196524),(265,122115601602514899060604972),(269,13909408037609945964597),(270,170427658133519),(272,15680227885003563122702),(273,72846562344937014544752821),(274,8620333598602042111179623808704553),(276,77380587629366377950445736),(277,1787965339506745350),(278,8855513641600037798089),(281,60480052568105),(285,175926222905361),(288,1585329197751697481),(293,136904701558953),(294,3579091739247529984020),(295,277330607474187983474303238160),(296,277330607695589446404865884176),(298,574474002107043251298816565393),(300,869296994543485073),(301,9335137994714264248482),(304,2292187139941215097370564656316460),(306,3726512548007251353608),(307,1085473625552068770),(308,4990047236500344315688311944708233),(313,208915598770267),(314,4612194981814492168240),(315,207264854622249),(316,88519075545185),(317,186923151294515),(321,51177427936563469212387987540404125700),(327,25300811814),(329,32644723813294625893433412),(336,1026930679088717888),(339,846777897163456660),(344,633901771793477300343650123924),(362,1116994423688986677),(365,67798335410198960808309684846675378220),(366,15495814494059871223834),(367,30528439411059537521967124),(370,8120942630),(371,105015844151461),(372,9076897086833086128283),(381,32038895677780574549164076),(383,1135025313866023008),(384,9335065917328211648672),(385,106115557081250),(386,1085494519158989007),(393,68727597178903),(394,9445872508950931841197),(397,77380587593326032837787810),(405,279803768797938281253037219872),(409,10773132750418941878293),(410,1603336999258267693),(412,170431214927913),(419,80273342496835),(420,32039854985041848588976134),(421,1139543209829277849),(422,3911083585281550499844),(423,213861857525859),(424,887298196832829572),(425,114860497212376374477168672),(426,80273342496881),(427,124804368744580),(430,13134590742770001485897),(433,25636347995),(434,13135613059886421262413),(436,60479649742880),(437,9003096602489420095689),(438,8560320698774204096645),(439,139100905914530),(440,112163609419908),(441,125357748953220),(443,66527366266921),(446,1531279404146696212),(448,12027664488512367419398),(449,12027736550504854511622),(450,1139546507760279705),(453,108209781791927237704228868),(455,4990047236500344315688311944708230),(457,20804984885),(463,2535578531065335141704109979615248),(465,15436882022),(466,93698540142612949106753586),(467,508963389251911712),(468,508963389251854368),(470,15034212557),(471,1567320846489067599),(472,15053020595190753755202),(474,923326993851793540),(476,881501563282706316697627066372),(477,932334193106534532),(479,1387177408666705956),(480,986377388634980484),(481,1720442134777831503),(482,14021056788619625865289),(484,1711554783766782029),(485,1477231810236194886),(486,563016479042773062),(487,1711436586065436741),(488,13429734148748914237484),(491,9003056068993060839629),(493,4612231012261315493953),(494,68725986705446),(497,107606942218116409036668948),(498,1080994217999442092),(499,1139534412930949273),(502,7140240110045289796707033200984080),(504,13208364209366475989071),(506,1531274455739957253),(508,9335174025162362724533),(509,129661352860747545828704270),(513,9187586566722210504888),(514,1134990675491045414),(516,34897343578491753037052001610801300593439343706178),(528,124834725465953233028005924),(530,1531292599561445449),(531,2515298597341762042045660530286658),(532,34155881083317008845799441),(533,76473450452703651844030626),(544,113945723088179530551541825),(547,30527775292244086959243305),(550,14094357434434529312862),(551,2150098845719447346883892655210500),(560,8120483862),(561,1603336999258103813),(562,15089914069593136472110),(563,10134429746),(564,8449478083853298245780),(566,76473634987712128990503090),(586,186923352809492),(587,238071984275478),(588,66800088347237478248366220),(590,76171403532808471092543643),(591,9335097462319832735908),(604,9445818456959444689056),(607,344406633953230221529427173151618998059176),(610,193520556793888),(612,12986944727637813633041),(616,90717829898260),(618,508963389251788841),(623,1585335794821480528),(627,1585388578895831134),(633,74357239909522245437104278),(634,25637544033),(638,1639378441399312433),(641,446469242895869996771547707021387884544006),(643,563016481458987089),(652,1062977070777794724),(655,6287809440369762416709180925820934),(658,9335174003719268466836),(662,886458768956150412175601197094),(663,186923150901267),(664,74659729681887830950191268),(665,1121523316177813670),(666,1878056574849941524),(669,1071984270166769830),(671,1031423831812808851),(680,1711436586065690701),(684,139103590449315),(686,1657386791655301168),(689,238047623241769),(692,14647012054643396198404),(695,500950148459655934462586937367972863614993),(697,17614319690372888063741565640026431525),(700,66527634972710),(702,13577312588992682000429),(703,1139548160853287093),(704,15237452008780970213426),(705,210015110160455),(711,14020088513050473570349),(712,65804249997893968256935446047940362281),(715,123709421068374),(716,9335178530961013309619),(717,13429788193594314162220),(718,13429788191944442880044),(723,66527836299305),(726,15385147569556372922388),(727,20805115957),(728,1080994217999302828),(729,1135039063399170220),(730,15680241428791149592593),(733,11363757328498919055401),(734,517249969179152952898182638133062834438188),(740,13503521126143398363182),(745,7383678611800449189304976166912020),(746,74357830281905344559308969),(747,131407076245678),(752,37480722203630075017445425),(757,76473782561672966346342588),(758,4949504702631821179408496675135656),(761,9187519006128783925417),(765,1697925785169985596),(775,626470506366910834173971660960),(780,1085494519158710445),(787,70126220933327874010955926),(806,544961945942671368),(808,262463237744544753136515039236),(814,563016480049291317),(817,11363649242107861958661),(820,74357940935341591244529842),(821,8855419053362740609158),(823,1022576255403432186992226877477),(825,1013428123457339524),(827,139104664338552),(829,1711436585126035516),(830,15385147562959034654773),(832,9482766002593493065876),(833,67077592113190),(834,8389402689),(838,1153060608667254972),(840,1098984424098644121),(841,562165247750425886306405890005727933677572),(861,1751936540138848260),(862,1720561982014980164),(863,1751958533056086060),(864,8120606758),(865,1787965337157812228),(866,186923151171603),(867,1823994134176776196),(868,1842008532686258180),(869,1878060425020145732),(870,1878038431565905940),(871,229252201406490),(872,633901769136772300528603799593),(873,13825794191),(874,3547445),(875,27716730918),(877,61149619874779626260955356431613665313),(878,3514641),(879,3547409),(880,124826092151012864009969687),(881,519972228317351986096842500730718748360748),(882,3252501),(883,685850821877394178768682688578),(884,3189150858733708117910822758813858586238697476),(885,3318043),(886,3350811),(887,262463237744585288282276012038),(888,8412679160296561352741),(889,3547423),(891,3219749),(892,3252517),(893,6247229765882245932743214602797062),(894,3350821),(895,262474118076930293647676858374),(896,252559716987521837668862312452),(897,1878069770869030957),(898,1337620769932607508),(900,1589797059492626440),(901,4169419059958408142889),(903,3547433),(904,148380726276937133354443399985792811409452),(905,14352044320389790793794),(906,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,14499618272979467206722),(910,871612550262721600381547347974),(911,115466436739913713262796860),(912,18610368442077862137924355328336510980),(914,544979540276461636),(915,37783433282871452972195881),(917,53331683188784),(918,633901773084911521688450408616),(919,846777897162416149),(921,68725987049552),(924,3547447),(925,307041169819187842248950251586),(926,14942340130748496445506),(927,9335137974922786513058),(928,37480611406061045989883948),(929,8389402704),(930,3350845),(931,139104060448961),(937,3547457),(938,3252551),(939,32038969419713175794016260),(940,309519165997544756919897989124),(942,218259904036963),(946,45944494316615273409970217),(947,14362869824),(948,102762605791361157845647366),(950,3318097),(951,224307217989731),(952,14020088513050473963612),(953,9003096605238333579460),(954,567659611894114294978831787170373013356594),(955,3318109),(956,80273342496875),(957,1139547610426122409),(958,1441214007528095785),(959,34897589233779443577745136996711258626300565733420),(960,1026900988382969956),(961,131957435981998),(962,23689838630),(963,554002134573219913),(965,508960089576054825),(967,33551491928950896100589612),(968,2039880),(969,4237311749177297981555786200275051154778791982),(970,9335137996365679403184),(971,563017031751532604),(972,6896326306411387118469117458792468),(973,900800198816596040),(975,864771401797632064),(980,3514721),(981,1134987379439861884),(983,131951194325124),(984,963850593599782998),(985,14020088505353087189065),(986,83572682702980),(988,1387154318989631524),(989,3449189),(990,3481957),(993,66524816048176),(995,9445818439364976771217),(996,3481959),(997,9445872482560236527665),(998,12953559092),(1003,14462751817976295047214),(1005,1008886589873487968),(1006,14905473675745324285998),(1007,1878056576125313060),(1011,3481969),(1012,633901773564405265466955940000),(1013,34156213124698790678626336),(1014,1860053722890649650),(1015,113811198795911),(1016,4612194980717128204361),(1017,1720443784716410974),(1018,107605761594952351419375652),(1021,68727597662268),(1022,1080973871933423697),(1026,15385039458423552778281),(1027,1117012568181407864),(1029,4612172463818771497033),(1030,20804460594),(1031,2535581008456939921856173227614254),(1033,1441214007528095789),(1034,900799097895395409),(1035,66524480446484),(1042,1044941228771451043),(1043,66524816048160),(1044,1121523312150683713),(1046,112163609419925),(1047,2854839792544414625348828544956407949227655265),(1048,1657386792661942317),(1051,563016480049553468),(1055,139104395829441),(1058,1531292599292936212),(1060,9335137996365948010692),(1061,9335174030110769086657),(1068,14020088513049668362285),(1072,9187550532977523703905),(1074,9445872508951535780027),(1075,16711753880),(1076,9224493560170953719986),(1077,7896021699202881994838),(1078,990898033041555609),(1079,626472923443588625910469632065),(1080,1585388571379613728),(1081,15053034108739421585474),(1082,1040457421494182009),(1083,55616823422429918951276679),(1085,72846303896839356083912840),(1087,229254953050189),(1088,2150158273188931589491075288940550),(1089,229256563826765),(1091,1585320400316342304),(1092,886463599641378489965073776712),(1093,1477232909882040388),(1094,990895282383364229),(1095,1139543211977195665),(1096,307042076661112988414421516332),(1098,60479649620016),(1099,127008962273404),(1100,16711352392),(1103,7047444454062500708488),(1110,945862663575195233759448121438),(1114,15681344921750932439087),(1115,15681453008141989330991),(1116,564567155771016743521914978452),(1117,170427859460103),(1118,16107044936),(1119,14362542201),(1120,1085494517279514710),(1121,126458199482470),(1122,20771641883031961094940478805752750100),(1123,1139543212245655733),(1124,4237311747515620990145539022876911316869955628),(1125,14020912673427523215380),(1126,16912916604),(1127,9335137994716412084412),(1128,37480832969660160073408558),(1135,1711436585125814331),(1140,12101573072442572177416),(1142,881516073602662532766835114052),(1144,126037453499358650271760452),(1145,9335174032860353724600),(1146,9076766473646993752159),(1148,1878038432035807252),(1149,170428396429350),(1150,1657456611449118793),(1151,5192923329947298464132501670740128),(1152,25636380763),(1153,1139547611097522360),(1154,123314603042287727034376258),(1156,1116972980930379896),(1158,125358687854692),(1164,8855513638850856059080),(1172,1711473419906539573),(1179,8892402629996791210129),(1184,11363649248705133256724),(1187,138555176222816),(1189,1819512526996881452),(1194,8412706195644597207193),(1196,15034138720),(1198,1657456611448856617),(1202,227056735281222),(1203,495449291633688608),(1204,53171412006154455839760145351451254816),(1205,25636610142),(1206,279803768023152502811975254033),(1207,14021056788619290443844),(1208,7121298999747529801881),(1209,25636356179),(1210,123617277219031559224901678),(1211,3416421),(1212,1607847196761096272),(1213,1333088032240345093),(1214,8389320742),(1215,1697913689065439254),(1216,3383607),(1217,25636610145),(1218,3416445),(1219,1612356293946564646),(1220,9187518979738423754817),(1221,210014909112423),(1222,210027525423126),(1223,1711436586065551420),(1224,20804182038),(1225,20804460597),(1226,1860048775423967273),(1227,3383679),(1228,3137917),(1229,9335178535360133562461),(1230,1391667816369373257),(1231,87),(1232,37783433377478385121067088),(1233,833250051756654632),(1234,66528037625950),(1235,3726535069304258691113),(1236,134702322122872),(1237,1153060609405583580),(1238,101716972797992),(1239,8301863595016805597320),(1240,2629753),(1241,2891897),(1242,238050777505852),(1243,13578406981846893895725),(1244,309521583959936521408279486524),(1245,3514697),(1246,3137889),(1247,495449291633590304),(1248,549490835948273696),(1249,84119082680392),(1250,2548021),(1251,1333091880732368901),(1252,3416405),(1253,3579091739247664300052),(1254,633895424932924320242417828000),(1255,454903698095939604),(1256,1040457422434017446),(1257,348486532767662125542815702431378405752964),(1258,30528956037008634191355940),(1259,101712879157288),(1260,210015110414430),(1261,3449173),(1262,3025572302003441532948),(1263,1153060608063012957),(1264,9445872513898734166197),(1265,13134568224770857803817),(1266,76171514078124785844101206),(1267,68727597342765),(1268,67076719509569),(1269,3407993),(1270,66524010545172),(1271,7895895594564756512854),(1272,15975173134797156794409),(1273,25636610158),(1274,3468280652822080651284),(1275,66524815949856),(1276,495447640419729440),(1277,7895967656007152246870),(1278,13134536697924198768681),(1279,71946493676246669232047892989447651334),(1280,77380587530275632416563253),(1281,2039971),(1282,14905446628856040955950),(1283,626470203544975451130223132820),(1284,19931742246),(1285,169328347742228),(1286,9335178535356911689821),(1287,3137905),(1288,1616854396015837264),(1289,208924121587804),(1290,68727597793372),(1291,9445872508951536042172),(1292,1153060608666992819),(1293,4464621025928227135520),(1294,262470492037476332793191841836),(1295,1098981675520925843),(1296,37480611392548597437677612),(1297,76473745654667421699965096),(1298,139100570427539),(1299,59152937974807478921969945592753242158),(1300,72544293960510362747142292),(1301,11363487112520941248532),(1302,23690453086),(1303,210014305050718),(1304,77380587552798587014054061),(1305,3416373),(1306,1153060607593439420),(1307,1153060609002676412),(1308,110511187230806),(1309,84120693293128),(1310,1441187618913329169),(1311,8892375605649576943782),(1312,138548666441821),(1314,9298122836801957142581),(1315,544991083806138388),(1316,3449209),(1317,14610321264214611951655),(1318,3383655),(1319,1585329197751574560),(1320,115465550363939856924033060),(1321,25636356147),(1322,1139534415481462938),(1323,12544200346373626339399),(1324,77380587593330983256924254),(1325,186921540542484),(1326,1711436585461653564),(1327,508967237341282352),(1328,24764170350),(1329,234199826416320516),(1330,210014304976943),(1331,539806844492207459139819962464),(1332,72846562326919316090921136),(1333,304565289076457720656460890156),(1334,14610375307411482837058),(1335,72845197092194933510815880),(1336,9445872482560236716185),(1337,292766964483670048),(1338,9187586566722411831477),(1339,2398346974700297781268),(1340,292766964684947476),(1341,76473561187227784720392392),(1342,1121528813870129333),(1343,1139511872942538905),(1344,1139548161390158012),(1345,25301065825),(1346,10920927384338698674214),(1347,7121289990348647751840),(1348,27918311521),(1349,29059506229),(1350,279803768023152502811975254024),(1351,1441220604597805088),(1352,170427859460137),(1353,14610384314611744227394),(1354,2271904730338006202848682145497134),(1355,1139516819536814132),(1356,1024087),(1357,175928370536496),(1358,3449161),(1359,34155881083315909804212289),(1360,29319919473868721944264712),(1361,8389599326),(1362,3137847),(1363,13134545706772720951337),(1364,7121289988698641997972),(1365,900803498021822473),(1366,9150454357554480742416),(1367,131957436039345),(1368,95668719894569),(1369,20804182054),(1370,208915598770268),(1371,41875671944174631588166372946561515688),(1372,25636380731),(1373,846777897163235461),(1374,9445872513900143747260),(1375,76473745654672370307825840),(1376,169328817643556),(1377,9261364533069014925476),(1378,13577312605486631624745),(1379,68725986730022),(1380,193521630584849),(1381,1531279404817858633),(1382,1139543212245614785),(1383,9335174030110769086652),(1384,68727597793340),(1385,626470202216796360426109673565),(1386,9445602263833211363488),(1387,114907354505308),(1388,633901471333153050184327233708),(1389,1477236208014245896),(1390,163284389371945),(1391,812187196989031197201966637124),(1392,18777597050398434003827652823878156341),(1393,186926976696388),(1394,9335137996365948010660),(1395,1860055372158091323),(1396,127243611915489679723798545),(1397,563012082338594889),(1399,14094915813161847996484),(1400,14610298737421724516418),(1401,9076843046387410083975),(1403,1711436584052219964),(1404,1878069770264805436),(1405,1477236208484032582),(1406,14094924823110485860390),(1407,77380587498732848476881044),(1408,1441187618443624493),(1409,27716730963),(1410,1612349146650951721),(1411,3481929),(1412,9445872497403442348197),(1413,2535581008456939921856172757729324),(1414,1531277205123473481),(1415,3481897),(1416,27918286958),(1418,140754468692149),(1419,1022420481855627428),(1421,1711498158918041660),(1422,12101573059248096681992),(1423,10920927384338228887560),(1424,4868332964281059952614886513688712),(1425,4868332964281059952611038222991496),(1426,7674638252319962153096),(1427,5192923331761462132468469508546741),(1429,12101424440460393652241),(1430,963858841211682832),(1431,9335174032860353331369),(1432,3375225),(1433,1080943079768596521),(1434,1612345298226036774),(1435,633901773527669423098173849748),(1436,9335151509363249086587),(1437,945862663575123158567989649502),(1440,544997683828957216),(1441,1117019716415586404),(1442,111225344864155832655814697),(1444,125355601207437),(1445,5132024103121443053809331965591684),(1446,238051180060713),(1447,186923151482900),(1449,6510305312),(1451,544961945942654984),(1452,186926976614468),(1453,186923487027268),(1454,436900847075721236),(1455,103914654343233),(1456,25636487265),(1458,10920981434130827100196),(1460,20804755494),(1462,186931808452628),(1463,1153060606586691772),(1465,5192923327529889708911492072898728),(1466,12544240871071811928084),(1467,1657386792527913040),(1468,27716730902),(1469,23690199062),(1470,69217939977471082215030897),(1471,34714120672276173033504160821674943897531067039766),(1472,66526963695648),(1473,5192910949640395843681501287022744),(1474,1711436584052072507),(1475,34156213124698790678568992),(1476,1711436585461653596),(1477,210014908588079),(1479,210013029539887),(1480,307042983687519092713074475052),(1481,42540427923887284501318277863484997820),(1482,1333156202162733064),(1483,210027525054511),(1485,13134568224769045602309),(1486,77378373745327715944513681),(1488,11806880083053258440752),(1489,76473561164703735578198178),(1490,1711436584051941421),(1491,1026940575633997924),(1493,234198726703366148),(1494,13208332681420103868489),(1496,1603340847884836932),(1497,4169459609949992198192),(1498,1603336998922854436),(1499,1031430429688086681),(1500,77380587498735597255950484),(1501,9445872502354197463202),(1502,25636462686),(1503,544988887400448032),(1504,25636356155),(1506,15053020599040051101762),(1507,170426852622355),(1508,1612345298225651719),(1509,14094897806459651350560),(1510,15385147566807593812028),(1511,108312969494662),(1512,107599010086635118155767844),(1513,1441220604597854240),(1514,1333122117302255624),(1515,13577312604387119996969),(1516,1878069772278186061),(1517,8389599329),(1518,9187325324955051303060),(1519,68917036850263168278593588),(1520,210014908981327),(1521,195720251220041),(1522,25636487227),(1523,8892344075504718577857),(1524,2271899778577775274351287710793772),(1525,74357793388417197140459718),(1527,14905446628855839596585),(1528,981902380337037398),(1529,8892402627796626940069),(1530,7748142940296344128765738736795692),(1531,186923151482948),(1532,1139547059999326328),(1533,9335151509363249086651),(1534,99136086672499946060914696),(1535,563003286044246048),(1536,131957436039341),(1537,62871780364736985262334088),(1538,981897982156013608),(1540,70126147047260292071727273),(1541,563003285909872657),(1542,24092491814),(1543,14942340134597927993410),(1544,14610298741271156064322),(1545,6308716582),(1546,56631157473327),(1547,20771337532983820851159295846537904132),(1548,9076798001593969721415),(1550,55617265986644105547710537),(1552,37783101322569310590861380),(1553,8458666062552179257257494409936916),(1554,1603338098971279396),(1555,1121523316177797284),(1556,292766964483620886),(1557,8855504620655411175605),(1558,74357498236005667501834374),(1559,139104663568484),(1561,2150170654704944627616125928456236),(1562,122113314206249757130006560),(1563,8117490733720645304465),(1564,106397573627092320303743008),(1565,15089670863666976956420),(1567,77380440019383342121549921),(1568,170431214927919),(1569,13209264929291949719559),(1570,108210962383546307593183300),(1571,9445872506202152616098),(1573,1585320400517718048),(1574,13134644792563807584292),(1576,563016480049487932),(1577,544988887534764064),(1578,14020088513050138124341),(1579,991319),(1580,1008890439170834528),(1581,4612194984565821636688),(1582,76473782561672966145056988),(1583,9445872513900143747292),(1584,1080973868241920017),(1585,1914091971422060592),(1586,1603411766250586180),(1589,13208377720165357969481),(1590,210014305050721),(1591,227056735281249),(1592,1085469776657326242),(1594,76473561187221734990135458),(1595,15386169880074447978573),(1596,9003096605238333579428),(1597,1139543212715376833),(1598,1121526065091354820),(1599,1121523316177084485),(1600,1121527164602982497),(1601,1153058409308528824),(1602,107599010140682713408241685),(1604,1531279404817784852),(1606,8389599342),(1607,99516004081798),(1608,11363649248705133297709),(1609,544997681681260576),(1610,8255381526),(1611,56494725401866776042316108800003833862),(1612,169328817643540),(1614,170431214952489),(1615,1914069978505052168),(1616,186925366124611),(1617,9335178535360133865660),(1618,9445872510600199495868),(1619,1878068121400131637),(1621,3025594820001578426373),(1622,8449455562006065258644),(1623,68727597809758),(1624,56631627259945),(1625,34156213174253781957345348),(1626,1441187618040913952),(1627,37480611550193828399530053),(1628,210014909112367),(1629,8188272734),(1630,68727597834343),(1631,968373436022988947),(1632,61147003104704680988997221355635703874),(1633,1878057676240994381),(1634,8781695141207319584934),(1635,1135039063399170237),(1636,9445854497302006735029),(1637,623978605807328117380103635080),(1638,131956831281231),(1639,1878069770600349756),(1640,37480611406061045989883941),(1641,119860593524888),(1642,9187586566719794487465),(1643,34714098371530974360876913147404806476809793323014),(1644,76473450434700800018735264),(1647,5030592243527534587363922174705809),(1648,9445872513900345131201),(1650,544994935318478921),(1651,1116976830227726456),(1652,1603336999258365988),(1653,14094843751719049592905),(1654,72846082459332233862955144),(1655,15302574180),(1657,262470492037476332792856092678),(1658,508963389520461862),(1659,13577312605487772540976),(1660,9335065910729732423820),(1661,1008926177124515936),(1662,9335097462319832539309),(1663,139103053660312),(1664,604171565474004522549808013446),(1666,11363649242107862130708),(1667,1387164214124421140),(1668,446504633733264354895377291542445255327785),(1669,1697924137312157775),(1670,8560329705974398263431),(1671,74357793388417197140197542),(1673,1139537714687090857),(1674,74357830281905344559308966),(1675,13134536681430517702697),(1676,1153060608667295932),(1677,505136361888357661698847539332),(1679,9335178533710396661980),(1680,136353804714048),(1681,8265109703064537825376),(1682,9076870068535266394151),(1683,75264524646616316440338529),(1686,170428396429334),(1687,10920927384338698674184),(1688,6789217066326187851929),(1689,1720513061935964326),(1690,604186074354943536044875022504),(1692,945823066051963421149261938732),(1693,210015110439015),(1694,34155881083317010591006793),(1695,22290487167475501496618226698650834957497245859920),(1696,945823973447362953717261746220),(1698,193520556802128),(1699,14094969864054763257903),(1700,8458774995835138141070224660217922),(1701,4169450606049742061616),(1702,139100905013300),(1703,210014908571687),(1704,1000289707808124493122297569312),(1706,77380587606848379209236642),(1707,1044962120431878255),(1708,15384854802590949605381),(1710,309517049787010571166598676524),(1711,277331515939669825596911108140),(1712,13577312605488510935113),(1713,77378373727307819205804185),(1714,7121289988698641997957),(1717,6247705145133200958469876819853316),(1718,42540427879314187761041281042110218388),(1719,462801633332184015567802841117213302530054),(1720,6653284006519700503033956215603204),(1721,4605257709405457075418461952541329095368704066),(1722,486445391383273513),(1723,463926290513469460),(1724,3800267996355449110536),(1725,1333162799232483336),(1726,591805162288193768964094181528),(1727,12101501001654058950673),(1729,1472713365590810630),(1730,1116994422614433833),(1734,103910358917173),(1735,9445818463007429484711),(1736,423374103127572512),(1737,1139544861982810300),(1738,238048294379556),(1739,71636566447461446955114564),(1740,508963389050363945),(1741,2150098845719558045365482201071620),(1742,76473450452700903064961188),(1743,13577871053489693007913),(1744,508967237542486057),(1746,122608030015634),(1747,292766964685078548),(1748,9335079424828760301736),(1749,15089945617330784911409),(1750,2535563671855190599000625655431212),(1751,2150098845719558045365482402496518),(1752,1153060608063275196),(1753,17614096554156082120668583234478899241),(1754,586853704731351957705168593062),(1755,1387141674538803220),(1756,508942495577907220),(1757,9335151503314123161762),(1758,122406432757876082136391684),(1759,609136323133350497794323972231),(1760,1139543212379906212),(1762,9445872508951536099516),(1763,77380144848951916751347888),(1764,15436791910),(1766,544997684231348246),(1767,10920927381589449818117),(1768,9482765956958927716392),(1769,1157564208629350464),(1770,119860593524843),(1772,252559716987521837669197955076),(1773,12986944728737795022865),(1774,16913186940),(1775,9335156015163040694444),(1776,117660630065216),(1777,16644751480),(1778,34897321292719144804444673821798500140157038510138),(1779,7416325284643843637334),(1780,139103321989229),(1781,72845455346594921403482248),(1782,1603340847884836937),(1783,77380144848943670346965168),(1784,119861130412236),(1785,210014305001551),(1786,626472622134718654160500687036),(1787,1010196854899879905402200621122),(1788,170426852614163),(1790,1531279405287546900),(1791,12544240873820591038484),(1795,1585320401323024457),(1796,1720442134375145553),(1797,12101564055897871294532),(1798,115464517386801925805645892),(1799,6653437517734143558468562321473542),(1800,1040457422433755271),(1801,13134568224770857869357),(1802,1441187618980470816),(1803,1585320400450560032),(1804,131957436039359),(1807,14362673192),(1808,62129320009769),(1810,67077793439785),(1811,77380144655278988214927513),(1813,1000289707808156018319689162793),(1814,8818052627323681316912),(1816,9298127371192272715900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5742c2897919d1 0x13e458b85b70d1e 0x684686853b0c42 0x128418e886f071a) (w 0x240c42d841d1312 0x2144429882910be 0x11e423a884d0be6 0x154c31982c508fa)) (q (w 0x194c34345f38496 0xc7c1138187039a 0x32cc2c2868f06de 0x14ec31084f90b6e) (w 0x241c681a11a1a 0xc7e280862f0aa6 0x89c3298255010d 0x1a6a043c19f0aa6))) (q (q (w 0x265c194822789ca 0xe6c3b587610ea6 0x21c29d825586ea 0x21e0cf83910aa6) (w 0x19842288ca70e95 0x177450e8da7064e 0xdbc10a80870b7e 0x1884343868f05d6)) (q (w 0x12a42508003000a 0x161420e862f0946 0x67c12a853c810f 0x27a212ac2eb06de) (w 0x56412a868f0cae 0x10741af84a10646 0x21e27c808684ab 0x21c43085b704a9)))) (q (q (q (w 0x154c31d85850b16 0xc7c280862f10ae 0x12ac42f835f083a 0xc8c0ac85f30942) (w 0x180c53040878496 0x264212accb30bc6 0x1f041c18739008e 0x13e43ad850b0526)) (q (w 0x16dc2df88610e36 0x1074002852104aa 0x117c2a9835f010e 0x12a442b85f30006) (w 0x2132043c24b0946 0x92c043825588f2 0x355450085d4810f 0x18bc2a9863b0d3e))) (q (q (w 0xda2149c32302b2 0x213418fc41d026a 0x8b62db885b045a 0x1d2441082271869) (w 0x62455989810e72 0xfa41c4873d0a66 0x214c64085b7045a 0x217c149885b010e)) (q (w 0x1425584a90946 0x215c2f980030496 0x376455940878942 0x11d412542279322) (w 0x21e0438851045b 0xc11681c510a1 0xa34434422d8be6 0x3ac6d7428d8cce))))) (q (q (q (q (w 0x1b544c88299053a 0x175613f80050e72 0x17543c688210d79 0x7d429c82150b6e) (w 0x2e4225828d0056 0x31f40ae8359179e 0x154c31d85a9093e 0x21c42b85f30006)) (q (w 0x344c1258e1109fe 0xc8c0ac822d10be 0x1a6c26788508ca7 0x16dc2ea882108ea) (w 0xac0fa8539042a 0x1ed405c844b051a 0x154c31d815d02f6 0x384427f88570006))) (q (q (w 0xc8c0ac8d130496 0xa3401589d08173 0x344c005844b06e2 0x7d40e7853882f7) (w 0x3204428402b8056 0xdbc34b8a810b6e 0x272441084550c0a 0x62455987310e72)) (q (w 0xac0f686671a1e 0xd640bd87b5005e 0x344c32980b9184e 0x154c31d84ff1c22) (w 0xc19181590496 0x8b442f80870be6 0xa5c4da87ac8057 0xd7c4ea84eb049a)))) (q (q (q (w 0x3940c486268173 0xd320bdc9911566 0xd740b588e90082 0x25dc3ef8b071596) (w 0x5ec39887351392 0xdd405c84c10996 0x9541af841d153e 0xc2ec802b10a6)) (q (w 0x214404388570be6 0xae2a9824b08ea 0x10c43d484c91045 0x7045598abf0e6e) (w 0xc51f85cb0312 0x18ec47980870be6 0xac42d8479109a 0x8b442f847510a2))) (q (q (w 0xa4a043c5530496 0x92c23a885119fe 0x217c2f98003010e 0x11f4015885b045a) (w 0x2bac42d402b8496 0x11d442884ab010f 0xac423877b10be 0x2e61258479109a)) (q (w 0xd141758ccf1621 0x16dc1af865904f2 0x9b42018c3f10a6 0x11e442680b90d5a) (w 0x1dec23a885f10a2 0x275c125863b108e 0x11f40d486410056 0x34c328402b8496)))))) (q (q (q (q (q (w 0x34142dd83bf01ce 0x1ce436a8ab3056a 0x2e60b2827f000a 0x2f7a0e0c47510a1) (w 0x2a4c3b441cf8942 0x329c3b7875d0142 0x2562116c0051392 0x38a125c48308fa)) (q (w 0x92e125885108ea 0x261457c8c7f0cf5 0xad43ab82b8849b 0xd7c5e64255800a) (w 0x9fc4f8428d8b0e 0x34140c786ee8527 0xbb41798a850e16 0xd76123800504fe))) (q (q (w 0x19641af85870295 0x154e26789d48297 0x17ce00282f9182d 0x1d8a313c47d0ecd) (w 0xa329cd7f0fbe 0x5944b646bd91da 0x1a445ce80031066 0x12f40a986250cce)) (q (w 0x29c418b823511fe 0x24ac49188790276 0x320c51d892306be 0x1a8c4cf89031c3e) (w 0xac3208ddd0c5e 0x189c23e82cd0496 0xfdc112881082a7 0x7c43f88c210f66)))) (q (q (q (w 0x1074255858706be 0x896575892a83e3 0x92c23e84ab14fa 0x18ec20182248ddf) (w 0x92c23e84ab059a 0x34c2f983dc844b 0x5244e781e901a2 0x9fc11289230de2)) (q (w 0x228c49386ef0006 0x267c23e824b0056 0x28ea112c62702a6 0x54c32082251532) (w 0x92c42b81f082a7 0xac0a9884310b6 0x1a8c160872c83e3 0x161409f8764844b))) (q (q (w 0x33c18b868d166e 0x210c1128003139e 0x217c35185010056 0x216c0f8835f108e) (w 0x360c684413f82a6 0x33fc47483e900c6 0x5944e787df0ec6 0x12841af8843000a)) (q (w 0x10743d18d44844b 0x189c18880608c4f 0x128411280030582 0x14840f8885f027e) (w 0x267c423802b0496 0x12fa09fc15310b6 0x7c62a2863b0ba2 0x18ec3518cc919fe))))) (q (q (q (q (w 0x15141c888470056 0x54c09f88531902 0x21c12542258496 0x54c112885f0942) (w 0xe3418780da810f 0x18ec16083f9156e 0x1e0a06dc5450c62 0x2adc32c84ab1a7e)) (q (w 0x216c2db84ff10be 0x19940078b4a844b 0x2dcc0f8868b0b52 0x18ec11286a3062e) (w 0x18c40a988470056 0x92c640854509fe 0x213c1c8884701b6 0xac42d841d133e))) (q (q (w 0x92c0a9813f10a6 0xba41904087810e 0x464106803681b7 0x1141164119822e) (w 0xad45598e07087e 0x46439c87a901b6 0x1a5c4108819103e 0x12ac18182790682)) (q (w 0x16dc2e6885f0cb2 0x13fc64085ed0452 0x215c29085010c62 0xc13f802b1082) (w 0x211c356863b14ea 0x54c1c880870a96 0x94454240db8496 0x1d8c2f98a911afe)))) (q (q (q (w 0x7a41df87310e0e 0x12ac0a487270fbe 0xd7c0b2827f0cb2 0x4664e780d301a2) (w 0x35546d880af1a29 0x18ec31783171726 0x217a09fc6ad0a96 0x36c429813f0232)) (q (w 0x1764420884310ae 0xac31d8a750006 0x54c043854b108e 0x34c2f940db8496) (w 0x63c3b4413f81a2 0x1ea4559813f1c0e 0x207c39c89c9049a 0x16dc34b88211032))) (q (q (w 0x46432c88531902 0x1764421885710be 0x29d4001824b0056 0x54c42380870a96) (w 0x46606d84a10c76 0x208c1388431157d 0x1d8c67f8d7f0b96 0x214c0b2835f0fbe)) (q (w 0x128408c862f14f6 0x152c53a800301b6 0x92c31d8391010e 0x54c423802b1086) (w 0xa043c1531132 0x6b404340db97ba 0xa08cc24b0956 0x85c19340df81be))))))) (q (q (q (q (q (q (w 0x7c623e885a82a7 0x12ac47882eb199d 0x8966d0885a841b 0xc8c16884ff164e) (w 0x151408c885f1906 0x16dc01580871086 0x35f2114c24b1902 0x56411486650cce)) (q (w 0xb4467e824b1902 0x21c191802b1906 0x13fc2a2811910be 0x31f41518b6e8453) (w 0xb4411485a9093e 0x21c191802b1906 0x151427f811910be 0x8a434f82248453))) (q (q (w 0x214c42f8c810b6e 0x464015824b1086 0x36840434225810e 0x2282114c5b70496) (w 0x21c0158229063e 0x2cca114c5b70496 0x2254116c235164a 0x15142998c2d009e)) (q (w 0x8a4457894309fe 0x172c20684070802 0x21c015863b0b6e 0x33ba114c2250496) (w 0x1074395424d88fa 0x32041264251848e 0x8a6112824b0452 0x892126c24d0449)))) (q (q (q (w 0x288c600427988fa 0x2e1a187c6311a6a 0xb1c481892b026a 0x31f448783df061e) (w 0x37c470f85a9133e 0x21c08c802b1bba 0x151427f8229044a 0x92c1268c810b6e)) (q (w 0x8a6112848504f2 0x20ca13cc4850449 0x1d34487892b15d2 0x4d44fc832d098e) (w 0xdd402b8b25045a 0x167c5f58aaf1232 0x377470f837118fa 0x9e41c782690012))) (q (q (w 0x46401584e10c76 0xedc1de8225010e 0x16dc2a284ff0452 0x11f4125824d1902) (w 0x36f47154057844a 0x111c54680d101a6 0x1413f8165139e 0x8a62668bc4844b)) (q (w 0x892116c35f1141 0x106c2b9422586be 0x72430185e90a1a 0x1f9c48086991782) (w 0x17042df899712ee 0x1d243a5874f0aee 0x91c002832d13f2 0x9a64e7890e849b))))) (q (q (q (q (w 0x35ba13cc2511c3d 0x18c301860917c2 0x1f0441083a119d2 0x8dc2ea876b0f1a) (w 0x5941af80050e56 0x1f044f1430f81a2 0x8dc30085d50b0a 0x2a12188c165046a)) (q (w 0x111c17986511412 0xc3c2078311134e 0x9fc13480d101a6 0x240c34f82c70006) (w 0xd7c13c892b0a96 0x15c002890f124e 0x46423e8ddd1c3e 0x267c12580870056))) (q (q (w 0x10743c5884284d3 0x92c043802b109a 0x1e1c0a0427984d2 0xe245c984a1061f) (w 0x38c31780870c76 0x152c42680570496 0x464134885f0d3e 0x218467f8db08623)) (q (w 0x21343c386970b6e 0x217c34f854b00ae 0x2064188811904d2 0x2bc69943118496) (w 0xc442508b930d16 0x152c317863b1032 0x464134885f0d3e 0x349c18d40af8496)))) (q (q (q (w 0x1b2c28584a109f2 0x21c191815912ee 0x213402b835f0496 0x216c34f854b0006) (w 0x464134885f04f2 0xc4418e80ae8623 0x217c13c885b0006 0x10f2057c11904d2)) (q (w 0x188412e868707b2 0x21842fb85f9147e 0x18bc27085cd1b1e 0xc6a188c69f0a96) (w 0x1614188831d105e 0x216c2a5869f015e 0xc8c0ac800304f2 0x92c071862f010e))) (q (q (w 0x2be08c826910be 0x240c42d82470449 0x92c057829105a2 0x217c42b80870646) (w 0x9a4421884d0232 0x219a015c0570056 0x4d41264057890a 0xae02b802a810f)) (q (w 0x2be00c80150cd5 0x26fa08cc5bf137d 0xbac39742258822 0x25dc14685ad189a) (w 0x11d446a424b86be 0x12ac0a5424d91ae 0x9e6630883884d3 0xa3625a84bd015d)))))) (q (q (q (q (q (w 0x5ac168c2df13b9 0xc461768a7685bf 0xa18fc6ff1565 0x106c6b942c5858a) (w 0x161c3b889a11012 0xc8632c84fb0b72 0x12b42718a110811 0x13ec3f983c30642)) (q (w 0xc862dc85870cb2 0x28821a0c19116c9 0x377c345438f9a5a 0xb0400143b78d1a) (w 0xf6623e88428583 0x26645c443f99c3e 0x48c4c843218642 0x101e62b88a28803))) (q (q (w 0xd0e1a1873f067d 0x22c2204c9ad0005 0x32ec458440d9546 0x197c6f2443d87f2) (w 0xa64284869b0cc2 0x200c36a88ab113a 0x16243fb899712ee 0x19143fc843d0c0e)) (q (w 0x179a223c3f91162 0x111c3a085c1171e 0x1fdc4cb83231156 0x19842c587ff0fce) (w 0xfe44588645087a 0x10f42ed869a887b 0x22c432287f7132e 0x1d1c452443d87f2)))) (q (q (q (w 0x161c2c288b3087a 0x11062678440887b 0x111e32588ab113a 0x1fda25fc4410c95) (w 0x22c224bc803092e 0xa2c00144c78c8e 0x14264e48b0c8517 0xc52286c6131585)) (q (w 0xafc00143158d4e 0x14ce2a48c08857f 0xa10ec21d0441 0x5cc00142218632) (w 0xb1e163800282e7 0xa18cc6910005 0xab400142a98552 0xaae1558002855b))) (q (q (w 0xa186c30d0005 0xa9c00142af855e 0x36606c8002854f 0xa070c0e10005) (w 0x18cc00142a5854a 0x152e31b80028a8b 0xa2b9c6390005 0xb0c00142bd857a)) (q (w 0x5de0bb80028587 0xa144c2890005 0xc240014307860e 0x5e60bc80028613) (w 0xa0bfc17f0005 0xa4416941818302 0x60e148818285a7 0xa0c3c291030d))))) (q (q (q (q (w 0xc7400142a38546 0x172e4d48002863b 0xa065c2910195 0x2c5c00145db9576) (w 0xac615880028bdb 0xa2fbc8f10005 0x2bfc00146019772 0x18ce45c80028c4f)) (q (w 0xa234c4690005 0x28c0014637995a 0x18e64f080028147 0xa31dccbf0005) (w 0x21b400145258a4a 0x14fe29f80028cd7 0xa348c8c70005 0x307400146ef962a))) (q (q (w 0x1c9e68080028e17 0xa2bfc57f0005 0x2edc001472d92aa 0x1cde64780028e5f) (w 0xa180c3010005 0x281c00143e787ce 0x1d5e69880028e7f 0xa298c5310005)) (q (w 0x287c001476594fe 0x46e08d80028ee3 0xa1c2c3850005 0x36a4001477b944a) (w 0xdb61b680028f07 0xa148c2911b69 0xc6c00147879612 0x1e2e55480028637)))) (q (q (q (w 0xa3d9c9af0005 0x1a0400147f19856 0x202666a80028d03 0xa408cb7d0005) (w 0x33e400142238446 0x4600880029053 0xa417cd650005 0x1fa40014839919a)) (q (w 0x218653a80028fd3 0xa0b8c1710005 0x774001486790d6 0x5f60be800283bb) (w 0xa086c10d0005 0x18400146198c32 0x21a6569800280c3 0xa106c20d0005))) (q (q (w 0x14cc001424b8496 0xd9c52d86628007 0x39c0b185f28a67 0x26445598c9913da) (w 0x2d5c1a48bfc8be7 0x39c3d9805f1386 0x1cb2331c4e101ca 0x2dfc13e84a10e5e)) (q (w 0x122a3d9c323056a 0x152c18b88ff057e 0x35b41a2486b8d52 0x1bc41be82c9019e) (w 0xd7c28585110c12 0x1fe44bb89c9121a 0x165c435890f0c8e 0x1a342c2864110f2)))))))) (q (q (q (q (q (q (q (w 0x300a435c4bb0d52 0x15bc419842f04b2 0x40c6f881f51146 0x23fc33286670592) (w 0x18d42d5892b0d16 0x1904245886b142e 0x26ec401870f10f2 0x191c3ff87e71002)) (q (w 0x1aa43468597121e 0x21ac245486d8976 0x1904346886d0b52 0xc5c2cb84bb0d52) (w 0x351c3c9448b8286 0x19642c38d0b04e6 0x1fdc4cb87f9130a 0x11a22cbc7ff0fce))) (q (q (w 0x243c12589230f9a 0x77449580df0902 0x191c3fc848b1bba 0x222c3f947938592) (w 0x1bd4487834f0e26 0x129c25784810fda 0x34c228845302de 0x249c64c8ac10f2e)) (q (w 0x265c40186d511d6 0x191c40089bb0fee 0x279c32c827f0352 0x23ac49381e4869f) (w 0x79632c88030e72 0x1b8a3f9c4950dc5 0x2ad42c6896b09a6 0x23ac1a782f103ca)))) (q (q (q (w 0x1fdc4cb87f9130a 0x1e4c4f386590c8e 0x796493848b1bba 0x249c0f288830b2d) (w 0x191c3fc8ddd11d6 0x335a0f2c48b0f26 0xbac07380eb07ee 0xd144c8869712d6)) (q (w 0x79449586b104da 0xb243c9827f0cb2 0x122c6ee88eb124e 0x200c36a87390286) (w 0x1fdc4cb87f9130a 0x1dd20f2c84f0c8e 0x9fc05c85f308a2 0x200c36a87390ff2))) (q (q (w 0x136425784a70cb2 0x191c3fb899712d6 0x3ac0ae86628173 0x1ecc06f82bf0f16) (w 0x34ec05c87cd109e 0x1fe44c288030e72 0x79445188011376 0x25ac26c86590d2e)) (q (w 0x23ac32387f7132e 0x249c2458ddd094e 0x19ac15f80a28173 0x114c2f987cd01be) (w 0x10e448788331656 0x2e0c5f38481081e 0x130405c892b0d62 0x249c32084a112d6))))) (q (q (q (q (w 0x1ce40a1848b1bba 0x1fdc4cb88030daa 0x228c32388011376 0x1c2c48740b983ca) (w 0x2fa44278481057e 0x19e410188eb124e 0x2ad432c869707ee 0x134c3fc89850172)) (q (w 0x265c2458ddd12d6 0x29a1a7c6470fee 0x49c09180a9035e 0xf5430682b50566) (w 0x1ce41a783c917b2 0x228c4e488030dbe 0x24dc419896b03ca 0x1fdc4cb86970b6e))) (q (q (w 0x2ad42c2892b0cb2 0x191c3fc89850172 0x2312053c48b1bba 0xfdc0538ab3027e) (w 0x23ac493869712d6 0x1fdc4cb88030e72 0x2e433c81e51146 0x26142458ddd0cb2)) (q (w 0x1fca053c6470ff2 0x196455982f1027e 0xbea054c96b0406 0x49e10189270646) (w 0x271c05d834d0d25 0x8c3ac41af8b7e 0x6bc22e8495192e 0x34b416c88fb031e)))) (q (q (q (w 0x17742df80a9024e 0x163434b896b1972 0x19e455a80a71712 0x23ac49386590172) (w 0x1c3c39c848b1bba 0x1fe44c289c91006 0x228c32387f7132e 0x58c4f6402383ca)) (q (w 0x356414f40a781a6 0x200c36a87f901a6 0x193c14889aa8153 0x13c423288728173) (w 0x26fc26589bf0652 0x33dc2f1823d026a 0x249c3a487a10fc2 0xaba093c41d11d6))) (q (q (w 0x25d20d7c289060e 0x6dc36341e585de 0x19646a041b78ca2 0xaba16cc2850523) (w 0x36741ef8625105a 0x1a9c50b8abd0856 0xab217dc573062e 0x33d2183c6110c3e)) (q (w 0x1284396434f899e 0xf560b287de8793 0xada08fc11f0569 0x73215bc18f01d6) (w 0x1f7a0d3c1d5034e 0x10e61af897717a2 0xcb461c84c51b65 0x4d43a587630f46)))))) (q (q (q (q (q (w 0x19042b7892a8917 0x20044dd88030e1e 0x84224ac7ff0fce 0xbcc37f459789b2) (w 0x177636a86fb13fe 0x1ce41948991071d 0xb34427438f8ea6 0xbd468c892e859b)) (q (w 0x2f9453545f385d6 0x104c20c89971316 0x32cc3db823d0486 0x13ec1af8ded1a96) (w 0x30344c3464f8b72 0x1a4e34186638c0e 0x1a0c36fc7c9130d 0x2acc2dc86838e6a))) (q (q (w 0x1bee241892c8dc7 0x1d6637d86851241 0x12ac405479391aa 0x10c49047b38b0e) (w 0x2a2c3e047f38df6 0x16146388ded0172 0x128434586870616 0x186c2b2869f10f2)) (q (w 0x2e601589251246 0xbac3448585061d 0x1a7c33b80b90fe6 0x2cbc37d89210c36) (w 0x28ec51c80971246 0x2cbc1c2892d059e 0x248a05cc92d059e 0x1d940ae81790aa6)))) (q (q (q (w 0x24b41678a3b083a 0x1bec49080b91256 0x248c26784288617 0x20cc3b2815d02f2) (w 0x2484475830b10d2 0x24ac49682cf0df6 0x31bc093430b8172 0x249437d89210b72)) (q (w 0x2e4495892d0056 0x24bc46a8a3b0616 0x1ecc19040b98f26 0x27340d341278956) (w 0xc2e0ae8ce8834f 0xc3e27589bd16c1 0x297a214c4cf0b72 0x24942dc841d0f96))) (q (q (w 0x121448782cf0056 0x1a8c37d8921099e 0x61a2a9c92d0172 0x79c0ab81a7005a) (w 0xd0c1368565012e 0x12142a9892b03ba 0xb3c01588790d46 0x2b5a016c92d0172)) (q (w 0x389c1a282070956 0x21e413686ad0aca 0x2e416786fb1242 0x55e016892f125a) (w 0x1bec490802d13c9 0x4ec49681571256 0x1b5c3a4402d8172 0x248409d88d503de))))) (q (q (q (q (w 0xb445181910df6 0x2cb4496802b124a 0x2e637d8921099e 0x341455380270715) (w 0x3634567415784fe 0x1f240ab89231472 0x24ac5198977161e 0x2acc37187310e6a)) (q (w 0x24b401589250322 0xb445186fb1242 0x55e37d8921148a 0x1f7c13e87310565) (w 0x57406d81910942 0xc743b280df0c66 0x228c0ab82c70172 0x24b40158925005a))) (q (q (w 0x121448780971246 0x55c163892b125e 0x12ac4904097925a 0x1d6404b40db8df6) (w 0x69e0ae82ac812f 0x77618e80df0555 0x57413e8a090681 0x1514163876503ba)) (q (w 0x1d64497809702ae 0xac49288a30322 0x149204bc02d125a 0x25c46a80b901be) (w 0x1b7c39a4157925a 0x6443418c9c83df 0xa241338344840f 0x1ab42a283190f9a)))) (q (q (q (w 0x20cc0338d78859f 0x9c60c8823504e2 0x9c45388ac7125d 0x1e443568191059e) (w 0xac49288791256 0xb445186fb1242 0x25c46a82cd0172 0x16e41034097925a)) (q (w 0x249445180970173 0xb6016892d0056 0x1bec4908aeb1475 0x55c49780db012e) (w 0x87c360402d805a 0x36e25f8920812f 0x1b40828147090d 0x44c15a883301ca))) (q (q (w 0x60413e828b0f62 0x18dc15382ab1146 0x200c39c83910ae6 0x37c01686410c8e) (w 0x14c3d8411385d6 0x1dc403b8105016a 0x10dc04080df0272 0x91c122892b1066)) (q (w 0x243c1758573046a 0xa2c15540778226 0x55e4fb802c828f 0x55c103c1351385) (w 0x37c31b41138226 0x1dc089415785d6 0x41203bc1571146 0x209c097811381be))))))) (q (q (q (q (q (q (w 0x14fc4fd8077005a 0x72c11a87c282af 0x27ec0ab80f500b2 0x1dc01681790a7e) (w 0x3d64d8802c80b3 0x4d44958ced1241 0xca43be8833046a 0x13407a8a3d064e)) (q (w 0x9f4233404d80a6 0x228c0268867055a 0x15cc016807700b2 0xc741ed892e80a7) (w 0x23ac4938329040e 0x6043d8828b0556 0x134433857300a6 0x164451802d00ee))) (q (q (w 0xb2026c02d1362 0xa2c0d340539662 0x41402f89ef036a 0x55e03b832881eb) (w 0x34cc4978a7b1a3d 0x91c49585431372 0x6240c881b9124a 0xa2c15680f502ba)) (q (w 0x337c02f808113de 0x15cc4758927020a 0x1644518053132e 0x191c401870f00ee) (w 0xb4320804d025e 0x2e82026c15701be 0xc8c0268833048a 0x26c402c88a300ee)))) (q (q (q (w 0x133c4c6404d805a 0x121c03883a480a7 0xa2c3c581810f62 0x37c18c87cd04fa) (w 0xb401185730c82 0x200c39c804d11aa 0x235409d802d0c8e 0x2c6c28c404d809a)) (q (w 0x249c25f4059930a 0x1de44885e880e3 0xaba040c0410d91 0x107c6ed40f582fe) (w 0x69e54184c682af 0x210a103c3f91161 0x8042f2427188ee 0xb3617982430532))) (q (q (w 0x90c2f28203064d 0x81e4d282068487 0x111c167c4771149 0xfe4458899f1146) (w 0x2b3445943419086 0x190c3fb899712d6 0xd0444d83f91162 0x81e10388af0683)) (q (w 0xd0e50e8d5d106d 0x10321d2c6a509ed 0xf6e10388a90056 0x1dd2206c41d09bd) (w 0x1a3c45686570b7e 0x7e45604437932e 0x25c50e81fb088f 0x16142f185e90b7e))))) (q (q (q (q (w 0x13ac2518317086e 0x2f04452841d161a 0x101c44e88ab08ee 0x1fe44e488030daa) (w 0x20043d487f7132e 0x22c432187ff0fce 0x10de13f88a90056 0x177437f80bb1b71)) (q (w 0xacc5328bc1008a 0x9fc4cb873916f2 0x1fdc280889d1156 0xd0445786431006) (w 0x81c454802b1162 0x226c4b9843688cf 0x265c421850108ce 0xd0445786430fee))) (q (q (w 0x22a401588b11142 0xf6c4598635040e 0x144c0d18bea886f 0x5fc347838d03ea) (w 0x1d9434088110512 0x4bc47f80df0632 0xc5c15f88a51436 0x210c27f886308ee)) (q (w 0xd0445784070c7e 0x22a401588b11142 0xf6c4598635040e 0x22bc09a8a1a8633) (w 0xac45888a10682 0xc6444d82071152 0x101c4218437059e 0x81c454802b1162)))) (q (q (q (w 0x27440c482e48633 0xc6401588b11c3e 0x133c103c2071152 0xd0613888a48633) (w 0x3c408243198632 0x1d6c56f406d80da 0xd6c20b839a87b7 0x10de70a8826880f)) (q (w 0x2fa46af83f717c9 0x134c26c83b088cf 0x180c3ad8888890b 0x131e5f2869703c2) (w 0x81c18c84d71145 0xc6601d8768840f 0x135e55980451321 0x22c462b82711145))) (q (q (w 0xfe40d3427187f2 0x4520d3c271114a 0x22a208ac03307be 0x190c458802b18da) (w 0x1e843d289971492 0x2294250841d1a8a 0xf7e10388a104e2 0x351226fc22b0ed1)) (q (w 0x191c40087a90942 0x9c445285259162 0x96c2fe453f840e 0x103c220889b1ba2) (w 0x218c45585b70a7e 0xf7c457859f113a 0x22c432381a71166 0x14a229fc271114a)))))) (q (q (q (q (q (w 0x1a54301860514ae 0x29343fc89c9099e 0x14fc29287f7132e 0x229425088b10c8e) (w 0xc1445488a104e2 0x12f460283df115e 0x228c4598207096a 0x69e1fc81a7133e)) (q (w 0xaba103c31d159d 0x11ec421427195c6 0x315c45181a707bf 0xf6a0d3c3f91162) (w 0x107421343db8e36 0x16fc445869a884f 0x26ec3fb8997045a 0x229c450864b1002))) (q (q (w 0x123c34a44b5834e 0x8f40e4865f17ee 0x8f65f285e30bce 0x66c1dc80d10d91) (w 0x13e4674850b0042 0x1d6c3af85370dee 0x16e44548adf0c7e 0x1041ba823d0b6e)) (q (w 0x227445583a10736 0x8f60d388a708be 0x12d411e841d059d 0x17643208571045a) (w 0x265c3fc89771392 0x1f9c40089bb0fee 0xf7c450864b0ffe 0x8f642181a7114e)))) (q (q (q (w 0x69c167c72d1085 0x2f14040839a896b 0x11dc452841d11d2 0x9425a80d11086) (w 0x18242508d0b06fa 0x142c67285110c06 0x2724116889d1156 0x20044dd87f912ee)) (q (w 0x69c45388a10c96 0x12d61ef823d1136 0x132c608822b0335 0x22ac2828021087a) (w 0x192c3fc89c9113a 0x10f60d388a70b12 0x8ac3018e0d15e1 0x22ac21e8b750a1e))) (q (q (w 0x1fdc4cb8977113a 0x1fe44e48b5b0b12 0x10741cd88e90082 0x192c40089bb045a) (w 0x10f645081a7114e 0x229c3ef84a1059d 0x228432587f9034e 0x37c3c542cf87be)) (q (w 0xb3c0ae88430a4b 0xc5c3a388a5087a 0x12d42c285871166 0x229c1ef823d1136) (w 0x55c034423d834e 0x1c57886d91116 0x14ca0abc0d10456 0x1040ab42cf81a6))))) (q (q (q (q (w 0x2d6c47484a90736 0xf644584157883a 0x30ea11ec23d07b3 0x11741d88025052e) (w 0x1fe44e487df16b6 0x381c32585930b2a 0x22c44d98a150ff6 0x22ac45983f90956)) (q (w 0x69c453822d113a 0x10435d43f99142 0x21fc20386f50742 0x11145c8816d087b) (w 0x1f7c5658203004a 0x27245ad86cb1c0e 0x1bf4199851082db 0xcce2548bc51722))) (q (q (w 0x195c3018c650d1d 0x14a61018e12896b 0x1c4c19987cf0ba5 0x128425484b51c1a) (w 0x14a41758b5b0cda 0x5b422e43338a96 0x25dc4e4866d0666 0x27240e187de82db)) (q (w 0x2e443018e0c8387 0x142a199c5110a1e 0x18143048e0d1722 0x12a4199829708b2) (w 0x19b4294816d0386 0x5b64e48b5b12ee 0x1d6c3018e0915bd 0x2e4438d8ded0a16)))) (q (q (q (w 0x8ac3e843338952 0xe6c285837b0b36 0xccc70684110c06 0x31dc5c8437b8952) (w 0x5a41bd86cb1c0e 0x227445588f90fea 0x25dc40186d508be 0x1ea44dd87f7132e)) (q (w 0x1fe44e48b5b1002 0xdee0d388a70c96 0x94222843d0771 0x117456585051722) (w 0x2d6c4bb86cb1c0e 0x12d470643b99392 0x19b41dc84a10666 0x152c4e48b5b12ee))) (q (q (w 0x383470483da8667 0x339430184a90773 0x265c4bb8ded0a16 0x2d6c40089bb0fee) (w 0xf6e32587f91392 0xee2199c2010665 0x30943ef8bb50c06 0xc741ed83330a1e)) (q (w 0x1ea45ad816d06f6 0x27244bb89971376 0x192c3fc87f71002 0x8b422f889d1156) (w 0x228411e81a7114e 0xf641ef83f90cda 0x110c5c8416d8682 0x272447c845905ea))))))))) (q (q (q (q (q (q (q (q (w 0x11446288b90834f 0x124c5c8422d8886 0x8b422a866f0fda 0x1fdc0d38297052a) (w 0x80432587f91392 0x1a9418e868c834f 0x5b60b68e1e8403 0x9dc17d83951729)) (q (w 0x1dcc42a8191193a 0x18d42cf87390e1e 0xd7c32488531006 0x8b61ac8841109a) (w 0x1bec11ec99f0045 0x12040714295933e 0xb240b6433388e6 0xdee23b823c8683))) (q (q (w 0x36ea14ac4770529 0x11c21cac8410c2e 0x327442a863f0712 0x13744c880e5072a) (w 0x5b4401873901c6 0xb56320829505aa 0x2dda1cacde91bd9 0x13dc2c2885b081e)) (q (w 0x12ec0a18747014a 0x1374354839510a6 0x1f9c3fc897701c6 0x213432482d50ffe) (w 0x2eea052c2950666 0x13fc2a485370ba2 0x37f21cac84110a6 0x1614514850b019e)))) (q (q (q (w 0x50c3a3831719b2 0xe54280835f0976 0x29442a863f0712 0x1fe44e4897705aa) (w 0xccc42686a90c92 0x29614a80e309ba 0x38c16ac47510b9 0x213a052c295014a)) (q (w 0x21721cac99f0df6 0x11d41ca83b988ee 0x24fa1edc39507b3 0x21521efc91717c6) (w 0x37b43088ad51a2a 0x36c434585f103ea 0xc5c5f3810f0b0a 0x317c42981430e8e))) (q (q (w 0x136c52a8665062a 0x21344208cd30966 0x25dc05283330d52 0x8f41ed86490ff2) (w 0xf6c1bd83db107e 0x28a4067837c821f 0xd7c28586090286 0x16142d4837b90a6)) (q (w 0x43c35484b70d1a 0x21343fc89771392 0xf6e1998649062e 0xedc2c285ab06f5) (w 0x2bc25986650d1a 0x1aa4426831707b6 0x25dc4e4810f014a 0xb5419986490ff2))))) (q (q (q (q (w 0xa9a052c29501c6 0x214a087c2bd02ee 0xe842b7817786be 0x213442d88230ffa) (w 0xc021bdcaab0a96 0x2172180c0a50286 0x1c5a1dbc475052a 0x2d620dbc005036e)) (q (w 0x61428586010c12 0x16945d3800f06be 0x18e433288cf062a 0xc5c354868d0b0a) (w 0x1824285885287b7 0x1fe44bb89c908b2 0x16a42c281770c92 0xa544e483db015e))) (q (q (w 0x12ec34686390cca 0x25dc05283170d52 0xedc18086490ff2 0x33c0a1811a82ef) (w 0xf6c05785a902ee 0x18e433283170d1a 0x272435480a50976 0xc0432487f912ee)) (q (w 0xe242794177876e 0x242ff80f30ada 0x10b413385cf0016 0x1aa42d8818519b2) (w 0x83c0aa84dd0766 0x6040a189d28017 0x18043c3820f0016 0x11d414a8333019e)))) (q (q (q (w 0x188c30d83170d1a 0x29425d86390cce 0x13741d983010d52 0x10bc1bd400b82ee) (w 0xa5423a814309ee 0x1aa405284bb0666 0x20044dd88030e1e 0x5b432487ff0fce)) (q (w 0x5dc26e83b70602 0x214c11683e281e7 0x25dc00580f3119e 0xa5432487f91392) (w 0xedc180816d0666 0x1aa425d868d0b0a 0xa54199884d062e 0x378c1608dba8017))) (q (q (w 0x267c005823d10f2 0x38a005c0a50a96 0x249c0cd40a587ce 0x4c427e8d7081c7) (w 0x1c36c8827064e 0xa5c05080d10faa 0x3094622816b01c6 0x13ec621835f00ea)) (q (w 0x1d4c0d4866d000a 0x1fe44bb89c90e72 0x20044dd87f7149a 0x29413f86491006) (w 0xe54486800b1bc2 0xfc0248ada80eb 0xfc0a98700807f 0x1a456d40e3800a)))))) (q (q (q (q (q (w 0xebc4fb83830262 0x1d7c3ce82170db2 0x28438080070386 0x344559803f01c6) (w 0x19b42708005059e 0x1fe44e487390ea6 0x1b541af88011376 0x2c6f086491006)) (q (w 0x1a626b8700807f 0x24aa01fc1a9007d 0x1a9444587770426 0xf4c2f9873b0962) (w 0x1824221850b0b0a 0xa6c176837d08ba 0x1384002835f007e 0x1fe44bb89c90cda))) (q (q (w 0x20044dd87f7132e 0x192440186d51922 0x2c6f080a504fe 0x1d44938395121a) (w 0x19244018739101a 0xfe052827f072a 0x1d606f813d0235 0xbb45da88d1036d)) (q (w 0x278c2b180d106ba 0x32440f481c3059e 0x5b413f86f11bfe 0x25dc4e486d50e1e) (w 0x267c03a835f124e 0x19b432488030ff2 0xe5401f8de1121a 0xfe4cf884f0016)))) (q (q (q (w 0x1a2a03ac0fb08e1 0x2aca052c68907ca 0x38e4c089971a9e 0x16e4526899715f9) (w 0x46e21c880481e7 0x20209ec65b131d 0x2061d0839b003e 0xe6c00f80411755)) (q (w 0x114531401f8742 0x181c30282b308b2 0x200c39c84970d2e 0x1fdc4cb87f91392) (w 0xac25589628083 0x45608a811c82a7 0x5564e4898512dd 0x19040b5c02d109d))) (q (q (w 0x66e024839c82ef 0x17ec323420f80c6 0x136404a812a8427 0x24b43528a58845b) (w 0x6ec307423d82ee 0x5dc496800b11aa 0x130411e41bb8b3e 0x2fc411ec433074a)) (q (w 0x12ec62f86650376 0x4c441941bb8d4a 0x8f45f8860f017a 0x21e462f86650cce) (w 0x167c00588d50d4a 0x23545af84bb0376 0x2f60bb892d0016 0x2f605e84bb119d))))) (q (q (q (q (w 0x120405e803f121d 0x8f65ed802c8377 0x143b2815d14a1 0x1fdc4cb87f912ee) (w 0xafc02689230c86 0x24bc0b8892b005a 0x24820b8c4cf047a 0x5c601681710046)) (q (w 0x14420eac1d502d9 0x25dc2fb823d941a 0x24c41af86450ff2 0x1e2c312815d0302) (w 0xafc2a583170556 0x73c385429581c2 0x1e2c08781811262 0x1f3407082bf0646))) (q (q (w 0x11f449d82950022 0x5c423b81711386 0xa5635382b0839f 0x24c42b984ff0939) (w 0x18fc238837515b6 0x5743e682a68603 0x1cbc498835f184a 0x25dc4dd83011266)) (q (w 0x192426087f91002 0x21f414a80111546 0x17c31d844b0516 0xc0615f80d9020a) (w 0xcce2a583170555 0xa2c19983010d65 0x28c32082bf01b2 0x3644e1863b1a46)))) (q (q (q (w 0x5c40e784770fb6 0x73e09d87cd057e 0x73c180c47d1275 0x16f20e7c17108ee) (w 0x18a4155435d97b2 0x5746bd437b8c2a 0x1c3c3e682a70676 0x1bc0b686491006)) (q (w 0x24ec15f810500be 0xe56078847d01be 0xafc078806f0225 0x1d5c18589308227) (w 0xacc13e860b0e5e 0x200c3fc873912ee 0x44c0b681910c92 0xafc23d89110026))) (q (q (w 0x24e2089c47d1276 0x8d41248d630bde 0x13c57981b90a82 0xdec0ae883500be) (w 0x37c3ab806d020a 0x18fc0788013057e 0x1924401870f071a 0x11f449d81131266)) (q (w 0x15046df8aae8617 0x68443d85ed0396 0x57429a89ea874b 0x41449880cf074a) (w 0xc2c0b6806f0006 0x44c499863f071a 0xafc23d891101e2 0xdea001c47d1276))))))) (q (q (q (q (q (q (w 0xe342a0805d01fa 0x5b2089c0f10c7e 0x1be02f806f17aa 0x24c4185c17902d9) (w 0x33c1ba853506ee 0x574037810500ba 0x1c3c08989330a4a 0x8bc32188030ff2)) (q (w 0x3c40018a870462 0xafc23d8911072a 0x73c09d847d1276 0x5c423b87cd02e2) (w 0x6e00d88848007 0x1e2a02ecbdb0005 0xab2037c0df0f9a 0x5f2089c0d90516))) (q (q (w 0x205413c417d861a 0x1cb45a48498839f 0x37c09d877b0eca 0x4418b82bf0f06) (w 0x16a4048422f80ba 0x13ac250868f023a 0x1ea402884710982 0x190c0788801020a)) (q (w 0x6040bf81cf0f5e 0xac414a86810c56 0x1dec0ee8765070a 0x152c15f80df0276) (w 0x5c41178a97062e 0x24602e80110006 0x2042117c6a70fd1 0xa2c199427980da)))) (q (q (q (w 0x20ba14ac2bf01b2 0x227c0fa42b18302 0x176c0be80310676 0x1b414487af04b2) (w 0x8bc06f81dd0eca 0x5c415f8091028a 0xa5454b83170a96 0x5c423d805d0022)) (q (w 0x2460e78bbe80bb 0xc0becbdb0021 0x96454b822e84b3 0x19aa12cc2bf0276) (w 0x37c3e6813b0146 0x128427082bf0d66 0xcce06f873e8147 0x43c3d780f110ed))) (q (q (w 0x43e14a8317057e 0x28c25082bf0665 0x2421cac13b0c82 0x11ec1ca812f028a) (w 0x43e06f810e8123 0x17412c817d0122 0x245202ec00302e2 0x245c489802b0642)) (q (w 0x52c4a24091923a 0x11ec002809108fa 0x2460b8800300ba 0x5c4048847d12bd) (w 0x5e4037409180ba 0x43a048c0910297 0x1843d184f1025e 0x247420e814b128a))))) (q (q (q (q (w 0x4418b847d12be 0x17423d82bf0122 0xcca030c1710006 0x24625082bf0276) (w 0x184048847d0145 0x2022030c00302e2 0x83440c40918c7a 0x44051c98306be)) (q (w 0x4ec234822f128a 0x224c15f80df0f9a 0x18423d8091123a 0x186001805d02e2) (w 0xc8c6e9810d14e1 0x346a048c893057e 0x14423883ad1b4a 0x4140bf862b0512))) (q (q (w 0x1bc1c281dd04f2 0x15cc27082bf01be 0xac414a890901e2 0xc09d809112be) (w 0x14602e8171128a 0xd1419f828905cd 0xafc09d806f0e5e 0x43627086b30123)) (q (w 0x20ea087c0d9028d 0xafc03681479816 0xcc423d891d01be 0x43c48484ab0122) (w 0x24615882bf0ae6 0xaac144826712e1 0x44086809101be 0xc0b882bf00a2)))) (q (q (q (w 0x1744a285731126 0x3c448440518f9a 0xd7c329409181de 0x3c423d891c81e3) (w 0xf240b6806f02ba 0x184028850102e2 0x1be02e883b0006 0x4364ed87bb0d79)) (q (w 0x4420e822f12bd 0x1e8c26780a309d6 0x24741af87cd0bee 0xf24037814508f6) (w 0xafc44980510a02 0x18402e800302e2 0xaaa001c17108fa 0xa008c6130c4a))) (q (q (w 0x11f40164003933e 0x34c526838a80a3 0x3a46bb8add0f6e 0x1464cf805080bb) (w 0x168c2fe40618c82 0x28e0e8816c80df 0x282a087ca6f02d9 0x70c40241458daa)) (q (w 0xd7c4e787f908a2 0x52e0b686490da2 0x5c665a84650651 0x24b423d871d1239) (w 0x1ea4673899f0076 0x260c40c881f1392 0x12ac067806112ae 0x5f62cb869682f3)))))) (q (q (q (q (q (w 0x24920e1c60714a6 0x4d442841d18056 0x8be62b87b0841b 0x2ad212cc1311045) (w 0x103c27b84a10a0e 0x13746694267825e 0x223c3528a3709b6 0x13044474279863a)) (q (w 0xaae286868e852b 0x19240028dd50881 0xafe2ad88488563 0xb9e3bc8347097d) (w 0x11ec0a5c14b0f35 0xc863c08c570f62 0xcc61a884771081 0xcc6198899f0f61))) (q (q (w 0x267c1b98de706a1 0x153c16488248667 0xb2600d81591082 0x6a19fca0306a1) (w 0x1fe40aa858518f2 0x6a0aac4ab0c86 0xdce1a88333112e 0x4ec43a80330229)) (q (w 0x33c3cf88410036 0x333c22e82eb05ea 0x190c2b987f91392 0xdcc33684ab02aa) (w 0x1f6c5e783590f5e 0xccc19f89090662 0x23040a5411586a2 0x18400d82c91212)))) (q (q (q (w 0x4542ac87810006 0x267c3da87af0d4e 0x5b200dc7ab02b2 0x139c037414b8ace) (w 0x133c3cf86a718ea 0x6c1a38779097e 0x4541ab851d040a 0x1eac3d7859f0c6a)) (q (w 0x20042eb87a903c6 0x1dcc0c1864903c6 0xafc31a859f0a3a 0x1eac08a83570f5e) (w 0x1e7a037c01b0776 0x1ebc19086a705ce 0xed41e08cd30f56 0x1be037801b0776))) (q (q (w 0x1ebc173834b0f3d 0xed41e08cd30f56 0x299c037801b0776 0xeec1da83c11be2) (w 0x11f4403406f8036 0xed41e08df100de 0x1be3da801b0776 0x4560b682cb165d)) (q (w 0x37c40aac47d0f69 0x6c1dd83b50782 0x6e00b801a82b3 0x7720adc15b0855) (w 0x12ec10041dd8a96 0x81631a8a7a8403 0x2fa215fc5771529 0x12ac1cf42c98aea))))) (q (q (q (q (w 0x7f60fe871085cf 0x5b209bc245026d 0x97c0b643218aca 0x98e131816c84bf) (w 0x5b20b9c17302d9 0x9ac0b6425384a6 0x9b6136816c84d7 0x5b2198c55f02d9)) (q (w 0x15240b643338ab6 0xd1e2b0816c867f 0x5b21a5c54f02d9 0xb2c0b643518aaa) (w 0xaf615e816c8597 0x5b2137c26f02d9 0x1fc0b6425784ae 0x20e041816c80ff))) (q (q (w 0x5b2042c08502d9 0x1cc0b6407980f2 0x6760ce816c80e7 0x5b20cfc19f02d9) (w 0x5d40b641a18342 0x1f603e816c82eb 0x5b20dfc1bf02d9 0xb140b642c38586)) (q (w 0x7360e6816c858b 0x5b20e5c1cb02d9 0x6a40c2416d83a6 0x60e0d48182830b) (w 0x15ba0d4c1a90ae1 0x11dc6f841d38bb2 0x6c1da83bb0782 0xd5c1588cfa86af)))) (q (q (q (w 0xf0403780030f3e 0x242400d83b50776 0x146a037c7b502b2 0x1f6a0acc5730616) (w 0x1be0378bdb0ce6 0x1be03781551211 0x113a0aacd951005 0x1b9c00f42b180c6)) (q (w 0x2b2c0b380bf01aa 0xd7c3ef84251912 0x2fe44189c90956 0x3222117c06f045d) (w 0x27243ef8ccf052e 0x24221abc35f0956 0x8be3da822f00c2 0x70a127cb8b049d))) (q (q (w 0xad415c8285043e 0x70e32c869710b2 0x13ba19ec2bd0679 0x2152114c4f10452) (w 0x7d21b9c02b00c2 0x2a32131c26304ae 0xe2c1c14385848e 0x1241f580a10ebe)) (q (w 0x1f140da83a1073a 0x5941af87070ec6 0x10444f4404981a6 0x17646fa438b9722) (w 0x258c30185850716 0x128425482eb05e6 0x19f45ad89fd13c6 0x27244bb87df100a)))))))) (q (q (q (q (q (q (w 0xd7c49d8323000a 0xd7c245438b82ca 0xac4542439592ae 0xbcc1ca42b1963e) (w 0x105c56f439585da 0x2843af83950756 0xac40c6876306be 0x34417682f30e0e)) (q (w 0x83c4e780d312ae 0xd7c4ab82ed0562 0x1c1c4e780d301a2 0x66c0da418d8ec6) (w 0x66e3b1870700c6 0xd345e2899d0531 0x2fbc20b83eb0502 0xd7c69783a1073a))) (q (q (w 0x34c36380a102ca 0x166a107c9cf01a2 0xe0c1d583f3168a 0x5243de80e913c6) (w 0x76c14082990e52 0x311a0edc16506be 0x14f40d485ef0b9a 0x2fe427c85850a82)) (q (w 0x1ef44b189fd13c6 0x140444987290292 0x18fc0f4816506be 0xb41f48379129e) (w 0x76c158818906ea 0x8ac3e880a10ebe 0x6341af81650336 0x34406987070fc6)))) (q (q (q (w 0xb60028957139e 0x1e2439487b91595 0x2f1456f8aa70f7a 0x2843af8397005a) (w 0x5940cd820f139e 0x1c1c3b1818d06be 0xa62016c00512ae 0x1e2436a87bd1a2e)) (q (w 0xd345e284550f1a 0xb41cd84070822 0x1d8c0c6819b0142 0x5941af8957000a) (w 0xb61c589cf01a6 0x2bc438a888b14c9 0x1f941158997153a 0xe145eb80630fc2))) (q (q (w 0x16142cf895f083a 0xcc04681830556 0x20ec09c888d023a 0x2d6c4ab8005026e) (w 0x33c25484a11392 0x37d420e8d9e826f 0x526191893b12be 0x3c20c6cdd3142d)) (q (w 0x4cc05540f18942 0x33c078811d0112 0xbac51986dd1a0a 0x34bc13287070e1a) (w 0x107c033827f0492 0x12c059408982ca 0xc40c1404b816e 0x2ce568892e8157))))) (q (q (q (q (w 0x5ba078c2f119ad 0xa041df829b004a 0x9637b81e105e2 0x1c020b7c2f31025) (w 0x42c06641db81a6 0x42e0738d9a819b 0x1ce44c289970385 0x70e40187f90fee)) (q (w 0x282a0f0c4191121 0x36da014c029004e 0x48c413420f85e2 0xac619088f284cb) (w 0x34e21c2c5c513e5 0x56c102438b8cb2 0x37ba1cac317142e 0x371c238439787fa))) (q (q (w 0x9b41a08a70873f 0x34009801a874b 0xeae5a688028037 0x13c0fa817303a9) (w 0x55432443ad833a 0xece26881ca82ab 0x27e0b2809f0da1 0xe7a1dac3ff08e1)) (q (w 0x67c68a439f872e 0x152c67043b78696 0xefe2c28c7a8777 0x3c00a8019045d) (w 0x5625b84b3001f 0x145457287950299 0x317c170862104c6 0x167c336801b142e)))) (q (q (q (w 0x17fa00cc3330c6a 0x14ec27c85f91b2e 0x67c2e683b704ae 0x3714572401b8696) (w 0x536199830b063a 0x28c4131c0390305 0xf062cf822285c3 0x145a1d6c3ad0399)) (q (w 0x5d631a85ab02ea 0xec21e4c8fd122d 0x114c0ab43db9b56 0x344229808082af) (w 0xd2401088e887c7 0x7ec2be43e58d92 0x128c1f28bc487cf 0x200c39c840087cb))) (q (q (w 0xe821f5cbbf0c92 0x11640108443084e 0x34c01489ed08ba 0x272440186d5000a) (w 0x192440089bb0ff2 0xfe624885808743 0xeb40ea8079045d 0x37c3ab81af04ae)) (q (w 0xb0c2b981130666 0xfac27540798616 0xeb6161804c8227 0x2d40478099015d) (w 0x6240e6404b8096 0x3ac0cc897e8133 0x105462540af86fe 0x66439e8c348333)))))) (q (q (w 0x144018753149e 0x4d440087a9098a 0xfae2228ca68333 0x145c1ac862904e1) (w 0x1614138c5730a32 0x34009822e87fb 0x2bdc422400d802e 0x4e25589c9130a)) (w 0x84c3fc835900b1 0x178c8e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12953264180),(2,67),(3,1769950938648330244),(5,16980385985),(6,163),(7,14631420108),(8,1130506872912248884),(9,1878069770600284180),(10,139103322218702),(11,70126146885093317594021948),(12,633901773564567417596147204136),(13,5192905997880459851354673313775656),(15,99134869016251545537388562),(17,1013427576855535702),(18,7971749583082149293950498632990760),(20,169329421623301),(21,2040039),(22,2765597330852361830842086162118931494109356073),(25,13423386765),(26,7647077554179323921082453219418132),(27,73753035317191153793925269),(31,1139536065151549513),(32,1697917537222033412),(33,53330676514869),(36,8437732485001629186793590225018888),(37,594277112988789785409853915271),(38,8449572657244570042420),(40,16711360632),(41,210027525447702),(43,2040009),(45,9076870068535266394247),(46,463926291855745065),(48,2039961),(52,6287799536849263634700497624121348),(53,841831266126312761059641966596),(54,64986551926765506207555719),(55,118207298977924),(56,7895751452434685771841),(57,110510113611816),(58,74357129229057803179991193),(59,500916249433715984838396036813523138248748),(60,8892362056913381654568),(61,7416419867933875028101),(62,110510113595432),(63,84122371432488),(64,1012734087004457316413960527890),(65,110510650499112),(66,110511187370024),(67,4169419077553345798185),(68,396174968452404993430821085201),(72,9150553418602596302968),(75,66527902998575),(76,8560118009300697546791),(78,16040190086),(79,881490688558243584377539174441),(80,1842008535035191302),(81,8560118003803140194344),(82,633901773896676373164203671724),(83,66524010586117),(84,207261968801797),(85,774709855079800873),(86,7637744768020833730696),(87,207264854646791),(88,8781695141208057897161),(89,9298122849997573242940),(92,62129319616553),(94,9335137994716412035158),(95,69292662220155787705254046303233933353),(97,1072075721021279122924192833544),(98,124824616366432827151122451),(99,175926222856209),(100,119859250946199),(101,12013756469),(102,945858736152543379),(108,84122639949876),(109,67707741649876616271642689),(111,10268876852),(112,84122639835188),(113,227057338851375),(116,13134545706773056495657),(118,794711),(120,34714098371530974360876913147404801973210165952518),(121,227056735281190),(122,73752924452052736723288116),(128,292760366608547862),(133,2150098845719558045365482536615940),(134,127246379318929298377179188),(135,72845197092194933309243432),(137,12987052816778924785717),(138,9335174032860353404968),(140,4169401061504629465120),(141,1032479775422441209476659093540),(143,170427658018843),(147,309519165886922851918858076226),(148,1071983720276877513),(155,94314214332772727986933914929205984809288088931791309897259630066420825751573),(158,208915598630972),(159,37782842847449505214029845),(160,67076719607873),(162,238047824478228),(163,74958714041416167811940425),(164,500937685973619976815002565263085600776233),(165,132506789158952),(166,9445872508951534665768),(167,74357498236005668643004591),(168,911161349783844494285801537584),(169,1135034107744231517),(170,66524480446500),(171,263428731653593967020461751152100020543774312351571972),(172,8560320698773867495464),(173,9335137994714801250492),(181,14362280022),(182,8560118009300832550952),(183,1441214007528038445),(184,123624471449220305413021728),(185,95118829191208),(186,9335097462319832473640),(187,16711860310),(188,689132664993546337),(189,93700311349837536414974005),(190,945823066384058868116385808428),(191,125905692565556),(192,125905155432500),(193,774709854475821097),(194,1026915284114505769),(195,1026915284114505781),(198,76473450452714096868393024),(204,13909353996615521148981),(205,15348019869485292093447),(206,96218475716648),(207,127005338427432),(208,127004801294376),(209,9076838540037728886919),(210,3984960646211441106985),(211,1349347549124263489093814691974944587864514597),(212,9150666052578913615913),(214,68725987049537),(215,1098981124422664244),(216,1823994134512418820),(219,49183585960216651305650352748297863172),(221,9335137992516650082390),(222,712757),(223,91820295004200),(224,136903627309152),(225,113945870689156467241000982),(226,68725986828341),(227,5050877122664404275556220410847333),(228,279807395833728110513388732462),(229,6789194543930004275240),(230,8560118009300832780328),(231,1080973871396167761),(232,136903559790678),(233,61151141169391593562277903632666271761),(234,8560118009300698333224),(236,62129319952425),(237,2068969203677620443952951140171782),(238,1139511872741122100),(239,67077121941551),(240,20605326116852563699248948854506668076),(242,15089999660526313381934),(243,1564845),(244,1387164214594281513),(245,1612349146650976263),(247,1400687111460151334),(248,136905305546864),(249,14020966716627682336813),(250,102266259734690),(254,18112881625602677411431079099828224049),(256,1139543212715417652),(258,9335137995816192155848),(259,9335174030110769086516),(260,29058572326),(261,604183958513357732669514055828),(262,123155503390753),(263,1387177408666705940),(264,33854018585804027250196524),(269,13909408037609945964597),(270,128459805810803499757592614),(272,12684992564),(273,72846562344937014544752692),(274,4058720597062304997408),(275,767553654400544877282775416836),(276,123323420585954959528837152),(277,1787965339506745350),(278,1288072926284955665),(279,9798992004),(281,60480052568105),(285,175926222905361),(286,7221164292126739657098875619541028),(288,1585329197751697481),(289,13578244852260778025005),(293,126037305659656299184988212),(294,1121501866774675520),(295,7748182559818357654923888069771280),(296,508960089106292777),(297,106114751782952),(298,11437458731452430729220),(299,132503030849576),(300,83572547919905),(301,9335137994714264248482),(303,106114751766568),(304,2292187139941215097370564656316460),(305,887303695665373225),(306,544987786076717079),(307,7707949542698017146508803417186337),(308,563012082607071305),(309,106114751537192),(310,132504104607784),(311,132503030603816),(312,841870561897736527933711548468),(313,208915598770267),(314,4612194981814492168240),(315,207264854622249),(316,76473450434696947164127284),(317,186923151294515),(321,51177427936563469212387987540404125700),(324,12550823988),(325,12013690932),(326,139104328851662),(327,25300811814),(328,115457027923128061063020588),(329,1950094376806293545),(330,1139543211976564831),(336,1026930679088717888),(337,103916265316404),(338,101715899752500),(339,846777896022474804),(340,9002857885867223318580),(341,626471413061293559543624073380),(342,9002839868169239298100),(343,9002857882567748780084),(344,9335174032860353331240),(347,170427658084359),(350,106115287646248),(351,277332120254960645426268094510),(352,136902151184436),(353,101715093651496),(354,136901613223976),(355,136901614051380),(356,277331515718263861816842534956),(357,136902151184424),(358,911216960371609801127262306349),(359,1531393204875075589),(360,3726548576804404494356),(361,1116998273120534581),(362,123709487775864),(364,115457027923128061062963244),(365,67798335410198960808309684846675378220),(366,15495814494059871223834),(367,3726548576804404363269),(368,42540427889220429376047691204699529257),(370,8120942630),(371,309518863655422901268899184656),(372,9076897086833086128283),(381,76473450452699251851149364),(383,1135025313866023008),(384,1008924524299616352),(385,106115557081250),(386,1085494519158989007),(387,1112490274037334068),(388,139100906020916),(389,125905154768936),(390,106115557072948),(391,495449291633688656),(392,2398342471100670410772),(393,68727597178903),(394,1139543211641413805),(396,102763675765575524700200980),(397,77380587593326032367927348),(398,16980090932),(399,6287809451250094793243592747188230),(400,136905372803112),(405,279803768797938281253037219872),(408,136904835899432),(409,132506789388328),(410,1603336999258267693),(412,170431214927913),(414,77378373754336014173110312),(415,128108608659496),(416,106115288473640),(417,20771641868168217552428756250306920492),(419,128108474212392),(420,32039854985041848588976134),(421,132506789404712),(422,3911083585281550499844),(423,508963389520486438),(424,128108608430120),(425,114860497212376374477168672),(426,80273342496881),(427,15385147562959034720309),(430,38094623734685834583377728561375711973269462958124),(433,25636347995),(434,13135613059886421262413),(436,60479649742880),(437,9003096602489420095689),(438,8560320698774203703348),(439,139100905914530),(440,112163609419908),(441,2039910),(443,66527366266921),(445,1022420481855356980),(446,1531279404146696212),(448,12027664488512367419398),(449,12027736550504854511622),(450,210015110357039),(453,945823972746328132121142968364),(455,1072093554632549874460981985302),(457,20804984885),(458,9445872508951670333633),(459,9445818463005751959728),(463,42540285934638239735802494555430191254),(464,37481165029084379035901957),(465,15436882022),(466,9445872508949119574056),(467,508963389251911712),(468,508963389251854368),(469,207264854482985),(470,8449572640197643239464),(471,1567320846489067599),(472,15053020595190753755202),(473,455615133318014573391468888084),(474,74356870952122223957688470),(475,9076883578784056729640),(476,136354543100024),(477,9445872513899807907892),(479,1139543211641413741),(480,76473450493252543580921908),(481,1720442134777831503),(482,14021056788619625865289),(484,1657456617690325089),(485,1477231810236194886),(486,563016479042773062),(487,1711436586065436741),(488,13429734148748914237484),(490,15385039471618564726825),(491,9003056068993060839629),(492,15101255800),(493,2292174755704676234238833057022001),(494,68725986705446),(495,195728372203627),(497,1012734087484104190276579794965),(498,446469242895887332465754006851631586623494),(499,1657386790648520749),(501,1878068121399894035),(502,7140240110045289796707033200984080),(504,13208364209366475989071),(506,1531274455739957253),(508,1860040528415645746),(509,129661352860747545828704270),(510,841869352861051788079726821428),(513,9187586566722210504888),(514,1134990675491045414),(516,101709120962600),(518,12987070839973862948937),(528,124834725465953233028005924),(530,1531292599561445449),(531,307043285808307049324398321730),(532,508963389252010064),(539,1441218405574484000),(540,15385147562957424009252),(544,13909390025412540121153),(547,1387141674136117293),(550,14094357434434529312862),(560,8120483862),(561,1603336999258103813),(562,15089914069593136472110),(563,519970068058180081307268407388601273663532),(566,76473634987712128990503090),(578,1837526928459399234),(586,62644818803587889274082266703355781137),(587,25300942870),(591,9335097462319832735908),(602,881489781532283384274107539524),(604,9445818456959444689056),(607,544993835538202689),(610,193520556793888),(611,63477898173746689206588640033191084076),(612,12986944727637813633041),(618,508963389251788841),(619,20804182023),(623,8052958443916355988912133391163398),(634,25637544033),(641,446469242895869996771547707021387884544006),(644,1878054376431001673),(655,6287809440369762416709180925820934),(660,1603336997245001773),(662,886458768956150412175601197094),(663,186923150901267),(664,74659729681887830950051892),(666,1878056574849941524),(674,16712114228),(677,16980549684),(680,1711436586065690701),(686,1657386791655301168),(692,14647012054643396198404),(697,16443547700),(700,66527634972710),(703,1139548160853286964),(705,210015110160455),(711,14020088513050473570349),(712,65804249997893968256935446047940362281),(715,33854018585813373099032620),(716,9335178530961013309619),(718,13429788191944442880044),(723,66527836299305),(726,15385147569556372922388),(727,20805115957),(729,1135039063399170220),(730,15680241428791149592593),(733,11363757328498919055401),(740,13503521126143398363182),(741,134698496884788),(746,130870130975790350511407122),(749,846777894210412596),(752,37480722203630075017445425),(757,76473782561672966346342588),(758,1022420481855488052),(763,126037453499314669202473012),(780,1085494519158644788),(787,77380587498732847335899188),(806,544961945942671368),(807,279807093786799207033199935553),(808,262463237744544753136515039236),(814,563016480049291317),(817,67627347927078),(820,74357940935341591244529842),(829,1711436585126035516),(832,9482766002593492795444),(834,8389402689),(838,1153060608667254972),(840,1139543212245655604),(841,7382818854),(863,1751958533056086060),(864,8120606758),(865,1787965337157812228),(866,186923151171603),(867,1823994134176776196),(868,1842008532686258180),(870,1878038431565905940),(871,229252201406490),(873,13825794191),(874,3547445),(877,61149619874779626260955356431613665313),(880,124826092151012864009969687),(882,3252501),(884,3189150858733708117910822758813858586238697476),(885,3318043),(886,3350811),(887,140754468692020),(889,3547423),(892,3252517),(895,262474118076930293647676858374),(896,252559716987521837668862312452),(897,1878069770869030957),(898,1337620769932607508),(900,1589797059492626440),(901,55615199933282455848034356),(903,3547433),(906,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,14499618272979467206722),(911,115466436739913713262796860),(912,18610368442077862137924355328336510980),(914,544979540276461636),(915,604171565473927954758066290740),(917,53331683188784),(921,68725987049552),(923,83572884029492),(924,3547447),(925,307041169819187842248950251586),(926,14942340130748496445506),(928,37480611406061045989883948),(929,8389402704),(930,3350845),(937,3547457),(938,3252551),(942,218259904036963),(946,1139511871801598004),(947,14362869824),(948,102762605791361157845647366),(950,3318097),(951,224307217989731),(952,1098981675520647220),(953,9003096605238333579460),(954,567659611894114294978831787170373013356594),(957,139100570148916),(958,1441214007528095785),(959,34897589233779443577745136996711258626300565733420),(962,23689838630),(967,33551491928950896100589612),(968,2039880),(971,563017031751532604),(972,6896326306411387118469117458792468),(980,3514721),(995,9445818439364976771217),(998,12953559092),(1003,14462751817976295047214),(1006,14905473675745324285998),(1007,1878056576125313060),(1011,3481969),(1013,34156213124698790678626336),(1014,1860053722890649650),(1015,113811198795911),(1016,8855504620655411175476),(1021,68727597662268),(1022,1080973871933423697),(1027,1117012568181407864),(1031,2535581008456939921856173227614254),(1035,66524480446484),(1043,66524816048160),(1044,9335065899184054960180),(1048,1657386792661942317),(1052,16912449588),(1055,139104395829441),(1061,9335174030110769086657),(1068,14020088513049668362285),(1072,9187586566722411831348),(1074,9445872508951535780027),(1080,1585388571379613728),(1087,229254953050189),(1088,2150158273188931589491075288940550),(1089,229256563826765),(1091,1585320400316342304),(1094,990895282383364229),(1098,60479649620016),(1114,15681344921750932439087),(1115,15681453008141989330991),(1117,170427859460103),(1118,16107044936),(1119,14362542201),(1121,126458199482470),(1124,4237311747515620990145539022876911316869955628),(1125,14020912673427523215380),(1135,1711436585125814331),(1140,12101573072442572177416),(1146,9076766473646993752159),(1149,170428396429350),(1150,1657456611449118793),(1151,5192923329947298464132501670740128),(1152,25636380763),(1154,123314603042287727034376258),(1158,125358687854692),(1172,1711473419906539573),(1184,11363649248705133256724),(1187,138555176222816),(1189,1819512526996881452),(1196,15034138720),(1198,1657456611448856617),(1202,227056735281222),(1203,495449291633688608),(1204,53171412006154455839760145351451254816),(1205,25636610142),(1209,25636356179),(1211,3416421),(1213,1333088032240345093),(1214,8389320742),(1216,3383607),(1217,25636610145),(1218,3416445),(1221,210014909112423),(1222,210027525423126),(1224,20804182038),(1225,20804460597),(1226,1860048775423967273),(1227,3383679),(1229,9335178535360133562461),(1231,87),(1233,833250051756654632),(1234,66528037625950),(1241,2891897),(1243,13578406981846893895725),(1244,309521583959936521408279486524),(1245,3514697),(1246,3137889),(1247,495449291633590304),(1248,549490835948273696),(1249,84119082680392),(1250,2548021),(1251,1333091880732368901),(1252,3416405),(1253,3579091739247664300052),(1255,454903698095939604),(1256,1040457422434017446),(1259,101712879157288),(1260,210015110414430),(1263,1153060608063012957),(1265,13134568224770857803817),(1267,68727597342765),(1268,67076719509569),(1270,66524010545172),(1273,25636610158),(1274,3468280652822080651284),(1275,66524815949856),(1276,495447640419729440),(1282,14905446628856040955950),(1285,169328347742228),(1287,3137905),(1289,208924121587804),(1290,68727597793372),(1291,9445872508951536042172),(1292,1153060608666992819),(1294,262470492037476332793191841836),(1296,37480611392548597437677612),(1299,59152937974807478921969945592753242158),(1300,72544293960510362747142292),(1301,11363487112520941248532),(1302,23690453086),(1303,210014305050718),(1305,3416373),(1306,1153060607593439420),(1307,1153060609002676412),(1308,110511187230806),(1309,84120693293128),(1310,1441187618913329169),(1312,138548666441821),(1315,544991083806138388),(1316,3449209),(1317,14610321264214611951655),(1318,3383655),(1319,1585329197751574560),(1320,115465550363939856924033060),(1321,25636356147),(1326,1711436585461653564),(1327,508967237341282352),(1329,234199826416320516),(1332,72846562326919316090921136),(1333,304565289076457720656460890156),(1334,14610375307411482837058),(1337,292766964483670048),(1340,292766964684947476),(1348,27918311521),(1351,1441220604597805088),(1352,170427859460137),(1353,14610384314611744227394),(1357,175928370536496),(1358,3449161),(1360,29319919473868721944264712),(1361,8389599326),(1362,3137847),(1366,9150454357554480742416),(1368,95668719894569),(1369,20804182054),(1370,208915598770268),(1372,25636380731),(1374,9445872513900143747260),(1376,169328817643556),(1378,13577312605486631624745),(1380,193521630584849),(1382,1139543212245614785),(1384,68727597793340),(1386,9445602263833211363488),(1388,633901471333153050184327233708),(1389,1477236208014245896),(1391,812187196989031197201966637124),(1392,18777597050398434003827652823878156341),(1394,9335137996365948010660),(1395,1860055372158091323),(1399,14094915813161847996484),(1400,14610298737421724516418),(1405,1477236208484032582),(1408,1441187618443624493),(1409,27716730963),(1410,1612349146650951721),(1411,3481929),(1413,2535581008456939921856172757729324),(1422,12101573059248096681992),(1424,4868332964281059952614886513688712),(1425,4868332964281059952611038222991496),(1434,1612345298226036774),(1435,633901773527669423098173849748),(1436,9335151509363249086587),(1437,945862663575123158567989649502),(1440,544997683828957216),(1441,1117019716415586404),(1446,238051180060713),(1447,186923151482900),(1449,6510305312),(1451,544961945942654984),(1454,436900847075721236),(1456,25636487265),(1460,20804755494),(1462,186931808452628),(1469,23690199062),(1472,66526963695648),(1474,1711436584052072507),(1475,34156213124698790678568992),(1476,1711436585461653596),(1477,210014908588079),(1479,210013029539887),(1483,210027525054511),(1485,13134568224769045602309),(1486,77378373745327715944513681),(1489,76473561164703735578198178),(1490,1711436584051941421),(1493,234198726703366148),(1494,13208332681420103868489),(1496,1603340847884836932),(1497,4169459609949992198192),(1502,25636462686),(1504,25636356155),(1506,15053020599040051101762),(1507,170426852622355),(1508,1612345298225651719),(1509,14094897806459651350560),(1513,1441220604597854240),(1515,13577312604387119996969),(1516,1878069772278186061),(1517,8389599329),(1522,25636487227),(1529,8892402627796626940069),(1530,7748142940296344128765738736795692),(1532,1139547059999326328),(1533,9335151509363249086651),(1535,563003286044246048),(1543,14942340134597927993410),(1545,6308716582),(1546,56631157473327),(1548,9076798001593969721415),(1553,8458666062552179257257494409936916),(1554,1603338098971279396),(1556,292766964483620886),(1559,139104663568484),(1561,2150170654704944627616125928456236),(1562,122113314206249757130006560),(1563,8117490733720645304465),(1568,170431214927919),(1570,108210962383546307593183300),(1577,544988887534764064),(1578,14020088513050138124341),(1579,991319),(1580,1008890439170834528),(1581,4612194984565821636688),(1582,76473782561672966145056988),(1583,9445872513900143747292),(1585,1914091971422060592),(1589,13208377720165357969481),(1591,227056735281249),(1596,9003096605238333579428),(1597,1139543212715376833),(1602,107599010140682713408241685),(1606,8389599342),(1609,544997681681260576),(1610,8255381526),(1612,169328817643540),(1614,170431214952489),(1615,1914069978505052168),(1616,186925366124611),(1617,9335178535360133865660),(1618,9445872510600199495868),(1621,3025594820001578426373),(1623,68727597809758),(1624,56631627259945),(1625,34156213174253781957345348),(1626,1441187618040913952),(1627,37480611550193828399530053),(1628,210014909112367),(1630,68727597834343),(1632,61147003104704680988997221355635703874),(1633,1878057676240994381),(1634,8781695141207319584934),(1635,1135039063399170237),(1637,623978605807328117380103635080),(1638,131956831281231),(1639,1878069770600349756),(1640,37480611406061045989883941),(1641,119860593524888),(1643,34714098371530974360876913147404806476809793323014),(1651,1116976830227726456),(1652,1603336999258365988),(1653,14094843751719049592905),(1657,262470492037476332792856092678),(1659,13577312605487772540976),(1663,139103053660312),(1667,1387164214124421140),(1669,1697924137312157775),(1671,74357793388417197140197542),(1674,74357830281905344559308966),(1680,136353804714048),(1682,9076870068535266394151),(1686,170428396429334),(1689,1720513061935964326),(1693,210015110439015),(1694,34155881083317010591006793),(1700,8458774995835138141070224660217922),(1702,139100905013300),(1704,1000289707808124493122297569312),(1706,77380587606848379209236642),(1707,1044962120431878255),(1710,309517049787010571166598676524),(1712,13577312605488510935113),(1717,6247705145133200958469876819853316),(1722,486445391383273513),(1727,12101501001654058950673),(1730,1116994422614433833),(1736,423374103127572512),(1737,1139544861982810300),(1740,508963389050363945),(1741,2150098845719558045365482201071620),(1750,2535563671855190599000625655431212),(1752,1153060608063275196),(1756,508942495577907220),(1759,609136323133350497794323972231),(1760,1139543212379906212),(1764,15436791910),(1766,544997684231348246),(1767,10920927381589449818117),(1774,16913186940),(1777,16644751480),(1781,72845455346594921403482248),(1782,1603340847884836937),(1784,119861130412236),(1785,210014305001551),(1786,626472622134718654160500687036),(1787,1010196854899879905402200621122),(1788,170426852614163),(1795,1585320401323024457),(1797,12101564055897871294532),(1799,6653437517734143558468562321473542),(1803,1585320400450560032),(1804,131957436039359),(1808,62129320009769),(1810,67077793439785),(1814,8818052627323681316912),(1816,9298127371192272715900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166135808303a9 0x272041c2eb07f9 0x1b4c29c853d071a 0xf8466382a6813b) (w 0x15cc28b851b006e 0x84e27f833f0616 0xdc0fa82890559 0x18641858573076e)) (q (w 0xab61a5800d09fe 0xd2c12b819f02d9 0xf843f882a684af 0x15cc28b851b006e) (w 0xaf427f833f0616 0x27604e8b2287fb 0xa0a1ffc139186d 0x1dbc57342838456))) (q (q (w 0xa0c05084510e2a 0xfac36142839932 0xbc433887150eba 0x8e410e42838506) (w 0x1ce43ff818b012e 0x87613f864b1006 0x1b14361865d0e29 0x5946424239800a)) (q (w 0x87411c8283148e 0x25dc39c87f7056e 0x29c3fc89c9000a 0x192c40186d50b76) (w 0x42c149421d84fe 0xadc559818b1322 0x2f1a085c27f0e72 0x3d2141cbab14c6)))) (q (q (q (w 0xda07ac5730442 0xa2433442218bda 0xfd64e383f487d7 0x100614384450fd9) (w 0x261466783d10cf5 0x9c66743d18956 0x37b442640278026 0x10ae13f85ba880f)) (q (w 0x10b63cb82030ce9 0xb6a217c00310a5 0xd4c27883ed0822 0x1db43e783d1064a) (w 0x2e1438b86bf0e32 0x26144e48ca10956 0x2e9412282371366 0x9521a9c9850956))) (q (q (w 0x4c01380d50176 0x1db405f83ed064a 0x1c5438b88830dca 0x91411b8353170a) (w 0x26ec4018739000a 0x19b450988010f52 0x191c3fc8985174a 0x10bc46c40138956)) (q (w 0x2fe1f4800e804f 0x2d04192c44111c1 0x192c3ff87e711fa 0x306060810886a7) (w 0x4ae09681098256 0x9ac59083d18126 0xec40e786ed00fe 0x2ae470b888709de))))) (q (q (q (q (w 0x1bcc4cb87a9099e 0x192440187f71002 0xef42708b4112a6 0xd4e1a9813b091a) (w 0x141a98b4110b5 0x3bc06b80cc86a7 0x22c03780cd8896 0x2dc04d808d03ea)) (q (w 0x2384135804b016a 0x73c03f81390882 0x254c26784ef081e 0x3432488010f52) (w 0x1bc06681f481df 0x2dc446809b011a 0x9ac18b804b016a 0x2d04077885a8097))) (q (q (w 0x3361a9800f000a 0x234c13583d10169 0x1bb42678ab90332 0x73c482807f0272) (w 0x245c270843b1702 0x1fdc4cb88030de6 0x20043d484c51236 0x12c46940ef8c86)) (q (w 0x1284255891f186a 0x1fc09c84cf09da 0x1cf45c0840f039e 0x245c07783bd07d2) (w 0x246c52788030ea6 0x190c40087a9098a 0x14066884d001a 0x2dc13583248097)))) (q (q (q (w 0x73c03f808f0272 0x1ea426784ef081e 0x216c4a986491002 0x33602580051682) (w 0x2dc1358c3511a5 0x1fc04781390e7a 0x13bc20781cf082a 0x1d4c3d484c5099e)) (q (w 0x213432188031002 0x33447389171236 0xe92025c04b078e 0x33646e808f8d4e) (w 0x265c5fa8b8f13ed 0xa62077c6430fee 0xbcc19781f914a6 0x200c36a875301de))) (q (q (w 0x13bc20887f7132e 0x20043d48887098a 0x334440b40ef8c86 0x4244c6419993da) (w 0x4e413780b50126 0x42655c882b00fe 0x35c03780550765 0x22c7188105019e)) (q (w 0x20f403f8deb016a 0xd04136813b011e 0x200c37987390212 0x103c26287f7132e) (w 0x190c40087a909de 0x214c1af8aee80ab 0xc5c63d8a170b0a 0x154423885f0d4e)))))) (q (q (q (q (q (w 0xb9c1d886ed01de 0x13b420f84110942 0x221c2678bbd09de 0x1402585d9098a) (w 0x1fdc4cb87f912ee 0x15632188010f52 0x1be36180bb1ad5 0x247c047844111a5)) (q (w 0x213426784ed0956 0x20043d4891711ce 0x12e02580550c86 0x1562bd85770d2d) (w 0xbf2077c1350095 0xf8c40b89ed03fe 0x25c34d41098e8a 0x6620fcc199039f))) (q (q (w 0xa3c26b80e703b6 0x2d844c680970b86 0x265c5e088030e72 0x2f040848bc50fee) (w 0x13942558bbd012f 0x1fdc4cb800509d2 0x12c32488011376 0x135c679410981de)) (q (w 0x76e5ed81991202 0x2f040e78299882e 0x14173c4cf09d6 0x1fdc4cb88030e72) (w 0x192440087a91c0e 0x23f40668a12864b 0x1fe44c28109064a 0x3bc32487ff0fce)))) (q (q (q (w 0x13942558096819b 0x1fdc4cb800509d2 0x215c32488011376 0x25c70382e6812f) (w 0x1ea407780cd10ae 0x1fdc4008739132e 0x1402586491006 0x246c6f981da812f)) (q (w 0x2f040e7891f011e 0x245c27284ab0952 0x1fdc4cb88030e72 0x76a066c8d30c86) (w 0x245c48d841b082a 0x1fdc4cb88030e72 0x2a8c48f40ef8c86 0x73c27580ef011e))) (q (q (w 0x234c06684cf1782 0x20044cb87a9026a 0x25c42686430fee 0x7e2025c04b000a) (w 0x25e27284ab1782 0xa3a066c1751745 0x133c5b085b71a4a 0xcea077c7f7132e)) (q (w 0x1102084c13b0682 0x2cec6b041f9800a 0x1ffc3f387f7132e 0xc962678a5085cf) (w 0x132c27281711789 0x82c05582aa82e3 0x1a3c08e86210066 0x57c17e40ab8c6a))))) (q (q (q (q (w 0xaae3c7869a8417 0x64e03181930369 0x82e14d820b0539 0x265c00280550881) (w 0x382a14dc64b0fee 0x6640ed84530822 0x12a42558b611572 0x135c1a6877485fb)) (q (w 0x25c3308bcb193a 0x1fdc4cb87f90332 0x29c13f88010f52 0x2a4425484a30956) (w 0x25e32588030e72 0x141e48a9105f9 0x1fdc4cb88030e72 0x1ffc3f388011376))) (q (q (w 0xcbe14d804b0c96 0x26ec3fb899705f9 0x200c39c8a911002 0x2b344ad42fd8c96) (w 0xcbc17e83df11ba 0x1425084ab0536 0x12c32587f912ee 0x2ae414c811285fb)) (q (w 0x20043d48a911c0e 0x200c39c87f7132e 0x15dc5b042998c96 0x1417e829b0532) (w 0x12c32587f7132e 0xbf6053810a8533 0x16fc0ed432f9006 0x246c0edcb611572)))) (q (q (q (w 0x245c54884a9065e 0x200c39c87f7132e 0x25a1a9c0050c96 0x278c4894097948e) (w 0xd4c63d85850b3e 0xcbc469809708a6 0x1425084ab123e 0x245c32587f912ee)) (q (w 0xa4c26b8d9a812f 0x76a197c7391522 0x265c48d81130836 0x2a4440087a90fee) (w 0x25c362832f0e72 0x29c48b87f91392 0x76e002864b1006 0x1b1c64e83ef0fb9))) (q (q (w 0x265c15b8b610226 0x9fc40087a90fee 0x192c40187391522 0x25c36281db0bb2) (w 0x1fe44e480050532 0x25e02580a70c96 0x265c4018055065d 0xa0418841138fee)) (q (w 0x466265811883b7 0x26fc4fc841507b5 0xf6c631874e8503 0xa6626584e312d2) (w 0x76c4fa8ae10501 0x2a743d481568623 0x1d2c3a687511392 0x306060812c82af))))))) (q (q (q (q (q (q (w 0x1faa096c0d302ad 0x55e1ed8a1d0b82 0xd4e47e8a0f00a9 0x4b40ed8db902ad) (w 0x128c08c873d186a 0x1409a841d0952 0x1e3c112412d86a6 0x305417982ed143a)) (q (w 0x25342678043026a 0x254c4af827f0056 0x1425484a3025a 0x76c14c8310825b) (w 0x21320abc4a90946 0xa6623c822588fa 0xc440ab84cb04c1 0x12a42518db903b6))) (q (q (w 0x10c176828082af 0x29ca140c957099e 0x11943648c29008a 0xa042e085bf178a) (w 0x128c0ab80d101a6 0x4d413f89570952 0x11609680050532 0x11448d847912bd)) (q (w 0x2fc50e4045825a 0x329417582f3146e 0x355410a82eb05da 0x215c05fc043001a) (w 0x14317869f08fa 0x55e1b382de825b 0x27e441082170411 0x82626585c70d36)))) (q (q (q (w 0x2a8439c803d063d 0x1e3c1f987ad16f6 0x303c20889bf0452 0x76c2328a05143a) (w 0x77a10bca7905e6 0x1e3c620819703de 0x13fc06641ef84fe 0x336006834b0b3e)) (q (w 0x241c140c0e70d85 0x11c64f87348533 0xa6401ec8bb007a 0x55e13f815706be) (w 0x55c15a8c230e61 0x9fc2ec866d06be 0x251461780cc82af 0x1f4c0f7894f02ae))) (q (q (w 0x854104873d15e2 0x29e40ed82f3042e 0x114096890712ae 0x55e25084a30952) (w 0x175420887ad0451 0xbb41798465143a 0xf8c2718b8e83b7 0x1ce40808b071042)) (q (w 0x22ec0ca803d0e6a 0x76c1048bc50142 0x3442298043052e 0x4b4483895702ae) (w 0x128425184a9008a 0x117c42e81351476 0x128c2548045025a 0x1bcc095403d8942))))) (q (q (q (q (w 0xaac4fc88210432 0x133c022c1d70b8a 0x170c4df41018dda 0x1662095c4cb0822) (w 0x7144b1412d8c4a 0xcc432a4157807a 0x28720edc631032b 0xbb40958bc50202)) (q (w 0x12a4251804305e6 0x256c485891f026a 0x71423c802b12a2 0x3a01ec03d02ae) (w 0x4062cf836b1b26 0x2474270845f0059 0xa5c09b87a2805b 0x13bc17582f305da))) (q (q (w 0x251448e841d0656 0x2174229802d185e 0x4de0e28963007a 0x2843b580630185) (w 0x4dc2668bc507c6 0x91c4838957026a 0x257c48e841d007a 0x1e9c3f381488187)) (q (w 0x138419584ef05d6 0x1da09bc95f083a 0x1d3c51987e71456 0x133419682470e96) (w 0x241c2508135026e 0x107412384a90946 0x30c4b189cf12be 0x1de0e2803d123a)))) (q (q (q (w 0x1dc061c47b10b9 0x16dc122889480ef 0xffc1eb8bf31076 0x10c1b8818305d6) (w 0x150c2cf87730072 0x251461784ff1b82 0x11ec0678963005a 0x21740e2803d0942)) (q (w 0xf5c27a8bf2805b 0x1b341b881831032 0x1dcc0ae83590072 0x13fc6e085430b3e) (w 0x24744e78945185e 0xb40e28963007a 0x253c42e807708f6 0x2d845a68820805b))) (q (q (w 0x10c17982ed0f1e 0x12a4251803d120e 0x94448a402d805a 0xbb466682608073) (w 0x2524021889505e6 0x128c254894d11ee 0xac01e894d048e 0x128c05f4077805a)) (q (w 0x1a7c31784a911ee 0x1dc01584a11292 0xb401581c512a2 0x2fe11f8b0080ef) (w 0x5c45e0869b0f1e 0x260439c87491042 0x13544a981911566 0xf400284a90946)))))) (q (q (q (q (q (w 0x98c28a413780ee 0x167c62f862115ca 0x52634f862f0aae 0x1a7c6aa81e310a6) (w 0x217c00684a10c5e 0x1dc09b847d1962 0xb601e81c5005a 0xb401ec47d10a1)) (q (w 0x4de42e807788ea 0x4dc01684771275 0x17442a402d80ee 0x239203bc8530056) (w 0x1da09bc8d70956 0x211c08a83150292 0x128431e802d0f22 0x55e52088508293))) (q (q (w 0xb2c0ca41498292 0x18bc01588550172 0x35d442a40b98d46 0x32ca0b8c8530056) (w 0x2e743fe884d06be 0x13ec0b882cb08f2 0x199c2c280b910a6 0x16e418b868b0d1a)) (q (w 0xac250885510b6 0x211c351862f0c7a 0x2e6006802d0292 0x55a0a4c4ab12c1) (w 0x2c2a05cc85d0172 0xb5405c41578b82 0x3ac1f2829c8173 0x46436a8a9d01ce)))) (q (q (q (w 0x4cc3d687a516f6 0x133c13f841d1592 0x4140d08ce68233 0x1fc135809102da) (w 0x45a0b8c13b111a 0x11ac673862d0196 0x1a6429b805b0cae 0x1e841b489970b6e)) (q (w 0x5c441d8ac90266 0x18fc19f84ff099e 0x107409d83171346 0x18d44af845f1476) (w 0x128401688e30172 0xfec0498b2082e3 0x1fc66083e906f2 0x207c11a883b0fce))) (q (q (w 0x2d845d98133103a 0x16e420e8005074e 0x253c49d84cf12be 0x12a4251850102e2) (w 0x238c49d89630276 0x117c51d847b005a 0x1fc0b640938172 0x4cc0c482351076)) (q (w 0x133c1d3834f1766 0x253c2b5841d0b72 0xb449d89a312be 0x28ec049894508f6) (w 0x23a20b8c0b908be 0x1a6402f881b153a 0x364c0648657020a 0x45c51482e30d1e))))) (q (q (q (q (w 0x61c0d081ca8193 0x37606e8ce701fa 0x257c08481e70192 0x326267813b062e) (w 0x2b242c285b50f4d 0x97c129883b1746 0x257c064823504d6 0x2b2441d40c9801a)) (q (w 0x414583807f0f4e 0x15041ba846f15f6 0xb8c0fa819f0462 0x117c51d841d022e) (w 0x79c06e800d0c7e 0x4ec4d184a10212 0x2e401688e3128a 0x1e9c0e485b481bb))) (q (q (w 0x17042df8ac905ae 0x94c52f883b03ea 0x37411a826b04be 0x1426780c90c2a) (w 0x107418b84a31346 0x12844a2835f12be 0x117c51d802d11c6 0x24c0b8800d0172)) (q (w 0x3662049c93b12c6 0x92471640c9899e 0x2234558883b0a82 0x31439140098012) (w 0x284364820b01ce 0xb5c004822f0076 0x112c655811103da 0xc5c00284a1087e)))) (q (q (q (w 0x18fc13f84cf12c6 0x238c05c80c9129e 0x263a28107005a 0x19fc0fa8ad50a81) (w 0x1d431682e90816 0xfa41c48bc50012 0x16a42d5846d001e 0x3fc08b80ab0196)) (q (w 0x4ec18b8957000a 0x253c27f863f08f6 0x2e422f8a3b0192 0xb447189630c6a) (w 0x6ca062c00d0942 0x28740c4815f0e0a 0x16dc2e085bf0a82 0x8d45568bb305ae))) (q (q (w 0x271410540dd92ae 0x6243a282d71566 0x68c6df8bc503ea 0x3fe006827f07d2) (w 0x2c8c70c86d30a81 0x37419d81e701fe 0x3dc08c838d1076 0x140678ce701fa)) (q (w 0xc5c25484a312ae 0x18fc23d84cf0276 0x28ec064894f09fe 0x238c4b180b908be) (w 0x257c04980c5005a 0xfa45e240dd9276 0x18b4007846b0012 0x32c2d4867f08da)))))))) (q (q (q (q (q (q (q (w 0x23fc06e81170156 0x253c31f84ff018a 0x117c23d8a3b0192 0xc5c4af8957000a) (w 0x24c31a80b90276 0xb447189631276 0x3a004c00d0942 0x364c5d18621029e)) (q (w 0x2ae006863f0d1e 0xe2429b840b00e9 0xcdc04e80c58c7e 0x27623d863f0206) (w 0x23a44bb84210ec1 0x274082805f0092 0x133c05586150c2e 0x2cdc5148091011a))) (q (q (w 0x33c44683ff023a 0x9fc04482d11076 0x11ec51d81a906be 0xc5c00284a108be) (w 0xb4471813b12c6 0x32c44a781650172 0x257c0498009128a 0xc5c0c640099276)) (q (w 0x3062024c8e30942 0xe6c22480898936 0x2f141f48411100e 0x66c15a80a101ca) (w 0x25dc08b87391376 0x144406787c10f7e 0x117c51d835f139e 0x5944ab80050942)))) (q (q (q (w 0x2e401688e30276 0x35d44a7863f04fe 0xc5c41f8c7b0b0a 0x240478049128a) (w 0x238c05c84a112c6 0x24ec255893b005a 0x2e423e80b908ee 0x13ac58187a08013)) (q (w 0xbe438a402d9396 0xd6c164404985e2 0x115c22e86750886 0x7d2049c9c9130a) (w 0x341b7409d801a 0x2e600683028157 0x23fa065c00d1745 0x3418d40dd801a))) (q (q (w 0x3fe006825a81ef 0x1e2083c00d05f5 0x1a9400c400d801a 0x133c18740798976) (w 0x247420e80090213 0x253c4af85b91276 0x33c18c8ce68223 0x26f4703411992ae)) (q (w 0x22c048414f8786 0x20ec03f80b7020a 0x5e4399840f083e 0x9b409d891d0012) (w 0x275c42e808f12c6 0xed41cf408b91c6 0x3ec30d8623072e 0x285c1a28abd17f2))))) (q (q (q (q (w 0x1a9c18b80ff0b3e 0x1741ee894512c6 0x24744a7819104fe 0x22c42e88e30276) (w 0x17142848a1c80bb 0xbb409586050f46 0x2d4c276896705e6 0x4d426780430282)) (q (w 0x255c48380090117 0x44402e894f123a 0x364a02ec0c31276 0x3ac14040b78b3e) (w 0x251461780b681f7 0x217423b805c816f 0x146c0df853880bb 0x30bc1ac84ff067e))) (q (q (w 0x41469e8455128a 0x27244cb811912e6 0x1e842db85bf12c6 0x13ac08487330f46) (w 0x17431f8009099e 0x4ec4eb895f083a 0x3fe49d885d11c6 0x62469e8b430a81)) (q (w 0x1ce44cb82bb12e6 0x13ac2db87ad0f42 0x11bc267827f0212 0x18fc00480ff01ca) (w 0x24ec4af841d00ba 0x3440d840ff923a 0x2d745bd8d5101a6 0x4d4267804309e2)))) (q (q (q (w 0x247420e8957120e 0x24ec4af80ff0012 0x339c0d0816c81ff 0x1fc0a340fd81fa) (w 0x258c09d8009020a 0x238c13680fd011e 0x217402e834b13ae 0x107c665883a8223)) (q (w 0x75439980b90062 0x44404880f904ae 0x9b4047896301fa 0x2447189d70276) (w 0xc602e885d0696 0x1d4c37986e91535 0x1eb406980d101d6 0x2d745bd82f305da))) (q (q (w 0x133c0218b5309da 0x2409a8957120e 0x24ec48e80310123 0x28b4206403181fe) (w 0x2ae448085908173 0x3ac4cb87e70456 0x2dec01687a10f4e 0x42426785bf09d6)) (q (w 0x2420e8957120e 0xc44af893b123a 0x105c536869c805b 0x3e63ec8adf0b92) (w 0xe6c08b8a350111 0xfa42088bf9100e 0xad43af80e501f2 0x33c11580a11522)))))) (q (q (q (q (q (w 0x66c39887631032 0x5941af83d5139e 0xe544a2827f099e 0x117c3538317107e) (w 0x14844ab89070012 0x4ec2ec805d0c7e 0x4fc33c405d90ba 0x20644e489850ed2)) (q (w 0x260c32c818f0822 0x2413f83dd0e66 0x238c02e896312ae 0x247449d8031005a) (w 0xb4048893a805b 0x217423d885d08ee 0x10742148854805b 0x2144015884d10b6))) (q (q (w 0xc6016800908ea 0xc202ec0c910a9 0xb2018c02d08fa 0x71a018c03108f2) (w 0x133c04340898286 0x211c1658402810f 0x45442340918c7a 0x2a22064c85f0c7a)) (q (w 0x324429879106ae 0x70401680310122 0x212c2024091805a 0x9fc01588550322) (w 0xc4048879100ee 0x211c01681c1005a 0x215c002808a8063 0x704426802b10aa)))) (q (q (q (w 0x11e401680310012 0x26016847d005a 0xb648e825112bd 0xc620f82450e55) (w 0x1ce03e8073045d 0x5aa030c0611099 0xec1174077933e 0x2600480768077)) (q (w 0x214462b8097109d 0x2203ec3910012 0x3ec2c8408b812e 0x2ae44c689011be6) (w 0x2043af4091899e 0x2c46a408195be 0x2c42f40c9925e 0x39c07886fe81f3))) (q (q (w 0xad436084d709b2 0x163c13f80e312d6 0x1ce436a8985132e 0x190c40187f90fee) (w 0x216c00480050cb2 0x3c603e80f910ae 0x265c6498123039d 0x3f600486430fee)) (q (w 0xbb4367811f0651 0x5bc26b80fd0dfe 0x1fe413f82b3056a 0x190c40187390ea6) (w 0x211c42b80fd8012 0x1e62078c85b01e2 0x1be426c806f01a6 0x1c5451786050cbe))))) (q (q (q (q (w 0xad40f58697059a 0x14270827f1882 0x200c36a873910ae 0x1f9c52687f91392) (w 0x3e44238be50ffe 0x190c3fb899700fa 0x3c442d80090b72 0x197c661873c80df)) (q (w 0x310434b87170c0a 0x1ce442b800504fe 0x1fdc4cb8be51006 0x1fe44bb89b70b72) (w 0x2432187ff0fce 0x293403784fb18d6 0x216c00486430fee 0x1fdc4cb8d3b01e2))) (q (q (w 0x3c442d80090c86 0x215c00282fc80df 0x211c00486491006 0x1f6037807d01f2) (w 0x1bc03e88570439 0x2872037c85b0012 0x32bc2df8157169e 0x241078719090a)) (q (w 0x1bc65e885a81e3 0x62037c07d0012 0x24ca00cc6a5040a 0x165c4b5407d8746) (w 0x83c32c80e3191a 0xe44025885101f2 0x265c40186d50bb2 0x213c42386450fee)))) (q (q (q (w 0x51207fc00900de 0x191440b880303fe 0x370442f41118012 0x44407f411582ba) (w 0x9bc12c832c81ff 0x57437f81cd172e 0xb4c26b82ed0312 0x190440b8ab31416)) (q (w 0x1bc42a834b10ae 0x1b5439c87530646 0x19143fb89971006 0x215c0fc41118012) (w 0x214408cc0090c8a 0x44608880fe823f 0xa7c465811510a5 0x1fe436a89851282))) (q (q (w 0x191c179806f1006 0x2442a80ff0222 0x3e4045885081ff 0x34c11341118722) (w 0x44432c80e301a2 0x1ce43fb80ff000a 0x213c42386451006 0x1a9c1ca41158012)) (q (w 0x26441328698827f 0x1fdc4cb88030e72 0xa5c0a2c0090c8a 0x161428585110c06) (w 0xd7c00d80ab0d1a 0x6435284bb10a6 0x1bc1c8804b10a2 0x25dc07f88550c7e))))))) (q (q (q (q (q (q (w 0x45442786450ff2 0x86c42f40198012 0x45432280050032 0x111c19340198012) (w 0x267c00c401b85e6 0x213c08888468033 0x170c6ae84de81ff 0x83c38a8c8d09ae)) (q (w 0x19640ef8857000a 0x272440186d50e72 0x45600486450ff2 0x2f241e685c305b5) (w 0x8ac4c8837f03d6 0x1bc2ec87150e32 0x19640ef8857000a 0x1fe44c288030e72))) (q (q (w 0x2432287f7149a 0x1b3c09282b4828f 0x4540a38bc105e2 0x200c39c827f01fe) (w 0x19143fb89970ff2 0xca208ac0090032 0x1c545e082dd0242 0x18141cd837f09be)) (q (w 0x21fc1e982150c1a 0x69c17580ab1986 0x33a42c28c450d1a 0x214c27d8ded06be) (w 0x214435280790976 0x17641c8885f0096 0x213c42b800500de 0x272440187531492)))) (q (q (q (w 0x265c52687f912ee 0x191440089bb0fee 0x2ae0048019022a 0x48617a86590289) (w 0xd7c6748bad034d 0x4f434c846709f6 0xbd43fd8c5507a6 0x265c05583850cb2)) (q (w 0x1fdc4bb8985149a 0x176408a86450ff2 0x6442b800500de 0x44442740ab8012) (w 0x4564f380088223 0x3092092c0ab01fe 0x1e4429816906be 0x1bc1c8804b10a2))) (q (q (w 0x1fe44bb80ab109e 0x6600480190c8a 0x6442f865903e5 0x200c3fc8753130a) (w 0x2405581250c8a 0x214a00cc00918ae 0x5540f4815d1b82 0x1b54004801900de)) (q (w 0x2ae00486451006 0x215c5488ab90e81 0x1fdc4cb88030e72 0x214400480190c8a) (w 0x217c055884701f2 0x1dcc00a82e08157 0x150c6e0859f0c6a 0x56352830509fe))))) (q (q (q (q (w 0x1a9400a809f10a5 0x19143fc897700de 0x2ac08f80090032 0x12bc464401590be) (w 0x2a8c11c848f09b2 0x9fc54880a7056e 0x215c002806f0bb2 0x26144e488030e72)) (q (w 0x2400c86450ff2 0x49642a80150157 0x4940b2835f0235 0x2400c86450ff2) (w 0x208a00ac855002a 0xbac51e8699052a 0x12ec62e868d0cae 0x3a4429859f0c6a))) (q (q (w 0x1bc08c88510d4a 0x265c3fc89770ea6 0x191440180150fee 0x44442380190012) (w 0x2aa037c84f10be 0x19143fc897701d2 0x213c0048019002a 0x1d4c05f401580de)) (q (w 0x5400486451006 0x5421580ff0032 0x6432288030daa 0x560048c570012) (w 0x200c39c80690d81 0x331200cc0090c96 0x324490406986a2 0x624260844c80df)))) (q (q (q (w 0x200c39c8ab302f6 0x402055c7f7132e 0x12fa05fc635060a 0x315c49340e9800a) (w 0x234c005891081ff 0x1a6c30183f08203 0x44602a8697098e 0x1e648980791235)) (q (w 0x2ec208cc4ad1bed 0x29a208dc3cf0b26 0x8c46a412584da 0x54239884c8047) (w 0x245ed8850828f 0x21420abc84f028e 0x10e42781470086 0x2d8411581691495))) (q (q (w 0x135c64c8ac11572 0xa3c39c86d5132e 0x214c32388030fee 0x211c267831702b6) (w 0x2442b80050086 0x214442f8015109a 0x213c42d8157028e 0x47e0a3811e8087)) (q (w 0x1c0436485c31a91 0x25cc48080e7043e 0x135c4c882cf16c2 0x1ce436a89c9132e) (w 0x200c3fc87f7051e 0x211c0ad88530c8e 0x10c17584cf023e 0x55c42f814710a2)))))) (q (q (q (q (q (w 0x213442b800510b6 0x10e004884f002a 0x213a08fc01b0221 0x2a945594157828e) (w 0x27442db818916c2 0x355c5b0415f8252 0x1fdc14789970312 0x21341a883870c8a)) (q (w 0x55c42884cf002a 0x21520b4c009109e 0x21442678169134a 0x6f4021800902ae) (w 0x22fc0a388508087 0x265c4c181478012 0x55e00486450fee 0x3bc09989df18a5))) (q (q (w 0x1a9c3e38823099e 0x18fc2a6832f108e 0x2b0442a80d105d6 0xb3c6c283ab1416) (w 0x1b544e4815710be 0x59432288030ff2 0x215c002864110a6 0x51c0218015109a)) (q (w 0x346004884f10b6 0xa4c42a82eb017d 0x191c4018739193a 0x240218015109a) (w 0x211c18b815a817f 0x55c42f80bf0267 0x54426884f01a2 0x2fe0048c5710b6)))) (q (q (q (w 0x51c00281650649 0x1fdc4cb87f912ee 0x10c00480bf0c8a 0x3440af885281a3) (w 0x213c0a38015109a 0x10c05f814700ba 0x24ba00ac00918ae 0x1f5a021c9590376)) (q (w 0x964f9802509b2 0x2202ec4770029 0xbd449380051372 0x256449580430046) (w 0x17405fc0150012 0x1b2424281ce81a3 0xb3c43f80e70e02 0xe1c488835f0e4a))) (q (q (w 0x264405584d706ea 0xd2c49a80051566 0x272440186d50e72 0x190c3fb89970ff2) (w 0x24e449880091266 0x8a05fc0bf01a2 0x2432c858718aa 0x24bc01f89c2828f)) (q (w 0x19143fc8985028e 0x248c004801512b2 0x15407e4147817e 0x2fc32287f7132e) (w 0x1740a341578012 0x57e23d801482b7 0x25ca0b2c13b0029 0xdf41c6843f11ea))))) (q (q (q (q (w 0x18fc00a80cf18b2 0x1fdc4cb87f91392 0x20d20b4c0090c86 0x17e02f807f163a) (w 0x59400a81690209 0x24441af805f0726 0x55c46b834102be 0x200c40087391376)) (q (w 0x56c49989310c86 0x5400480bf028e 0x1fe011800880bf 0x265c07180251545) (w 0x191440187f70daa 0x9600481150cb2 0x1fc068892701f9 0x33203fc01508ee))) (q (q (w 0x18d449c8d15040a 0x2acc49e80fd0312 0x13fc19f89350242 0x190c401873908f6) (w 0x544ac89330c7e 0x2fe004807f00be 0x24e409f80251279 0x17c49989350a02)) (q (w 0x9603f80bf11ae 0x3c424284d70141 0x4541e280e312d6 0x1ce449a80050cb2) (w 0x26144e488030daa 0x190c3fb89970ff2 0x85400c40bf8012 0x26440c480e71a1e)))) (q (q (q (w 0x176405f83a11566 0x200c4888739004a 0xcfc31f847b09fe 0x256449a89330c86) (w 0x14004805f00fe 0x964cf8019802a 0x1407f84bf0ecd 0x17e0048521004a)) (q (w 0xe1c00480ab0c8d 0x9402f804b06a2 0x121a02fc0090a42 0x148401284e10c82) (w 0x16bc0b6407f8012 0x1ce400a834104da 0x2ae00486471006 0xd540ae81a10145))) (q (q (w 0x1ec06780d7053a 0x1b541a0827f020a 0x2ac45e86471006 0x2400a808506a2) (w 0x1ee03f839100be 0x4ec03d80e500a5 0x200c3fb8739132e 0x148401280150c8e)) (q (w 0x12a029c05f0012 0x9400a805308f6 0x24aa012c0090a42 0x1b844c84053811e) (w 0x1d4c39c8343151e 0x200c3fb84af0b86 0x191c4f38797191a 0x19640ef827f000a))))))))) (q (q (q (q (q (q (q (q (w 0x249c02fc2f50012 0x1ee4cf8025124a 0x1ec0118bdb12b1 0x3a203dc009133e) (w 0x1fe004899f124e 0x2eb438a822b0f31 0x44430186050cbe 0x16e44c58a2f17ca)) (q (w 0x1403f80431256 0x272403d8927002a 0x1d4c00d8a4d0ff2 0x9fc3fb8997116e) (w 0x1ce426b87ff124a 0x191c40186d5004a 0x14a03fc99f0012 0x249400a84cf134a))) (q (q (w 0x1bc6ee8767004a 0x244cf807f00f6 0x940af804a804b 0x57c012404b8012) (w 0x1814293869680a7 0xa40108459073a 0x1450282970d8e 0x198409887208053)) (q (w 0x5140548827064e 0x1ee17f801480df 0x6c037407f804a 0x39c26b86d50ea6) (w 0x191440187391322 0xb3c03c406f8012 0x281401486c71222 0x272436a800500de)))) (q (q (q (w 0x2acc40089bb0ff2 0x264407385d509ae 0x9fc45a899700aa 0x1fdc526845f0032) (w 0x19143ff88030e72 0x209a037c009004a 0x28bc08f81230052 0x1fc2ea806f0b72)) (q (w 0x1b543a980e700a6 0x20044dd87f91392 0x2acc4c8899700aa 0x12c00c827f116a) (w 0x1ffc3fb8a4d08be 0x1914401873909ae 0x235a014c009004a 0x14e012801508ee))) (q (q (w 0x62014c04b0052 0x14c012845f00be 0x261401489290096 0xa600486450ff2) (w 0x121438a84191061 0x26945f286c90d86 0x23c49c85b90742 0x22d43f38997000a)) (q (w 0x24f43ff87f7149a 0x270c0578477126a 0x39c22f8019002a 0x200c39c827f056a) (w 0x14e00480250c8a 0x12bc1e780d308b9 0xbc4024829101f6 0x13642bb80e719ae))))) (q (q (q (q (w 0x2a8c64682b509ae 0x26144e486d5000a 0x293445a89970ff2 0x200c39c827f0fee) (w 0x45432c86450ffe 0x117c00c80530012 0x66014804b004a 0x11641d783f9196d)) (q (w 0x341c222852f0ede 0x1e74053822b0226 0xa4c17684650e2a 0x2a4464e8121031e) (w 0x24d413f801b1566 0x1d4c3fb800511ae 0x272440186d50e72 0x2400c86450ff2))) (q (q (w 0x9423d8096804b 0x5423b8009002a 0x6464e8932804b 0x1260af808a8053) (w 0x191440187390052 0xa600a84770012 0x11dc49c813f1261 0x24e4353809e8097)) (q (w 0x5423b81010096 0x25dc0af80250646 0x2400c86450ff2 0x12403d80490052) (w 0x197c2df8590804b 0x145e086990d36 0xe0c281404b8032 0x1d7c02584d909a6)))) (q (q (q (w 0x264407380fb0d92 0x1401289c3056e 0x26ec4018739002a 0x14843ff87e71002) (w 0x154053827f0052 0x19143fb89970092 0x96004845f0032 0x8e426c80fb1525)) (q (w 0x29c15b8aa31322 0x1ce400289351522 0x10ac13f87f91392 0x6432288030daa) (w 0x124012805d0012 0x641238a9a804b 0x243419a81548053 0x180c1ca851f0ca2))) (q (q (w 0x1a643538dc901ce 0x1d9c64e86c11322 0x2ae4267892b014e 0x1415b8c570882) (w 0x1fe44bb88030e72 0x6432287f7132e 0x377407f895904fe 0x25644c18009004a)) (q (w 0x9432287f7132e 0x10c49540498012 0x13844cf8025002a 0x48401140158092) (w 0x5401280090092 0x191440187391326 0xf9c0aa40158012 0x28428f8651120a)))))) (q (q (q (q (q (w 0x264448081990176 0xadc0148ab90d82 0x1fdc4cb8753000a 0x5413f87ff0fce) (w 0x2a44053892712b2 0x9432288030e72 0x25645ed80090032 0x2462b8009004a)) (q (w 0x282c0b1810a802b 0xa4c17687150456 0x8c00d8ab3031e 0x1b543a98005124e) (w 0x200c39c80151522 0x2400c80250c8a 0x191440187391326 0xc2c3b240098012))) (q (q (w 0xfaa00ac0090586 0x16e45c340198012 0x2418488648037 0x2416281da804b) (w 0x215c25f885c8053 0x241d6884e8093 0x36004800c8097 0xbac2c285ed0a2d)) (q (w 0xad40c5894a80a7 0x5f44b5405d8572 0x17e32c8cb517a6 0x792037c4cf1381) (w 0x46417786ed008a 0x50403784ad094a 0x9c2022c659099e 0xc7400485731336)))) (q (q (q (w 0x242cf8ae50c42 0x5c0418ab480df 0x1bc41c8a4100f3 0x191c3fc89c9130a) (w 0xccc18582c310ba 0xc742f6406f8012 0xccc185807b95ca 0x14c00b407f8012)) (q (w 0x3442e8a41142a 0x20e4199830b0ae6 0x5e004806f00fe 0x2400282c30091) (w 0xc2c3b2883880a7 0x1e2037c00900a6 0x1c7c0a440798012 0xa9c175866d0ff6))) (q (q (w 0x2614401875301be 0x190c3fb89970ff2 0x7f467b40838012 0x130c4c287e7170a) (w 0x262c05c8819103a 0x316c2c6814f0b72 0x253c2558659083a 0x20c4ab895f123a)) (q (w 0x1404037866d0426 0x14c23d830b000a 0x124004804b002e 0x4c54d4017800a) (w 0x200c3a988390bb2 0x7a009c0090c8e 0x1a1441c401f888a 0x2fec04e40538012))))) (q (q (q (q (w 0x18642e682a300df 0x15cc10283c11b82 0x2b2041c0090b3e 0x35fc017883b0272) (w 0xd640198371160e 0x17d425e8bf90e6a 0x4b41598ae50a3a 0xabc13e86291432)) (q (w 0x167c2b980df063a 0x1e12017c009123a 0x64401740858c0e 0x10c408180b4805f) (w 0x32c007825d0136 0x13b2045c13907fe 0x22c2508141010a 0x4d426780311076))) (q (q (w 0x2dc4a78191123a 0x5fc2cf85730a02 0x253c01782a3054a 0xa6c23d80090106) (w 0x1322017c01700a6 0xc603382450e12 0x12fa042c949097d 0x1d92047c1910af2)) (q (w 0x23c04240978012 0x173418e806e810b 0x5fc04282050782 0x15cc009859f012e) (w 0x4e004847b000a 0xc441d813900d9 0x1284102894f0322 0x1dec0c0812d045e)))) (q (q (q (w 0x37c3b2831d03ba 0x14c004859f123a 0x5c017801308f6 0x4c038892c8027) (w 0x4e0028049000a 0x1ffc3f3895d097d 0x4c00b80050c8e 0x144c062800e805f)) (q (w 0x37d431383ff146a 0x13fc377831d01be 0x64433140318012 0x2172024c5b91c4a) (w 0xbc016802f1472 0x1c9a009c0170026 0x7540e682eb009e 0x2904423826d0ff6))) (q (q (w 0xc2c2b98839001a 0x1ec00484090666 0x2419984090616 0x245ed8838802f) (w 0xb423d8132805b 0x105c00f8bd8805f 0x130c04982c906b6 0x25ac7038a15085a)) (q (w 0x14044698137003f 0x1fe44c2865909c2 0x1ea44dd87f7132e 0x2441c86471002) (w 0x290400f884c80a7 0x26ec3d480530006 0x1fdc4008985132e 0x20e432c86470ff2))))))) (q (q (q (q (q (q (w 0x20aa00fc0090a02 0x6440da80670116 0xabc041815d11b6 0x37c6c9868101ea) (w 0x353450b868f025a 0x234c2cf85730942 0xce2029c0090006 0x31e415788db04fa)) (q (w 0x37c6a6859f0ae6 0xa0a033c0090006 0x64c0da876900ca 0x17aa036c0090322) (w 0x20c11182050022 0x19c0ae806d11b6 0x167c2b98d4d01be 0x14c00188dd11a6))) (q (q (w 0xec3b440678012 0x2406780e101b2 0x14c70380668077 0x1ce438789c90f52) (w 0x192440187f91002 0xbc00f800311a6 0x2400285d9002e 0x12841e1806c80a7)) (q (w 0x1c3c4e489970cae 0xeec50b88550e72 0x200c3fc87f702ba 0xc5c08386a7072a) (w 0x215c42688470c92 0xbc00f859f00a6 0x2400b85d9000a 0x213c00188d4802f)))) (q (q (q (w 0x34ec46d401f8012 0x265c20488390426 0x2447086490fee 0xc2c204847b0eca) (w 0x236a017c0090006 0x442f180310b72 0x37d434580df0b0a 0x23842b984a11a9a)) (q (w 0x2427080030d72 0x74c415802d0482 0x1f9c23d88d3083a 0x1ffc38789bb0f52) (w 0xbc32388031002 0x5c2b9800311c2 0xbe0048013003e 0x108c41c8a410e65))) (q (q (w 0xc2c1a380591046 0x28a018c00910b6 0x1cc117809d033a 0xa2c144817506da) (w 0xc418b82a90bda 0x241858573068e 0x215463787f68063 0x102401883fd0c92)) (q (w 0x211c00f801710b6 0xc6004802f0026 0x265426584e31981 0x151c07740538b72) (w 0x16642a84ff0c7e 0x140425184a900a6 0x1f9c3fb885b000a 0x1a033c66d0ffe))))) (q (q (q (q (w 0x115c3ad897b1bf2 0x132c02386090702 0x26546e68b050a56 0x1c3c39c85b90322) (w 0x29343fc89c91006 0x19c02c86470fee 0x216c0028391005a 0x1e323801f002e)) (q (w 0x1d6c56f83610121 0x200c39c88570e36 0x20044dd87f7132e 0x107432387ff0fce) (w 0xb9a02cc4a90946 0x14c02c84cb0b7e 0x140425084a30952 0x1ffc3f387f70ae6))) (q (q (w 0x211c18b866d0c8e 0x213401682410012 0x191c40087a9000e 0x5c017885b0062) (w 0x1e009801f000a 0x1c42e800311c5 0x1e07680090026 0x1f343b885db045d)) (q (w 0x7340ea804f0012 0xc2c19982bd04da 0x81a009c0090ae6 0x15c41c81f10012) (w 0x1c320899f02d6 0x3b40b540178012 0x132017c64108f2 0x1c163847d133e)))) (q (q (q (w 0x6b442340318012 0x267c0b5863d10c2 0x290400385570c82 0x2400b80310cda) (w 0x5c028885a802f 0xa9a00bc0070c82 0x13600485730442 0xc2c1628331063a)) (q (w 0x2132027c0091072 0x3ca00dc8550036 0x1d2401c80518322 0x11e40278247065a) (w 0x267c0b580170056 0xa201cc0070c82 0x5ac31e847d0036 0x138435b802f133e))) (q (q (w 0xc8c2ec86410056 0x1c00b80390cda 0x5ac23e820c8037 0x1c2708641133e) (w 0xcc4026401b8036 0xbe004830b058a 0xdcc02b83a900c1 0x37425081088073)) (q (w 0x20e435183170b72 0x2442382c106e6 0x10740978743009b 0x242b9805700c2) (w 0x1c00d80310072 0x243e64007802e 0xf044cf81ba802f 0x1a94012809d0b9a)))))) (q (q (q (q (q (w 0x6e00486191072 0xc600482c300fd 0xc442886a50299 0xaa2018c009000e) (w 0x2416040398012 0x14e004830c809f 0xa2a02bc009055d 0x2406a40598012)) (q (w 0x1b6004854480cf 0x15ca037c0090a95 0x2414440718012 0x1fe004831c80f7) (w 0x172a041c0090811 0x242fb40858012 0x23e0048a208117 0x2eaa048c0090d21))) (q (q (w 0x2438540938012 0x27e0048a628137 0x1cda050c0090afd 0x2429840a38012) (w 0x2a6004877a814f 0x88a055c00901ed 0x2441440ad8012 0x2de0048838816b)) (q (w 0x186205cc00910c1 0x2406f40bf8012 0x32e004824a818b 0x772066c009035d) (w 0x2418340d18012 0x356004815881a7 0xc2a06bc0090589 0x2400140d98012)))) (q (q (q (w 0x37600482c28007 0xaf206fc0090219 0x2410040e18012 0x3a6004827881c7) (w 0xdea020c0090081 0x2400840ed8012 0x3be00481728023 0xcf2078c0090781)) (q (w 0x2410940f58012 0x9e004802681ef 0x25a004c0090559 0x364018885b01ba) (w 0x10dc0474031816e 0xacc14281230652 0x200c3a987390572 0x169c32282e50b8a))) (q (q (w 0x11f4001893b11ae 0x2444ac893510a2 0xc40c880b7000e 0x24623b892a8063) (w 0x1c018893910b6 0x3041164031933e 0x357424286eb012a 0x8ec09881e50e2e)) (q (w 0x129c25782f705de 0x357416488de812b 0x7cc03c84af094e 0x170c3a989c9130a) (w 0x323440187f90b8a 0x196442b85010c86 0x11d442e80d9000a 0x34199800710a2))))) (q (q (q (q (w 0x4c42340798062 0x29a009c00d00f2 0x1aac06b802908fe 0x4c4278c5710ba) (w 0x364199800d10a2 0x357413d400d800e 0x7cc5e982b30692 0x27244c2831301ce)) (q (w 0x118426987530e72 0x1fe42e285c3015e 0x169c32c8aa31006 0x244449a81910c8e) (w 0x256446b847b0602 0x340188007000a 0x25ec22d40138006 0x1c5414886c3079e))) (q (q (w 0x183414280471aba 0xacc15c81f30802 0x27244c289970a46 0x170c3a987390e1e) (w 0x1fe43fb82770b8a 0x191432c85a71006 0x64432085791a42 0x1e60c8897c808f)) (q (w 0x14001804702d6 0xc4006801308ee 0x1834142835c8027 0xacc1c2858303e6) (w 0x1d4c32c819104ee 0x1fe44c288030e72 0x2be32287f7132e 0xd24364897b08b1)))) (q (q (q (w 0xa1c5ec84d3090a 0xacc2c1837f0c1a 0x19640c883771546 0x2724401870f0e72) (w 0x19143fb89970ff2 0x2174239884d0183 0x215c018800508ea 0x34003801310a2)) (q (w 0x3f403c884e81fb 0x36018800d0026 0x794568813d08cd 0x265c3fc898505b6) (w 0x14b2009c6450fee 0x2f6401d852701a6 0x7cc00984af079a 0x293426085c5199a))) (q (q (w 0x1d4c39c89c9130a 0x1fe43fb8aa3191a 0x246c32286591006 0x140423e847b12be) (w 0x23844a98521000a 0x12c06e80d90006 0xc4241895f18ae 0x3442d80071272)) (q (w 0x254c28080ae8027 0xee42d800311c2 0x257c00384831271 0x3442d80130076) (w 0x2ce2006c0050062 0x8142db869700fe 0x4e038859f01e2 0xc600c82150139)))))))) (q (q (q (w 0x168446f800f0422 0x16dc1fb80ad0b0a 0x1964646896b03e6 0x26144cb8013016e) (w 0x200c3fc87f70ea6 0x24ec46b864708f6 0x2fc00183050c7e 0x24e44ac802b09fe)) (q (w 0x1c038893310a2 0x6c03e4013801a 0x2b42e6809c8037 0x6c42a403b817e) (w 0x1a9405e80250076 0x1c05b899f0b3e 0xbbc17b85968037 0x964dc8aa3191a))) (q (q (w 0x16c01282151561 0x32342db85770a72 0x11dc009403b800a 0x6cc0ae805680f3) (w 0x8dc0c582eb0e1e 0x191401289b91006 0x150c01d861f018a 0x2494690892709fe)) (w 0x190462b80790096 0x4c00d800500e2 0x1dc003001a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1581209),(2,67),(3,1876065),(4,74357830277400643675553832),(5,16980385985),(6,15368847463),(7,14631420108),(8,138001327259796),(9,15369764976),(10,139103590096936),(11,1581245),(12,9076897086833690337467),(13,1085493419378180198),(15,14362001472),(17,1013427572023410752),(18,309521583959936521408279486510),(19,15301640256),(20,1153058410315161640),(21,2040039),(22,16912425057),(23,1121522214719946792),(24,74357940935341591244406831),(25,13423386765),(26,7647077554179323921082453219418132),(27,73753035317191153793925269),(28,1098981675520901284),(29,1085493414546317424),(30,136904231805024),(31,1139536065151549513),(32,207265324367876),(33,8892294497969222975574),(34,309517050156031027631316541472),(35,64684615462123446102147113),(36,7584145449),(37,125908443381800),(38,5050924154411078354429073745903680),(39,16711688377),(40,227056735281193),(41,12953559213),(42,3129451),(43,1098981675118133396),(44,1466515),(45,9076870068535266394247),(46,14906365385718871957526),(47,7748672788003145138356357152710688),(48,16711745608),(51,151734014066692),(52,8781690628810659381288),(53,841831266126312761059641966596),(54,2040053),(55,2072821),(56,2007269),(57,110510717607976),(58,74357129229057803179991193),(59,1753208),(61,1532083),(62,15435874400),(63,2072765),(64,54500416845910991410937907616581591058),(65,12415664168),(66,16442687608),(67,508962289740161065),(68,616562148762744643301225062501),(69,15385431335365560205380),(71,4575269945379467411500),(72,1080987615895617622),(73,11546080100356),(74,6491079212653848764752204436840465),(75,139100570288281),(76,8560118009300697546791),(77,6788964835605768536137),(78,12483674284),(79,12645793054724),(80,139105000104161),(81,10201768070),(82,633901773896676373164203671724),(83,9113736533433573114020),(84,16980050067),(85,1153060609002799278),(86,8892402629997194158295),(88,8781695141208057897161),(89,9298122849997573242940),(90,1139534411521491084),(91,2064508),(92,1121531563320606913),(95,132506655170733),(96,37783396452461189670649897),(97,136353871896696),(98,1253525),(99,175926222856209),(100,1013427572224737344),(101,15385413288532263084105),(102,134152969289876),(104,139100570402969),(106,1044961022799544360),(107,16711622696),(108,15369281576),(109,67707741649876616271642689),(110,12416393256),(111,15533005287955236618308),(112,12953526312),(113,139104396083425),(116,9335137992516717183121),(118,124807187726484),(119,11611185192),(121,227056735281190),(122,9445602264933595480104),(123,76171182113334440018509864),(124,123708011380860),(125,218257487486980),(135,72845197092194933309243432),(141,114861087508187283341484109),(146,72846562326919316090921000),(147,309519165886922851918858076226),(148,1071983720276877513),(149,463924093235306528),(150,1139540462862303411),(165,132506789158952),(168,911161349783844494285801537584),(169,1135034107744231517),(181,14362280022),(187,16711860310),(194,1026915284114505769),(208,127004801294376),(210,3984960646211441106985),(214,68725987049537),(219,49183585960216651305650352748297863172),(225,113945870689156467241000982),(232,136903559790678),(236,62129319952425),(240,20605326116852563699248948854506668076),(242,15089999660526313381934),(243,1564845),(249,14020966716627682336813),(262,123155503390753),(274,136903627702344),(279,9798992004),(281,60480052568105),(286,7221164292126739657098875619541028),(289,13578244852260778025005),(294,1121501866774675520),(295,7748182559818357654923888069771280),(298,11437458731452430729220),(307,7707949542698017146508803417186337),(308,563012082607071305),(310,132504104607784),(313,208915598770267),(314,4612194981814492168240),(326,139104328851662),(333,8120967233),(336,1026930679088717888),(344,9335174032860353331240),(347,170427658084359),(351,277332120254960645426268094510),(362,123709487775864),(364,115457027923128061062963244),(386,1085494519158989007),(400,136905372803112),(408,136904835899432),(415,128108608659496),(421,132506789404712),(422,3911083585281550499844),(424,128108608430120),(433,25636347995),(434,13135613059886421262413),(440,112163609419908),(441,2039910),(453,945823972746328132121142968364),(455,1072093554632549874460981985302),(465,15436882022),(467,508963389251911712),(475,9076883578784056729640),(476,136354543100024),(479,1139543211641413741),(482,14021056788619625865289),(485,1477231810236194886),(492,15101255800),(493,2292174755704676234238833057022001),(499,1657386790648520749),(506,102769615554106417018642437),(511,8117490733720175542417),(512,227057339219987),(515,13134982583976807161957),(530,1531292599561445449),(531,307043285808307049324398321730),(539,1441218405574484000),(540,15385147562957424009252),(561,1603336999258103813),(578,1837526928459399234),(586,62644818803587889274082266703355781137),(587,25300942870),(591,9335097462319832735908),(602,881489781532283384274107539524),(604,9445818456959444689056),(660,1603336997245001773),(666,1878056574849941524),(680,1711436586065690701),(686,1657386791655301168),(692,14647012054643396198404),(718,13429788191944442880044),(726,15385147569556372922388),(729,1135039063399170220),(752,37480722203630075017445425),(806,544961945942671368),(807,279807093786799207033199935553),(841,7382818854),(863,1751958533056086060),(877,61149619874779626260955356431613665313),(882,3252501),(889,3547423),(897,1878069770869030957),(903,3547433),(911,115466436739913713262796860),(924,3547447),(925,307041169819187842248950251586),(926,14942340130748496445506),(937,3547457),(938,3252551),(942,218259904036963),(948,102762605791361157845647366),(958,1441214007528095785),(959,34897589233779443577745136996711258626300565733420),(967,33551491928950896100589612),(968,2039880),(980,3514721),(995,9445818439364976771217),(1007,1878056576125313060),(1011,3481969),(1015,113811198795911),(1031,2535581008456939921856173227614254),(1043,66524816048160),(1068,14020088513049668362285),(1080,1585388571379613728),(1088,2150158273188931589491075288940550),(1089,229256563826765),(1094,990895282383364229),(1119,14362542201),(1121,126458199482470),(1135,1711436585125814331),(1149,170428396429350),(1152,25636380763),(1187,138555176222816),(1196,15034138720),(1202,227056735281222),(1205,25636610142),(1209,25636356179),(1211,3416421),(1216,3383607),(1218,3416445),(1221,210014909112423),(1222,210027525423126),(1227,3383679),(1231,87),(1245,3514697),(1249,84119082680392),(1252,3416405),(1260,210015110414430),(1268,67076719509569),(1275,66524815949856),(1290,68727597793372),(1294,262470492037476332793191841836),(1299,59152937974807478921969945592753242158),(1312,138548666441821),(1318,3383655),(1321,25636356147),(1326,1711436585461653564),(1333,304565289076457720656460890156),(1353,14610384314611744227394),(1357,175928370536496),(1361,8389599326),(1368,95668719894569),(1370,208915598770268),(1372,25636380731),(1378,13577312605486631624745),(1384,68727597793340),(1386,9445602263833211363488),(1388,633901471333153050184327233708),(1389,1477236208014245896),(1400,14610298737421724516418),(1434,1612345298226036774),(1449,6510305312),(1451,544961945942654984),(1456,25636487265),(1460,20804755494),(1462,186931808452628),(1476,1711436585461653596),(1477,210014908588079),(1485,13134568224769045602309),(1504,25636356155),(1513,1441220604597854240),(1515,13577312604387119996969),(1517,8389599329),(1522,25636487227),(1535,563003286044246048),(1545,6308716582),(1561,2150170654704944627616125928456236),(1568,170431214927919),(1579,991319),(1606,8389599342),(1610,8255381526),(1617,9335178535360133865660),(1625,34156213174253781957345348),(1626,1441187618040913952),(1628,210014909112367),(1630,68727597834343),(1641,119860593524888),(1652,1603336999258365988),(1653,14094843751719049592905),(1659,13577312605487772540976),(1663,139103053660312),(1669,1697924137312157775),(1686,170428396429334),(1689,1720513061935964326),(1693,210015110439015),(1727,12101501001654058950673),(1736,423374103127572512),(1750,2535563671855190599000625655431212),(1752,1153060608063275196),(1767,10920927381589449818117),(1774,16913186940),(1777,16644751480),(1782,1603340847884836937),(1784,119861130412236),(1785,210014305001551),(1799,6653437517734143558468562321473542),(1808,62129320009769),(1810,67077793439785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xec009847700ed 0x12bc0188a1c8077 0x2ad413988df001e 0x25ac2c285a107ee) (w 0x26144cb80ad03e6 0x1fe43fb85b70ea6 0x1c43238c8d1006 0x196405f84ff000a)) (q (w 0x22007c63f060a 0x2b5455840098106 0x334a018c53900b6 0x27426080190972) (w 0xc42db85cd13b2 0x1ac431f8143002e 0x2432487f7132e 0xc1431f800f108e))) (q (q (w 0x217462b884f08e6 0xac27f80bf0a86 0x6c01d885710aa 0x26009800d00e2) (w 0x3da007c0fb04a9 0x315c048401981ba 0x253442d802b12be 0x2600680130012)) (q (w 0x1d4c4c281f30f1d 0x196440187f9092e 0x187c01b8056801b 0x270a009c0710c3a) (w 0x78200dc45f000e 0x179432f82430aba 0x38943a487e1158a 0x91c02885b903b2)))) (q (q (q (w 0x2f040918d2c8063 0x62c0ff808e8077 0x2db202dc64d16ae 0x181464a868b013e) (w 0x24a03cc07f0cae 0x48c3b482b5050e 0x1a5c34c85bf02a2 0x16c031806500f2)) (q (w 0x91c4fb80b70076 0x265c3fc89c90e72 0x1df43ff87e70fee 0x1c432388030ea6) (w 0x24ec2ec86b9126a 0x6c01889330056 0x5428080050012 0x214400188d7016e))) (q (q (w 0xf142424015800e 0x1c7c4b5891103ca 0x27244c289970252 0x24cc2db85c10ea6) (w 0x323440187f90fee 0x11f449d8647197a 0x214400188d7002a 0x1c49a8009000a)) (q (w 0x11dc00ac00712b2 0x16e23980148037 0x117c031c9c31099 0x178c2ce84548123) (w 0x1afc20c835b0f9e 0x197c1bc8197143a 0x262c4b280f30c0a 0x272440187530486))))) (q (q (q (q (w 0x2f943ff87e70ff2 0x19143fb89970b72 0x2be23b8846815b 0x142808091015a) (w 0x265c02a80150016 0x2dc02d86450fee 0x1c03e80070012 0x1fc13e805680b7)) (q (w 0x16dc29c81890566 0x191440180410e72 0x127c1ac8371003a 0x11cc19f80d5006e) (w 0x1c402d84ff0c7e 0xf6400a80b701b2 0x32f442a401d802a 0xee4004801d0036))) (q (q (w 0x36b200dc01508ea 0x2b4468581f70b82 0x16cc3248c8d142a 0x2174041858507c2) (w 0x6407b851710ae 0x13fc239833f01aa 0x7433686590036 0x242ec800500e2)) (q (w 0x6600a847501b2 0x19143fb805100f9 0x6e00c8009000e 0x7642684831239) (w 0x7201bc475129d 0x14280803108e6 0x7600c80150012 0xdc00e847511c5)))) (q (q (q (w 0x6c00a80b70016 0x117c0038062803b 0x109a018c01508e6 0xe641a6845506c6) (w 0x16fc04783e70832 0x48c34d40378b82 0x1063fb8997092e 0x63c01bc065006d)) (q (w 0x23c0ff81b30372 0x15401d80410b82 0x265c3f3877d065a 0x1d4c39c870f1392) (w 0x200c3fc87f70ffe 0x2412380050c92 0x2b1202dc0310032 0x32e2031c4130b7e))) (q (q (w 0x265c4c0818b16d2 0xac02d83b88107 0x1da200ec015003a 0x10042b4405b82a2) (w 0x1d7407d8c950572 0x2e00580ae8123 0x7600e8015016e 0x99c5eb858d0909)) (q (w 0x1f9c3be832d03ca 0x17042608753130a 0x200c3fc87ff0aee 0x192464686b51546) (w 0x542ec80050c82 0x6412383230cda 0x2152056c009003a 0x3894056894f08fa)))))) (q (q (q (q (q (w 0x64004801d0cb2 0x2bc01583b8815f 0x383a056c015015a 0x244000806506c2) (w 0x134c2bb8af10eaa 0xf145518c8d09b2 0x6c29080310003 0x1ce44e489851376)) (q (w 0x200c3fc87f71002 0x117c00285010c92 0x66004801d0032 0xb54001847d11c5) (w 0x5405680190037 0x6462b804a8033 0x7400c8de2803b 0xc611a8098803b))) (q (q (w 0x315c00389c3117d 0x744496404b8032 0x6402580768133 0x9d401886928097) (w 0x190404c824d0b72 0x1abc6ee899f01ae 0x29c17580290d42 0x7419880d7005e)) (q (w 0x54004800701b2 0x7602583910032 0x1941cc809f00d5 0x106428d815d0372) (w 0x12ec08e86db0066 0x91c1c88071018a 0x1fe44e488030e1e 0x4bc32487ff0fce)))) (q (q (q (w 0x6240c78d3305d6 0x1df44cb824713ee 0x1f9c03188030ea6 0x14446184ff0ffe) (w 0x6da014c6490fee 0x23ec032828703fe 0x1ce432682b30366 0xbe32488030e1e)) (q (w 0x574018c0370371 0x34b42db85390026 0xe440028029092e 0x1fe44e4870f0e72) (w 0xbac3ff87e7132e 0x5402888c309fe 0x1df4017818f0312 0x1fdc04188030ea6))) (q (q (w 0x12c00482470c92 0x4e00c8ddd003a 0x109c57883f50121 0x10643f78df1091a) (w 0x189402c86db045e 0x14040668057013a 0x1c3c39c8927000a 0x1fdc02887f91392)) (q (w 0x22343ff87e700c6 0x20cc05a808d07fe 0x45c2ec8071092a 0x1df41758ddd0976) (w 0x31432488030ea6 0x2412389f7025e 0x54011804b003a 0x16c34c40298032))))) (q (q (q (q (w 0x328c0328657013e 0xa40ae85130372 0x1c3c003800500e2 0x18c4cb87f91392) (w 0x63c17587ff0fce 0x200c3a9877d005e 0x91c32487f70106 0x377400e804b0012)) (q (w 0x54011884f0026 0xc2003c019124e 0x1c0ae84971a5a 0x1ce442780050052) (w 0xbc0c789970e1e 0x1f9c3fb80830efa 0x1d4c3fc89c90ffe 0x2412386491006))) (q (q (w 0x249c00a8023003a 0x26ec000804b0032 0x1ce44e4898500a2 0x200c3fc87f71002) (w 0x14280892d0c92 0x12c004801d0032 0x12404c4001933e 0x74000899f0c82)) (q (w 0x93a000c0190012 0x27dc4138bd3012a 0x265c40186f30ea6 0x1e32c86470fee) (w 0xad40e182850019 0x220c04d80070246 0x1964551842510b2 0x26144e488030e72)))) (q (q (q (w 0x8f2003c6470ff2 0x25c045801102ba 0x1bc4bb80c500fe 0x1c006c0b70013) (w 0x37423d891106be 0x1fe442889351262 0x70a009c0010c8e 0x30400ac05f0246)) (q (w 0x1d4c32c8aa310b2 0x265c3fc89851006 0x1d200cc6470fee 0xf2c30f862b06ea) (w 0x13640c2873b00ae 0x47434c808d0982 0x12841b184b5111a 0x4e403f80c500de))) (q (q (w 0xadc049401d8002 0x1f7c306844502ce 0x2400e845508ba 0x272439c8851126a) (w 0x1fdc4cb87f912ee 0x31c41a88011376 0xd7c32388030ea6 0x7600080b71262)) (q (w 0x4c23d89110032 0x214449a8931000a 0x32009c29b0002 0x11ec48880cb06be) (w 0x214406e89310ff2 0x1dfa006c6470002 0x7429485871106 0x16fc23d891106be))))))) (q (q (q (q (q (q (w 0x25dc39c803b0082 0x1f9c4cb87f9130a 0x1df442889310ffe 0x191c3fb88030ea6) (w 0x34000824713ee 0x1fdc4cb80550536 0x3600980050c8e 0xca455c81fb011d)) (q (w 0x1cc440c8c411536 0x344004827d0e96 0xd7c0958045016e 0x54c5ff4009826a) (w 0xedc04e4013816e 0x34407680ef00f6 0x18fc009807f012e 0x140628009129e))) (q (q (w 0x217406e894512ae 0x2600084cf026a 0x23c11f82030349 0x17146c880451826) (w 0x133c11981910256 0x17844bb85108033 0x27a440c81ab0822 0x23c3308ab91826)) (q (w 0x2a6c1948cb5047e 0x21c425a401d899e 0x265c4bb87a90d32 0x743a4874b0ea2) (w 0x4c336806f00fe 0x255c0028019129e 0xd7c00084cf128a 0x240008b53128a)))) (q (q (q (w 0x292004c13512be 0x37404b801101de 0x21c000807f018a 0x21400089450bb2) (w 0x176413486b9016e 0x2514061891d0012 0x4006885d1276 0x3601688d68013)) (q (w 0x1bc25084b50d31 0xa84006807f19d6 0x2724423847b11a6 0x1fdc4cb87f912ee) (w 0x133c00088d90c8a 0x2600488e311ae 0x23ac496892701b5 0x43a004c00911aa))) (q (q (w 0x1a442a400d81c2 0xc006885b0b72 0x220459a400d8b6e 0x28c07640138b86) (w 0x21540d083510162 0x62415d80eb0026 0x16dc3018365001a 0x240434c8a5312e6)) (q (w 0x25dc526899716c2 0x1fe43fb87391392 0x1407086431006 0x133c42b8323004e) (w 0x400180170722 0xb407080a900e6 0x22c25084b4801b 0x265c03783170d32))))) (q (q (q (q (w 0x1fe43fb80b712ee 0x21343248bdb06be 0x38400184cf001a 0x240008323004e) (w 0x4e0018850801b 0x216a006c00d0012 0x1e457886a71be6 0x180c231836501f6)) (q (w 0x24044b9869901d6 0x215c00284cf131a 0x272440187390006 0x1fdc4cb87f912ee) (w 0x1bc19180270c8a 0x24009802d0002 0x24191801f001a 0x26004800310ba))) (q (q (w 0x211c05b8a410359 0x22006c00908fa 0x216a006c00d02ee 0x215c4298855024e) (w 0x1405b80010056 0x2401e8920803b 0x11f4429400d801a 0x14d440c40278002)) (q (w 0xe44c580cf02ba 0x1a3c09686570022 0x2f9448083da8023 0xfa43f2881b19ee) (w 0x442508cff01be 0x16e465985850b12 0x213442d835f083a 0x13ec002807f10ae)))) (q (q (q (w 0xac423c802708fa 0x35c00681770c7a 0xac42a800900da 0x211c004817708fa) (w 0x9e004817708fa 0x20645f28a6b0d2d 0x1284146808b07d2 0x16242c581970022)) (q (w 0xd7c32786930b0a 0x24d4477806d00fe 0x16e449884791222 0xac449c802b1266) (w 0x235c00080d70c7a 0x240068177004e 0x4619080b8801b 0x44013c00310b5))) (q (q (w 0xc00e40298c7a 0x24006863d0022 0x32c40c8d3a803b 0x24c449989471222) (w 0x35c0158029003a 0x4004800d08f2 0x13409783a6803b 0x19b4001832300da)) (q (w 0x4c0308373083a 0x11e4008801d004e 0x4600680090c7a 0xc3c883910911) (w 0x360088009001a 0x2411284790011 0x214c10680188023 0xac42a800110ae)))))) (q (q (q (q (q (w 0x22009c009001a 0x14009401988fa 0x6442380110032 0x12841df8a408023) (w 0x1d8c4bb808b1bda 0x1f1c1af88231afe 0x216c42988550d5a 0xc3c8804f0056)) (q (w 0x340088001002e 0x6442840118012 0x388442a40118022 0xac23e800110a6) (w 0x5dc0088009001a 0x11dc004c99f0012 0x2423b8852801b 0x22008c0011246))) (q (q (w 0x267c008401388e6 0x66021884e802f 0xedc23984070745 0x2ac6d8861b0b0a) (w 0x12ec03f80a101c6 0x25dc006885b0d4a 0x5c00486450ff2 0x64495401d816e)) (q (w 0x31c07488228033 0x2432288030ea6 0x2dc00e800d10b6 0x6600484e10032) (w 0x242408007121d 0x1e49380dd002e 0x134c012811b1439 0x32345518b8b07ee)))) (q (q (q (w 0x1fdc4cb897713ee 0x2164401875317a6 0x196432287f9130a 0x34003401d802e) (w 0x25aa003c019000a 0xc8c0028047002a 0x261442c88030ea6 0x265c00c86590ff2)) (q (w 0x5c00386450fee 0x46c16c4007801a 0x7409181c3056a 0x21644bb88030e72) (w 0x25ac32c87f9130a 0x5c32287f7132e 0x640038857000a 0x1c1ec816a800f))) (q (q (w 0x3400f40078012 0x52c0924015800e 0x846744019886a 0xad429380fb15b6) (w 0xe2c57882850566 0x196427d811b0e06 0x2a8c26984d9191a 0x26144bb88030e72)) (q (w 0x26ec3fb89970ff2 0x3d200ec6451002 0x2152010c05303ce 0x2b64426834b003a) (w 0x1464685b70032 0x8407c866d10ae 0x400486b104da 0x2e2c6e7800e8033))))) (q (q (q (q (w 0xafc57881d70316 0x12bc50a400f802e 0x7442640218b26 0x1364269800f0026) (w 0x215c0028aa3191a 0x200c38787390cb2 0x8432287f7132e 0x211c07c885b0032)) (q (w 0x1c00f80150012 0x1c00f801b002e 0x164c2a840078012 0x1e4cf8006801f) (w 0x4e42b800311b9 0x213a00ac001007d 0x5e004848108e6 0x39407380810069))) (q (q (w 0x27dc21b838f0bbe 0x20044dd88030ea6 0x18fc00385bf06be 0x6600484e100fa) (w 0xad43058285144d 0x130426980190246 0x1a5c34c898b0b7e 0x265c1af84b51972)) (q (w 0x1fe43fb873912ee 0x191403f84bb1006 0x214c42b885d109a 0x140038009109e) (w 0x400b80b700de 0x11dc00a890e8033 0x5c05b80190012 0x28542e0880e802b)))) (q (q (q (w 0x5ac2c38c8d0166 0x140068923124e 0x400380150cda 0xbbc17b8c328033) (w 0x8455185c10b7e 0x161c50a8c8d15a2 0x64429885710ba 0x40028007002a)) (q (w 0x190423a816a802b 0x2200ac009002a 0x5406480b70016 0x34423400b8012) (w 0x214a00cc015001b 0x7600c80010006 0x2423980cb1099 0x19143fc80e10006))) (q (q (w 0x2c00c801d000e 0x19c05d805c8033 0x16b421c8b9b02c2 0x5c0068003109a) (w 0x9cc549873d0dca 0x1400a8013001e 0x342c4bb88030e72 0x2e2452e86590b0e)) (q (w 0x19243fc89850022 0xe003800b0032 0xc00a801b0011 0x5401180088007) (w 0x22400540058006 0x13c04c80071246 0x5446a8005125a 0x267c00080030012)))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h42 h44 h52 h58 h59 h63 h64 h78 h91 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2911⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,(R u57 Z1242 57),(R u108 Z2267 108),Z3188⟩,⟨⟨(R u108 Z610 108),Z4094,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1527,Z2541,Z3505⟩,⟨Z929,Z1787,(R u101 (R u85 Z2745 85) 101),Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1154 u31 31),Z2030,(R u121 Z2939 121)⟩,⟨⟨Z359,Z4022,Z359,Z359⟩,Z1316,Z2329,Z3302⟩,⟨⟨(R u15 Z728 15),Z4124,(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2594,Z3547⟩,⟨Z972,(R (R Z1844 u44 44) u52 52),Z2791,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3921 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1195,(R u57 (R u42 Z2067 42) 57),Z3052⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1433,Z2382,Z3320⟩,⟨⟨(R u78 Z818 78),Z4143,(R u78 Z818 78),(R u78 Z818 78)⟩,Z1656,Z2646,Z3598⟩,⟨Z1020,(R u101 Z1898 101),(R u63 Z2815 63),Z3783⟩⟩,⟨⟨⟨Z148,Z3981,Z148,Z148⟩,Z1220,Z2188,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z499,Z4075,Z499,Z499⟩,(R u85 Z1482 85),Z2435,Z3401⟩,⟨⟨Z896,Z4163,Z896,Z896⟩,(R u42 Z1727 42),Z2689,Z3652⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z2875,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨⟨Z247,Z4007,Z247,Z247⟩,(R u121 Z1268 121),(R u108 (R Z2271 u106 106) 108),Z3206⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4098,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,Z1533,Z2560,Z3510⟩,⟨Z936,Z1808,Z2765,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),Z2035,(R u121 Z2943 121)⟩,⟨⟨Z377,Z4027,Z377,Z377⟩,Z1336,(R u42 Z2340 42),Z3306⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4128,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2615 u52 52) u59 59),Z3568⟩,⟨Z989,(R u108 Z1858 108),Z2796,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3926 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R u121 Z2102 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1437,(R u15 Z2389 15),Z3327⟩,⟨⟨Z822,Z4148,Z822,Z822⟩,(R u37 (R u1 Z1666 1) 37),Z2677,Z3614⟩,⟨Z1034,(R u37 Z1906 37),Z2829,Z3789⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3987,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1224,(R Z2196 u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u27 Z528 27),Z4080,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1493 85),Z2450,Z3445⟩,⟨Z901,Z1735,Z2693,Z3658⟩,⟨(R u85 Z1064 85),Z1958,(R (R Z2885 u52 52) u64 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z2016,(R u121 Z2930 121)⟩,⟨⟨(R Z296 u69 69),Z4011,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,(R u37 Z2281 37),Z3210⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4105,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1539,(R (R Z2567 u52 52) u58 58),Z3517⟩,⟨(R u27 Z945 27),Z1818,Z2769,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3906,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2047,(R u121 Z2974 121)⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,Z1340,(R Z2353 u14 14),Z3310⟩,⟨⟨(R u15 Z785 15),Z4133,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1642,Z2630,Z3574⟩,⟨Z1001,(R u37 (R Z1888 u5 5) 37),Z2802,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3931 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1206,(R u42 Z2124 42),(R u108 Z3095 108)⟩,⟨⟨(R u42 Z469 42),Z4066,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1441 u91 91),(R u63 Z2394 63),Z3335⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4152,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),Z2681,Z3618⟩,⟨Z1039,(R u37 Z1911 37),Z2851,Z3813⟩⟩,⟨⟨⟨Z176,Z3992,Z176,Z176⟩,Z1228,Z2222,Z3168⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,Z1507,(R (R Z2461 u44 44) u64 64),Z3465⟩,⟨Z908,(R Z1760 u106 106),Z2699,Z3665⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),Z2897,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1132 21),Z2023,(R u121 Z2934 121)⟩,⟨⟨Z333,Z4017,Z333,Z333⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z721 78),Z4109,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u78 Z1543 78),Z2590,Z3525⟩,⟨(R u27 Z956 27),Z1831,Z2776,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,Z2057,(R u121 Z2981 121)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u78 Z2370 78),(R Z3315 u127 127)⟩,⟨⟨(R u78 Z814 78),Z4137,(R u78 Z814 78),(R u78 Z814 78)⟩,Z1652,Z2642,Z3579⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1892 101),(R u63 Z2811 63),Z3776⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3935 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,(R u21 Z1452 21),(R u63 (R u15 Z2402 15) 63),Z3352⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4157,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1712,Z2685,Z3635⟩,⟨(R u21 Z1045 21),(R u101 Z1933 101),Z2859,Z3821⟩⟩,⟨⟨⟨Z181,Z3998,Z181,Z181⟩,Z1232,(R u108 Z2257 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u108 Z600 108),Z4090,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1518,Z2488,Z3491⟩,⟨Z924,Z1771,(R u37 (R u21 Z2719 21) 37),Z3680⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),Z2907,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨⟨Z186,Z4003,Z186,Z186⟩,(R u57 Z1245 57),(R u108 Z2268 108),Z3198⟩,⟨⟨(R u108 Z611 108),Z4095,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u78 Z1529 78),Z2547,Z3506⟩,⟨Z930,Z1791,(R u101 (R u85 Z2746 85) 101),Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2031,(R u121 Z2940 121)⟩,⟨⟨Z363,Z4024,Z363,Z363⟩,Z1325,(R u42 Z2330 42),Z3303⟩,⟨⟨(R u15 Z731 15),Z4125,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1606,Z2606,Z3563⟩,⟨Z981,Z1845,Z2792,Z3759⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3922 u12 12),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,(R u57 (R u42 Z2070 42) 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4043,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1434,(R u63 Z2385 63),Z3321⟩,⟨⟨(R u78 Z819 78),Z4144,(R u78 Z819 78),(R u78 Z819 78)⟩,Z1657,Z2674,Z3603⟩,⟨Z1022,(R u101 Z1901 101),(R u63 Z2823 63),Z3784⟩⟩,⟨⟨⟨Z151,Z3982,Z151,Z151⟩,Z1221,(R (R Z2191 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u78 Z502 78),Z4076,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u85 Z1487 85),Z2437,Z3412⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,Z1728,Z2690,Z3653⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R (R Z2880 u52 52) u64 64),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z284 78),Z4008,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1271 121),(R u108 (R Z2273 u106 106) 108),Z3207⟩,⟨⟨(R u78 Z650 78),Z4099,(R u78 Z650 78),(R u78 Z650 78)⟩,(R u78 Z1536 78),(R (R Z2562 u52 52) u58 58),Z3512⟩,⟨(R u27 Z941 27),Z1810,Z2766,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),Z2043,(R u121 Z2944 121)⟩,⟨⟨Z379,Z4028,Z379,Z379⟩,Z1337,(R u42 Z2341 42),Z3307⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4129,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2616 u52 52) u59 59),Z3569⟩,⟨Z990,(R u37 Z1873 37),Z2797,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3927 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1202,(R u121 Z2106 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1438,(R u63 Z2390 63),Z3328⟩,⟨⟨Z823,Z4149,Z823,Z823⟩,(R u37 (R u1 Z1672 1) 37),Z2678,Z3615⟩,⟨Z1036,(R u37 Z1907 37),Z2838,Z3791⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3988,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1225,(R u108 Z2198 108),(R Z3155 u127 127)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4083,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1500,(R (R Z2456 u44 44) u64 64),Z3447⟩,⟨Z903,Z1750,Z2694,Z3660⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),Z2887,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2017,(R u121 Z2931 121)⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,Z1294,(R u37 Z2284 37),(R u63 Z3225 63)⟩,⟨⟨(R u78 Z699 78),Z4106,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u78 Z1540 78),Z2580,Z3519⟩,⟨Z946,Z1819,Z2770,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2051,(R u121 Z2976 121)⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2358,(R Z3311 u127 127)⟩,⟨⟨(R u15 Z786 15),Z4134,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1643,Z2636,Z3575⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1889 101),Z2803,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3932 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1213,(R u42 Z2135 42),(R u108 Z3097 108)⟩,⟨⟨(R u42 Z479 42),Z4067,(R u42 Z479 42),(R u42 Z479 42)⟩,(R Z1443 u91 91),(R u63 (R u15 Z2398 15) 63),Z3337⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4154,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2682,Z3619⟩,⟨Z1040,(R u37 Z1913 37),(R Z2853 u127 127),Z3816⟩⟩,⟨⟨⟨Z177,Z3993,Z177,Z177⟩,Z1229,(R u108 Z2254 108),Z3178⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4087,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1511,(R u108 Z2468 108),Z3467⟩,⟨Z920,(R Z1762 u106 106),Z2700,Z3666⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),Z2900,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),Z2025,(R u121 Z2935 121)⟩,⟨⟨Z336,Z4019,Z336,Z336⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z722 78),Z4110,(R u78 Z722 78),(R u78 Z722 78)⟩,Z1544,Z2591,Z3540⟩,⟨Z959,(R (R Z1839 u44 44) u52 52),Z2777,Z3747⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,Z1190,Z2058,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u78 Z2371 78),Z3317⟩,⟨⟨(R u78 Z815 78),Z4138,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1653,Z2643,Z3589⟩,⟨Z1016,(R u101 Z1894 101),Z2812,Z3778⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3936 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R (R u42 Z2142 42) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z491 78),Z4072,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u21 Z1456 21),Z2409,Z3384⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u42 Z1723 42),Z2686,Z3644⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),Z2862,Z3823⟩⟩,⟨⟨⟨Z182,Z3999,Z182,Z182⟩,Z1233,(R u108 Z2258 108),(R Z3182 u64 64)⟩,⟨⟨(R u108 Z601 108),Z4091,(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z1521 u14 14),(R u57 Z2490 57),Z3495⟩,⟨Z925,Z1772,(R u37 (R u21 Z2720 21) 37),Z3686⟩,⟨(R u21 Z1078 21),Z1983,Z2908,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨Z187,Z4004,Z187,Z187⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2269 108),Z3199⟩,⟨⟨Z612,Z4096,Z612,Z612⟩,Z1530,Z2548,Z3508⟩,⟨Z932,Z1797,Z2753,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1157 85),Z2033,(R u121 Z2941 121)⟩,⟨⟨Z370,Z4025,Z370,Z370⟩,Z1328,Z2332,Z3304⟩,⟨⟨(R u15 Z737 15),Z4126,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1620,Z2610,Z3564⟩,⟨(R Z983 u91 91),(R u108 Z1846 108),Z2793,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3923 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,(R u57 (R u42 Z2074 42) 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z429,Z4044,Z429,Z429⟩,Z1435,(R u15 Z2386 15),Z3322⟩,⟨⟨Z820,Z4145,Z820,Z820⟩,Z1658,Z2675,Z3604⟩,⟨Z1028,(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63),Z3786⟩⟩,⟨⟨⟨Z157,Z3983,Z157,Z157⟩,Z1222,(R (R Z2193 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R u85 Z1488 85),Z2439,Z3415⟩,⟨Z898,(R u42 Z1729 42),Z2691,Z3654⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),(R (R Z2881 u52 52) u64 64),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z287 78),Z4009,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1280 121),Z2276,Z3208⟩,⟨⟨(R u78 Z651 78),Z4100,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1537,(R (R Z2563 u52 52) u58 58),Z3514⟩,⟨Z943,Z1811,Z2767,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),Z2045,(R u121 Z2945 121)⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,Z1338,Z2343,Z3308⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4130,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2618 u52 52) u59 59),Z3570⟩,⟨Z992,(R u37 Z1878 37),Z2798,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3928 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1203,(R u121 Z2109 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,Z1439,(R u15 Z2391 15),Z3331⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4150,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2679,Z3616⟩,⟨Z1037,(R u37 Z1908 37),Z2839,Z3792⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,Z1226,(R u108 Z2201 108),Z3158⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4084,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1501,(R (R Z2458 u44 44) u64 64),Z3449⟩,⟨Z904,Z1754,Z2697,Z3661⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),Z2889,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,Z2019,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z309 15),Z4013,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1296,(R u37 Z2287 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z718 78),Z4107,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1541,Z2588,Z3521⟩,⟨(R u27 Z953 27),Z1822,Z2771,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2054,(R u121 Z2977 121)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u78 Z2365 78),(R Z3312 u127 127)⟩,⟨⟨(R u15 Z787 15),Z4135,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1646,Z2639,Z3577⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1890 101),Z2804,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3933 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3100⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4069,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R Z1444 u91 91),(R u63 Z2399 63),Z3339⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4155,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2683,Z3620⟩,⟨Z1041,(R u37 Z1915 37),(R Z2856 u127 127),Z3817⟩⟩,⟨⟨⟨Z178,Z3994,Z178,Z178⟩,Z1230,(R u108 Z2255 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4088,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1513,(R u108 Z2472 108),Z3488⟩,⟨Z922,Z1765,(R u37 (R u21 Z2710 21) 37),Z3668⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z2903,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,(R u21 Z1141 21),Z2028,(R u121 Z2936 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4020,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨(R u78 Z723 78),Z4111,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u78 Z1545 78),Z2592,Z3545⟩,⟨Z968,(R (R Z1842 u44 44) u52 52),Z2778,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3916,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1191,Z2059,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1431,(R u78 Z2375 78),Z3318⟩,⟨⟨(R u78 Z816 78),Z4139,(R u78 Z816 78),(R u78 Z816 78)⟩,Z1654,Z2644,Z3591⟩,⟨Z1017,(R u101 Z1895 101),Z2813,Z3780⟩⟩,⟨⟨⟨Z139,(R Z3937 u12 12),Z139,Z139⟩,Z1218,(R (R (R u42 Z2143 42) u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u78 Z496 78),Z4073,(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1470 u31 31),Z2413,Z3397⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,Z1724,Z2687,Z3645⟩,⟨(R u21 Z1050 21),(R u101 Z1935 101),Z2863,Z3824⟩⟩,⟨⟨⟨Z183,Z4000,Z183,Z183⟩,Z1235,(R u108 Z2259 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u108 Z606 108),Z4092,(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1524 u14 14),Z2511,Z3496⟩,⟨Z926,Z1773,(R u101 (R u85 Z2736 85) 101),Z3689⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2909,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨Z189,Z4005,Z189,Z189⟩,(R u57 (R u27 Z1251 27) 57),(R u108 (R Z2270 u106 106) 108),Z3205⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,(R u78 Z1532 78),Z2551,Z3509⟩,⟨Z934,Z1799,Z2764,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),Z2034,(R u121 Z2942 121)⟩,⟨⟨Z375,Z4026,Z375,Z375⟩,Z1335,(R u42 Z2335 42),Z3305⟩,⟨⟨(R u15 Z742 15),Z4127,(R u15 Z742 15),(R u15 Z742 15)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2613,Z3566⟩,⟨(R Z988 u91 91),(R u108 Z1855 108),Z2794,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3925 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,(R u57 Z2080 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1436,(R u63 Z2388 63),Z3325⟩,⟨⟨Z821,Z4146,Z821,Z821⟩,Z1659,Z2676,Z3613⟩,⟨Z1033,Z1905,(R u63 Z2826 63),Z3787⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,Z1223,(R (R Z2194 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4079,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R u85 Z1490 85),Z2444,Z3420⟩,⟨Z899,(R u42 Z1732 42),Z2692,Z3656⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u78 Z288 78),Z4010,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1282 u91 91),(R u37 Z2278 37),Z3209⟩,⟨⟨(R u78 Z654 78),Z4104,(R u78 Z654 78),(R u78 Z654 78)⟩,(R u78 Z1538 78),(R (R Z2565 u52 52) u58 58),Z3515⟩,⟨(R u27 Z944 27),Z1813,Z2768,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),Z2046,(R u121 Z2973 121)⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,Z1339,(R u42 Z2346 42),Z3309⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3572⟩,⟨Z995,(R u37 Z1879 37),Z2799,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3930 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R Z2112 u106 106),(R u108 Z3088 108)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,Z1440,(R u63 (R u15 Z2392 15) 63),Z3333⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4151,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),Z2680,Z3617⟩,⟨Z1038,(R u37 Z1910 37),Z2842,Z3810⟩⟩,⟨⟨⟨Z175,Z3991,Z175,Z175⟩,Z1227,(R u108 Z2205 108),Z3166⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,Z1504,(R (R Z2460 u44 44) u64 64),Z3460⟩,⟨Z906,Z1757,Z2698,Z3663⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),Z2890,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),Z2022,(R u121 Z2933 121)⟩,⟨⟨(R Z323 u5 5),Z4014,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1305,(R u37 Z2290 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z720 78),Z4108,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u78 Z1542 78),Z2589,Z3524⟩,⟨(R u27 Z954 27),Z1825,Z2774,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1187,Z2056,(R u121 Z2979 121)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2369,(R Z3314 u127 127)⟩,⟨⟨Z797,Z4136,Z797,Z797⟩,Z1650,Z2641,Z3578⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1891 101),Z2806,Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3934 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3105⟩,⟨⟨(R u78 Z486 78),Z4070,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1447,(R u63 (R u15 Z2401 15) 63),Z3341⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4156,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2684,Z3632⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R Z2858 u127 127),Z3820⟩⟩,⟨⟨⟨Z180,Z3997,Z180,Z180⟩,Z1231,(R u108 Z2256 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u108 Z595 108),Z4089,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1515,Z2485,Z3489⟩,⟨Z923,Z1770,(R u37 (R u21 Z2716 21) 37),Z3670⟩,⟨Z1076,(R u37 Z1972 37),Z2906,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),Z2029,(R u121 Z2938 121)⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3301⟩,⟨⟨(R u15 Z725 15),Z4112,(R u15 Z725 15),(R u15 Z725 15)⟩,(R u78 Z1546 78),Z2593,Z3546⟩,⟨Z969,(R (R Z1843 u44 44) u52 52),Z2790,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3920 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1193,Z2064,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z415 1),Z4041,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1432,(R Z2376 u106 106),Z3319⟩,⟨⟨(R u78 Z817 78),Z4142,(R u78 Z817 78),(R u78 Z817 78)⟩,Z1655,Z2645,Z3593⟩,⟨Z1018,(R u101 Z1896 101),(R u63 Z2814 63),Z3782⟩⟩,⟨⟨⟨Z141,(R Z3938 u12 12),Z141,Z141⟩,Z1219,Z2170,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u78 Z497 78),Z4074,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u85 Z1475 85),(R (R Z2432 u79 79) u127 127),Z3399⟩,⟨⟨Z894,Z4162,Z894,Z894⟩,(R u42 Z1726 42),Z2688,Z3651⟩,⟨(R u21 Z1053 21),(R u101 Z1936 101),Z2869,Z3825⟩⟩,⟨⟨⟨Z184,Z4001,Z184,Z184⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2266 108),Z3186⟩,⟨⟨(R u108 Z607 108),Z4093,(R u108 Z607 108),(R u108 Z607 108)⟩,(R Z1525 u14 14),(R u121 Z2516 121),Z3500⟩,⟨Z927,Z1775,(R u101 (R u85 Z2742 85) 101),Z3690⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),Z2910,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
