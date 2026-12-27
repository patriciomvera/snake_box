import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2695798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (lf 14966841495) (lf 139100905906333) (lf 1843297)) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 1630279) (lf 1067481769849749676)) (node (node (lf 29139004465171) (lf 1597475) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 14966972559) (lf 8255135803)) (node (node (lf 1253401) (lf 12885778496) (lf 1253401) (lf 1253401)) (lf 1098981675319574692) (lf 8255135771) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (lf 53330676293657) (lf 12953575607) (lf 1153045214564942032)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 100616656707719) (lf 13960249480) (lf 663601)) (node (node (lf 86321931657363) (lf 16912449571) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 15101206673) (lf 9445872513899808129212)) (node (node (lf 87971199090824) (lf 2031683) (lf 87971199090824) (lf 87971199090824)) (lf 1107986125593821334) (lf 53332555767837) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677893777) (lf 106115557105825) (lf 1062975421309026468)) (node (node (lf 44533509398537) (lf 116558433779736) (lf 44533509398537) (lf 44533509398537)) (lf 385069) (lf 7315529805) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783081) (lf 46734814781461) (lf 141303889002688)) (node (node (lf 51129237020685) (lf 15772336214) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026805) (lf 123709890928845) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (lf 29140078370853) (lf 1859779) (lf 893035)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 3288702989) (lf 1695823) (lf 16443416757)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 1540282755446358086) (lf 3178761)) (node (node (lf 121508719730829) (lf 2031718) (lf 121508719730829) (lf 121508719730829)) (lf 95509714830349899919622172) (lf 53332690034775) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (lf 999903581619568790) (lf 1564735) (lf 1585320401457348688)) (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (lf 8412526040113556504708) (lf 14430101703) (lf 909391)) (node (node (lf 29139004497941) (lf 14362001443) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 53331750412305) (lf 2072701)) (node (node (lf 10330320810210796666888) (lf 14227767363) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1098981675319459988) (lf 14967070931) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (lf 10805813393) (lf 864796144299327662) (lf 1153045214564843680)) (node (node (lf 1216014781417381894) (lf 9664552976) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 26940786663461) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 117108525670547) (lf 105564391079976) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6107603027) (lf 210014909087838)) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (lf 4228358203) (lf 68725718556749) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 123705863905425) (lf 869299194305052832) (lf 6913024071)) (node (node (lf 97316510998665) (lf 10201382936) (lf 97316510998665) (lf 97316510998665)) (lf 1433773) (lf 5167947789) (lf 1859763)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 12544200348022960848916) (lf 3227907)) (node (node (lf 85837127537679366701088780) (lf 15033221216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570860085) (lf 123709890863261) (lf 3457327))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (lf 55528894341157) (lf 55531042021381) (lf 1941739)) (node (node (lf 10134659219) (lf 10469859356) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 6375989319) (lf 140754200477940)) (node (node (lf 14429659287) (lf 12214648886) (lf 14429659287) (lf 14429659287)) (lf 12282388627) (lf 12617996332616565440534) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 16912449643) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 6510338127) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (lf 18143888220177) (lf 4362592311) (lf 1585320401457250336)) (node (node (lf 11342585993) (lf 9663963152) (lf 11342585993) (lf 11342585993)) (lf 56628540153895) (lf 963883583311200390) (lf 16040935598)) (node (node (lf 46732801155093) (lf 15301640227) (lf 46732801155093) (lf 46732801155093)) (lf 4228243471) (lf 5436448785) (lf 14020088513050138345532)) (node (node (lf 1261025489527668744) (lf 15033172035) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711958) (lf 1810525) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (lf 12953329817) (lf 11806208975238779502624) (lf 1053967672365564066)) (node (node (lf 11745239183) (lf 10200834072) (lf 11745239183) (lf 11745239183)) (lf 92919941079177) (lf 1695939) (lf 2056437)) (node (node (lf 117108525703317) (lf 117659019165736) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 14430150867) (lf 1720442135247568958)) (node (node (lf 120409073885339) (lf 14227955796) (lf 120409073885339) (lf 120409073885339)) (lf 12819341499) (lf 105181121531399715726917660) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3539303) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 1153027620096835744) (lf 6912794663)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433763) (lf 14832771277) (lf 16712114405)) (node (node (lf 47830433718279) (lf 12080431156) (lf 47830433718279) (lf 47830433718279)) (lf 864788446912544912) (lf 121510330671253) (lf 3318163)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (lf 35738221912093) (lf 139103053717661) (lf 3391797))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 99517413531813) (lf 13758931077) (lf 1941613)) (node (node (lf 10403111059) (lf 11274616867) (lf 10403111059) (lf 10403111059)) (lf 11879686285) (lf 100949364644900102929432590) (lf 17181909238)) (node (node (lf 12282159251) (lf 138550679928886) (lf 12282159251) (lf 12282159251)) (lf 33538661720085) (lf 1108003719927611542) (lf 3244303)) (node (lf 14966841505) (lf 106115557138589) (lf 123710025195735) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 11732417495893935570990) (lf 141302345490593)) (node (node (lf 42333143932933) (lf 100065222246416) (lf 42333143932933) (lf 42333143932933)) (lf 88859811084653856798556166) (lf 114362498449544) (lf 909393)) (node (node (lf 46732801122309) (lf 1925155) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 123709085573265) (lf 141304224522429)) (node (node (lf 720660063086346376) (lf 835651) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 68725718605909) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 15101075617) (lf 1441187619047604256) (lf 59930162274341)) (node (node (lf 13892968591) (lf 100065759117336) (lf 13892968591) (lf 13892968591)) (lf 792726454291169416) (lf 1925339) (lf 2056439)) (node (node (lf 99516339626117) (lf 11275165736) (lf 99516339626117) (lf 99516339626117)) (lf 4362477609) (lf 14430134419) (lf 141303956119745)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 12819325083) (lf 123709890977949) (lf 3506473))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 811075) (lf 6913040425)) (node (node (lf 7674638256168252850312) (lf 100066027552796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1053944579064430754) (lf 15906611405) (lf 16980549845)) (node (node (lf 10256632912558071889926) (lf 138550545711156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3557187603) (lf 1098995421161226388) (lf 3449251)) (node (node (lf 88521223348365) (lf 16644866148) (lf 88521223348365) (lf 88521223348365)) (lf 68723570810925) (lf 9298167940976811278492) (lf 3522869))) (node (node (node (lf 9731907719) (lf 3473789) (lf 9731907719) (lf 9731907719)) (lf 125906229469349) (lf 125908377247941) (lf 68726792429645)) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 14027448463) (lf 8389615707)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (lf 1387137825643986964) (lf 6376104027) (lf 3391763)) (node (lf 14966546575) (lf 139101174472861) (lf 15101321423) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (lf 14966841487) (lf 7084401006900703232156) (lf 53332690051153)) (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (lf 6641602578041397330052) (lf 56630687948871) (lf 1135037413930401964)) (node (node (lf 46731190509587) (lf 1597603) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 8781650092566125265038) (lf 16980599003)) (node (node (lf 18143619768341) (lf 15772155968) (lf 18143619768341) (lf 18143619768341)) (lf 1098981675319574676) (lf 104576584825608357357961242) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (lf 53330676293649) (lf 12953575599) (lf 1013431976714698912)) (node (node (lf 918828891648401540) (lf 123154966773776) (lf 918828891648401540) (lf 918828891648401540)) (lf 783718705347707014) (lf 647245) (lf 1657385143260282928)) (node (node (lf 99516071190675) (lf 16912769148) (lf 99516071190675) (lf 99516071190675)) (lf 12819226767) (lf 1008921229322190992) (lf 9335178535360133824700)) (node (node (lf 1270046982634954770) (lf 2031811) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1107989974220062870) (lf 68725987057741) (lf 3490077))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 141300197728433) (lf 1099004218327990436)) (node (node (lf 82209907429036952849072136) (lf 117657945423896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 483373) (lf 5436448781) (lf 2056403)) (node (node (lf 7822230220957885309074) (lf 105565196386356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318524493969) (lf 1531274456545771588) (lf 3162371)) (node (node (lf 51131384569877) (lf 16644751446) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026781) (lf 139103322218709) (lf 3260715))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 29139809902597) (lf 1613893) (lf 909419)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 5436465223) (lf 16712130775)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 1540282755446358038) (lf 3211529)) (node (node (lf 6936696433977169445004) (lf 16912449638) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 6510338139) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 999903581619568782) (lf 35738356244535) (lf 12986944728738600452128)) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (lf 1368103) (lf 13893165191) (lf 909359)) (node (node (lf 46731190542357) (lf 14362632278) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 5436465169) (lf 1711436586065690716)) (node (node (lf 1261025489527685140) (lf 14228676692) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1499191) (lf 16846151899) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (lf 12953329821) (lf 1581121) (lf 1153045214430625952)) (node (node (lf 1216014783430647814) (lf 16644177936) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26940786647049) (lf 1695949) (lf 679987)) (node (node (lf 117110136283283) (lf 11274838056) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 5704933395) (lf 210014909087806)) (node (node (lf 12550643867) (lf 123159530176596) (lf 12550643867) (lf 12550643867)) (lf 8254890043) (lf 51132995575837) (lf 3195173))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (lf 123708011454617) (lf 1153027620231151776) (lf 6913024039)) (node (node (lf 114908697043081) (lf 10201423896) (lf 114908697043081) (lf 114908697043081)) (lf 1417379) (lf 7315628109) (lf 1728691)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 1531274456545656852) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 15033262176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 139103322218653) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 3449251) (lf 22541666164743) (lf 22541666164743)) (lf 55528894275589) (lf 11953940561512599404548) (lf 1958123)) (node (node (lf 10403094675) (lf 15771861020) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 7449731143) (lf 140754200477940)) (node (node (lf 100615582834823) (lf 12214689846) (lf 100615582834823) (lf 100615582834823)) (lf 12550824083) (lf 1108007568553951430) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 16913358972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 6376087639) (lf 3309885)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (lf 35736342732825) (lf 4362592303) (lf 1585320401323032608)) (node (node (lf 11342651529) (lf 10939924496) (lf 11342651529) (lf 11342651529)) (lf 30239724199943) (lf 13356277897) (lf 909421)) (node (node (lf 29139004465157) (lf 15302156388) (lf 29139004465157) (lf 29139004465157)) (lf 7449600047) (lf 6510223377) (lf 14020088513050138345532)) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (lf 1396146124410372118) (lf 53332555817045) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (lf 15100813465) (lf 1441187619047702576) (lf 1876069)) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (lf 97318121808009) (lf 1794255) (lf 2007267)) (node (node (lf 99516071190661) (lf 123156577386536) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605713) (lf 14698586323) (lf 141304224751841)) (node (node (lf 12550627475) (lf 15772319828) (lf 12550627475) (lf 12550627475)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (lf 417827) (lf 565315) (lf 61029808136231)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532079) (lf 15906513101) (lf 16712114389)) (node (node (lf 47832447000599) (lf 12080472116) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 1098999269653364932) (lf 3326211)) (node (node (lf 103914386186381) (lf 15301656676) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311917) (lf 139103053652125) (lf 3424565))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 95119098552453) (lf 15369674949) (lf 8389501029)) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 14027448519) (lf 17181909236)) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (lf 11363464594523139899412) (lf 1108007568553853078) (lf 3440913)) (node (lf 12819062935) (lf 139101174472885) (lf 15101321435) (lf 3375425)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293661) (lf 106115691405495) (lf 141302345474257)) (node (node (lf 9887797121270329483268) (lf 105562780467216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 88859811120685952352403462) (lf 114362498449544) (lf 909361)) (node (node (lf 83417800140907063963435012) (lf 1925283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702671) (lf 15101206733) (lf 9445872513900345131228)) (node (node (lf 87971199107220) (lf 1597542) (lf 87971199107220) (lf 87971199107220)) (lf 855784546461073558) (lf 68725718605853) (lf 3326235))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 88521223381137) (lf 1441187618913386528) (lf 130307497435301)) (node (node (lf 927837190414786694) (lf 105563317338136) (lf 927837190414786694) (lf 927837190414786694)) (lf 92919873962120) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 117108525670533) (lf 15771959336) (lf 117108525670533) (lf 117108525670533)) (lf 3288670225) (lf 14698569875) (lf 141304157634784)) (node (node (lf 33537319477269) (lf 125358687682646) (lf 33537319477269) (lf 33537319477269)) (lf 16845889723) (lf 139103053766869) (lf 3522857))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 1614019) (lf 843817)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 14832738445) (lf 16980549813)) (node (node (lf 10256777027746147745798) (lf 105565330604086) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3959873587) (lf 9003002017000365523092) (lf 3514795)) (node (node (lf 103914386137229) (lf 138553766936676) (lf 103914386137229) (lf 103914386137229)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3359031))) (node (node (node (lf 92919001325703) (lf 3506557) (lf 92919001325703) (lf 92919001325703)) (lf 125905424130181) (lf 117111747289221) (lf 110016824868412175078228012)) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (lf 12684992653) (lf 14966972615) (lf 8389615675)) (node (node (lf 14429905047) (lf 123158187999296) (lf 14429905047) (lf 14429905047)) (lf 11363464594523139899412) (lf 6241869851) (lf 3178773)) (node (lf 14966841499) (lf 103915996946589) (lf 14967070935) (lf 3506497))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (lf 855771900466610318) (lf 9298023808194401697964) (lf 53332690051105)) (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (lf 8412490009117514285188) (lf 56630687883271) (lf 1957999)) (node (node (lf 46732801122323) (lf 14227767331) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 1712209) (lf 16980598971)) (node (node (lf 13745439023113) (lf 16644571200) (lf 13745439023113) (lf 13745439023113)) (lf 1098977826827436180) (lf 14967087323) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 10625756967207516209168) (lf 12819325111) (lf 1153045214564941984)) (node (node (lf 918828892453707908) (lf 125353990062096) (lf 918828892453707908) (lf 918828892453707908)) (lf 819750800901554310) (lf 745549) (lf 1007699)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1728595) (lf 9445872510601273245884)) (node (node (lf 1270064576834273307) (lf 16912449603) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3522845))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (lf 123708011454621) (lf 141300197728417) (lf 9003074083391570215076)) (node (node (lf 82209907429036952849055752) (lf 123155503644696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 876603) (lf 6241755205) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 12080144436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783057) (lf 1531274456545771540) (lf 3187075)) (node (node (lf 51131384569869) (lf 138552827412566) (lf 51131384569869) (lf 51131384569869)) (lf 68723839311931) (lf 123709890928797) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3506547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528894308389) (lf 55531042086981) (lf 876643)) (node (node (lf 5570224147) (lf 125354795368476) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 6376005711) (lf 16712130743)) (node (node (lf 10268893319) (lf 123157516910646) (lf 10268893319) (lf 10268893319)) (lf 12148170899) (lf 1540278906820018198) (lf 3227913)) (node (node (lf 8117288054694580748428) (lf 2031723) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187741) (lf 53332690001999) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 999903581619536014) (lf 4362592315) (lf 1585320401457348640)) (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 14430036103) (lf 7449927759)) (node (node (lf 29138736029701) (lf 15033172003) (lf 29138736029701) (lf 29138736029701)) (lf 3154436111) (lf 6510223437) (lf 1711436586065690684)) (node (node (lf 1261021641035644936) (lf 14362001475) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638307581975) (lf 14967070875) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (lf 15100813469) (lf 35738356260913) (lf 6913040483)) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (lf 10920688686960707141640) (lf 1679555) (lf 1666398938913718322)) (node (node (lf 86321931657349) (lf 13087604776) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 6107619411) (lf 210014908956734)) (node (node (lf 14698127515) (lf 125358553464916) (lf 14698127515) (lf 14698127515)) (lf 4228341787) (lf 68725718556701) (lf 3227941))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (lf 1335331) (lf 9445602264933595480224) (lf 7449927751)) (node (node (lf 114910844559501) (lf 15771828248) (lf 114910844559501) (lf 114910844559501)) (lf 1532077) (lf 7315496973) (lf 9224480056518695862450)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 121510330785989) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 15772418144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 139103053717709) (lf 3309875))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (lf 88255274378863047984037892) (lf 14295867589) (lf 1925347)) (node (node (lf 12013707411) (lf 16644276252) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 7449862223) (lf 140754200477940)) (node (node (lf 118207768879239) (lf 15772074038) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 999917328870719638) (lf 3326221)) (node (node (lf 10805797015) (lf 16913465468) (lf 10805797015) (lf 10805797015)) (lf 139100906021021) (lf 6376054863) (lf 3244351)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (lf 53328528777241) (lf 4228341815) (lf 141302345490653)) (node (node (lf 1155085) (lf 92368640737296) (lf 1155085) (lf 1155085)) (lf 56628540203047) (lf 14027382921) (lf 7449976913)) (node (node (lf 46731190509573) (lf 835619) (lf 46731190509573) (lf 46731190509573)) (lf 91277957943850287122137102) (lf 15101206735) (lf 1711436585126035516)) (node (node (lf 88520954929289) (lf 15301640259) (lf 88520954929289) (lf 88520954929289)) (lf 1396149973036613654) (lf 68725987057755) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (lf 12953329809) (lf 1441187619047702560) (lf 59930162520133)) (node (node (lf 11745222791) (lf 92369177608216) (lf 11745222791) (lf 11745222791)) (lf 792726454291169416) (lf 1925327) (lf 2007251)) (node (node (lf 117108257235077) (lf 125355600674856) (lf 117108257235077) (lf 117108257235077)) (lf 4362477613) (lf 14295916691) (lf 141304224751809)) (node (node (lf 14698111123) (lf 16644735060) (lf 14698111123) (lf 14698111123)) (lf 16845873339) (lf 123709890978005) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (lf 811043) (lf 581699) (lf 13208364209366475784230)) (node (node (lf 7674638247921714299016) (lf 92369446043676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925295) (lf 14832738501) (lf 16712114357)) (node (node (lf 47832446984211) (lf 15772057652) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 990909030104334484) (lf 3350935)) (node (node (lf 121506572230797) (lf 15301697636) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311901) (lf 9298167940976811344076) (lf 3473717))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (lf 125905692598437) (lf 14295801989) (lf 8389501005)) (node (node (lf 14161207443) (lf 12080021539) (lf 14161207443) (lf 14161207443)) (lf 12684992677) (lf 14966989007) (lf 2056315)) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 3457297)) (node (lf 14966546583) (lf 106115557073053) (lf 123710025162959) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 12953575611) (lf 141302345474209)) (node (node (lf 86321394720901) (lf 13087408144) (lf 86321394720901) (lf 86321394720901)) (lf 100617059377319) (lf 13289160840) (lf 7449747505)) (node (node (lf 83418980732527781374738436) (lf 2031651) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 14027432081) (lf 9445872513900345131196)) (node (node (lf 84122707067016) (lf 1925187) (lf 84122707067016) (lf 84122707067016)) (lf 1107989974220161190) (lf 53332555767885) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 106113677893785) (lf 141300197744829) (lf 1099008066820260036)) (node (node (lf 18143082831881) (lf 10201096216) (lf 18143082831881) (lf 18143082831881)) (lf 96768366002312) (lf 1679437) (lf 2023635)) (node (node (lf 117110136348821) (lf 16644374568) (lf 117110136348821) (lf 117110136348821)) (lf 4362477585) (lf 8043744303020015894674) (lf 141304157634752)) (node (node (lf 51129505521685) (lf 14362132566) (lf 51129505521685) (lf 51129505521685)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 1630403) (lf 827433)) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 15906480269) (lf 16443547861)) (node (node (lf 10256777044238822162438) (lf 12214362166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 3691405331) (lf 1098999269653250196) (lf 3547567)) (node (node (lf 121506572181645) (lf 876646) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 9298167940976408625308) (lf 3408183))) (node (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (lf 125906229502117) (lf 125908377182341) (lf 139104127590605)) (node (node (lf 29138736029715) (lf 12885426211) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 13893165199) (lf 1007707)) (node (node (lf 118209782145159) (lf 125357211287616) (lf 118209782145159) (lf 118209782145159)) (lf 1387141674136010772) (lf 6376087635) (lf 3227925)) (node (lf 12819030159) (lf 139100905971885) (lf 14967038159) (lf 3522881))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 999887088542466190) (lf 9298023808194401632412) (lf 53332555735073)) (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 12027736546106338197510) (lf 909415)) (node (node (lf 15944596496389) (lf 14228414548) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 6510223439) (lf 16846119099)) (node (node (lf 10330320810210796666888) (lf 138551351017536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9002857884217955877012) (lf 14832853203) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 10805813401) (lf 12819292335) (lf 9445746397716005126304)) (node (node (lf 1215997189231337478) (lf 9664512016) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1384489) (lf 745551) (lf 1007667)) (node (node (lf 99516339626131) (lf 100066832859176) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715618958) (lf 5839167571) (lf 8255299679)) (node (node (lf 1270064576834265106) (lf 16913031292) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1531963) (lf 68725987057693) (lf 3293473))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (lf 106113677861009) (lf 141300197630113) (lf 1099008066820014244)) (node (node (lf 97316511015053) (lf 125354526933016) (lf 97316511015053) (lf 97316511015053)) (lf 10994736881380318609442) (lf 7315497029) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 13087703092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751766697) (lf 1531270608053633044) (lf 3195139)) (node (node (lf 85835946946058649289785356) (lf 125359358771296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064504349) (lf 139103322218701) (lf 3326251))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (lf 29140078338053) (lf 46734412128261) (lf 1007723)) (node (node (lf 82814444134824463330082835) (lf 10469818396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3020201997) (lf 7449747535) (lf 16577650871)) (node (node (lf 12282175639) (lf 125356540198966) (lf 12282175639) (lf 12282175639)) (lf 12550856883) (lf 1540282755446259734) (lf 3293449)) (node (node (lf 8117414157133615939732) (lf 2031851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 6510338135) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 1318945) (lf 35738356211759) (lf 12986944728738600452128)) (node (node (lf 10268844169) (lf 85771570872336) (lf 10268844169) (lf 10268844169)) (lf 30239321546759) (lf 118211393151111) (lf 7449927727)) (node (node (lf 46730922074117) (lf 15033720928) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 53331750395921) (lf 1711436586065559612)) (node (node (lf 1261025489527685128) (lf 14362894422) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (lf 10805780625) (lf 35738356260897) (lf 106993846205060452603936802)) (node (node (lf 113809185431687) (lf 85772107743256) (lf 113809185431687) (lf 113809185431687)) (lf 97318121824421) (lf 1794253) (lf 2023669)) (node (node (lf 99516339658901) (lf 116559507521576) (lf 99516339658901) (lf 99516339658901)) (lf 4362477615) (lf 5839151123) (lf 210014103650366)) (node (node (lf 120407060603027) (lf 14227914836) (lf 120407060603027) (lf 120407060603027)) (lf 8254873627) (lf 68725718491165) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 303139) (lf 1153027620231053472) (lf 7449927719)) (node (node (lf 114910844690577) (lf 16644243480) (lf 114910844690577) (lf 114910844690577)) (lf 1925293) (lf 14027432133) (lf 16980582645)) (node (node (lf 30238247673863) (lf 125356405981236) (lf 30238247673863) (lf 30238247673863)) (lf 864788446912544936) (lf 121510330785941) (lf 3293443)) (node (node (lf 86322065875085) (lf 16644833376) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311925) (lf 121510330736797) (lf 3375413))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 88255274414894044026257412) (lf 15369609413) (lf 2056427)) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 6375989263) (lf 16712122612)) (node (node (lf 118209782161559) (lf 16644489270) (lf 118209782161559) (lf 118209782161559)) (lf 33538661834773) (lf 1108007568553951382) (lf 3211535)) (node (lf 12819112091) (lf 106115557138605) (lf 12913153249393756520526) (lf 3309887)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 4228309039) (lf 141302345490641)) (node (node (lf 42333143965709) (lf 98965710602256) (lf 42333143965709) (lf 42333143965709)) (lf 56628540137479) (lf 13960265924) (lf 7449976881)) (node (node (lf 46732801187861) (lf 1335398) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 14027448465) (lf 141304224653501)) (node (node (lf 720660063086346376) (lf 15302418532) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579116744491030) (lf 53332555816989) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3211615) (lf 10000375941) (lf 10000375941)) (lf 15100813457) (lf 11806208975238779502624) (lf 6778560549)) (node (node (lf 13892706439) (lf 98966247473176) (lf 13892706439) (lf 13892706439)) (lf 96768366002340) (lf 1794243) (lf 2007219)) (node (node (lf 117110136316053) (lf 11275124776) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 14698602707) (lf 141304224555201)) (node (node (lf 14698373275) (lf 138552693194836) (lf 14698373275) (lf 14698373275)) (lf 12819325107) (lf 139103322218715) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 1351843) (lf 680003) (lf 843877)) (node (node (lf 7674638256168252850316) (lf 98966515908636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925307) (lf 15906480325) (lf 16980549861)) (node (node (lf 47832446984199) (lf 16644472884) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 1098999269653364884) (lf 3416479)) (node (node (lf 121508719730843) (lf 15772450916) (lf 121508719730843) (lf 121508719730843)) (lf 33538661785629) (lf 9298167940976811344028) (lf 3506485))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (lf 99517145063557) (lf 15369543813) (lf 8389500973)) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611185293) (lf 16040730831) (lf 1024123)) (node (node (lf 12282159239) (lf 116561118134336) (lf 12282159239) (lf 12282159239)) (lf 1387141674136125460) (lf 1794139) (lf 3522833)) (node (lf 12819062927) (lf 139101174472877) (lf 15101321431) (lf 3440961)))) (node (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (lf 53328528744465) (lf 106115691372719) (lf 141302345375905)) (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (lf 96218610196615) (lf 13960265864) (lf 893009)) (node (node (lf 83418980840616371454885892) (lf 2031779) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 123709085556881) (lf 9445872513900345000124)) (node (node (lf 87971199107208) (lf 1925315) (lf 87971199107208) (lf 87971199107208)) (lf 1107989974220161174) (lf 68725987057749) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 123705863938201) (lf 141300197744817) (lf 1099008066820260004)) (node (node (lf 44531361882121) (lf 13087473688) (lf 44531361882121) (lf 44531361882121)) (lf 96768365985928) (lf 6241787981) (lf 2023603)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 91880723694654925561987088) (lf 1744981) (lf 141304157438144)) (node (node (lf 33537050976269) (lf 14362173526) (lf 33537050976269) (lf 33537050976269)) (lf 1548349) (lf 139103053766813) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (lf 1351717) (lf 1728707) (lf 197918938923048)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 8707854109071898083468) (lf 16443547829)) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (lf 92484965266054652776169490) (lf 1761367) (lf 3383707)) (node (node (lf 121508719730837) (lf 1925222) (lf 121508719730837) (lf 121508719730837)) (lf 95507501207548606221221916) (lf 1826911) (lf 3424567))) (node (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (lf 125905692565637) (lf 8412670172895966150788) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 12886237248) (lf 46730922074131) (lf 46730922074131)) (lf 15906218125) (lf 16040845519) (lf 1007675)) (node (node (lf 7896026202252887867526) (lf 12885737536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846776247694688404) (lf 6376087579) (lf 3277077)) (node (lf 14966513807) (lf 139100905971869) (lf 1008928926708973774) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27be24185e50ac1 0xe6e1cd86bf0745 0xe8e3c5886b107d 0xdfe1bf86b70711) (w 0xdfa1c4c361073d 0x1cb241fc13904ee 0x149c2b149f18dee 0x27d6352872c93e7)) (q (w 0x17e410680610a05 0x159a4fbc319063a 0x27e63c3875f104a 0x1c8639286b10e41) (w 0xd54392c11106ed 0x27f61f8838293f7 0x1f6a4ffc8811049 0x280e3c38a019102))) (q (q (w 0x28161aa818b0722 0x21d44394a078222 0x1c2c505c83d1413 0x168c507c60d141b) (w 0x1acc32346798cf2 0xa341c746418c82 0x1f0413682c7082e 0x1d243a2874b0f52)) (q (w 0x62a323c0070e86 0x1a1c3954a1182a6 0x28564ff87869427 0x285e39686a70721) (w 0x1d643ad88850fc6 0x12ea50cc829105a 0x158a50dc5f90be6 0x1ad42aa4a1d8d56)))) (q (q (q (w 0x1b0c2ab45558aba 0x287e1aa83908abb 0x28861b583690851 0x21fa511c5270a89) (w 0x289e4388a259102 0x78a514c70f0e5a 0x6a515c1a9024e 0x15ca516c15f02ca)) (q (w 0x12242b6c56d0d7a 0x11d42ac45738bea 0xdda518c13f145f 0x28d61e68a338212) (w 0x21fc3974a378d56 0x1ccc4bd4a398ebe 0x1ce44c34a3b8e6a 0x1c6a51eca3b13a2))) (q (q (w 0x8cc0cf4a3f8d72 0x107421182d89483 0x2916118819e9487 0x155a3cfc8750f3d) (w 0x1b3c3794a47826e 0x292e4ac8a498e66 0x1fca526c957129a 0x220440d4a4f9472)) (q (w 0x8e44c24a51904a 0x21ac3d04a53939e 0xdcc0e68a558fa6 0x295e43a87f486e7) (w 0x1bc637986af0de1 0x20ea379c86f101d 0x296e43f8a599102 0x21843564a5d8c22))))) (q (q (q (q (w 0x1b3c37448618ebe 0x298636986e894bf 0x25ea531c86b0fa5 0x29960cf8233148a) (w 0x25ba533ca010f9d 0x21d440e4a698de2 0x2092536c83d14d7 0x29be2b08a5994b2)) (q (w 0x210a51cca391075 0x29ce3fd8a71908a 0x295c3e84a758c22 0x16041d781a694ef) (w 0x1606373839e875f 0x29e63ab87d106f1 0x207a53dc6f70e51 0x15243d08a7d90d6))) (q (q (w 0x1f5c1bc4a7f839a 0x15ba540c8210eb6 0x1a943944a838bee 0x1d5c41e8612950b) (w 0x21d441e4a87903a 0x2a2e23685529513 0x10ea546c6f70e55 0x1b845234a8f94ea)) (q (w 0x9e44eb82d8948f 0x1bba548c25704e2 0x12342b64a938dc6 0x2a5e208872c952b) (w 0x22043f94a998dee 0x1d7c3f984389103 0x89c46d4a9b90fe 0x56254ec19f148a)))) (q (q (q (w 0x28043f941598f02 0x2a7e11382048f03 0x10c43fb8a6306f9 0x235c09b88de9543) (w 0x2a9635f83829547 0xe3a553c34705b1 0x1552186c311061a 0x104421c4aa988da)) (q (w 0x2ab611382069557 0xde2557c4dd0e45 0x1a9c3944ab186aa 0x24bc09b89249567) (w 0x1b543678958956b 0x2ae637286ee956f 0x1a9c3954abb956e 0x1d463a88784957b))) (q (q (w 0x26d23c2c75b0f45 0x25623d1c6cf0db2 0x205255fc9b7026e 0xb1c25487c51072) (w 0x2b0e37186ec9583 0x2b1636d86cf12ad 0xe0a563c6e50dd9 0x2b2e0958ac986ca)) (q (w 0xdfa566c48d0035 0x1cd43784acf84e2 0x1b6c1f9871e95a3 0xb1c3aa87c695a7) (w 0x25dc11e819e8f8f 0x1ad42b84ad591be 0x2b66298855695af 0xe6a56dc9f50ac1)))))) (q (q (q (q (q (w 0x2b7e2108add8542 0x2b861ff86db0e3d 0x1842571c5e70c21 0x662572c75b1086) (w 0x4c44a44ae7844e 0x1cba551caa3025e 0x1b642ab4ae98d0e 0x133c24f4aeb8ba2)) (q (w 0xbb416c44cf893a 0x2bbe43a87d095db 0x268e48f89a30035 0x1f5a578c6b50e3d) (w 0x151a579c821108a 0x15c2540c3551502 0xffc1c14af5891a 0x2be614e839a95ef))) (q (q (w 0x1cba43fc88110fd 0x29dc21d48819536 0x2bee543854a9537 0x234257ec8451041) (w 0x11745664aff8b3e 0x95c12c82ba959b 0x2c0e33887209603 0x662582c5f11529)) (q (w 0x1bf43964b07847e 0x1af436583a09613 0x2c36353872c9617 0x151a587c7030b1d) (w 0x1f141634b118d56 0x14ec0d7858e8f8b 0x2c4e4fa8562835f 0x2c5611e812f0341)))) (q (q (q (w 0x5a4485898f1459 0x2c662d381cc962f 0x28b64c589071459 0x23ec58dc6e70741) (w 0x2bda58ec25904b6 0x10d257bc3610db6 0x298c43b4b1f8f02 0xf6c38783771643)) (q (w 0x1bdc591c1090b4e 0x1c3a593c355164b 0x2a6c1be4b299642 0x10d254dc2650672) (w 0x1d5c3fa8b2b8822 0x2cb61aa83770fa2 0x25e2597c5a70e1d 0xf6c1e689c50e6a))) (q (q (w 0x2cce36986ee9663 0xdda59ac5cf1551 0x23c0cc4b3794ee 0x1bdc43b870e9673) (w 0x1c3a59dc7d30eb2 0x8643074b3d8dee 0x2d06047819e967f 0x21c25a1c6f70e19)) (q (w 0x1c3c1c78b459402 0x28a25a3c6f70822 0x10441c74b498dee 0x1f6e3af87db1697) (w 0x2c7e2088b1f071d 0x10d45a6ca5710e5 0x2d4609681a0969f 0x17fa5a9c4d70d05))))) (q (q (q (q (w 0x81427d858d8b1a 0x1f6c3f94b55841a 0x11cc32147db9556 0x2d663ae887c96af) (w 0xf6c2d38b2906e9 0x2d762f3856096b7 0x2b6a5afc6ab06ed 0x1d643ad8885105a)) (q (w 0x179c1c787df0fc6 0x21ac4144adb8822 0x2d8e2b0888516c3 0x2b6c35386ab152e) (w 0x2d643864adb8bce 0x21ac3ef4b598fca 0x1cb41c787df910a 0x2d9e434874896cb))) (q (q (w 0x1a0a5b4c0070f82 0x2dae31e864305f2 0x1a0c17982f9057d 0xfac1fe82d896db) (w 0x1c5b3881087d7 0x283430443fd8952 0x1d5c439870e941b 0x2dbe505870e96cf)) (q (w 0xd541ba4b718c26 0x2dd6439870c96e7 0xe125bbc8691021 0x20c15f4b7986c2) (w 0x6b42df858e96f7 0x2dfe33e863c96fb 0xb625c0c355071d 0x1cb21f6c3ed0802)))) (q (q (q (w 0xee42144b8394b6 0x1d4a1dcc20d040e 0xbcc5a947538eaa 0x9e431f82bf0c86) (w 0x109417a82d88eab 0xd841c483850706 0x2224538860896a7 0x2e1e4ff8870970b)) (q (w 0x1f8c416c8451059 0x2b260938ac89713 0x27c25c5c36705b1 0x2214306870f085e) (w 0x1d7c3ac883b10e2 0x149c2b088251052 0x68a3afc59f0dee 0x1bdc38540e181c2))) (q (q (w 0x20962088b808347 0x1512414c6cf0ddd 0x1baa5c6c5a1022e 0x2a243e84b8f8daa) (w 0x2e4612f83789513 0x10d2505ca0b0c25 0x18325c9c60d14e6 0x29b43064a6f94de)) (q (w 0x2e5e36886e8972b 0x1132544ca8906ed 0x19cc4b34b99877e 0x2e7653b84349737) (w 0x2dbc3064b9f86ee 0x2e8652c860c96df 0x10ec5d1cb4d0e19 0x2e241c94ba5879e))))))) (q (q (q (q (q (q (w 0x2ea633b870c974f 0x1c325bac75716e9 0x1d743c84bab8d2e 0x113c1fa8a428f23) (w 0x18425d6c22b08a2 0x42c46b4baf8a26 0x2ece53e88769763 0x118c5dac70b0a96)) (q (w 0x2ede31f86430ce2 0x2ee638786a50a89 0x1d643ad88771042 0x1a3e9c7d30fae) (w 0x15123a4c74b0e92 0x21dc3558759103e 0x1d2e3e9870f06ee 0x8223acc6d10c79))) (q (q (w 0x1c40c7481f8356 0x4441e7874a9043 0x131e263870a9777 0xe025dec0f90a95) (w 0x1d743dd4bbf86c2 0x1f963ae87e48f77 0x2ac25e0c1ab03d1 0x1d743ec4ab18222)) (q (w 0x1f665b482c68ebb 0x2efa5b4c6710e15 0x1f4c1bb4bc384fa 0xf3c0888bc58d4e) (w 0x24a44928bbb9776 0x1f063e082c6978f 0x2f263858bb30a89 0x21c42a286a50e15)))) (q (q (q (w 0x20442544bcb9036 0x2f361f182d89023 0xfee1fd83e905b1 0x1c3a5e7cb4d0e29) (w 0x21cc2a18bd18d4a 0x216a5e9c757103a 0x6b42c7485b90ba 0x1f4443a878897ab)) (q (w 0x2f6617a838297af 0x2ec25edc11106f1 0x27c1804bb18222 0x2f7e3538a9697bb) (w 0x18fa5f0c7f70871 0x85446d4be38cfe 0x280c0c74be58442 0x29ac3c44a03872a))) (q (q (w 0x1d143a1800697cf 0x1d1621084488e87 0x15923dbc85d0f6d 0x2fa60a98a11142a) (w 0x149c5ae4beb8a4e 0x2fbe2d0860c97db 0x15925f8c2150c19 0x179c3af4bf3974e)) (q (w 0x15145f3818a8ebf 0x93c1298bda97eb 0x1d5c4398b3c97ef 0x2fee5958bf98fea) (w 0x2ff63ac84630a85 0x11225ffc14f031d 0x1a643044c01846a 0x1e2e435878a8d33))))) (q (q (q (q (w 0x30160c58c038fee 0x2072537c5e714dd 0xd541c9481d94ae 0x3e42c8855694af) (w 0x302632e89d6980f 0x190a34ec69d0c21 0x1aac2b24c0b88fa 0x10ec601818e981b)) (q (w 0x210c2f3860c981f 0x1d6e21d87fb0eb6 0x18fa421c6d50ddd 0x1b443774c118da2) (w 0x305608681909827 0x35a60bc1a903cd 0x1a9c3874c19813e 0x1f444398c1b86ee))) (q (q (w 0x1fd421a47578eae 0x1e4e43687928fa3 0x21ce2b38a590c21 0x24c252cc47d0aa9) (w 0x6a407b4c1d8bce 0x1bdc3884c1f8252 0x21ec3eb8c1a8e23 0x308e53986129843)) (q (w 0x79a612c5d10aad 0x2a1c5c64c27835a 0x67a543c5270b42 0x30ae0478c29845e) (w 0x81a616c2270335 0x2e741ba4c2f81d6 0x30c6339870a973b 0x1c32619c5310add)))) (q (q (q (w 0x20da61ac67707b2 0x2ea379c4a90de6 0x24c0d048378642 0x30e619e8436986f) (w 0x159261dc3370875 0xfbc5e64b899712 0x3d607a853c979b 0xe52533ca6706ed)) (q (w 0x188a61ec4390f02 0x135c31f4c3f8bee 0x2ecc2a14c418c86 0x3116602843a9887) (w 0x311e1ea82130875 0x30da624c6710601 0x59c1cf4c4b844e 0xf6c2d6874a989b))) (q (q (w 0x2ece5d9870e989f 0x19b44cf80f50d99 0x2f3207ac66f0972 0x3146227844b068a) (w 0x288a629c10b11b1 0x151262ac10b0b5a 0x315e2d68bb39766 0x2c406c4c598dee)) (q (w 0x3176343872898b7 0x15aa62fc5ad0a89 0x268a630c5370be2 0x42c62c4c6382ea) (w 0x27cc528854498cb 0xf941fa82d898cf 0x18403183a098d3 0x1a343478ac098d7)))))) (q (q (q (q (q (w 0x31be18f82a298db 0x31ba638c055033d 0x15c41d0839f18d6 0x107c6344c6f82de) (w 0x18aa639c44f08a2 0x31de2e38c758a36 0x286e4a389551435 0x2c7263cc5f70c51)) (q (w 0x1892637cc6f02de 0x2d4263dc5f10b72 0x19cc3864c7d8112 0x3206579854898ff) (w 0x320e0cf80310335 0x2f345218317089d 0xd2c5214c8587de 0xc9a643c44b08a2))) (q (q (w 0x290c1a28c898162 0x321c1f78bcd190a 0x322e20d82d8990b 0xdfa646c1ab0779) (w 0x26ba647c0310066 0x149c4de4c918d0e 0xc645764c93935e 0x325609b855895db)) (q (w 0x325e35986c90701 0x326635986c90709 0x1a64dc4dd0149 0x17c42b647538ea6) (w 0x327e058820c993b 0x1c3a650c0ad01b1 0xb4c2034ca38b5a 0x1b7c1408384880f)))) (q (q (q (w 0xe2418f83a0994b 0x2f641c24ca786c2 0x1ff63ff87fc97b3 0x109c1cd83210419) (w 0x32a618b839a8643 0x140a5a9cca716a5 0x11cc1424cab8166 0x3162656c3850ab2)) (q (w 0x113a62cc10b0a4e 0xe72657c2391486 0x21ac4274cb180be 0x21ae2e18556909f) (w 0x32ce1fb83e705b1 0x278262fc11718bd 0x32a42274cb58cb6 0x149c6334ca9883e))) (q (q (w 0x32de01a855898cf 0x1af435781350342 0x32ee0b3819a9973 0x32f64f183d511cd) (w 0x11ac2548b771005 0x32fe339867516ef 0x124202dc05b106d 0x19ac348449188ba)) (q (w 0x18c623086308cd7 0x11fa29ec45f0a79 0x964152447f88b6 0xa8e12c82a2854b) (w 0x1a0a340c6690d01 0x95c14246838cd2 0xa0e12b8282850b 0xa22143c257050d))))) (q (q (q (q (w 0x1b941c4428984ae 0x1a4636a8b788713 0x2cca41bc6e5171d 0x95c5764b798dc6) (w 0x27f609789fc95db 0xa6a33dc6610cf5 0x94414c429b84a2 0xd7e129835e8533)) (q (w 0x121a235c45308d5 0x1994317448788aa 0x9b6127826c8c5f 0x2b7a137c24f04dd) (w 0x1b745ab4adf82ee 0x2f8e36b8be296af 0x302a626c6e51899 0x1b8464a4c0b8dba))) (q (q (w 0x2db63348b6c992b 0x321a627c117189d 0x198465f4c87846a 0x31b63318c6c997f) (w 0x27da642c2351909 0x1b543aa49f78636 0x31be1c58c6e8eab 0x1a323c24f0c8d)) (q (w 0x1d1c003474f8e9e 0x1e3a680068e8f 0xb1a073c77901cd 0x1efc163474d8f7a) (w 0xb1e3e182c68ef3 0xd7a18ac7c90629 0x203c254435f8f9a 0x1efe40984a88f7b)))) (q (q (q (w 0x12a23e1c8150951 0x206427844a9902e 0x160e418858289e3 0x18ba3e4c8490c5d) (w 0x212c31747cd909a 0x203e43186ac8c5f 0x1ab2409c8670d59 0x21d407346ad90ca)) (q (w 0x160e43a858281cf 0x1dd2407c875101d 0x217418a477590ba 0x13c642e84f0862b) (w 0x1e923c7c8450f1d 0x1ffc3bb47a58ffe 0x1d36436874c8eef 0x1d1a3d5c86f0f55))) (q (q (w 0x21bc3bc474790de 0x1ef643787bc8ef3 0x1df23b2c8690ec9 0x21a43d6477d90d2) (w 0x1ece43487b28f5b 0x202a3ffc8691005 0x21a43e4480390d2 0x201642c88048f93)) (q (w 0xb1a003c859000d 0x21643df42c790b2 0x1d9e41c87668f7f 0x1e9a3ccc8390f31) (w 0x20e441a47a79072 0x1d3e41c874e9017 0x1e6a3e1c8390f85 0x1fc43b6479b8fe2)))))))) (q (q (q (q (q (q (q (w 0x1fc64cf801a8edb 0x6a258c4b10035 0x116c00d445f88be 0x2056480801a88b7) (w 0x6a22ec45d0035 0x12b400d446188c2 0x12de25b801a895b 0x6a40bc92d0035)) (q (w 0x262c00d4819932e 0x20d64ba801a9063 0x6a41cc9a70035 0x257c00d4845931e) (w 0x212e4cd801a9093 0x6a426c8bf0035 0x251c00d48599326 0x6e44e801a90bb))) (q (q (w 0x12ea00cc0190975 0x3c25d48639206 0x5600a84ba801f 0x1fc225dc91b10c5) (w 0x97431847f19236 0x205612688148c63 0x1f32230c25d08c1 0x95431747cd84aa)) (q (w 0x1f2612a87c88c5f 0x206240bc8f3102d 0x241c41848199226 0x20d647f88349063) (w 0x211241cc9231071 0x23ec42448459216 0x212e48b884a9093 0x2162426c8b31099)))) (q (q (q (w 0x23dc42e4859921e 0x6e449801a90bb 0x31ba431c453197d 0xf3c47748658dce) (w 0xd5c3ec4867879a 0x11cc25047d986b2 0x5400c89a290d3 0x116a436c9e7001e)) (q (w 0x1fd2437c16b02c2 0x1f941c848758eae 0x1c7a44ec88b1127 0xe1245fc68105fa) (w 0x240613c88fb86ca 0x240e0928135102d 0x127248dc68712a1 0x5840b5886f08ba))) (q (q (w 0x24b613b838490df 0x251e1e783d511ad 0x116a45fc8bf0e35 0x58440b495f8a6a) (w 0x28644f9416182d6 0xd141a58c8a92eb 0x113a4c5c4510896 0x14a41fe498f883e)) (q (w 0x42c57d43fd8a56 0x2f9c2a549938b42 0x136417c8680932f 0x1afc38e871f0702) (w 0x2c441bb471d8d72 0x1d2a4cdcaef14d6 0xd1416c474b978a 0x52c3a4499f8696))))) (q (q (q (q (w 0x2f162048448934f 0x2c22637c5d303d1 0x14342544b098bc6 0x1b0c2b84c8b8a0e) (w 0x41e0838190997f 0x2df2660c3390875 0x2df638185fb0a6e 0x330e29c817301ed)) (q (w 0x331609381a906ca 0x247c4f3899f1155 0x332611a88a4998f 0x332e0ae80070f05) (w 0x2c24666ca5b0c19 0xe42584c5930bc6 0x33460a58ccf86ba 0x5ec669c421073d))) (q (q (w 0x335e32e89d899ab 0x33662c985e30c19 0x155a66dc0070efd 0x122c24c4cdd827a) (w 0x33862e68a8a99bf 0x338e2fe85fb10d9 0x3c00a80191069 0x339e353838e99cb)) (q (w 0x36a674c28f0725 0x3282675c09d010a 0x1bfc20c4ca180f2 0x33be28b80da99db) (w 0x33c604e8085001e 0x184a679c09f01a1 0x53c4d34cf58a1a 0x2a560bc8a94934f)))) (q (q (q (w 0x285a67bca250f0d 0x211c41d87e5144a 0x33e62cf8612942f 0x1984333870d13d1) (w 0x33f637b8c7e99f7 0xf7a67fc9b7135a 0x60c2a243df8fce 0x340e333870a9a03)) (q (w 0x15b257ac17915e9 0x1bec3874d058bfa 0x33ac65089a29a0f 0x28c63708a309a13) (w 0x268a0d1c6730345 0x318a685c17302f2 0xc243954c6382fa 0x114c2a14d0d860e))) (q (q (w 0xc243974d0f88ae 0x5ec2b84309860e 0xc146738d0c9a23 0xd841c14305860e) (w 0x32262138c8899cf 0x1c52681c6611a05 0xf146834d0d85be 0x336e66d811e9a27)) (q (w 0x3456037810f0321 0x15142a5846507f9 0x3ec2d94d179a1e 0x1efc3a4883301fe) (w 0x1b1438f40fb9022 0x198c3944d19870e 0x1bfc39646638cce 0x346636d8d189a37)))))) (q (q (q (q (q (w 0x17a430884e70e51 0x347601f845a89cf 0x15125ffc06b17fd 0x2062072c0ff01ca) (w 0x347e0078019002a 0x62a686c2e31a19 0x8ac0f54d218f1e 0x347612b8d1c9a47)) (q (w 0x1cb2672c98319c9 0x1bfc3954d258bd2 0x156426a85d89a4f 0x34ae0ea80d69a53) (w 0x1172696c1791031 0x141424f4d2f8032 0x34ce1d1818e9a63 0xcae19583310f89))) (q (q (w 0x6400780151089 0x8a468443319382 0x1b9c631856e9a13 0x4ac5ec8cac9a6b) (w 0x2f6651886e106ca 0x1b9c246817d0ae1 0x34de3fe8434995b 0x10d269cc88b0e59)) (q (w 0x64269dc78b0fee 0x16fc4364c039806 0x1c143914d3d8ba6 0x342c671856c9a7f) (w 0x28945ef83909a83 0x2f7e21c87f31402 0x1b841f8813d19cd 0x351632c89e09a87)))) (q (q (q (w 0x27c25a7cb4f1679 0x1bdc5b74ccd999a 0x2e8e5d184349a8f 0x35262f485e30f85) (w 0x352e2f485e31021 0x18326a6c88b0e5d 0x17f46724a7394e6 0xc945e64d4f8bf6)) (q (w 0x8d46438c8518a2 0x35462cf860c990b 0x1832287c50f0c25 0xe8c3084d538b4e) (w 0x34ba6abc1911aab 0xe42697c489091a 0x11726acc7f31402 0x14c45184d5b8256))) (q (q (w 0x147423884a09abb 0x19dc5e7843a9abf 0x6b40f14bcf87a6 0x12242fe856a9ac3) (w 0x359628b849e9ac7 0x359e267847f0939 0x357a5f0c78b17c1 0x19b43184d5f810a)) (q (w 0x127c01a84968c63 0x2f7e2088bde9ad3 0x15626b5ca010729 0x29b42a24d6d8256) (w 0x210a6b7c60d14db 0x147424c4d718dc6 0x1ca26b9c08508e2 0x1a1c6bac60d14b6))))) (q (q (q (q (w 0x1cfc3764d778dee 0x35ee05680d09af3 0x155a6bec6591379 0x35fe599813d0d7a) (w 0x36062078295071d 0x1d3c4d382970725 0xaf26c1c7c50f82 0x35a6c2c28b0652)) (q (w 0x10ea017c0d9005e 0x43c2a543338666 0xf3c3864d8788d2 0x177425785d69b13) (w 0x8542d38a0e8baf 0x2fbe10d8bee8bbb 0x17e46c5c5150c51 0x81c19180ba9b1b))) (q (q (w 0x203c4414d8f8412 0x297e3998a5e9b23 0x2926c9c08f0341 0xbc401b84db03ba) (w 0x12426cac0d301b2 0x1b4c2ac4d9789f6 0x22409981a09b33 0x57c0b288169b37)) (q (w 0x367e3728a5e9b3b 0x1cba6d0c5c30aa9 0x22243954da39112 0x5a45414da5905a) (w 0x36a601a88169b4f 0x36ae41d89ff0ac5 0x36b61d080550339 0x23526d7c6a50ac5)))) (q (q (q (w 0x36ac3064db18ba2 0x1bdc5b388829b57 0x169c1ed8b4896cf 0xf6c3528b6e9693) (w 0x183441e8a6b18be 0x2040d04db38b3e 0x36de05882049b6b 0x1bb636787350dd9)) (q (w 0x322a0b0c08102c1 0x2c2c2b84db98eda 0x15c40b4dbb82de 0x20f460e860c9b7b) (w 0x1f422f4dbf94d6 0x59404088169b83 0x370e0cd81a102be 0x8bc6e2c165033d))) (q (q (w 0x57c40b4dc780ea 0x5b40cf4dc99b36 0x373660e8d469b97 0x373e0cd80530341) (w 0x2dbc6e8c6a51b55 0x375664c86429ba7 0x20063a1880108d5 0x1c8a505ca0b0e29)) (q (w 0x1bfc5604dd78cfe 0x1cbc39684eb0d16 0x37664ff8a250ac2 0xe0a6edcc1d0c11) (w 0x141406c4ddd8dc2 0xa141bf4ddf8162 0x368e4168da2850b 0x14c42b84de18d0e))))))) (q (q (q (q (q (q (w 0x379609388169bc7 0x379e09f812b102d 0xd843728cb10711 0x37a602f82a29963) (w 0x37ae1f2899f1759 0x15126f6cb830c19 0x1a243944def8222 0x37ce29885529be3)) (q (w 0x11226f5cdeb190d 0x154a6fac235133e 0xf6c5144df788e6 0x1592514c6f70b5a) (w 0x4e46524df993fe 0x379609c8de49bf7 0x17846fec52d1b55 0x343421d4dff8b2a))) (q (q (w 0x1512700c3d31a1b 0x15922bec5790afa 0xd541bb4e0382a6 0x381e20883909c0b) (w 0xddc690cd210fad 0x154c01e85569c13 0x62a706c6d31c17 0x8542d08997932e)) (q (w 0x21c5a84e0f8216 0x384e10a86129c23 0x347270ac59f1a1d 0x34761bf838306ca) (w 0x1fca70bc1090315 0x42c5f54df99bf2 0x42c2d0854a9c33 0x179c2088a189c37)))) (q (q (q (w 0x10cc5d5872a9c3b 0x21843fa888310e2 0x115c1aa83cf101e 0x2eae20886f708b2) (w 0x387e22b84551c05 0x343a5f7c5e717dd 0x2bcc1bb4d0f8b5a 0x4ec23a85549c43)) (q (w 0xf3410d8b2a9c47 0x389629086229657 0x389e09680810331 0x38a62fa85150c45) (w 0x1562640cc8106ed 0x45c1bb4e2b88e6 0x240636f89009c5b 0xa0a717c2310335))) (q (q (w 0x8c40d04e3185f2 0x38d6049819c9c67 0x1c8a71bc3f90e3d 0x20ba71cc6d90ba2) (w 0x11cc32048939126 0x21ae36c886a9c77 0x27fc70f8ac31319 0x13ec2b84e3d9036)) (q (w 0x1b8c2b74e3f8ade 0x2ce61178b389c83 0x390e43087cf06ed 0x1cd4722c6cf1585) (w 0x39262c885489c8f 0x114c22b81171901 0x155c26a85589903 0x34a669485569c97))))) (q (q (q (q (w 0x10d2726c87d1679 0x1b541c14e4f9ab2 0x394e39c86f09ca3 0x15a272ac82d0d59) (w 0x395e22b845502a6 0x396672b85f71319 0x115c1aa86ad105a 0x396e2ef86f708b2)) (q (w 0x116422b83550d59 0x17042aa46ad8dee 0x15ac030856e9cbb 0x39863678a929cbf) (w 0x398e37185311cbd 0x25ca356cafd0d59 0x5e42ba4e659756 0x39a611686249ccf))) (q (q (w 0x18f2735c6f5101d 0xa4456d4e6d88e6 0x39be2f38a9895b7 0x10444d2873512e5) (w 0x1a1c62e872f0dee 0x22044b94e718bce 0xaf410782310652 0x524145838d033e)) (q (w 0x2d8442785690caa 0x11543438e71110a 0xe362f3845908ae 0x2a52715c6dd1c55) (w 0x1b646704e738bbe 0x2eba73ac53119c3 0x4c46124e77843e 0x290c2244c258db2)))) (q (q (q (w 0x39ee1ed83769cf3 0x15d2578c6c315e1 0x5e436186b9091a 0x39fe35d8b569cfb) (w 0x2a524fbc9f701b1 0xd5473d4e818bee 0x371603e8dc49cf7 0x1262741c51b0c45)) (q (w 0x1552742c51b08de 0x8cc3154e8788e6 0x15cc58280149d13 0x3a2e29a8556960b) (w 0x2c12746c23912e5 0x1f40b6848d1d0a 0x3a1617f8682960b 0x38aa747c51b0941))) (q (q (w 0x17e43114e918a6a 0x3a562f88b0e9d27 0xdda74bce210a8d 0xf6c6404e9995de) (w 0x17244d288dd1903 0x127a74dc5910b8e 0x1b0c38d4e9d8126 0x3a8611986229d3f)) (q (w 0x125c371807d0921 0x3a6a751c8430942 0x2624751894506aa 0x12ac75085c109aa) (w 0x26941aa8c809d4b 0x15845288d0e9903 0x251436a8ac3131a 0x26244d288dd1902)))))) (q (q (q (q (q (w 0x17042e385c90c2a 0x177c22b84550b22 0x11bc7514a519d4a 0x12ac4cc8657132a) (w 0x1ce473289a49903 0x25147448d0f8e66 0x2b0a528ca511902 0x54c4494c819a1e)) (q (w 0x263272bc3551cae 0x22f42088e571902 0x3a342ef895d1342 0x1b3c2e386210c56) (w 0x25744d08d0f14a2 0x269472d895c9903 0x170474d89889caf 0x396c72b86209cb7))) (q (q (w 0x22f41aa8d0f1902 0x32064ae89a114a2 0x2a644428b611cb1 0x1ccc39c89a512e6) (w 0x294445e85df0de2 0x2ea61e98ba89caf 0x39662e4822d0c45 0x1fcc5128a131331)) (q (w 0x23741ea8213086a 0x25cc20886f71cb2 0x22f43998739134a 0x25744d08e5714a2) (w 0x42c71e85489cb3 0x17042e4898911ba 0x395c72c86210b22 0x22f464089450daa)))) (q (q (q (w 0x2574229845714a2 0xd547034a519342 0x268271ec1531903 0xbf43414e578de2) (w 0x1afc31f838105fb 0x265413c86ef0d76 0x1b5432d86571256 0x343c4a289991cb3)) (q (w 0x395c399895d14a2 0x1bdc6274a519342 0x343c72c8944989f 0x26644ae8e570e66) (w 0x2946528851b1342 0x387c45e80930719 0x221432d8b611256 0x29444c889991ce2))) (q (q (w 0x1a8a1c6c95d0de2 0x1ab44a248bd90b6 0x1bbc4c486d51c2a 0x29444c8895d16f2) (w 0x1ab61c6898d0dc6 0x26324aec7e51a99 0x2694367838d1526 0x2974397438d8d5a)) (q (w 0xe361c689a08d5b 0x1262528c473092d 0x86c5cf4d0f89ea 0x38562398df29a9b) (w 0x387e29b85fb0add 0x18f272bc5370add 0x38c431e4e598d8e 0x38c635a86c70c86))))) (q (q (q (q (w 0x3a425c8c0f91721 0x1f40cf4e5b824a 0x304a738c16b1ccb 0xe344d08e898dca) (w 0x36b60b58dac9d1b 0xe9274dc23f0335 0x195c4cc4ea38dce 0x2902746ce8d132a)) (q (w 0x3a9e0b38ea58126 0x154a754c0930941 0xe12755c5c30db2 0x672756c1370dc2) (w 0x2cca757c035007a 0x1b7c1c24eb18dca 0x48c1c24eb386c2 0x67a75ac6df04f2))) (q (q (w 0xbdc1414eb78126 0xef60d983bc85ef 0xaea75cc2791d65 0xf3c21a4ebb8116) (w 0x3afe04284989d7b 0xe4a760c1111421 0x644184ec3943a 0x3b164d98015001e)) (q (w 0x3b1e09181331061 0x2c7c5a3860516c9 0xe025a3c4110dee 0x2a9a764c27906c6) (w 0x15e42544aa78682 0x105c5604ecb8996 0x1bdc5074ecd882a 0xfc1414a0f8b3e)))) (q (q (q (w 0x3b461ff88da9d9f 0x35d2655c5171955 0x34fa769c59f0dee 0x1d4a69fc2d907da) (w 0x2f4a76ac1050232 0x644264bd38b3e 0x3b5e466800f002a 0x3a52617c0e9185d)) (q (w 0x5274ac5b70a6e 0xe4276cc5150a36 0x27fc5008153143a 0x3b761d882d89db7) (w 0x38523ecc7d906ed 0x5945734e158dba 0x1bdc1ed8b2e95cf 0x11346468aa6965f))) (q (q (w 0x3b7e36486c10456 0x9b2545c5c11515 0x1d3c3d6815719d2 0x1c52674c7c50f82) (w 0x2bbc1ec837505d2 0xb4c2024ee19412 0x138c24344058592 0x10442f38b129dc7)) (q (w 0x3b9e41288fc9dcb 0x23c43db833b0559 0x20404387e11122 0x23e440a80670726) (w 0x59c0af81650342 0x93c12982510462 0x2d4a040ce2f0292 0x1b9448c824d0daa))))))))) (q (q (q (q (q (q (q (q (w 0x23d45ad88d2849b 0x94c0cd824d044e 0x1494407424d849e 0x179c48486e30ade) (w 0x10443ee8b650bbe 0x94412688f91696 0x1bdc47e825504a6 0x23e41c488f4849b)) (q (w 0x10e45a583cd0812 0x9443fe87e50876 0x23c448491984a6 0x234c48c8847175e) (w 0x6740cd820f044e 0x23447849198bce 0x224619e83391122 0x23f407c819d1232))) (q (q (w 0x9344908e611212 0x66a126c0f90102 0x3e4126890d0466 0x23c43db82ac849b) (w 0x20541c980870fc2 0x9440b3815f11f2 0x19c0a4824f04a6 0x20447e889100a6)) (q (w 0x20477288fc902b 0x1f9444587e3105a 0x20612982510726 0x20448682330341) (w 0x59c0b488f91212 0x3e412688150292 0x93637288428103 0x2dba40ac735171d)))) (q (q (q (w 0x3292448c5a707aa 0x34ec0c549198266 0x32963c78190971f 0x35606c81d901a9) (w 0x766370813f1259 0x24b613b80310575 0x158a69dc24d1239 0x1c40c84a85950a)) (q (w 0x94c1288b4a9dd3 0x3bb636583849dd7 0x2d5a777c7331239 0x1bc448e4ef184f2) (w 0x158a777ceef1de7 0x8c42254ba7974e 0x3bde2988e2a9deb 0x242277cc6c716ad))) (q (q (w 0x1a1c39785e71526 0x2454777890d0db6 0x2d2c3f2888b123a 0x23e4208825304a2) (w 0x1cd448e4eef9a76 0x3bbc47e4efb9de6 0x3bc44884eef9df6 0x1f7c3954ef1920a)) (q (w 0x2eda77ec4111df7 0x3bac47c4eff81f2 0x3c0672988fd1a76 0x104439586871229) (w 0x3c043f2888b0dee 0x34ec47c8e5311fa 0x203a69dceef1242 0x3c0612a82530a4e))))) (q (q (q (q (w 0x3c0e37b85e718b9 0x1afc7564f05922a 0x179c3944ead9666 0x3bc44784f078dee) (w 0x220c32d86571e02 0x210c35d8f05122a 0x242477789210dee 0x34ee69d890d1ae2)) (q (w 0x30da777c59f1445 0x1bdc7804ef1826e 0x2f6629a8bd89e03 0x3b2273cc2311cf1) (w 0x2472784c6df07c6 0xf6c4694d3b9a76 0x94c07c813106f6 0x3c2e69d88f5049e))) (q (q (w 0x23c248ac6591229 0x234c11e8915186e 0x23d41e783db11fa 0x24145778f0b1a76) (w 0x94c715891106ea 0x3c2c69d88f5049e 0x203c292890515de 0x156a478c25304aa)) (q (w 0x247248ac6dd08e6 0x2432785c9051d62 0x155c2e28f059e0a 0x234c445891d0da6) (w 0xe4c07c81090fca 0x3c2c47c815306f2 0x203c29288f11162 0x954127825304a2)))) (q (q (q (w 0x2bbc4828d3b11ea 0x134c31e48d38dee 0x3c2e75888f891e3 0x209447e8e531e09) (w 0x247459986e511f2 0x241446987dd1106 0x234e69d88f504a2 0x1a662f386991e0d)) (q (w 0x234c2cf8883107a 0x3c167808e53121a 0x3bae4698eeb11fa 0x2472773ce531dcd) (w 0x3c043ee4eeb9dd6 0xaf2775c8d31dd6 0x3c144694f01869a 0x21c463f4f05923a))) (q (q (w 0x95412986f710c2 0x34ec47a83cf0a4e 0x9564698f0511fa 0x954469cc131221) (w 0x3bac47c891d0dca 0x3bae049819684ab 0x182267ac59d19e9 0x141424b4f058bce)) (q (w 0x2044584f0d8902 0x93c1298bf706f2 0x23e25fbcd3b11ea 0x3c464128f0f9572) (w 0x9445fb87cf1402 0x1cd447e8d3b11ea 0x248448e86cf1de6 0x28047734ef384aa)))))) (q (q (q (q (q (w 0xefc07c837d0f9e 0x1b9438f855711f2 0x170c53086b90d7a 0x23d412782510e66) (w 0x3bcc48286d91a76 0x248247cc2551242 0x3c42773c25515a2 0x23d412888470fca)) (q (w 0x3bcc48286d91a76 0x9544908ee711fa 0x1a843ed8f0e9e27 0x94c1288f130c22) (w 0x179c77989050db2 0x23f411082551242 0x95647c890d1dce 0x9445a58a790fb9))) (q (q (w 0x34ec47a824f04a6 0x95445880811e16 0x3b9c47e8ef3120a 0x93e3ae88508103) (w 0x18aa129c34318b5 0x12fc2d9425589ea 0x138c3528b5c90a3 0x20448e48b189ce)) (q (w 0x23e61b38c8c8103 0x21925a5caf30a89 0x242262dc6b50d6e 0x1d2a773c08116f2) (w 0x9447884ef38b3e 0x2d0a128cd3b11ea 0x24444908673079e 0x23d412886d10d9e)))) (q (q (q (w 0x21f43e78a011a76 0x19cc46942518eba 0x243437b859f0e16 0x1bc439a87391242) (w 0x241404089090dc6 0x23f43ae887d1dce 0x2fdc482408184a2 0x682040c0811dce)) (q (w 0x14c44354251810e 0x206040891c90d7 0x1f22317c4590c5d 0x11643e647c988b2) (w 0x1f3626e8e8488b3 0x3902469c6d315b1 0x4dc76348f58a62 0x241636e8df691fb))) (q (q (w 0x3b2a484c6e31505 0x1b7c764490d8cc2 0x247600b8bd89223 0x1c72490c6e71b75) (w 0x8544c9471d8d5e 0x2a0e19a8bce9327 0x51a56cc25d1dbd 0x3ad2005c1430016)) (q (w 0x19b456c414386ca 0x127401e8d66828f 0x24f404888aa95b3 0x24f403f89a29687) (w 0x164c2ce84a8979f 0x2fde135837897b3 0x2b82400c0811001 0x3b0a69dc7030b7e))))) (q (q (q (q (w 0x18aa6ddca0113fe 0x28544f94df78a42 0x275c68f4a158316 0x39060a685629a3f) (w 0x3a1603d82a10575 0x3ad600880090289 0x155c6adc13f1ab5 0x12a42cc85429d8f)) (q (w 0x3b2604087531002 0x29ac2d484c70a85 0x1dec08d4ecb9412 0x36d208dc0810e86) (w 0x48c0cd4db58266 0x92c0d04edf82c6 0x7643658a309dcf 0x3c2e2f389c29463))) (q (q (w 0x12dc22d85d90ab5 0xa7c15a4f0f895a 0x5940af88589e23 0x110415981a09e27) (w 0xacc04982bc8567 0x3c4416c42b3826e 0x3c3c25c807b154e 0x96c36583651a52)) (q (w 0xfbc1f983e307e2 0x4dc370837f070a 0xac471943e39462 0x373a158c3e3026e) (w 0x1b2c2ac845b0462 0x95c518838306ca 0x1106370813707c6 0x1102719c685064d)))) (q (q (q (w 0xac61f182b10566 0xace1aa83cf168d 0x46a12ac2550c49 0xf8e0a9815502ae) (w 0x37c2220c5cb0e45 0x297462e4b478d4a 0xcce10e833294bb 0x10441aa8d590865)) (q (w 0xc8c17d8edc9ab3 0x82455681e503ce 0xe3c025815a8647 0x18c2b6415b8722) (w 0x15c2b64df180be 0x11d475f4edd80a6 0x1bf42f587289d7f 0x203640684869e1f))) (q (q (w 0x2042f585ed1581 0x21f43fe84329e23 0x1c961ab87249e2b 0x3c5e45f867f0e35) (w 0x1ace35986c70ab5 0x3c6630884bf0c19 0x1d0a636c08118d9 0x20400347438102)) (q (w 0x1d1e0408746800f 0x1d4a1fec08107f9 0x2043a447538102 0x1d3e040874e8e93) (w 0x1f1a3e2c0810f89 0x2043e047c78102 0x1d36040874c8f83 0xb1a3bcc0810ef1))))))) (q (q (q (q (q (q (w 0x20468b42c78102 0x332e0408cca9a2f 0xcaa560c0811581 0x20407d432b8102) (w 0x336e0408cda81f7 0x360a4d3c081134d 0x2046ec4d838102 0x3b360408ecc9bb3)) (q (w 0x3b523ecc0810fb1 0x2046744ed58102 0x33a609089a28103 0x3c6e03d82a10579) (w 0x268a78ecab912d1 0xa6278fc121025a 0x20ca790c74f0f6a 0x21464288f238f7e))) (q (q (w 0x2e7a792c74f0f89 0x24c15f4f278222 0x34de69b888a9e53 0x1d8603987430ec1) (w 0x3cae1bc8bf704ca 0x3cb6136874f0f5d 0x2f6c79582ab0046 0x17b439742ab8222)) (q (w 0x17842c98d6e9e57 0x3cc62f3872e9e5f 0x2162799c1531429 0x273400c800f002a) (w 0x203c1b7811a9e6b 0x6ec31a80df009a 0x1c2c2b089f30056 0x2d842a285430e1e)))) (q (q (q (w 0x220c4428a6b1412 0x3a3437b8ed31e0e 0x12a231ac5e70a4e 0x86c6a94f378ea6) (w 0x323c1b2884c9aa7 0x3bec5c04f398702 0x3cee14a868f082e 0x14e437381750add)) (q (w 0x3cfe26884989e7b 0x3d0615e8033056d 0x4447a1c10911bd 0xddc0148f2c9e8b) (w 0x9fc3204f2d86ea 0x5663a3815884ff 0x204208dc0df0235 0x2e2a7a3c5e50bc2))) (q (q (w 0x1b941cd839f053a 0x16b408b8c1a9717 0x38b260dca0915de 0x4d42aa4e2d879a) (w 0xc424c4f4988ea 0xe427a5c4750aaa 0x39b27a6c35502a6 0x39b633686690dba)) (q (w 0x32527a7c5e713e1 0x373c1c18d1d0d96 0x121a64ac6e1026e 0x29127a8c8111006) (w 0x6827a9c16500fa 0x2e027aac19f01d2 0x1bdc5094f578522 0x1a1c77d8f4c9eb3))))) (q (q (q (q (w 0x1b8c6094efb8dee 0x3d7633b8ac09eb7 0xe7a7afc1630335 0x3b9a6f4c39d1bd2) (w 0x2acc1bb4ee7826a 0x3d8609a81a09567 0x159a7b1c1531b75 0x1d4c4064f6582a6)) (q (w 0x27ac71c88ea901b 0x3d9e12f863e9c73 0x3da61c986ab1c05 0xb3c31f8ecf0c79) (w 0x203a167c66d0cd2 0x4b40cb4ecf8f92 0x3db60aa85629ed7 0x31c27b7c1250335))) (q (q (w 0xac1f14c7180be 0x1741dc4f718a86 0x3ac22e4f7380c2 0x54c5ef4f75807a) (w 0x159a5efc5e70442 0x30a27bbc5e71c3a 0x11727bcc08f02ce 0x8ec0cc812d0242)) (q (w 0x275c548863e8477 0x19b433482d705aa 0x3dee0b38a409523 0xefc1e683cf1c71) (w 0x124271cc6690cde 0x2442504f7d80c2 0x275c36f8a909eff 0x3e0e1898ac09f03)))) (q (q (q (w 0x1b541b080f50741 0xf2c3e340f58dca 0xdc0f34f858782 0x29dc219403783d2) (w 0x1a3476a890c9f0f 0xddc3868b3d052e 0x28245c0872b152e 0x1fd45008a2515de)) (q (w 0x10441aa84330fe6 0x2eea486c3cf0dee 0x88421c4f898b3e 0x3e3609788ea9f17) (w 0x3e3e35786bf0701 0x304633686691821 0xb3e49d82cf1811 0x34a2604c65713bd))) (q (q (w 0x4dc35e86bf13fa 0x29ac5fe49fd9666 0x3c1c31a888313ae 0x277c34386690a4e) (w 0x1ce44e6859f0cda 0x18d6378873513d6 0x8f40988c37059d 0x27f44aa8b2f11d6)) (q (w 0x18d444189b31412 0x12e454989c11e0e 0x277c343873513d6 0x23343788739139a) (w 0x18d632b89d6859f 0xb3e4ef82cf0da2 0x27f64ef8e6d0c69 0x149c7698d0113e5)))))) (q (q (q (q (q (w 0x2d844fe89b30b3e 0x3c1c441888514d6 0x1a1c39a89eb0bce 0x1bc439c89cd13be) (w 0x3d6c31a42cf859e 0xb3e4ef82cf1382 0x38e44aa81370705 0x86c3fe8435077e)) (q (w 0x309439788eb1116 0x25b435e86bf0822 0xb3c4c18eb11666 0x27042f389df0d0e) (w 0x1ccc4e686cf1526 0x1f43f846358de2 0x66c0cf8c8301d6 0x52447582270412))) (q (q (w 0x2d8453889f317de 0x104439788851112 0x1bbc372896d0852 0x260c16b82d51366) (w 0x17fc4ef8687059e 0x27042f384b9096a 0x1ccc4e686cf1526 0x1cba16bc6350de2)) (q (w 0x104470e8a1d113a 0x2a4225ac5e702a6 0x14f400882a30cae 0x19bc1b080f50d9a) (w 0x277c36784b905aa 0x317207ac6e50cda 0x1d745128bdb0d4e 0x97c2a388231036)))) (q (q (q (w 0x275c3ac8c1108c6 0x3d44aa81110cae 0x1b9459989b30a4e 0x157c2f384b512da) (w 0x19b44ef86870cd2 0xb3c4c182d7119a 0x3d63788733139a 0x1b3c07a8a931381)) (q (w 0xa8e19c893a81eb 0xddc1c880df1e59 0x31fc14b83551eae 0x1bdc1e788251752) (w 0x2824445875d0fca 0xb562088f591106 0x31fc2198f810545 0xf547c68e508547))) (q (q (w 0xb544aa86bf077e 0x27ac4ef86e512da 0x2674167898301ea 0x282416a89550546) (w 0x3d6444588830ffa 0x1b944ef896d0822 0x1bdc1678983133a 0x2092151c0f513d6)) (q (w 0x304c4eb42d78516 0x2d92151c2a31812 0x38747bb8a1d0ca6 0x54c20884b50bce) (w 0x24ec13c8c108973 0xb5414889d712aa 0x222c3f283950cae 0x270420881531426))))) (q (q (q (q (w 0x1b9437189df12da 0x260c4ce86f70dde 0x233407a89eb059e 0x30244eb40f58546) (w 0x31b207ac0f50da2 0x4c40cd42a38b2a 0x14f6539843a859f 0x227231acc030875)) (q (w 0x2a64334ca19143a 0x3172336c41102a6 0x9941ba466f96c6 0x227678a8c7e8fe3) (w 0x23367ac887f0865 0x3d92475c0fd1b05 0x5ec619493b8bce 0x1a3439449558dce))) (q (q (w 0x5c460f468d8bd2 0x349a4b6c53506d2 0x3946654983881a 0x26ce3e38c8a933b) (w 0x27063e0828f0e91 0x183430885951915 0x5340a88752939b 0x1bec1e4870c93af)) (q (w 0x27ae2838ac093bf 0x10ca4fec6f718b9 0x1842539c3d3066a 0x1d943e04a919916) (w 0x88475e476580e6 0x2d962d38bf096c7 0x54c02480471ed1 0x2ff6290862697e3)))) (q (q (q (w 0x3026209840d0f89 0x1552608c5271d95 0x4ec52c4c1f806a 0x2b9e03a8ae694b3) (w 0x143a619c0871ed5 0x4d40ce450f8b46 0x2e0415483749a03 0x1ff43f2875d0866)) (q (w 0x56c00387828553 0x1f9c20b874c82b7 0x8f4167478387c2 0x38b43558b8c859f) (w 0x1d223f3c75d14d6 0x3d44f34d298232 0x279e024876081eb 0x328a0ddc1bb0865))) (q (q (w 0x12142b24e3987aa 0x3caa736c9d70ea6 0x13ac53d4ebd9812 0x16c278ac5ed0ac2) (w 0x15823dfc7bf1066 0xfcc7684ee39dc6 0x16e42e48ce49da3 0x1c8c37a87289e57)) (q (w 0x1bee37d870c9ecb 0x20027b4c4110e55 0x945bb4f77804a 0x3e062b2818d09d2) (w 0x3e027c6c1ab0409 0x151c26289f30afa 0x26027c0c5270a8a 0x3e4633086671b12)))))))) (q (q (q (q (q (q (q (w 0x1fa61f082c70fd1 0xd7a7c9c4831581 0x534400435f8e9e 0xdf27cac45502a2) (w 0x20e27cbc3cb04d2 0x4bc57b4f9980fa 0x1bee1e286fa9f37 0x21821d5c3ab10c1)) (q (w 0x12a27cec6670cca 0x1cbc39684eb0dfa 0x3e86210844a9f3f 0x346a7d1c68b0e5d) (w 0x9843234d1b882a 0x1927d2c26506aa 0xea43964fa7815a 0x20142354fa98dfe))) (q (q (w 0x201626285b11066 0x19ea317c62f10c1 0x1664408467b8996 0x1c0443048338b52) (w 0x131440047018f82 0x2aa430c5450a8e 0xe417b43118622 0x1c9c343862e85ef)) (q (w 0x1c9e360863c8c5f 0xa0a667c155199d 0x3d416c4fab8cfe 0x290e07a8a4285b3) (w 0x2eb25a9c0f516a5 0x3d43aa4bad81ea 0xfb607a83ec8eab 0x2daa1fdc0f507f5)))) (q (q (q (w 0x3d45e64b6b81ea 0x31a607a8c68979b 0x2bb2639c0f518e5 0x3d46434aed81ea) (w 0x32be07a8cae990f 0xfaa659c0f51965 0x3d462843eb81ea 0x3e07a800e98a3)) (q (w 0x267a4c5c0f51315 0x3d400a499f81ea 0x6607a8018802b 0x3212678c0f519e1) (w 0x3d46974c8581ea 0x2c1607a8b049a5f 0x37aa6fac0f51be9 0x3d45534deb81ea))) (q (q (w 0x3b6607a8ed8954f 0xc8a69fc0f51a7d 0x3d473c432381ea 0x3d607a8b8a9cf3) (w 0x5621d5c35b0755 0x20e25c5ce8d01be 0x8e44624fad82be 0x3c42e4faf8462)) (q (w 0x3ece0bb839a9f63 0xf7a7dac40f0f89 0x5442543df8e9a 0x37527dbc00f0032) (w 0x23927dcc2790dbe 0x547d84fbb8456 0x2a9c2244fb18032 0x6440b4fbd9486))))) (q (q (q (q (w 0x2a9c2274fbf801e 0x39e413a82be9f83 0x112c20d8aa69cf3 0x2a9c4c74fc388a2) (w 0x263e7e183e71966 0x22e2552c6af1549 0x3f164a08fc38222 0x15927e3c3cf0e29)) (q (w 0xb742194fc98092 0x1f12796c3751e5a 0x23527e5c3c10796 0x8fc61b4fcd87aa) (w 0x2314088894c9f9f 0x3f4e10e888e9fa3 0x96e12d82570709 0x18a214fc29f0575))) (q (q (w 0x45c45b4fd58a42 0x231a7ebcbb1115e 0x3f6e4a78fd98222 0x1c8c04f80a10d01) (w 0x8cc471468183d6 0x8bc4474fdd844e 0x89c46a4fdf844e 0x3f8e05880d09fc3)) (q (w 0x216256ec16b15b9 0xb627f2c121025a 0x9e45df4fe78356 0x109416c4fe98dbe) (w 0x9e43404feb884e 0xffc1c1837f0d8a 0x4645c546818db6 0x3fb6289889a9717)))) (q (q (q (w 0x249c46a8f9b1249 0x314e62988b89fdf 0x3752191c1a90645 0x134c24d4dd584f2) (w 0x49c09c884c9fe3 0x1be42c14ff3915e 0x3fd6049849c8b07 0xdd27fbc02d10c1)) (q (w 0x3efa7fcc3cb04d2 0x106c16c4fbf802a 0x275c27184a88837 0x43c3088cd91e32) (w 0x138e22a85e70306 0x9c405186c5155d 0xdfc0f583830d02 0x822138c83f0db6))) (q (q (w 0x3ef2340c20b00b2 0x290c3404aaf8356 0x2abc0f34681955e 0x136c1a680a29f7b) (w 0x290c7de81e30892 0xa847d944db955e 0x1cdc11c898e9f67 0x3c2455382be9f7b)) (q (w 0x57c1914f0984f2 0x11441a38a428647 0x2a9c65744519dea 0x106a657c3f707ce) (w 0x373c6e4441b883e 0xc3c14c4dc98336 0x5c40bb88589deb 0x3fc08787529ff7)))))) (q (q (q (q (q (w 0x3ffe345872a9ffb 0x2be2191c0170645 0xba41ba4af9884e 0x3fac40f82d8a003) (w 0x400e7ca8560903f 0x3a1478d842515d9 0xb94136442595ba 0x2e0477a872e95bb)) (q (w 0x3bd62f98ed69d0b 0x247a78dc12f1f9d 0x1a4612b88f70d22 0x40160bb81711345) (w 0x401e476810b119d 0x102804c4630935 0x4036320900b8f9a 0x403e471810b1189))) (q (q (w 0x29c44f984e30ac1 0xf7a271c527105a 0x13143df42eb85d6 0x2fbc2d08a6c87bf) (w 0xf5462b4a6d8a4e 0x3a41cd4c578dee 0xadc15d8319179e 0x9e475c82a7125a)) (q (w 0x27647f483eb053a 0x2542496c91f13da 0x9d45f1501198ba 0x57c0b289a2a027) (w 0x20fc56784daa02b 0x16e443644db87e2 0x146428f886c907f 0x151c5f38a10959f)))) (q (q (q (w 0x366c80a4be78a4e 0x405e75288cf0466 0x1efa80cc5f910d9 0x60480b47bf88ca) (w 0x401c1098bf4a02f 0x27ca80dc8cf11da 0x54c80ec5e71c3a 0x408619e88aaa03f)) (q (w 0x22aa811c21f1155 0x20b47c0502581b2 0x1f743f18a6b0f1e 0x40a633f82d8a04f) (w 0x244464b8be305b1 0xaec15f831707d6 0x40b613c80932057 0x40be0a4820f1b55))) (q (q (w 0x40c61098411171d 0x116c16c8bcf053d 0x190c5f18365007a 0x24441bf8c970702) (w 0xa7e13c891f054e 0x2122488c2410891 0x5945204be382be 0x1ec41c503380f6)) (q (w 0x57c40c5035810e 0x40e623f84a0a06f 0xc5c56c80630549 0x24c79482bb070a) (w 0x2b6636a86ef0d7e 0x359c25584f32071 0x217e3fe885ea073 0x40aa81dc7170c7d))))) (q (q (q (q (w 0xaea815c2791602 0x1f741c8503d8516 0x42c1098be6a07f 0x410e5f08a10a083) (w 0x2af65128abd0721 0x21ca822ced90c45 0x21ce2f285070906 0xbf2823c59f17e9)) (q (w 0x190c824c63f08de 0x1b5437786bb1f1e 0x19d47ae504b84f2 0x179c2d08b929ebb) (w 0x22ec2088217118a 0x24041df83f31fe6 0x22e44268f39111a 0x40c44bd4f3984f2))) (q (q (w 0x49c1df83f311c6 0xd94480838101f2 0x9e44b2885902a6 0x3754480845a90b3) (w 0x49c46c4dd584b6 0x6a7f9d01f1092 0x87c768888f1592 0x57c42e4ed1842a)) (q (w 0x40f612f903ca063 0x41362dc85c90031 0x25040a9901d1285 0x31f47aa885ca09f) (w 0xc3c3955051847e 0x41560d6886ca0a7 0x63a82bc04f0729 0xcbc21c505997c2)))) (q (q (q (w 0x41760a98974a0b7 0x20fa734c5cb1cd1 0x8445fa483f8b92 0x16dc2e38fb0a0bf) (w 0x418e1358a80a0c3 0x12427d6c1651f59 0x419624e84a109e6 0x3d32833c6971b11)) (q (w 0x20e2834c153204e 0x11dc320506b80c2 0x6a44d1506d84f6 0x41c628d886ca0df) (w 0x3cb63fe875d1e59 0x9ec23b900b20d9 0x1e3c57e8f80a017 0x3e063e787d713fe))) (q (q (w 0x1b1c5b5507393f6 0x41de3c4818ca0eb 0x41e601680231336 0x41ca07acfeb01e9) (w 0x41144d1507382a6 0x8cc09681d1035a 0x1aec32140eb81d6 0x9ec23b90458d5e)) (q (w 0x2f8e0b28be2a0f7 0x179c59e8b8713e5 0x312c46c4b878b3e 0x41fe08b8a6ca0fb) (w 0xd545c68af31c59 0x420e7c08376a103 0xaec842c3170549 0x110c3405087857e))))))) (q (q (q (q (q (q (w 0x1a245604681868e 0x110c55781e8a113 0x1664560508b868e 0x3fb4543508d8b52) (w 0x67c54e820f045e 0x1a244064a9d8126 0x3c1c34a8bc89fdb 0x18242cf85270dee)) (q (w 0x206c5358a25107a 0x179c2cf85270a8a 0x87c2898612a11f 0x168410a8b94a123) (w 0x289c7374b95971a 0x3b8c3045093967a 0x18d619e86349dc7 0x38b2543c219150d))) (q (q (w 0x444839509595de 0x425e2f38c66a0e7 0x96415b509982a6 0x120c79b509b84ae) (w 0x42543ee509d890a 0x48421289a2a12b 0x59c1138eeb1866 0x21840168546884b)) (q (w 0x21865778a6b06f2 0x8f47758c3319d1 0x16fc051908a99d3 0x2a7c28085ff095e) (w 0xd3421f8681155e 0x30cc1fc8e79068e 0x247c2af8ce9047a 0x88c19e84388a03)))) (q (q (q (w 0xc2ce8b768d03 0x29ac43085470a8a 0x6943c987a8955f 0xf2c1e0826d0b26) (w 0x1514001815501ce 0x29ac430837706f2 0x149c840835515de 0x1e4e05980d8834b)) (q (w 0x38b42a387bf0a89 0x27823dfcaef14d6 0xb44024c338cae 0x38b41bc85470a8a) (w 0xe443ee8aef14d6 0x28a674c3550a4e 0x188c0f4851b05e2 0x172c075812d1c4a))) (q (q (w 0xf3412f88ed0572 0xd5474b8a81077e 0x418a051c2330126 0x224c4f942b988d2) (w 0x88c53a86809127 0x18b414a870094eb 0x20f41c78ff91dc6 0x29ac3f2875d13fe)) (q (w 0x1c061aa88231036 0x3a1253ac51314e9 0x28945f6872f0ca6 0x1d1c41287b113fe) (w 0x208c40d826b0fca 0x104429385471502 0x1ec680e815502ae 0x2a42380c7010a89))))) (q (q (q (q (w 0xf2c21787c71e5e 0x179c4e74e858a4e 0x63274bc9850e6e 0x5443c488271f92) (w 0x9b43d587629dc7 0x63410e802300e6 0xc40247638316 0x29ac43085470a8a)) (q (w 0x2f6c1e587630f12 0x4447c0852706ee 0x401482a82088ec7 0x11bc23b84091956) (w 0x94c24d8a130cd6 0x1204455852113c2 0x6342b2821d00ce 0x1e444ff8a250316))) (q (q (w 0x1eae11688231036 0x20162a383df0a89 0x207c33f834917b9 0x22ac5a1852104a6) (w 0x2f76116891f054e 0x2f74290825307d9 0x64410e88ab1686 0x247c153825f0046)) (q (w 0x202c75e4253845a 0x16c61ef85b10d12 0x16c434483cb1565 0x22242a384c507be) (w 0x209c416821314d6 0x27cc6338a151f02 0x30522d8c1110a4e 0x13141ef8b770426)))) (q (q (q (w 0xf7c24189e087bf 0x151c2a284c51eee 0x27fc3c78afd0ac2 0x268429387cf0fae) (w 0x31744f043df8222 0xcb4440480b8dfa 0x4441108a149567 0x22ac1a6874497bb)) (q (w 0x2dda3a2c20f043e 0x62430880250a0e 0x3ea417287829d7b 0x25bc8398a191562) (w 0x22242a38ebd0e8a 0x1e443ae8a6b1076 0x20bc41389ff105a 0x319c4f9859d0b26))) (q (q (w 0x1c245ee898507f2 0x2e5447681111342 0x120469847838a4e 0x6445f6861100ce) (w 0x29ac3c889ff107a 0x3dda50cc8231036 0x18425eec151029a 0x27fc42385611e1a)) (q (w 0x2f740c887870f22 0x34c623189a10a4e 0x17ac20887bf207d 0x1efe1aa85270bda) (w 0x3af62db85c710d9 0x2fce14b848517e5 0x3c3683f822711d9 0x3f027bbc40b1f69)))))) (q (q (q (q (q (w 0x11441fb83e71486 0x104467444518462 0x2d2c7164ce98bd6 0x16442e588ed022e) (w 0x38b67868eea9697 0x11aa786d07f11d9 0x266c83c87ff8ffe 0x16ac3c4837d1022)) (q (w 0x149c80d818b1f02 0xf3408881811342 0xdf27dac8ed0426 0x2bbc535899b1fee) (w 0x3f2621d87f51f83 0x19f423787270e35 0x167469847278dae 0x1d744fd4d318a8e))) (q (q (w 0x27cc449842f105e 0x54c1aa81111e66 0x1c7c35a858e9fef 0x406e38183f9035a) (w 0x2bbc76683d713f5 0x2fd43c484c509d2 0x3b045f38beb140e 0x15dc80d88ed0422)) (q (w 0x22ac28d851510da 0x26842938bfd0c4e 0x8e42ef81530222 0x10245cc4627939e) (w 0x22ac7a689fb069a 0x208c10887e50eba 0x172c5fa854511da 0x149c11c86270b22)))) (q (q (q (w 0x189e0a989cf0222 0x1fa61d482e50fd1 0x29ac41e85130c15 0x22ac4768b8d0b42) (w 0x83c29382350456 0x2e662f3891f131e 0x3c425f3c091057d 0x3b0620983350b56)) (q (w 0x2eba3dfc7bf19d1 0x59441a501b8446 0xb5c15d503f82be 0x2a04411825f0fca) (w 0x104c74242d78a8e 0x11663a984589503 0x12a2831c6cf1571 0x11944048bd90e02))) (q (q (w 0x1ec43a387530e92 0x10442f385270572 0x1c0680e815502ae 0x3b02404c7870315) (w 0x2e3c6228bf50e4a 0x84c1e685271f02 0x20b44448f0e971f 0x3e92760c9f30b62)) (q (w 0x55c5f94fa584c6 0x1f941d58fa497e7 0x2e321d5c8231036 0x11641d5507995fa) (w 0x1d741bb837904c6 0x3fb21d5c3551046 0x87c4104459809a 0x3fb610f8ee89043))))) (q (q (q (q (w 0x2ebe10f8baf0746 0x3364035850701f5 0x63c6d5861119ea 0x20bc3c8810f0a4e) (w 0x179c4f989ff1076 0x420631b854699b3 0x209c3ae8a6b1562 0x149c0a989f3105e)) (q (w 0x1dbc053508b8222 0x2abc17284f10ef2 0x209c41585931562 0x181c1d482950ca2) (w 0x27cc6338f81043e 0x41cc5f98ba71126 0x149c1aa81531e66 0xa0a053c1110bce))) (q (q (w 0x40fc54e44f185ea 0x40b483d8a3b1286 0x25f432d89290de2 0x25fc47f88bb0cae) (w 0x25fa303c82915a2 0x25fa449cad10cb6 0x2e9a51dcad10cae 0x149c1aa80a70c9e)) (q (w 0x622053c5e702a6 0x24403f80f91da2 0x9e4815838500ce 0x20bc3c880a71286) (w 0x41ec4bd85e713e6 0x24a451d897d1492 0x256c30381531126 0x1b941c68ad112fe)))) (q (q (q (w 0x29e36788290d7e 0x29e0538ad11301 0x2e9a05ac0b505b1 0x3e820c4c157051e) (w 0x2247b546078462 0x28ee10c8d6e9127 0x1b5c31e8fab0c85 0x2abe05389e0953b)) (q (w 0x190a768c07d1345 0x3efa7b5c4770502 0x2c027d0c5bf0ba6 0x22ce4598b018126) (w 0x233a7d5c83d0c11 0x196c49e891f08a2 0x34fa228c0a7155e 0x182447686710b22))) (q (q (w 0x216c41d8b8d0d46 0x209c41589ff14d6 0x2a1c476482b923e 0x20ac2b181490a02) (w 0xd041a388ab0a26 0x149c73c8329069a 0x1b5c39b89cf123e 0x2764049902d12ae)) (q (w 0x1a1c32d8657127a 0x233c48f84511d2e 0x32a2280caaf014e 0x377a415c23102ce) (w 0x20f44558609011e 0x2e346b78a6b0432 0x110c22289cf0b42 0x45c22887371d2e)))))))))) (q (q (q (q (q (q (w 0x247c47689571966 0xfe40538527119e 0x189a228c50107e6 0x263a280c9e50bce) (w 0x189e4b78b9914a6 0x83c79985e714a5 0x422c3a2896e931f 0x1cdc4e78783142a)) (q (w 0x1c7a3c1c11113ca 0x209c32586d71cd6 0x27cc5d389d90b22 0x54c1aa908b18ce) (w 0x247c31381110a4e 0x25ba313c451014e 0x179c28089cf1f7a 0x29c48f84510c4e))) (q (q (w 0x189e32b89d88a03 0x2b144ab829f853e 0x29c32d893d0a02 0x2a1e32d8aae8a03) (w 0x1d146b78a191a61 0x1e0c32b815312de 0x255c0888a87127a 0x273c74b84510a4e)) (q (w 0x29c55785010e6e 0x196c14f893c8a03 0x29c55785010db6 0x2e644c7896e853f) (w 0x32bc52189cf089e 0xfe42288bb107ee 0x247c55383f312ae 0x2a1c49e83e7014e)))) (q (q (q (w 0x273a280c0a7053e 0x140439b8e97172a 0xfe41f988ed12ae 0x11440538527053e) (w 0x2ac456e89fa853f 0x2dfa280c7a908a3 0xa7c4c246db88de 0x3e7c5ae40a7814e)) (q (w 0x1d4c3e789ff144a 0xd5429382b906f2 0x179c208897502aa 0xae60448ed0853f) (w 0x35ba3a2c8f905b1 0x27223c1c1110442 0x2c324c7c9c70cb2 0x2c7c21a8a1990fe))) (q (q (w 0x84c4714a878822 0x2b761138cba955f 0x274a5bfcdbf0a89 0x196c4e44b958cb6) (w 0x32a632b89369733 0x1842657c6571269 0x4844254d318a12 0x34fe0cd8c831ce2)) (q (w 0x3e5a6dfc65d1729 0x1a2c8444ddf8eba 0x211c6ef8c089cd7 0x322c34486111102) (w 0x1e0c4eb874f17b2 0x5340a885271e5e 0x2a026efc221142a 0x20f47c5843b081a))))) (q (q (q (q (w 0x151c4118a6b0ffa 0x8842938ddf08d2 0x2a06654893488d3 0xa7e2518637053d) (w 0x29d40a48b391129 0x249c2088637a03a 0x39c66df8a809bbf 0x10ec229899b0fe9)) (q (w 0x1c148144e799f92 0x5440a68e789d2f 0x1d12768c527188a 0x1d16391867f1fd6) (w 0x3e7e33e85d30e35 0x209a7dec65b1191 0x16c42b1857b01ce 0x39e1ac814d18ce))) (q (q (w 0x15ee1ac814d2105 0x1d3c2b18c091b45 0x41408c85271716 0x16c62f381111d1a) (w 0xa3439787df1049 0x377a6d1cfcb0d16 0x2ba26efc8b51d12 0x40a67ab8fc98fbe)) (q (w 0x2bbc6938fa506e9 0x19ec45e462f8c5e 0x35bc42b8c8b1082 0x1d343e38e851e5e) (w 0x1c242938413085e 0xf041e58e8d0bce 0x196c4b4442f814e 0x15123a6ce890cf7)))) (q (q (q (w 0xeac34487c717b2 0x1cbc1e583c1051a 0x220c21988250cc6 0x55443087f50fba) (w 0x104480e81892052 0x149c19c874d06aa 0x3a342f38633014e 0x6445ee85468e9b)) (q (w 0x285429387871036 0x2c341e58b9e90af 0x10ba586ca251bb2 0x3a341e5842d2112) (w 0x10b60538413081a 0xcd441e87c71521 0x104c2168ed11f82 0x53442b8b0d081a))) (q (q (w 0x3cbc50a859d02a2 0x29c29382210f06 0x2ba2216ce8d0bce 0x55c43089371106) (w 0xd54208901d02aa 0x149c3a68e89124e 0x3a3405385e70c66 0x1c2429380e6885f)) (q (w 0x40a44e440e7814e 0x29c74489650822 0xeac402474d9266 0x1f742198f57079a) (w 0x5540ab88610fea 0x25941aa841119d2 0x1d342f685eb1d12 0x24cc4c889cb0672)))))) (q (q (q (q (q (w 0x29c3848527085e 0x16c21d5c7330c66 0x4643a78fcb0d16 0x368c1e58e8d020a) (w 0x3a3408281190e9e 0x6244b4442f8bce 0x198a2d8c5e70cb6 0x10bc33386651b22)) (q (w 0x29c293836f0b62 0x2ba422c436f8bce 0x28945ae89f30e5e 0xdbc21987f313fe) (w 0x3a3408281190a4e 0x3a2405383390bce 0x10be343896886df 0x29c1b784110cf5))) (q (q (w 0x29c2f38ddf1d12 0xdbe1d5811101f2 0xab405480bd0871 0x28043db83150fe6) (w 0x1a2c14688250fc2 0x1d3c3a48fcb0ee2 0x2722054c4110672 0x2a205ec96517e6)) (q (w 0x289431740a986e2 0x10cc3f987f51402 0x17b405e874f0152 0x25941aa84110e9a) (w 0x24cc4e583391d12 0x4640828e8d06de 0x18cc37887330756 0x2a605385271ce2)))) (q (q (q (w 0x2542035c06b031d 0x196c14d40bd8cb6 0x1ed460482e5055a 0x10e421d874f0826) (w 0x1fec3dc8151030a 0x2f7c07f810f19b2 0xce4384822109c6 0x286a0c2c5e7014e)) (q (w 0x3634830862518ee 0xdbe55c89408537 0x2a41b8c0bd1249 0xeae26988be8153) (w 0xfb438f8e970e41 0xeae1d5871a88b3 0x3fac16c83671899 0x18be1978fca8b63))) (q (q (w 0x137a3a6c41120b9 0x11bc2e9851d0142 0x88c54744df8cfa 0x1e0e50c8b9e8ee3) (w 0x2a43daccb51279 0x10447c383768f6f 0xd840ec47b986aa 0x1f863718a5e83b3)) (q (w 0x2f8a42bc3611231 0x924712491982ce 0x286e36f8f6a9433 0xff2547c6d71f3d) (w 0x114c40043fd88ae 0x56674681589003 0x203208dce8d0235 0x4445c5480d88aa))))) (q (q (q (w 0x2c36524904a9523 0x11625c5c08b2015 0x96c5a944598dae 0x2f8e3708ec697bb) (w 0x3d42229c45316ed 0x1b7c6ea4b7788aa 0x36463308f5c99d3 0x3cba6d1c4552139)) (q (w 0xffc1384dd58a5a 0x1d1636b874484e3 0x306a6ecc3fd1d91 0x4841914c1b87b6) (w 0x136e11584da8647 0x125a3a2c3ed0e89 0x4bc5524ddf8902 0x415c5bb4e7187fe))) (q (q (w 0x11943c385eb1402 0x41045088f3309d2 0x54c20882131c32 0x54c80e898e9c33) (w 0x274c70c88e6931f 0x177c4ba4e1993ba 0x54c05384111cd2 0x177c7ea888e9d0b)) (q (w 0x27cc107821d0426 0x1f8c3c7882d1422 0x3a1470c8291072a 0x29c208898f0e66) (w 0x98f82a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,954862087519273109),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(23,7674638256168252850309),(27,8117414157133615939717),(45,113260906021007),(53,10330361346455935041543),(64,28317776298909169624835092882556359134184931999748),(81,1551071083543023641128912832013999790091707681075420897300),(83,139094060081216),(84,9335173996571569872981),(90,837764099563708551),(94,12080021545),(106,62870636581021727692275848),(112,1270046982634954773),(114,12544200348019135275027),(115,2821188563954995596705200462453725100207407123),(117,74961702850825617472168085),(122,9187302802008508219542),(125,168797668150216573936684183442075429158916),(131,10330320812410021150725),(141,15717068780757343856017412),(161,1031423831812808851),(163,77379628146444925622624413),(172,1992356458997280194564),(173,51509329287318229683920247373133037572),(176,55314555042511816999641128),(194,5131712102331862359842771100180501),(196,28412966863738020437499911),(209,208915598712924),(210,4649841502959057529392961616838444913766072326),(215,9224371956933029240979),(221,96716463925149483609071637),(236,959367338091946117),(285,492749102924242514252317917318),(294,16711606453),(295,2941237),(296,761196308224704645),(297,1716584345501717937447008109260734958851936310186364534789),(298,1153045214430617760),(301,134152566628500),(310,10773348923201055662084),(311,10773348927599370608644),(312,76472675473262179528188052),(319,1062975419295572101),(321,810742502202318980),(322,68915708509051679579209860),(323,1026919682362613892),(324,1026919682631049348),(332,10847144907794660253702),(333,9445872500152154193972),(335,9683574666993773073546776047430047786032471113734),(337,2535576054278599099717986134999084),(338,100067236438150),(340,1072075721353374567144484126761),(341,3434430467545675139617442544597636995849723910),(344,8265100717857529208985),(345,4612122903329062166566),(348,136349710696585),(355,1806001728584532012),(359,959372834039341206),(362,4612149925477253308469),(363,3428063968400517164201328838615060),(364,102266259734690),(373,269902967459890680502558244892),(379,98967322140813),(382,138554371571901),(386,1720545485649223727),(388,210013029539887),(390,1396146124410445839),(392,1216014784571498502),(394,128452426897000134244352014),(400,999899734335553686),(401,8191345248616529993875),(405,14905446628855839596585),(408,981902380337037398),(409,11806208974138261053457),(431,163425616602537183589726994436),(439,1121530459713880116),(440,12080971828),(441,1866130252360779871084523250941964),(447,103366241058964),(452,1121500773102297238),(454,1491011),(461,104465886920854),(465,2892057),(469,77380587633871626778149073),(471,155039394127890),(476,67102467358087024095707278),(478,9224227824150620029075),(495,1894350075469960122598777906842322603751001983986604064774),(497,215421516141055859897210675204),(501,1139514621721690274),(502,1139514621251829917),(509,851279847053607069),(510,32039670540121858879045636),(514,1135012671898681519),(515,9298023808193663434908),(525,869299743725289634),(530,1116993324244508825),(534,5131712103238925668452862592753684),(535,12214722614),(544,76473782561670216627486877),(552,6247705145133938837241673724141572),(553,32040223973969267557703684),(556,77380587539282836839481501),(557,887298196832829572),(558,896305396087570564),(559,950348591616016516),(560,124804368744580),(564,1182076985717155296462739432356236789824036884),(565,1459221259950268420),(575,1026937276964839556),(579,1468229558850871302),(584,117661570228358),(596,15053020595190753755202),(598,923326993851793540),(600,932334193106534532),(602,4058720593213074628633),(603,986377388634980484),(604,36876037964422370969444377),(605,119860593524899),(611,14020088513049064480837),(615,13758939272),(621,7121258456904046452884),(623,1139536613564719249),(625,1062184593820167800035664404501),(627,14094897806459651350560),(632,851279296895164548),(640,7870337527507329603326250598998020),(647,12987070831176427241489),(670,29319919527907518755242016),(682,120960574849172),(686,1130537661654278292),(694,122060220711062),(697,123709488226454),(701,17614299400537759427581279822292353043),(702,1531276106215890964),(704,968378385771675798),(705,126035128804232467466305562),(710,1008928926440472731),(728,9187302803108221173913),(747,1135030266232471708),(750,37783433354953239218593817),(771,1153027620096893081),(787,16644866151),(791,14905446628856040955953),(792,1868003),(794,19647258322155502548688904),(795,228695175058326844084492485276017403289640),(800,129757741613220),(803,3456759802112509794809503356636015011421011972),(817,25636462686),(820,14130629346659406372886),(821,1958062),(822,4612109404625479065625),(823,4501469476429635403846),(828,37783433323428041827393568),(829,12214255657),(832,1441205211435089937),(833,138554371571884),(838,1720442134777831503),(840,100616253898804),(844,14094897808108918898775),(846,12987007780782785044512),(854,4058720597062372016160),(857,1022438075987951764),(877,1139544861513105613),(886,139104933036225),(888,2097401),(889,12950091770787864870978),(893,1711436585125814331),(896,1182076985717013314641638093337423558260097044),(904,1711436585126035516),(910,9445872512250003554485),(912,1153060608667254972),(914,11363577188362718978073),(915,1153060608197492941),(929,1751936540138848260),(930,626473226191728011716364353693),(931,1769950938648330244),(932,1787965337157812228),(933,4612100396326377136148),(934,3468379745758583644185),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,76171514145718916993065096),(939,15385147558008749203476),(940,1121526064957112516),(941,29319845718413225780183072),(942,3547445),(943,4612122915425703477313),(944,19948751844240868136501252),(945,6227534774450568299419228198452185511127334798187191391666182),(946,2150079032935904588249800676261892),(947,3318025),(950,3350797),(952,29319919473864323226796049),(954,3481873),(955,3547409),(956,1769972931565568044),(958,3252501),(960,2629943),(961,794785917376331066018887893012),(962,3514653),(965,3449113),(967,3514649),(968,3547417),(969,7674777876553801015432),(972,3318043),(973,3350811),(975,3416349),(977,16980549716),(978,3547421),(979,3318049),(981,2090509514293225451864261232324911216750975739082385309716),(982,3252517),(984,1126319677704355523350017616774119525661868052),(985,3252519),(986,2031784),(987,1139509673046237269),(988,2398346975800010866708),(989,3547433),(990,14499618272979467206722),(991,1382790497985136106442319331859669843305480212),(992,1783483730447679532),(993,14942340130748496445506),(994,1819512527466643500),(995,1842030525603495980),(996,218259904036963),(998,16913375373),(1000,1873533183275270176),(1001,11400650838089163833364),(1004,51177427936563469212387987540404125700),(1005,2398324455052759318560),(1007,3137847),(1008,139104932864215),(1010,3547447),(1011,130881604994736979389620253),(1012,307041168638461097597651427356),(1016,11363649245956354228265),(1022,3547457),(1023,1787984032748314628),(1024,3689691126247949647876),(1025,3252551),(1026,462804624196584106184806590227570263031828),(1028,1855500640340590612),(1029,210023364673627),(1030,3763487110841554223108),(1031,1878068121400131634),(1032,14610298737421724516418),(1033,1945622115810689074),(1034,1139547611432755381),(1035,756685010740740136),(1036,1026900988382969956),(1038,2793793),(1039,549700692219197857197966205078),(1040,10330613552982870114321),(1042,1396151622304178214),(1044,16980582646),(1045,1153027619761283225),(1046,3514711),(1048,954843394345042004),(1049,119688268305299409180672066),(1050,864771401797632064),(1051,140754199961781),(1052,1134987379439861884),(1055,1117016417478754461),(1057,16712122549),(1058,963850593599782998),(1060,819735405523927094),(1061,80273342496870),(1062,684627416702812184),(1063,3449191),(1064,20605184100368234344513846969725632540),(1067,1031424932129742981),(1068,2821376421257933753103927879972346292637196313),(1069,3481969),(1070,810728206269186100),(1071,3023169),(1072,69288037731723697135179020372218626054),(1073,4612176960270029594628),(1074,7933045808234115694745),(1075,1134992872366907445),(1076,125908377272456),(1077,1139534415213011092),(1078,136354073264332),(1079,6752237998240103989380),(1081,3800466176182080241686),(1082,11843372695856515293204),(1087,3137857),(1088,4058707070319363227680),(1096,37783433305411992103944221),(1097,720662262310944901),(1102,37783433323410447493726256),(1112,945892588104166460805685567520),(1113,11342733336),(1118,1914090322020401200),(1119,77380587633871626778149068),(1126,4612149924927296208944),(1129,1121517267924459668),(1141,28317776302989068642130713966038496449290116964356),(1144,9003042556543770403012),(1146,1121518367436087446),(1148,9224227824150620070045),(1149,1098977825887781011),(1150,815235655193903188),(1152,1031423831812767891),(1153,7859069664260307075112),(1154,125908847075538),(1156,1121520016703504534),(1158,309516142797443911269879291952),(1160,7121298999746992775313),(1162,1031445275242807444),(1164,84122774044726),(1165,12080504884),(1166,117110136438931),(1168,968382783818088601),(1174,9150409318808891129956),(1181,12618009843414642122777),(1187,810733703222796349),(1194,122060220833975),(1198,170981440864318),(1199,7859263343234412232836),(1206,117110270566547),(1210,3468379745758382317590),(1217,210014103412795),(1221,77378373745326065200660625),(1223,5132066192775418570974450407383060),(1225,3579051200253008257049),(1227,27808430103891370167156756),(1229,15384967400829514850324),(1230,56494056015493839418056447216622551044),(1231,869296994543485073),(1233,136349240836228),(1235,14647012062339038109700),(1241,262472608100405034161413668908),(1248,17613609726801645310645872814238875652),(1254,1010265462141159845005571407904),(1259,15089828501747556081668),(1263,1711436585125765173),(1267,21460868448531279285133316),(1269,2150175605558518084890695901233196),(1271,12618036870511105556559),(1272,210015110283326),(1273,1540282755446382614),(1274,210013029818430),(1275,4564057206446336809721012212007047),(1276,1265563178176659478),(1277,11363577188362450542617),(1278,210015110357086),(1279,3383639),(1280,3383607),(1281,18740379517029239962648584),(1282,18740379584583234373206036),(1283,25691961310803128658108438),(1284,3416445),(1285,37782916796576829731733536),(1286,37783433354953239219109968),(1287,4612172460519766794272),(1288,10330568524683647590420),(1289,210014909030462),(1290,28412966877236173258014740),(1291,1589822349669490710),(1292,1013431976714248337),(1293,125909249466501),(1294,1540282755446104086),(1295,1396149973036736534),(1296,864796143829500051),(1297,1531274456680013844),(1298,3383679),(1299,3137917),(1300,4612109403525766094877),(1301,6936791011218812985484),(1302,954847243776589908),(1303,1098995421160833157),(1304,117110136447109),(1305,11363464594523139842073),(1306,11363487112521276694553),(1307,11363568183911840456729),(1308,194071185047614),(1309,240188780772708477728842743825),(1310,1157562001754161216),(1311,9445872512251077689564),(1312,123705327009928),(1313,106115691282594),(1314,106113140965512),(1315,990909030104211609),(1316,16980582625),(1317,1121520014353989684),(1318,98964368785460),(1319,176478999003198),(1320,125908377272518),(1321,136350247157824),(1322,2531613),(1323,1396146124611698710),(1324,1031445275242373253),(1325,3137889),(1326,4501469478079372591136),(1327,139104933036257),(1328,140754200477909),(1329,3449141),(1330,689133215487361088),(1331,1400652473018236948),(1332,17181360182),(1333,3416405),(1334,3579060210200840740884),(1335,3579082729299630407712),(1336,3514721),(1337,1441220604597878829),(1338,436900845264027665),(1339,2629941),(1340,1878030185027371028),(1341,210015110414430),(1342,3449173),(1343,1866192158128120523177374324523020),(1344,15302197288),(1345,563000535318634528),(1346,14094852763866106617878),(1347,3468280652822214918176),(1348,1589803657367797780),(1349,1099002018432434381),(1350,210015110414398),(1351,9445872513899338244253),(1352,3136189716049103593478),(1353,16712106199),(1354,14899929223),(1355,1720442134173589559),(1356,1720443783441031223),(1357,30527775292244086355132436),(1358,76473007717332334281031812),(1359,7010469897823791005838),(1360,160950945671151468505186172948),(1361,689132662241525788),(1362,135802303979668),(1363,869296994543542434),(1364,120960574922900),(1365,1441187618577842208),(1366,8191061518541202309262),(1367,8264843959344669401113),(1368,11363577185613537116185),(1369,33248928320056223494045713),(1370,6198795141428650868776),(1371,136905640345652),(1372,16712106167),(1373,136901479596084),(1374,15238406781245875216406),(1375,9297848145814540156980),(1376,262470492037476332793191841836),(1377,140754200461527),(1378,16980549684),(1379,140754200461495),(1380,1098981675319402643),(1381,1098995419684708499),(1382,968383332164452484),(1383,1117016417277452433),(1384,16980582593),(1385,9445872513898734166197),(1386,64078713818876617916153884),(1387,1108020212937572502),(1388,616563056158076652664898486425),(1389,31133418915278655752429609),(1390,100615851286676),(1391,106115154387079),(1392,9445872513898734067869),(1393,1585320400987488288),(1394,1932097572764778528),(1395,707149264069992583),(1396,210013633888318),(1397,1139527817807241364),(1398,105015844151461),(1399,3416373),(1400,1153060607593439420),(1401,2793781),(1402,135254360342663),(1403,1139511323186667668),(1404,100617059377302),(1405,29319845709414273399390228),(1406,3514709),(1407,9297843613625530097688),(1408,11342733465),(1409,1153060607593250925),(1410,1031448024155627655),(1411,8301741982433502462088),(1412,436899197338763296),(1413,116010759012502),(1414,1121522216397611177),(1415,9335052421375286984858),(1416,1531270607113969684),(1417,14094852755069543628822),(1418,869294244422164616),(1419,84122774044758),(1420,703187724824897537175839735820),(1421,968374537145335958),(1422,118208439959606),(1423,2398346975799809458208),(1424,3121461),(1425,37783433305389451108917273),(1426,4612122896731656658969),(1427,4612122897831369613337),(1428,1391681012522254396),(1429,11806353092075787296797),(1430,2398346975800010735636),(1431,1711436584387518493),(1432,77682671352606235182931997),(1433,16712122581),(1434,117111746961556),(1435,1445688469291941908),(1436,84122707067025),(1437,169882935853116),(1438,208915598639164),(1439,106389051217826614903808017),(1440,87971199107217),(1441,136348636086288),(1442,3121463),(1443,210013029818447),(1444,4612122919272450531357),(1445,5132063715993589362929527905755186),(1446,3121473),(1447,4612100385331395133472),(1448,720662262310830213),(1449,74357940741665912989597844),(1450,67707742001203571661652110),(1451,125909249728676),(1452,1400688211777126460),(1453,37783433305389451108974621),(1454,1540284404713799750),(1455,1387154318989631508),(1456,3449175),(1457,96718677692073663508422681),(1458,12987070831177568067609),(1459,210564866080828),(1460,1711498158918287452),(1461,9298258017367942070468),(1462,1135037411916849288),(1463,37783433305411993916112928),(1464,37783433305410893599178784),(1465,1387141674270367780),(1466,1878069772278399036),(1467,32040297760945562395926534),(1468,16711868629),(1469,792726454156796037),(1470,139102919516317),(1471,4340851632354503067912448912916500),(1472,1396149973036736550),(1473,194071990353982),(1474,1724931989905834064),(1475,4612122915425703395350),(1476,1400667318371532822),(1477,1135033011521355909),(1478,12544222866021097578525),(1479,1182075624255238631937928457206652540115140628),(1480,1387199404939059250),(1481,29319919527907518889558048),(1482,15301640233),(1483,140754200477925),(1484,15033172009),(1485,1026920778988101686),(1486,19647332235247982129479712),(1487,19647332235247982129446932),(1488,1544788004811014176),(1489,37783433354935644885319712),(1490,37783433354935644281241632),(1491,28412966863738020437475350),(1492,1711436586065338413),(1493,562986791423369269),(1494,1153027619291414685),(1495,3579091711206292094993),(1496,810733700538114069),(1497,37783433282889047305846804),(1498,37783433354950489835864084),(1499,4949474988139360190908788021829652),(1500,114860497212360430753120276),(1501,4612100396326712680473),(1502,1531305793096949828),(1503,1098981675453816996),(1504,8117414171977224265868),(1505,9003042535651304448173),(1506,869298093987987519),(1507,475423382946137693177195593753),(1508,37783433354950489835978772),(1509,15200680126069894455316),(1510,869298644079460514),(1511,1116972981131706408),(1512,1711436584052219964),(1513,15385147560759206117436),(1514,9224371956933029675165),(1515,2531609),(1516,123314344747336099095494722),(1517,11363577184513824161817),(1518,9076897063191639670932),(1519,3579060199205053530137),(1520,1265547233580154912),(1521,66498779337645340180627590),(1522,864776896871931929),(1523,96768365985937),(1524,26297162157928485549711380),(1525,26297272838392927807021076),(1526,1540284404713824326),(1527,12986944724889839869981),(1528,103374594950219900188172295),(1529,3800421137435417001991),(1530,27808430166941764950343700),(1531,11363649242107861958661),(1532,176480005619772),(1533,4612100385331260874784),(1534,9445746397716004733073),(1535,10330424401798990340103),(1536,869299194305052817),(1537,1445673074249859080),(1538,1445673074249875476),(1539,1098995421160382485),(1540,1819512527936544812),(1541,1031448573777313925),(1542,1540278906014556182),(1543,19647258394216945212899336),(1544,15385147574503235821645),(1545,16712122597),(1546,10330415389651463372805),(1547,8117414157133615890579),(1548,62870636653085369849487502),(1549,1878069769794920477),(1550,963862685744357416),(1551,990909025943101573),(1552,15790975927630359339028),(1553,1445708812874547232),(1554,1139527817807241369),(1555,8117553784115428565140),(1556,84122707042440),(1557,10268885137),(1558,86321931665556),(1559,999887088206897294),(1560,1711436586065633372),(1561,2031717),(1562,1711436586065240109),(1563,92919471218836),(1564,11806208975238779371537),(1565,11806208974137992675345),(1566,19647332212727234408218646),(1567,1013430876867526816),(1568,1099004218328064164),(1569,1715922041267961924),(1570,19647258394216945212899348),(1571,11806479192864883712025),(1572,6936768500367971418221),(1573,92919269892244),(1574,1121500773102272665),(1575,68725181423645),(1576,77378373754332164943773841),(1577,6715317487940734992405),(1578,12544348967910376710169),(1579,4612068869480053448724),(1580,4612077878328240087065),(1581,1103500118488055961),(1582,210014909030494),(1583,12544348966810663952413),(1584,1108009218089869510),(1585,1117010917370028164),(1586,4612068869479717904409),(1587,3468402264857574031380),(1588,869298643609600157),(1589,1107994922022486151),(1590,33551491928950896100589612),(1591,76472122102460217629556876),(1592,91819959591047),(1593,77378373722804218773110941),(1594,1153045214430601376),(1595,1153060607928934560),(1596,1153045214095081632),(1597,9445746396066401747101),(1598,87971467567237),(1599,1711436586065633340),(1600,1396151622304178198),(1601,87971199107205),(1602,1153027619626958993),(1603,1153027620096721041),(1604,8781474434586324025489),(1605,15053020599039849799746),(1606,9224227824150620029085),(1607,103366240837765),(1608,14227988564),(1609,117661972086867),(1610,959370086870941849),(1611,124807187701924),(1612,124806717800596),(1613,1067447680156934276),(1614,1013430327111630998),(1615,8191210148874247389329),(1616,936845490254913671),(1617,14020088513048594579485),(1618,1932061834005872648),(1619,1107986125795221654),(1620,11275116584),(1621,1071978770998018193),(1622,118211594346631),(1623,125355600699432),(1624,1121500773102297223),(1625,1139516821281816738),(1626,2031657),(1627,9002970490149545255045),(1628,1112506216687542405),(1629,100616052613268),(1630,1134992874849968189),(1631,1130538760830238870),(1632,1441187618913329184),(1633,968371786755506323),(1634,118209647976595),(1635,1116998822943662096),(1636,1026926828717899792),(1637,25994340335139282386731012),(1638,4612122919274463871008),(1639,1396163717401862163),(1640,1396149973036507155),(1641,1107991623487602838),(1642,1108003718786638002),(1643,16644866089),(1644,168797668231338786826306289714199779262485),(1645,207993875794555023565875363844),(1646,9003002017000365400221),(1647,936862535100989575),(1648,139102516822221),(1649,136354408882380),(1650,981897982156210240),(1651,1098981675453816980),(1652,8449424030210194456708),(1653,7674638256169058181253),(1654,11732683208822041788462),(1655,7637744768020833730696),(1656,65893984233300869403254917),(1657,53199119357155448965939336),(1658,1585320400853245984),(1659,3137817),(1660,12987070831176964505632),(1661,208924121587772),(1662,208915598712892),(1663,14020660528483909926972),(1664,959350843336884357),(1665,208915598762076),(1666,118211393142934),(1667,1711436584052031547),(1668,9150521906049991196817),(1669,136353871487108),(1670,940931148534558564588571697184),(1671,1004416529646256264),(1672,1108003719927611575),(1673,1711436584052072507),(1674,10330559509787811454981),(1675,6896281739058667973788143892611076),(1676,77380587498732848476881044),(1677,210013029621815),(1678,9002898420463094104198),(1679,1026940575633997924),(1680,1391629878721429524),(1681,8117436690524915531916),(1682,1720442134375030846),(1683,210014103388219),(1684,119989023840511190087385094),(1685,547232368000732618430704918670),(1686,8412683654554367066212),(1687,8043748802220791185540),(1688,12986944728737727643665),(1689,1589788262325731336),(1690,9150584977888808198276),(1691,1724914395572043808),(1692,237502699651134),(1693,1153060607526084765),(1694,1139547059999326365),(1695,6752228993240006836326),(1696,1117010918779699332),(1697,959372835784401053),(1698,16643825705),(1699,4612122919274463854624),(1700,14942340134597927993410),(1701,14610298741271156064322),(1702,240180014953599021312559521812),(1703,1004420928095387712),(1704,12987070831177568526368),(1705,12987070831177568362525),(1706,1265564827913945120),(1707,29319919473846178935898120),(1708,2398346975800010866710),(1709,7859209291242790887558),(1710,118211795656837),(1711,13758505093),(1712,8080520668986196787340),(1713,135254360342735),(1714,113812742217864),(1715,1026937276561686660),(1716,13960265861),(1717,1860020734655774742),(1718,9002970490152766840979),(1719,29319919527918515347783700),(1720,16711868597),(1721,112713230590085),(1722,4501501003276764282912),(1723,4612149942521629999136),(1724,9298280544713135882432),(1725,6493974569610130817159),(1726,117654522871849),(1727,9187577547977009832093),(1728,11437445232199360462895),(1729,3456759802610970293228846808983953707041439748),(1730,92917859754023),(1731,12544240884268098854917),(1732,14020088513050138124341),(1733,1153045214564835488),(1734,140752589545632),(1735,67102983767830900373586054),(1736,37782953658532082238308398),(1737,87971199090833),(1738,66800826099900788803485832),(1739,122609909424262),(1740,1121513419298078868),(1741,99516540985477),(1742,756688860172288040),(1743,139104932864183),(1744,1139534415078654100),(1745,262474421489161483201370275844),(1746,188574432346174),(1747,1108009217821393049),(1748,7268773850052505419816),(1749,29319919527919614859411478),(1750,9076622340863711936647),(1751,1540298698834763798),(1752,9335047913923944972316),(1753,37782510954692559136620573),(1754,815239503753126021),(1755,7010550965915685666961),(1756,9924825746548594450498),(1757,15237433991081509568534),(1758,7342560826347343609896),(1759,1867817),(1760,7785255666367503343748),(1761,6198826668829361446952),(1762,10738671751),(1763,10268844167),(1764,6678478047391455019048),(1765,968361891083649159),(1766,529889116310689490254967406624),(1767,87971199090823),(1768,37178048044889095121666070),(1769,309514329740872988338164072470),(1770,3579078225700204052500),(1771,76473782561666368001245357),(1772,462804790350093481308189430282135533568004),(1773,106393368089208984949096488),(1774,959370086871089300),(1775,13960249415),(1776,188573157146686),(1777,1108003720128938134),(1778,6678478045741919027240),(1779,7859128219301800099880),(1780,9076653868811560534184),(1781,1153027618351849617),(1782,4501442454832206561312),(1783,12544200348022960726041),(1784,122060220457095),(1785,1098999269787607236),(1786,7121298999747663904913),(1787,1153045214430232721),(1788,1445703314645237782),(1789,1031423832416821381),(1790,29319919527921814218211350),(1791,4612122917624860639254),(1792,114859759342597481028755488),(1793,12617964804669589348377),(1794,1387141674270367764),(1795,1396151622304153622),(1796,18135842874288826065534996),(1797,1098999269653364869),(1798,1121517267790217349),(1799,3579051193653321211926),(1800,761196308493181061),(1801,12986944727638283100185),(1802,125908847091925),(1803,10330415389651731947542),(1805,12544222866020157857817),(1806,12654903331561725681686),(1807,135254628819094),(1808,1535760461839351828),(1809,120960574529669),(1810,1013431976714305681),(1811,5903665252851260727429),(1812,1013430876867518624),(1813,125908377288852),(1814,41209495975410401392554721483684323381),(1815,106113140965524),(1816,8449559153044570308740),(1817,7010555477762455486575),(1818,92919001432212),(1819,77380587633871626241056925),(1820,14020088513048594620445),(1821,129757741752484),(1822,11437373174605322559513),(1823,1108003719927685270),(1824,12617996332616565071891),(1825,36875853429412795251048468),(1826,140754468937943),(1827,139104932782273),(1828,12544781312374891642900),(1829,1098995421161300116),(1830,237502900961340),(1831,19647332235249081641074710),(1832,1121499673456427156),(1833,16711950529),(1834,1544801748974714930),(1835,1108007568822427798),(1836,1099008066820137156),(1837,125908376821907),(1838,1013427027905642644),(1839,1108007568553951367),(1840,16980582615),(1841,1121518367436087431),(1842,87971199107207),(1843,9076798001593970114695),(1844,1153060607929073821),(1845,33551602609415338357899308),(1846,8296352310013454361379438493581316),(1847,14093875475599671697463),(1848,1139546507558756505),(1849,14429511775),(1850,139102651064525),(1851,1585320401456799761),(1852,136127071479149137956886385403760730062854),(1853,11363757329598631878676),(1854,138003609215111),(1855,135805055705252),(1856,15101255815),(1857,1013431976714674336),(1859,125908847075476),(1860,16711983287),(1861,1098999269652856979),(1862,67),(1863,123708817047688),(1864,125908376780947),(1865,1013430876397756576),(1866,1139534415481462938),(1868,1878034033519509524),(1869,1013396238090027156),(1870,114362498228377),(1871,9445872510601273245907),(1872,1013431976714698905),(1873,7932955736241568268438),(1874,123706400776342),(1875,123707340431513),(1876,114362364010649),(1877,1139534415078768836),(1878,1121513417351659673),(1879,108312164221061),(1880,16711852215),(1881,1031424932129833108),(1882,954862087519248519),(1883,92919471218838),(1884,1031424932129874068),(1885,92919873962117),(1886,1139547060267884750),(1887,959381083127947397),(1888,11327864374596757672120642850157152776184955871254),(1889,103374594981762691779313686),(1890,981901280825409620),(1893,15385147574503101579341),(1894,262470492037476332793527459884),(1895,126045163959114853190877234),(1897,4612181467719021535264),(1898,15089819494550180372486),(1899,981897982155882520),(1900,123709689569415),(1901,15237433991081979469849),(1902,122060220211335),(1903,968373436425642131),(1904,15385147558008279416877),(1905,15348082927575582801927),(1906,115465033783040500491018262),(1907,8301994206003068993669),(1908,10330361346455935025169),(1909,761196308224721044),(1910,1098994319703179412),(1911,12544348973408069525524),(1912,959366237774938265),(1913,4612122914324513988628),(1914,8302039249149590962200),(1915,125908511531156),(1916,125908377297060),(1917,37782732284083602010316825),(1918,1400686561704026167),(1919,4949474988139360298996830359486549),(1920,869287647956312200),(1921,1720443784045273175),(1922,1585320401323090000),(1923,1720443784515035223),(1924,8449478080004202184840),(1925,136353803935839),(1926,74959156637155004527419445),(1927,210014103625815),(1928,262472003526792244406432153644),(1929,1008890439305035872),(1930,14094852772111974023247),(1931,77380587633871626241147053),(1932,1585320401457225760),(1933,1013409433303359641),(1934,136905573056566),(1935,1116979029519540358),(1936,252559716987521837668862312452),(1937,12876304794493026664514),(1938,262463237744553761983627837444),(1939,210469454010749894714980565017),(1940,96768365985945),(1941,8302030241949530955840),(1942,589385676195812714953657517110199597547526),(1944,1720435537305329726),(1945,28412966877248818111520788),(1946,1008926177124515936),(1947,262470492037476332790507159556),(1948,1551068090753068115214836317948421080746318556796021284888),(1949,549495783079452719),(1950,122060220588179),(1951,995408230879887496),(1952,96768366002309),(1953,7822122094977765023765),(1954,954848886466486293),(1955,119687567288493311217205314),(1956,120960574496901),(1957,990909029970133125),(1958,11437373172956055117849),(1959,1720443783642538046),(1961,12953264263),(1962,87971199082632),(1963,11437445230550093045801),(1964,210015110357054),(1965,16711983319),(1967,968361891083747475),(1968,959354691828908165),(1969,15237433991081509568537),(1970,945862663575195233759448121438),(1971,1099008066820259877),(1972,1720442135247331383),(1974,12617996332616565317651),(1975,959354691829022867),(1976,462799306899207946952516221462738133770261),(1977,67102725657544451289251975),(1978,7342691439533838475398),(1979,14905446628856175190060),(1980,12282175633),(1981,123707340300424),(1982,117661570228375),(1983,114362364010641),(1984,6267527041043050268294787979460628),(1985,2251609936497372893390938420232236),(1986,15089914069593136472110),(1988,4612122914324849532953),(1989,11806353092076257017881),(1990,7010605009111415439502),(1991,135802303979684),(1992,1711473419906539573),(1993,17614360255194815450199068847160803372),(1994,247614304797877565876598923268),(1995,11363649248705133256724),(1996,9297848144166145523836),(1997,1139511323186667673),(1998,227056332455986),(2000,9335047910075655233576),(2001,210013029646383),(2003,7305658333200229924999),(2004,210013029638203),(2005,1873550777609060432),(2006,1134991228871409788),(2007,106113677393944),(2008,981897982156111924),(2009,104465886945415),(2010,2765504758429055343117635038824149229584457750),(2011,119860593524838),(2012,1031432078955454612),(2013,1026926828717899804),(2014,10200883224),(2015,981897982156013608),(2016,69288037731723697135210547218877661190),(2017,6715299436706505596949),(2018,6715425574331791884309),(2019,14020088505352482988085),(2020,170980971102270),(2021,14905446628856040955950),(2022,6198808639032118452264),(2023,1013402835428253844),(2024,8264952076524132671509),(2025,5756032705080064180249),(2027,810733705034899477),(2028,8412399899736201928725),(2029,8412526029114077519893),(2030,88520954478620),(2031,88520953921552),(2032,756693258352263196),(2033,6494042131851214160008),(2034,8264848494286016135264),(2035,783720904035377307),(2036,1031427681043259561),(2037,105015642783906),(2038,10330613552982870097937),(2039,76470756885714495001133084),(2040,1067465824917815432),(2041,247755639924258673895719645419843113680921),(2042,108864805871769),(2043,28412966877254317213392921),(2044,11363649248705133297709),(2045,1008906931979452512),(2046,15089819494548301324294),(2047,210014908694575),(2048,11363685274753373192237),(2049,56826525293524543281516596012574236676),(2050,136351724003460),(2051,1116978479696093205),(2052,114362497957957),(2054,76170776127303093832450181),(2055,8264843990133075779605),(2056,1720474021890080820),(2057,1139536614974136489),(2058,136349710737540),(2059,1117016414794096793),(2060,1117016417613070540),(2061,1585320401457127441),(2062,3579060210200840953878),(2063,3579060210200840953881),(2064,136349106053169),(2065,1116971878934913049),(2066,74961075454363176883257360),(2067,6308091860250353609142682482032660),(2069,1139536611954204808),(2070,9335083925128846000281),(2071,48664835593099931642683474),(2072,6641517000300547833908),(2073,123706400776327),(2074,9297920205609078169724),(2075,8412404431376664789092),(2076,1026937277165666436),(2077,77682819061745439835922596),(2078,92917859672101),(2079,864775251229179968),(2081,215421214167868895066453123092),(2082,135805055565988),(2083,309514329408786528776199782420),(2084,76171329678278180971454628),(2086,1013431426018943123),(2087,475423987851643254722466840601),(2088,68008718888338689780400180),(2089,1720442132025958439),(2090,1117005970977038491),(2092,19647332181193240051105800),(2093,1441187619047596064),(2095,227806659927573427674333478929),(2097,16980582583),(2098,117660898623622),(2099,114852565098908380782043185),(2100,17614299400537759427590288122937810964),(2101,9298055312498387615868),(2102,129757741392005),(2103,1116979029653635204),(2104,1117016417277452494),(2106,9298258017366935437508),(2107,1873511190358032392),(2108,15827743311141397766173),(2109,135805055344773),(2110,6715376035289874481180),(2111,3579060210200840937501),(2112,12544240880419606929428),(2114,100067437764742),(2115,819748051920945286),(2118,2535563671855448907461402672087084),(2119,563003285574426644),(2120,1585320401322582033),(2121,37782510945686460199043127),(2122,11474257655553352679453),(2123,3579082729299831341076),(2124,29319845718424220560728084),(2125,11812544675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695798,get4 s2695798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272c14890270729 0x54c80e84111392 0x127a70cc633014e 0x292470c4e858a42) (w 0x263e33d838d131e 0x38664e48a6d11cd 0x229a6c6c2331b19 0x407453a81491856)) (q (w 0x10444e488c90bce 0x1ccc763c65b1d2f 0x263c053867b0de2 0x9f4540498fa0c6) (w 0xe241f58feb177e 0x88450a8149194e 0x1b9452f89330bce 0x2af25dfc8f30d9e))) (q (q (w 0x28443c38abd9402 0x24dc46a86870426 0x24cc2ef87331cd2 0x10440a9901d12ea) (w 0x2efe0538bbf124e 0x3fbc6cf8a6d1265 0x30ac44a4a6d924e 0x179c80e8a750292)) (q (w 0x104437887331266 0x263c5df88b514da 0x263e054836d014e 0x64439486a70555) (w 0x20ec3c8875d144a 0x1a8434d8611108e 0x10b4234833d066a 0x88450a8151029a)))) (q (q (q (w 0x4022155c5e7014e 0x29ac45485470122 0x220c28285130902 0x27743318a5d0cde) (w 0xaac2f385270cce 0x10b605382211d1a 0x1b04382901305b1 0x418c4b244698e8a)) (q (w 0x9ec75d442d885a 0x3d47d9817110ba 0x11a41648427053a 0x168446b872991ee) (w 0x195c6b7894f0b22 0x25042f3822112a2 0x2924293842d129a 0x2d845f6442d814e))) (q (q (w 0x67a50ac481110a 0x259c83d82271232 0x1bbc04989690cae 0x41fc83188b911b2) (w 0x10b621680a70d9e 0x2502536cab912c9 0x2924536842d1576 0x10b64c786cf0e12)) (q (w 0x1f9433386651025 0xd547fb8f4d0f7e 0xe2c1c684110a4e 0x35aa332c153203a) (w 0x28445f587870ca2 0x1ccc4a8829b041e 0x54c80e8665129a 0x204e05384110e12))))) (q (q (q (q (w 0xe34380829f0f61 0x40740ab85e70716 0x2d7432888c8853f 0x6943ee88271702) (w 0xa9c29388cb053e 0x55c1c5838d0822 0x29d47ef4701a03a 0x41fc0a487011d6e)) (q (w 0x29c20885e7203a 0x218484083788e03 0x20bc413875d14d6 0x2efe6e385228f63) (w 0x1d64279867d0922 0x271c231849d0942 0x2724049865705ae 0x1bbc39986bb118a))) (q (q (w 0x149c2af87010de2 0x10b440980a70d9e 0x3f7c75b42d7931e 0x158c5f7901b0292) (w 0x22144448b6114e2 0x29342f3891b0e5e 0x104440982d7116e 0x29c2938709085a)) (q (w 0x3fcc67442d7931e 0x1684815807f0116 0x25a432b8d6f12ce 0x8842f3852720c6) (w 0x29243678a6d014e 0x1c0655c88b8885b 0x195c4b347598d9e 0x1b94526cf1d1027)))) (q (q (q (w 0x1d6458086ef205a 0x263c16b842d0d9e 0x1d6632b89c8885b 0x29c80e8a6d938e) (w 0x22c42c4beb82a6 0x29245f5902b00fe 0x29c80e838b0d9e 0x22c79c485982a6)) (q (w 0x195c4644beb80fe 0x2ba2674c8c71857 0x9dc70c8d67142a 0x1bbc0498ad91ce2) (w 0x1804367853f19d2 0x24c5f54a158bce 0x1b3c50a902b0122 0x271a50ac0a70c02))) (q (q (w 0x27248168beb8cae 0x1bc4399890f118a 0xe2c2088859142a 0x263c05382d7085a) (w 0x10b62318e4885af 0x39a412a8c771de9 0x3f9242cc5cb045a 0x89c6258eb702ca)) (q (w 0x27944d082aa931f 0xb5c46789cf05ae 0x1ae436283a48557 0x28562f99018874b) (w 0x83410480b920a9 0xe94220867d142a 0x8b4234829d084e 0xefc1e688ed0b96)))))) (q (q (q (q (q (w 0xf7c1bb43a5923e 0x220c62e880b0d4e 0x5240a883a51f82 0x26842938ec101ce) (w 0x279432b89d90c02 0x1c24332896f0d0e 0x1d8a073c2d7014e 0x29ac3d58ee30d4e)) (q (w 0xe9447688050292 0xa9c4d08527079a 0x25bc4ec860113ca 0xb5c05387090cca) (w 0x22ac19987d8874b 0x8341be80b104a6 0x208c18184270eba 0x172c116880508d2))) (q (q (w 0x26844f287090372 0x29fa129c601123e 0x1d3c2d584670132 0xcbc2068c091e22) (w 0x84c73c8435066a 0x1fd43c4825311da 0x149c0a481511f82 0x25bc4ec89e51342)) (q (w 0xb5c05387090cca 0x2662f685eb0bbe 0xddc40286a70f55 0x2647c08fb5171e) (w 0x17ac2f683a50af6 0x19944b780e70bbe 0x18044d085270e12 0x2794053865713b2)))) (q (q (q (w 0x1edc15589e105ae 0x26616b8957119e 0x2764073c2d71865 0x26616b80990dae) (w 0x255c4e784251e19 0x2643db82d7014e 0x94e3db80991d4e 0x27943db82a7053d)) (q (w 0x29c129896f139e 0x278214fc2d712ae 0x1f745ae88250ca2 0x268429381a50f62) (w 0x40740aa815706aa 0xa7c16b80a7054e 0x25bc3db8957139e 0x12720d2c2d704a6))) (q (q (w 0x28c556846300ba 0x2ba414585df01d6 0x10443ee8883104a 0x8cc7758f1f0126) (w 0x10443df897480bb 0x286481087b88147 0x2ba447685df079a 0x2fcc430888300ba)) (q (w 0x5540a4841113c2 0xd545a580e70146 0x18043db80990a4e 0x26844ab80a7034a) (w 0x94c4b7870913ca 0x1a1c406405d85ae 0x327c40f40998d12 0x24b43da40a39fd6))))) (q (q (q (q (w 0x39c4b7805d0e12 0x1d3446740eb85ae 0x69616b80eb014e 0x410c3c3869b1579) (w 0x94e0a984111422 0x23b445585cb1c49 0x94c1078213043a 0x40744e781a50bbe)) (q (w 0x29c07588cf02a6 0x40b43da40eb85ae 0x247c02e80e713b2 0x62a02ec0eb05ae) (w 0x1e0c21a40e78426 0x23a466c88d481d7 0x2bdc384810b11ba 0x16846d541a581f2))) (q (q (w 0x149c0d288af0bce 0x22ba0d2c0f915ee 0x694129c21b0442 0x2d4c57b8149201e) (w 0x17407c86910dca 0x2a41b680a70d9e 0x25ac0c289268153 0x22e20d2d01f071a)) (q (w 0x694053429f9d8e 0x69414f88b4834b 0x87482c41a5814e 0x2e64499429f80e2) (w 0x17405481a50557 0x69633d89268153 0x83c19c864d1101 0x52474b819b15b6)))) (q (q (q (w 0x10442f38181203a 0x179c0d284110c6e 0x17415580a701f2 0x10e2054d0630152) (w 0x61402e41a58376 0x24f446789e51342 0x36ac0268158830b 0x40c10d85a114de)) (q (w 0xe2c7cd88ed022a 0x29c2f3805d0a4e 0x335c49e41038302 0xcac0d241598152) (w 0x211c5c987fd0786 0x2fbc10d85a10e9e 0x41ba08ac5e7022a 0xc5c5aa820500ca))) (q (q (w 0x36404f834f0632 0x21b4059851701a6 0x22ac113808f09be 0x743a08a751a76) (w 0x56408a88ed0236 0x25d40a480df02ae 0xdb4081896f0822 0x10ac0c281810f6e)) (q (w 0x24f44e785e7014e 0x157c05489e51342 0x308c34040a980ba 0x2a2081c2230a26) (w 0x45c47340a99492 0x46e3458880822b 0x63a054c0a90f69 0x28044ff878b17e2))))))) (q (q (q (q (q (q (w 0x6163f987f702b3 0x1044347895d1b01 0x6ee32b8950834b 0x174155d0631f89) (w 0xcae088904e85af 0x10ac16b838b1856 0x29c02e8fdb1fa2 0x1d2416d87c085af)) (q (w 0x5240a8841301ea 0x25446d586ff15d2 0x1ca444485912022 0x23dc2f3832b09c6) (w 0x88407f894512a6 0x3f5c293810f0222 0x2a4053842b00ba 0x222c7e58f2c81eb))) (q (q (w 0x215432f8ae9034a 0x40740ab8ed50e9e 0x2a415383550822 0x46408288cb1d1a) (w 0xaac2f388b700ba 0x18cc053805d01ea 0x3d602e8fd105ae 0x4447eb822d0535)) (q (w 0xa6e07a873300ba 0xa6c39988591fad 0x3f7207ac05d01ea 0x29c08b907d203a) (w 0x30dc36786ef0dca 0x2a4049819d0292 0xa6e07a805d01f2 0x179c2088de10ac5)))) (q (q (q (w 0xa6c4a689511282 0x24c372819d0292 0x17407c85270dde 0x29c05480f50d9e) (w 0x109c1ce40f59492 0x339c1b083eb053a 0x3e4367825b0dca 0xa6e05480f500ba)) (q (w 0xdfc4b482791025 0x3e414d8c5307fe 0xa6e05480f500ba 0x2724053901f1191) (w 0x407c46342ab8536 0x1fc22d42d7938e 0x3ee4480902b08ee 0xcac32b82d68657))) (q (q (w 0x3e4367825b0556 0x2a407a80a700ba 0x3df46b3429b8536 0x67456c82772072) (w 0x1c24049902d1576 0x157c367825b06da 0x17407c80a90a7e 0x3d6524829b01ea)) (q (w 0x96e464810b11cd 0x233c07c81491c59 0x25ba14dc9cf0222 0x20bc21287e51902) (w 0x149c2f3829b0ac6 0x23b44e780a9014e 0x255c08888cf022e 0x1f1a053c0f500ba))))) (q (q (q (q (w 0x276214dc335065e 0x29c19582ab9866 0x2a448f805d01f2 0x3f3c47640a781ea) (w 0x29c08888cf022e 0x255c02e80f90152 0x8b413842d781ea 0x2a402e80f90b96)) (q (w 0x29a138c2d7014e 0x9c480380a9202e 0x17607a82d700ba 0x29e2f3866309c5) (w 0xe7a054c5151d25 0x158207ac6bb0d92 0x59481842718c9a 0xcae580902c85af))) (q (q (w 0xde2199cc8b15c9 0xd3e1ac814d1a42 0x46e604811b0f89 0x62a1d2c3c10796) (w 0x18bc1d243df93f2 0x109638188be874b 0x2baa220c5190c45 0x2b8a233c1290a6a)) (q (w 0x11a60c88791108e 0x15522bdc3a30315 0x11f460585ab8076 0x31dc50a86248c6f) (w 0x26144e7873714a6 0x1a4629088aa8ccb 0x1a6e4e785c30cc9 0x3e0a394c8b10c21)))) (q (q (q (w 0x18bc21c44eb89d6 0x1d36604862f886a 0x1d8e04e813b03d5 0x2cc10684f501b1) (w 0x16ec2e6886c8f07 0x1ec618c82d88f57 0x1b0c3818ce110d9 0x1efe19a8c088f6f)) (q (w 0x20161e183d10f89 0x202e21a87bf0875 0x21561e383d70f89 0x1d3440582c11f95) (w 0x21661ab83768e9b 0x3c82430c5210941 0x4a460b48b18a5e 0x24b609489a29203))) (q (q (w 0x36ec2b184171161 0xe2c1c689ff1db6 0xb7421d48b182a6 0x34e24aec3cb06fa) (w 0x3f9c10549758fca 0x13de27b84f5064e 0x27e602e8b331355 0x2ab61e583350f71)) (q (w 0x159a55ecc771dad 0x8b446d4ad9809e 0x5400c845a95b7 0x11f623e84790976) (w 0x115e22a84570ac1 0x211a571c52515d5 0x1aa572c0c50eee 0x14cc5ea406b82a2)))))) (q (q (q (q (q (w 0x3b9257bc5d10e06 0x9840404b0182a6 0x2b64458408184ca 0x9864ff81531b76) (w 0x320470e87df1625 0x202458c5e70822 0x2061c5838d06aa 0x158a56cc1af0031)) (q (w 0x2d2e2f58b138a5a 0x3a343a1877b0239 0x1dee2978f6c823b 0x2d4e20b828d1701) (w 0x2e3e19c833d1129 0x2fda5f7c0ad01a5 0x14cc2a941138226 0x21b25f8c6d90b76))) (q (q (w 0x2f5c7024bf78b1e 0x3e45714bd78316 0x8540848e0895c7 0x276260bc35502a6) (w 0x16341064c238cb2 0x16360588783040a 0x23623c1c1531041 0x156a619c95b079a)) (q (w 0x3c00a845f0282 0x19f423e84bb0032 0x1aac5ae4c4b8db2 0x314e32c88e496bb) (w 0x38da64fc6e512d1 0x202266cc6d90ba2 0x92c12a48099b76 0x33a628a862084ab)))) (q (q (q (w 0x1882690c0e90281 0x299c7a64d398a36 0x312c74f8eaa94cf 0x312e2e186d908fa) (w 0x5469dc4bb08bd 0x119c52c86c3151e 0x170c23e8c4b1d56 0x239c10a88c894b3)) (q (w 0x312e2d28612951f 0x155c0cc85351b81 0x57c22d4d6b9e92 0x3d246b5855502ca) (w 0x367e09885d11ad7 0x2e0e30684091705 0x31726ddc2151421 0x3dda676cae919da))) (q (q (w 0x378621d8435066a 0x205a625c50d1895 0x32861148ceb1942 0x41a2d9cf230b65) (w 0x27fc394410780de 0x1345bb4729944a 0x3efa70cc5610ac6 0x3172716c51d0a2e)) (q (w 0x1b1c3224e378d4a 0x18342cb8c8a9c93 0x1a1c7874e718c22 0x367e36c8d9e9cf3) (w 0x3784402840f20b5 0x11cc7544e938f86 0x3a7e02387489d2f 0x3782754c6c70db5))))) (q (q (q (q (w 0x367a75dc7c31f96 0x54c70b4d9f844e 0x43407e87529c2f 0x1e4e28b87929d83) (w 0x1d3a763c4730935 0xac44bf4c15982a 0x3aa467042b19192 0x12742798491002a)) (q (w 0x1b640498e9717e2 0x4ac2ab4e9788e6 0x3c22f4ea98a6a 0x95c12e8b569d93) (w 0x128402b84969da3 0x54424285669dc7 0x14be2978e409dd7 0x3002720c2431c49))) (q (q (w 0x1bd47ff4ef5869a 0x37e06f811c9e1b 0x2e72791c3291889 0x22c2796c3cd0436) (w 0x1c642ab4f2f82a6 0x4dc42186bd154a 0x38746d74f398db2 0x12e62f381530972)) (q (w 0x36be10d8223111d 0xf3421d8a770fe1 0x104449347f18436 0x6846e78da894ef) (w 0x34060448d009b53 0x15aa7a8c5310ad5 0x5ec1cf4f5d8d6a 0x15127b6c4091ed7)))) (q (q (q (w 0x195c4ea4f8196be 0x3e1e088818a9f07 0x3e6e2d383db16dd 0x3e7e1ad8d910e19) (w 0x36224e0c28d1381 0x166c08e4fa58ce2 0x3a343a488111066 0x21f4833872a823b)) (q (w 0x1ee43e7875d144a 0x166e37b835506ee 0x1c4a220c5f90881 0x45c2d683771642) (w 0x388462f471387b6 0x1aec5b54c5f822e 0x286c4d14e218d5e 0xeaa7dace810756))) (q (q (w 0x3ee62db8703120a 0x1c7c78b8fb50805 0x6dc72b86af0d76 0x12bc74a81ed036a) (w 0x189411c822d0e06 0x3ee20dac5b70c42 0x6de4da87a30a66 0x6dc02e81b51385)) (q (w 0x1a8a0dac5b70c42 0x104421c81b790be 0x26f44b18687067a 0x1b8c37289791142) (w 0x19c428283ab172e 0x1c0c2db86cf0e36 0x1a1c0db843683db 0x227c4d78411067a)))))))) (q (q (q (q (q (q (q (w 0x1b947dc896112ee 0x1741d58b970d7a 0x1c6c1df867103da 0x1c0c0da86cf0e3e) (w 0x8e43108505041e 0x6d62db8625046e 0x25bc1aa90951901 0x1aac1ac8fc0836f)) (q (w 0xeae11b8bfc83db 0x6d2201c3250851 0x1744a544378be2 0x1743d146219292) (w 0x13ec7a5471f9386 0x2ff632d89ae90bf 0x3a562fa84890ad5 0x26d26c5c5f51b15))) (q (q (w 0x3b1278bc9c300ba 0x28fa198c33100ba 0x1abc7ae4a3f8d5e 0x31dc722886c9d8b) (w 0x92c39b84371b16 0x1b8c2fb856a9c8b 0x10dc69784b110da 0x3b7424f4f5d8e6e)) (q (w 0x3b6400a85f51f6b 0x10dc6978f5d1f73 0x8e46c54f5d8e6e 0x117a25dc4bb1f83) (w 0x12ec6978f5d1f72 0x32fa25dc737086e 0x2b5c38d4cbf8d72 0x31da38dccbf147e)))) (q (q (q (w 0x3c39b84bb0472 0x12ee39b84370032 0x28fe2f486890e5d 0x43c0c880250a95) (w 0x20f453588470f22 0x63c010818a95af 0xf4c1e28f108043 0x334401087529ebb)) (q (w 0x1fcc3fb8a010f16 0x63c06086109f73 0x54c76d87871076 0x8474f818e9f8b) (w 0x1f943c88cd1072a 0x1794254850f108e 0xcb43e087c71f8a 0x10d421c83d3078a))) (q (q (w 0x3cda196c1531bfe 0x840c7850f008e 0x29c466883950bca 0x1fec5008edb0f16) (w 0x37fc19687f30fee 0x11468b432d82a6 0x3a7e6c3818b0322 0x17627e2c7410e41)) (q (w 0x1b842aa85590b0e 0x3f3e04788968b0f 0x23c044815f0035 0x3f560d0819b1b9e) (w 0xef22c0c4210b01 0xff21dec70507ce 0x152c2a28045004a 0x15aa1f3c18b0322))))) (q (q (q (q (w 0x22727efc45d08be 0x258244ec4110dee 0x1bba7f2c96300ba 0x10ca62dc6e518b6) (w 0x195c4d64fe7879e 0x26bc7f9ce891fdf 0x914634844a9fef 0x402e32b89aea013)) (q (w 0x97c3538fa50c81 0x3e961e7837d06ee 0x2fd2533c35514cd 0x205a807c5ad0a4e) (w 0x251c59e50138cb6 0x17be37985eea02f 0x56a379c5c91d05 0x56e1aa81050232))) (q (q (w 0x31d2694c1051a51 0x22cc8094c758b82 0x22ce009800d002e 0x3102741c6571031) (w 0x18fc341825d04ae 0x310612e82570596 0x3102693c4151a4d 0x5c4d14c418da2)) (q (w 0xd42809c013001a 0x406615d909b0122 0x241c02e8ac31089 0xb2c80c490796ae) (w 0x966168825904ae 0x4c0068017120d 0x95e367825d04ae 0x245a12cc42b04b1)))) (q (q (q (w 0x5c12c88170cb6 0x95a12cc013001a 0x245a12bcc410e6a 0x23fc12b88190cae) (w 0x3400b901304b2 0x17142aa400d8026 0x95e26886248027 0x10ea12cc5b50c49)) (q (w 0x3ba212ec33d043a 0x11c0c642cb843a 0x23fe2908c3e85a3 0x268a483c6e30ad5) (w 0x241c4d14c418dc6 0x17dc006845f08ba 0x117c22e8570920f 0x3b5c58b8c41001a))) (q (q (w 0x12dc4838f350442 0x157c00684ad0962 0x241e048849c8ae3 0x3b5e1aa83cf1c9d) (w 0x3422f845d1a21 0x2ba44254d118dc6 0x104421c87f3144a 0x3cd62ef8fde9dd3)) (q (w 0x15c400683391dd2 0x3f7e68888490dc6 0x3cd6371800d1e69 0x3ba419e89070035) (w 0x21247ef88171e6a 0x3422e845b1a22 0x1d3a2b8c9a30ae2 0x3a0a424c0ff021e)))))) (q (q (q (q (q (w 0x12c425b886d0da2 0x241e425800d095a 0x3a0c5cb873516d5 0x15c4672845b08c2) (w 0x21b4483884b1882 0x3425684b70962 0x241e32d884a88c3 0x2daa620c0b118d1)) (q (w 0x5343b04d118da2 0x3cd636989a29dd3 0x3422f845b0aa6 0x127404885229fbf) (w 0x117422d9013892e 0x205c00684ad0962 0x3fd40a05019920e 0x116c2ac90190b8a))) (q (q (w 0x205c1b6845f08ba 0x3479a8fdf120e 0x97410e8c029e6b 0x6c41a8111079e) (w 0x24c0488e53109a 0x21b424e901300ce 0x3cd441883311072 0x117422d8907102e)) (q (w 0x12b425884b708c2 0x2c347414461801a 0x117422d90131096 0x217400684ad0962) (w 0x205a230c9a308c2 0x37a2230c461120e 0x397a25bc2d30776 0x17c472f484d8bea)))) (q (q (q (w 0x241e352856490bb 0x125c478c8f116d5 0xa0c019849a9807 0x2dac31e82f909a6) (w 0x3a0e3448a7a9bd3 0x3cd66048fa30f89 0x37727d1c1350ab1 0x21c4224ddd826e)) (q (w 0x3d3466d4fdf80f6 0x3fd61c5838d199e 0x3302809c07917dd 0xf541098711169a) (w 0x1a9c3558bb2969b 0x30ea3e9c7d306f6 0xf6c62f4bb38446 0x317e79c86f09877))) (q (q (w 0xa1a79cc5a30c25 0xa4452b501988e6 0x154c705901894af 0x16ae01f85aaa033) (w 0x1b4c80c84731c61 0x33ba2d5c5ab050e 0xd146344cef8482 0x406e1e78b9ca033)) (q (w 0x290c0588c691de9 0xcc01c827301a2 0x343c2b65021869a 0x173c2de800e9a1f) (w 0x35b63708d6ca053 0x40b607480f103c5 0x40c608483db06f9 0x3a1a6b6c5351ad9))))) (q (q (q (q (w 0x89c19150418b8a 0x94601d82508647 0x410e1ea82170875 0x11f2825c5f11cad) (w 0x11d47d1504f8bf6 0x41562de85569f47 0x190a82bc1310aad 0x41662398e2b0d8e)) (q (w 0x3e9a009c1310025 0x2b45aa858d062e 0x2d562e286228b1b 0x41b4250851b16d9) (w 0x1b847544fa788ee 0x211c3f3883c9d53 0xb7c16e837c8fcf 0x84c0848b9e85bb))) (q (q (w 0x13b439542df86aa 0x12c512811d1532 0x16bc3f980290202 0x10d480d8b9f1c9e) (w 0x1bdc1aa8b1f17f6 0x16be1ea841105be 0x278a82dc65713b5 0x3d5e3f98a011eae)) (q (w 0x219c19b82170862 0x261a218c8ef0822 0x22b4218905d9ca6 0x20e481a8075127e) (w 0x320c0928abf0262 0x2924119819f0336 0x28f437844318a7e 0x22b2831c60120c3)))) (q (q (q (w 0x3e43dc833d1b8e 0x219c09a81251072 0x4c429f8abf20c6 0x3d5c21950639492) (w 0x40d40d04f578672 0x418c218815f0466 0xd44af44319492 0x4c6e781a10aae)) (q (w 0x3d5a009c23f0b8a 0x10c4009893f10ce 0x292449190630822 0x10c655c8970806b) (w 0x1bc201aca49006a 0x155c61b895f8c3a 0xd455f86ef0d7a 0x278a01ac53f1492))) (q (q (w 0x3d5e49f8abf8cb6 0x292482e8a49006a 0x12ac25985d8806b 0x351e2f38d468bb3) (w 0x148a6e8cdd11ae9 0x1224007503589ea 0x1a844404d2f9a5e 0x2b14549505d8d5a)) (q (w 0x253a310c62112ae 0x11e472e4ac58cae 0x397620888cc88f3 0x3442831cb671531) (w 0x1aec3688a8b08e6 0x594828506f8d7a 0x233410789471d6e 0xa2c15e83290872))))))) (q (q (q (q (q (q (w 0x196c49280930ffa 0x25642088f591116 0x414639c89430e66 0x3642839c1491481) (w 0x9d435182d90606 0x18fc0a2833d0362 0x3d5444b85770b1e 0x14847d88b6d186e)) (q (w 0x185c30f861b0a2a 0x120c24f84cf0a0a 0x1aa41ad86550902 0x1a1c4a288f7072e) (w 0x24c839888710b6 0x2214427865b124a 0x10447ac888b0fca 0x41ec837905112b2))) (q (q (w 0x1aec35e86e31296 0x196c49286ef0d72 0x1ccc39c89430da2 0x6c6368836f0de2) (w 0x25421b7c47716d5 0x6c64a88ac50362 0x3a6a1cbc6892119 0x124479f461f8242)) (q (w 0x256429f86208d53 0x18845bc89488c43 0x22dc74b8ac4909f 0x1bc439a8943096a) (w 0x2544525894d1236 0x2aec4a0884f1296 0x2564310894906e2 0x1886004814086e3)))) (q (q (q (w 0x2dea427c4111281 0x28948084887869a 0x6ec4a748f79076 0x183a525cf5b0377) (w 0x225c2d3851311ee 0x83c11e824711ae 0x28ea55dc3710dee 0x252446b859f0a4e)) (q (w 0x3e423081250242 0x320c0cd8fcf00fa 0x1bdc47b4a3b833e 0x31f416b48f786e2) (w 0x144c307821911ae 0x252409a82d68c1f 0x3f3c0d080f9212e 0x28ec0a488f70c1e))) (q (q (w 0x292c4a585e71576 0x3a1c0dd42d786e2 0x167c2d389491546 0xb5e1b882d70b22) (w 0x183e2cf85271add 0x87c41085131aa9 0x28ee6188dd891ef 0x31224e0c35b1381)) (q (w 0x1b9466a4aa384be 0x24ec3288ec29577 0x22140a987e516c2 0x179c78388b71116) (w 0x1b8c4a0894b05ae 0x1bbc55c89511236 0x6ec4ab83710da2 0xb5e1df8d468377))))) (q (q (q (q (w 0x54c334c66913e1 0x394c4a6491b8bce 0x262a0ddc9570376 0x3da4c5cc732032) (w 0x162c3664b7b86d6 0x162e07480ed0ade 0x822366c57b0c25 0x82a624c17b0456)) (q (w 0xcb2620c4491882 0x5a472b432d8442 0x1b8c7a84c738dc6 0x35564f78ac099ab) (w 0x38ac23986c71a21 0x13cc66a85d49d87 0x2cfa79fc4d10966 0xac2294b3f8a26))) (q (q (w 0x3f3e0b48b389ea3 0x3ec26e0c0891b81 0xbec0524fb18166 0x14d4094855a85f7) (w 0x32da2adc6dd08e6 0x4d460f4cb7826a 0x2c1e0988b06983f 0x398c47a80e908b9)) (q (w 0x6cc6614e6399aa 0x2b041e984188367 0x1cb453d83131f52 0x1cb63e187ef0dee) (w 0x18825eac5bd17a9 0x3dd42c746218022 0x31a45e04f758aa6 0x154a5e0c345133e)))) (q (q (q (w 0x398c4694fa98da6 0x3e6a731c5311c1a 0x2d7c5c64f9b8dee 0x211c3ae811716bf) (w 0x1f0a808c83d14d6 0x1c3c2f68c090996 0x3c3c53d872b0e1a 0x1f3c3ae8a2510fa)) (q (w 0x14c41844cb8dee 0x2912418c0e90062 0x179c394501982d2 0xec417787b08e53) (w 0x414628e90128f63 0x8a44cf841d1f19 0x230c08488e09f1b 0x224610d8890a0e7))) (q (q (w 0x37de12185c51bed 0x151c2a284c51001 0x190c605845aa0fb 0x302c14084609817) (w 0x2f345e14c0b8dbe 0x11825e1c6df0836 0x230a83fc1270272 0x24c2840c8c100ba)) (q (w 0x30ea841c92f00ba 0x16f43104c3b8a4e 0x422629985590aa6 0x22242198fff1eb9) (w 0x209c41687fd1822 0x160a845c6f7105e 0x2bb22c1c5290b32 0x4942304aed86ce)))))) (q (q (q (q (q (w 0x425e0cd8c83212b 0x1c5418384c11581 0x3804689843b086a 0xbae1d482ea8e2b) (w 0x17fe25584af0bfd 0x344e083806b0e91 0xa041c1836508c1 0xe52700c37f0dbe)) (q (w 0x269c3a4811f05a2 0xb8c38642d18efa 0x29ea3bec3d30866 0x21b284dc9f10626) (w 0x10ca84ec5b50b82 0x2fe620883d517f2 0x149c0a98b890729 0x427e0d5820a9713))) (q (q (w 0x1bb238fc6cf0e3d 0x1b8456550a18dca 0x428e2fb89549597 0x6ca639c5fb18e5) (w 0x1b5c36d41b386d6 0x34e62e08d388db7 0x1602669c6e519a5 0x10741de458182f6)) (q (w 0xd63698034877b 0x23fa42ec53710b9 0x1b4c82c48ff846e 0x2f562998bd4a0b3) (w 0xb5220fc41f1785 0xd9c25b42d59756 0x2eae2108c48896f 0xbaa5e1c4f51e7d)))) (q (q (q (w 0x8a405142eb8cc2 0x2f061208bc08147 0xd3a14fc337053d 0x54c404434f81fa) (w 0x12fe25f88509013 0x403a27bc4f909ed 0x22c7d344f98216 0x56e746815a90a3)) (q (w 0x1c52396c6630e59 0x4444ac47159a06 0x340c7a84c4991a2 0x386279fc5430a8a) (w 0x9c453d4f518cc6 0x3cfe6088f3e84e3 0x275c1af8f9d0951 0x36240a8814d02a6))) (q (q (w 0x12a43308667058a 0x3c23042c593ae 0x199e0d681a906bf 0x1c3a203c2c9080d) (w 0x26b22bcc6f90af2 0x158a37cc9bb00ba 0x35d4442818316c2 0x60e2f3868718ba)) (q (w 0x6440c7814f1ff9 0x8840a98daa9f3b 0x3b847bb8b929f4f 0xf8c3a783cf06aa) (w 0x55453585430056 0x35bc6d5883d02ae 0x2e4e2cf85271aa2 0x3d5465c816508c1))))) (q (q (q (q (w 0x25fc118819f1973 0x3c743778e6f1eef 0x3dda7fec0930da6 0x8f461b4f778822) (w 0x2cbc473900f8262 0xac439a895113c6 0xac6464860112fe 0x16444f18b671ff9)) (q (w 0x37745238c5f077e 0x1b8c4de86bf0d7a 0x278a5b3c6d30dde 0xf341e788e7184a) (w 0xca412f8aa098bf 0x38d415e82bb01f2 0x393c54381490516 0x2d9c4a8835518be))) (q (q (w 0x25a47bb86bd0bce 0x1b8c4de80931572 0x2722543c6d30dde 0x2a1e1078a870466) (w 0x1bbc5438cb91d6d 0xac2543c0930da6 0x278c4e48ffd144e 0x2a1c4bf87351ca6)) (q (w 0x1bc437786e3137a 0xe72158c6d31192 0xf6c5194a878836 0x2a8623b86429467) (w 0x7a25b3c0a120a1 0x290c6348c5f813e 0x34dc7b44cb98846 0x3a2a69bc2130822)))) (q (q (q (w 0x36947014ddd8252 0x41da327c6510c9e 0x2034608806f021e 0x1df45604da596ee) (w 0x209c3fe8a091822 0xa3c6d28e03105e 0x17b42f5828d0522 0x149c208866d072a)) (q (w 0x43c0c6428f82a6 0x95c63c406f80de 0xd345f342578bee 0x78c3d8820a8523) (w 0x9625f3cc2f0352 0x195c4f142598be6 0x12ce25985da98f3 0x176e31284d10c51))) (q (q (w 0x23bc08b8867173d 0x83c125823f130e 0x1b4482d462586aa 0x31e44ed462993c6) (w 0x369681c849090cf 0x10c2745cea5127d 0x18a474588d102a6 0x409c6404431938a)) (q (w 0x276c58689591892 0x261c4f189710cae 0x26944f48e531572 0x31264688629127e) (w 0x10c44e289b71d16 0x3a2e837905a8863 0x18a421889e30dde 0x3d5481988388863))))))))) (q (q (q (q (q (q (q (q (w 0x2c3442889590c4a 0xd44db80930822 0x26da01ac9e320b6 0x25c401a8c491d16) (w 0x28f43778ab913c6 0x271421881490de2 0x2a4c314893f0c02 0xcf455540358c52)) (q (w 0x17147124431843a 0xd655f80348c4b 0x1baa314d06f1825 0x17147114959956e) (w 0x6b42dc858e956f 0x14cc2da89049893 0x194e3298a849d17 0x7a410385850ba9))) (q (q (w 0x31361b48c4c8bab 0x278c32b8e8913b5 0x1e4442387289d4b 0xd44f64f778f0e) (w 0x3e660448f989ffb 0x27fc4f981491d6d 0x8c42f386111076 0x1cfc7ab8ffd13a2)) (q (w 0x27b437888d11ffa 0x3d5401e906aa0a3 0x12841178c371d6e 0x144c456808d093e) (w 0x3ff44e890510a0a 0x3eb2828cf5711a2 0x22b2835c20f18fa 0x86401d8987110e)))) (q (q (q (w 0x41ac47781450436 0x24c61b8eb71eaa 0xdb44689051041e 0x14fc7fe89d11eae) (w 0x16743fd8eba910f 0x2fd43c785e5081e 0x54c5088f33140e 0x4441108dd50a4e)) (q (w 0x25c439f8ac69423 0x26944f489871422 0x1b444438ffd13a2 0x3c02508c9ed13b6) (w 0x3ccc10f88ad0122 0x409c1c9828b0bce 0x3a944b8835502a6 0x27444d289e91422))) (q (q (w 0x4447ab89ed1ffa 0xefc77a4887910e 0x221e63c8886934b 0x24c433cf0910cd) (w 0x2444334a119246 0x27fc41d8e77115a 0x2844468815313e6 0x248c75289710bce)) (q (w 0x27b41b88ffd13a2 0x27b2433cf57110e 0x3ff4433873f0de2 0x221e6d28d6690cf) (w 0x20e2491c73f0de1 0x20e648e8d9b1b9e 0x1d243a98f471ce1 0x3ff44e84a1199b6))))) (q (q (q (q (w 0x3bc409b88389b4b 0x38d448e8f989073 0x161a48ec137033a 0x3d2423a85d90d52) (w 0x6540b28da50c02 0x89c09b81691f5a 0xcc77641959072 0x161e3708137196e)) (q (w 0x3bb20cac1951239 0x35c44f645d98d6a 0x20e60b68e648d53 0x271248ec3611635) (w 0x6544db88670d52 0x1aa6245849e832b 0x17842548c8b1e71 0x11aa4e6c9cd0bca))) (q (q (w 0x179c84d446b9862 0x32de19e90429637 0x2d026eacc2f0281 0x88467c4247848e) (w 0x3d5403084609683 0x19b271ac19f18fa 0x279c5c44e658bce 0x34ca4f3c1531406)) (q (w 0x1f1c3a489cd008e 0xd6c7274a038f82 0x20346fc4d33878a 0xcbc14a82931f16) (w 0x3fc08789e71406 0x2e4c5fa8a830bca 0xcb42cf852709f2 0xcb60a982211a66)))) (q (q (q (w 0x13e65388fb91399 0x3e2c61e87fb0526 0xa4e1108153065e 0x13e60a984f90ff5) (w 0x333c010832d05a1 0x273442387e50f22 0x10d43e087c707aa 0x88469980bd14e6)) (q (w 0x250c4a0829302a6 0x254c4a283710376 0x1fdc0ac84f88527 0x254c11082930fe6) (w 0x6ec4a18371128a 0x6120acc94102a6 0x2e2408f418582a6 0x63c0c580470092))) (q (q (w 0x6000800502a6 0xe541c8804f1819 0x43c38a0113fe 0xcbc1ea82c70efe) (w 0x6145398439086a 0xa62000c1531a66 0xcbc3e087b31426 0xe4453984390d4e)) (q (w 0x280451287fb072a 0x34cc4a987870f1e 0x161b881bb1286 0x11e19e832f0ec9) (w 0x1a9c60888331475 0xe447fa84e90e92 0x3b6c5358a09199e 0x10e43f987f51402)))))) (q (q (q (q (q (w 0x63c6998945008e 0x400280210316 0x25040a980bd12a6 0x6ec4a183d307aa) (w 0x30341c8411f86e2 0x10e2149ca0113fe 0x47c14987f3008e 0x14010818f1a66)) (q (w 0x54c05e89530002 0x6ec4a183d31282 0x15e4254400586e2 0xa4c504867509d2) (w 0x1fd47dc8ba31db6 0x393c21a86a70fe6 0x25144a98001000a 0x54c0dd894306e2))) (q (q (w 0x120474240019282 0x2524293908b0aca 0x1dc33685df0c4a 0x25040a9894512a6) (w 0x25341b880bd124a 0x87444b820f02b2 0x250c000821311ae 0x422c2b240058376)) (q (w 0x11e0a985270cda 0x11c4a48d9716a9 0x244290849f0902 0x25042af894512a6) (w 0x25341b880bd124a 0x87444b820f02b2 0x250c000821311ae 0x362002c0050376)))) (q (q (q (w 0x188c19485b91f62 0x24429080050de6 0x5644a680bd124a 0x235c10e8897041e) (w 0x6ec4a180010426 0x6ec4a1866d0bbe 0x1552000c3711282 0x304c4a7400588f6)) (q (w 0x437289510cae 0x213a000c1b1116e 0x1b440dd89431572 0x60008951158a) (w 0x1f94326888b1ed1 0x149c32783951712 0x2fe2023c41102a6 0x21243e240bd8b5a))) (q (q (w 0x5662d68bfa823f 0x60008a4b1295 0x11dc0d8c08b0941 0xb1e1138eb68533) (w 0x14a42c180e11add 0xf4c6048c6d0f32 0x37b4769883d078a 0x1bdc3068b6f1122)) (q (w 0x1234047823a81c3 0xb466898f468477 0xcb67d485ab1df1 0x1fcc3fd8a710e51) (w 0x30dc817819c88f7 0x167c293854289d3 0x160e384892289f3 0x60dd83710002))))) (q (q (q (q (w 0x384a0ddc6d71bad 0x164480b43718b4e 0x184a2d5cb550c46 0x19362d383d50e2a) (w 0x168c30484c10e15 0x193e01588008983 0x326a38ac21b0c99 0x44ab42ff85fe)) (q (w 0x78c0d58df48003 0xd940918e508e53 0x1dfe36985568ecb 0x23ccc1171cf5) (w 0xfcc00047b3979a 0x131626284c687e7 0x131e42e884d0029 0x2cea426c5a1136d))) (q (q (w 0x3f8a427c7990b5a 0x40da42ecc691782 0x163440c489782ca 0x2a7c0d581a905b2) (w 0x27c44b82291226 0x25f47378966916f 0x235e4898a431fd6 0x206429983b301ed)) (q (w 0x2c40568d1f05b2 0xece48982050166 0x347c5ea83b505b1 0x244c05981ff0162) (w 0x20620ffc0a1013e 0x3d8a1dac96d02ee 0xf944cf83270516 0x27fc580897d18d2)))) (q (q (q (w 0xba456049259226 0x346c38684c10a5a 0xd541ba86f7174e 0xc9c00089db0516) (w 0xfe41f2899f0606 0x244c4ea8c6907e2 0x1f3c43883bf132a 0x3b92174c9251076)) (q (w 0xba6174897d1c3a 0x158c292877f13b1 0x13fc17443e596c2 0x1dfc2998d1f09c2) (w 0x7841f2888513b2 0x259c44b88c70292 0x7fc10585df076a 0x27c04e81db0766))) (q (q (w 0xba605081d30452 0xf962f985f91a3d 0x24960bc81731031 0x271c17489419376) (w 0xecc0ff820b07ca 0x274050809f0452 0x347a0ffc1d303b6 0x231a174c5fd0bf6)) (q (w 0x3644e980750972 0x14d422f8d1f09ea 0x26ec4ec877f0a66 0x244c1f289c705d2) (w 0x287472743b38162 0x1dfe1108e1d0bce 0xefc3bf8625138d 0x231c4a0814912fa))))))) (q (q (q (q (q (q (w 0x2c41d98207112e 0xec44be89670852 0x10245218feb0f62 0x76c0e981e103fe) (w 0x28404f82291226 0x32c28141db813a 0xc7c19280650197 0x5e400a820d091e)) (q (w 0x24040f38819035a 0x2c40ed809d0452 0x81a0ffc0a105d2 0xba40ff81d5124a) (w 0x2c404e80a10452 0xece732896683ff 0x10a644b83b5118e 0x7544ed89c7040e))) (q (q (w 0x38ca0eac5d10b8a 0x18965ef84b50652 0x271a492c51913ed 0x231c4b389250c4a) (w 0x225c1da805300be 0x240440c801503e6 0x76c11480b103aa 0x7ce0d680a1013a)) (q (w 0x362065c0570195 0xc64065806509e6 0x7cc106831f064a 0x79c40c81ad002a) (w 0x28411481d51202 0x26ec05881db013a 0x18944b341d583fe 0x163445b83b5118e)))) (q (q (q (w 0x2741148319062e 0x7ce4e389bb0162 0xc9a18bc5bd184d 0x7d42c680c900aa) (w 0xeca0fac0b103f6 0x32402a88c71912 0x7cc06c40c980ea 0x79c2e889db0192)) (q (w 0x7fc4dd80b103ea 0x13d427f83e5138e 0x8a40ed83171a3e 0x2ce2064c1d50142) (w 0x276c73288c7112e 0x25b448089670ba2 0xf944e380c91032 0x8a40ff89bb03aa))) (q (q (w 0x3260ed809d0142 0x39944dd81b31a59 0x3fac44b8967118e 0x6ac489909f040e) (w 0x399459c88c68367 0x244c7f5820112ce 0x754214820483ab 0x271c0d982e91376)) (q (w 0x79c2e885c513b6 0x244c06482d90356 0x347c059809d013e 0x28411481db062e) (w 0xd345ca89348193 0x6ce0ed82290892 0x27c064897d1486 0x13dc06c40c99226))))) (q (q (q (q (w 0x75640c805300be 0x259c45881b312f9 0x5241da89c71376 0x82c10283e505d2) (w 0x40e780a10452 0x4a440c80ad027a 0x26ea0d9c09d0192 0xf9417489c717be)) (q (w 0x2f7c31189c683b7 0x76c10381791376 0x2841148329019a 0x4c446381cf03ba) (w 0x3240948819015a 0x259c521897d013a 0x27c48981b31fd6 0x2c0429089c6819b))) (q (q (w 0x1f8c3f2882d1116 0x14c50f89bb01aa 0x8a4103814902f2 0x409888c7039e) (w 0x4a440c80ad027a 0x25f4204809d0192 0x6cc7f589671486 0x336066809f1226)) (q (w 0xba44e38f2f1375 0x25f44b380cd07ca 0x40d98a431fd6 0x324098813d118e) (w 0x326050809f1226 0x3361f884db0509 0x3e47ed8fa712fa 0x149c489815318ce)))) (q (q (q (w 0x60402e89db0b3e 0x3e40668fda81ab 0x31c7c640cd9226 0x74c6db8c68818f) (w 0x52406384490452 0x3fac2ef822918ce 0x276c2cf809f1226 0x26b41f289c700ba)) (q (w 0x28417489bb0192 0x3544b38181019a 0xf944e382e91376 0x3244d685df0142) (w 0x2762063c09f013a 0x46d581490712 0x31c4be82211f12 0x244c06a89671fd6))) (q (q (w 0x149c2ef809d013e 0x26ec02e89db0b3e 0x2841f289c705d2 0x22da063c0c9135a) (w 0x2c41cd881900aa 0x3fac4ec85b1189a 0xba41f2809f1226 0x31c46388970142)) (q (w 0x1d440c40cd813a 0x8a410288b70352 0x225c05082e907ca 0x35604e80c7118e) (w 0x20642c4812116f5 0x2b40fc8d1f05b2 0x27c48980b30162 0x31c46388970142)))))) (q (q (q (q (q (w 0xf3c1f140c7813a 0x3344b3870f13e6 0x1bdc2ef81b9132a 0xac4428b611412) (w 0x220c53585450a86 0x27c06380d511ae 0x149c02e89db0b3e 0x3244d683e5138e)) (q (w 0x33605082e91376 0x3540668a4312f9 0x31e04f8913018e 0x6a44cf81d51a3d) (w 0x82c84f820d035a 0x31c04e80a10452 0x336489809f1486 0x2064383836b1919))) (q (q (w 0x2b468f82d918d2 0x290c06680b30162 0x274050809f1226 0xdac0f08c8c819b) (w 0xb6440c8707035e 0x2cc05880ad1a3e 0x274050809f1226 0x40744e340d5818e)) (q (w 0x14c4b389bb124a 0x347c40c817702f2 0x6b40d482d90292 0x354105909f041a) (w 0x28404f82291226 0x31c06489ad013a 0x26ea06ac0cd12fa 0x225c0bc88c7203e)))) (q (q (q (w 0x13cc28c8065138e 0xc7c18c80cb01b2 0x259c4be82d90806 0x121a065c9131fd6) (w 0x380c7888803052a 0x2d843be83951022 0x1ff43f28a091d96 0x1cac4458883110a)) (q (w 0x14642f585030d0a 0x276c4e386f70cda 0x26ec02e8527203e 0x52444b8179118e) (w 0xb4c1d38f730772 0x26544ea84e10196 0x3fac4b3840912fa 0x188a065c0431226))) (q (q (w 0x148480f89c70b72 0x407c4e380c70452 0x3244d680cd12fa 0x27c06a8feb12ce) (w 0x26ec0508d1f1226 0x81c44b8179118e 0x8a40658d1f035a 0x3244d6809d0142)) (q (w 0x27c06a80cd018e 0x188c0f083828197 0x3cc7ed86d50a42 0x271c4ec809d1032) (w 0x259c463897d203e 0x3dfc49a40f39376 0x26544ea828f0a42 0x271c02e89db0dee))))) (q (q (q (q (w 0x409c1c8835b203e 0x5cc46389bb01e6 0x6a41038149112e 0x32c40c80dd185e) (w 0x26b4114899513aa 0x27405080c908fe 0x1024066897d018e 0x27c06a8feb12ce)) (q (w 0x7742c740c99226 0x14ec1dd83b701ee 0x7dc68f82d91032 0x7f405980b1015a) (w 0x27406380d50192 0x31e489809f0142 0x16fc4e38f8913b5 0xec41dd81e91892))) (q (q (w 0x244c52182d912fa 0x80c05880c70452 0x2f2c5518ab08193 0x32e3ee8a0115de) (w 0x152c18784c51581 0x2bf443e872b1a4a 0x1f3c3eb875d144a 0x19c45da40cd8dee)) (q (w 0x97c3238301005a 0x2e040a780cd1562 0x1d2c1e480cb0722 0x10844b386f706aa) (w 0x271c7c4897d0696 0x16fc82681df13b6 0x31c4ca89d50b22 0x231c07c840901ba)))) (q (q (q (w 0x26b409380010242 0x32e16d85770252 0x1cac2768fff1581 0xcbc56040cd93e2) (w 0x17b480189f281ab 0x276448489bb01aa 0x266c5b08433005a 0x222c44188850ffa)) (q (w 0x1c941bb86ab019a 0x3e244e3899513aa 0x10ca06acbbb0b52 0x1fd443e872b20ce) (w 0x1f3c577875d144a 0x3cc06a837c81e7 0x276c37a83bf12fa 0x2c3c56c81e91972))) (q (q (w 0x15dc06482db0196 0x31c11489131a3e 0x80c05984090352 0x4a44d680ef01f2) (w 0x49c0008121118e 0x413428f86228193 0xc0404882868197 0x267c26884d901b6)) (q (w 0x290c20e8cb918d2 0x8a44898f8912fa 0x31ba06ac001018e 0x271c06a89db07da) (w 0x26b446380c90196 0x244c0948121024e 0x2cc0d480c70452 0x26ea064c2030162)))))))) (q (q (q (q (q (q (w 0x21c46618a251e9e 0x271c2048b3d1442 0xfb42c8904d13b6 0x78c0f283bf18d2) (w 0x244c05980b10192 0x3260d480c70452 0x35c26884f51a3d 0x78c0f287b10b0a)) (q (w 0x1744dd40cb9226 0x31c1f282e90baa 0x3ce4d68229040e 0x35c4ed831901a9) (w 0x172426885d3138e 0x81c06581df01e6 0x3564d68229018e 0xf92079c2211aad))) (q (q (w 0x141407989c70a3e 0x25f406880d700ce 0x3540f48cb90f62 0x4a40908127118e) (w 0x81c2ef80cb01f2 0x31c11489130192 0x146482640c98352 0x3562118c688197)) (q (w 0x271c06a877f12f9 0x26ec1df80d70196 0x231c5f3896703ca 0x5c40748173205a) (w 0x52444b81fd0402 0x8a448984090192 0x1dfa064c1a9018e 0x82a065c411077e)))) (q (q (q (w 0x271c82680b30bf2 0x259c0f289bb0196 0x5c40748173118e 0x31c1148149112e) (w 0x418a065c0c90352 0x31344ec40f38bbe 0x3e2446380f312ce 0x347c4e385cf135a)) (q (w 0xefc2c88585209a 0xfec00080b30412 0x81405883ed13b6 0x3ce48982290352) (w 0xe7a07bcf151ea1 0x19b44ec89670dca 0x3e244e385f71376 0x48407689ad118e))) (q (q (w 0x276c07981e50252 0x2c41fd83ed0002 0x32c10482050bbe 0x6a406382291226) (w 0x134468f40cb8192 0x3a427a81e50b0a 0xd14105820501ae 0x32c4be8c690162)) (q (w 0x6a406382291226 0x11244be40cb8192 0x231c4ed89c71f12 0x27d45a38ecc81e7) (w 0x2d4c4f58608835f 0x222c44487e514e2 0x335c6698967035e 0x25f44ca89d50a52))))) (q (q (q (q (w 0x6be3a583d91f12 0x206c51289fd13a5 0xe9c49a81af0a8a 0x25f4079899f069a) (w 0x174c4e389db1f12 0x26b4463904d097a 0x3b42ef80b31a3e 0x407c81290242)) (q (w 0x82410285910b0a 0x40b40f48a2b03c6 0x244c0d480c90196 0x2d9a064c0c70452) (w 0x1a547d540cb8452 0x167c2a28bc914d6 0x347c28c901281db 0x3ce11685b90b92))) (q (q (w 0x267c1a58a43213d 0x34c0428818835f 0x31c28c80d717ce 0xf942dc8d1f0166) (w 0x3cc489822d0b92 0xd744e040c7818e 0x2e343528b7081e7 0x184c41e8a6b07b6)) (q (w 0x57c23041b38b3e 0x66c0eacdc5039f 0x776126800083b7 0x77e4e28867136d) (w 0x1c2c3878b1b05d5 0x138c43d88890cd2 0x15120f0c5e718ce 0x4a423041e38b3e)))) (q (q (q (w 0x4ec51741e58276 0x7ce35b8aba83d3 0x42620fac1111de5 0x352a0fbc1110b3e) (w 0xefc3e941f9934e 0x7f60888c6683f7 0x3eea0ffc31f0549 0x8061aa86f70e26)) (q (w 0x411c3c486ab14f1 0x183a101c1111f0e 0x13479242058bce 0x37b41ec83c90626) (w 0x3b4c6d581050232 0x81453786f71a8e 0x9362cf85270bce 0xc52142c5f31891))) (q (q (w 0xc343478295060a 0x41d47154287882e 0x66403e8460851f 0x170455442d39126) (w 0x3b7c41c846085d3 0x366c0ea42eb9b36 0xc360498f08860b 0x2192189c36908c1)) (q (w 0x320c23083690a72 0xc560b788391d6e 0x118218bc313073d 0x3d0a0bac17d02ea) (w 0xe6a18cc0011762 0x202ac05500a6 0x29c777431f9a86 0xc960ca88d0814f)))))) (q (q (q (q (q (w 0xc9e2cf85a711bd 0x26ba1a2cd2f0ae9 0x3c642d9434b8222 0xa8e2d182a286bb) (w 0xdd21b4ca251e0d 0x22143ae8b6116ba 0x1c921d3cf071116 0x1bdc5d243b18782)) (q (w 0xed60888eee8767 0x3a621dbcf5b12f1 0xee65d287f50d4e 0x27421ddc6a71b11) (w 0x1744dc43e3806a 0x100e5908d8887cb 0x3e2a211ca390c19 0x2e842b34429980a))) (q (q (w 0x121e6a4874c88ff 0x136e7118ddd08c1 0x5860cd81610341 0xdda276c8430001) (w 0xf3c35586a50806 0xeee1dd837689ef 0x208c57e875d10f6 0x177c07b44ff879e)) (q (w 0x874038863481ef 0x14662c88bba8a07 0x14ee46f805d11c1 0x27cc352889119b5) (w 0x1e446d580210316 0x20ec4ff852f108e 0x27322bac2210c1a 0xa6a2c2c75314e2)))) (q (q (q (w 0x21f44e6843b13be 0x2bbc3ae8a710fea 0x16261e782210fae 0x2622c6c7531399) (w 0x2fb478389f3009a 0x8647cd40998bce 0x206c07683688b63 0x179c29383b50222)) (q (w 0x36a42aa40ed8dee 0x17562d38b4c876b 0x2d3c204817b0711 0x2d8c43f89f08c1f) (w 0x2a4231ac5e70c4b 0xf3c6a3404d809a 0x17477788668cd3 0x19362bc864c8d0b))) (q (q (w 0x1a561b2812b070d 0x117a383c3ad1581 0x1d60cc8e2700ea 0x37ca392c5e11625) (w 0x40a4002477d8da6 0x1fec6864005801e 0xf4c3c4878f1412 0x200e2058d328eff)) (q (w 0x1dc2432c1cf0335 0xac04c4771867a 0x289453e877b0a86 0x167c438887713fe) (w 0xae2f3908f0a4e 0x1a4c7828a5b1e0d 0x1bdc015870b0d3e 0x150e72989b88133))))) (q (q (q (q (w 0x40cc230815f0c3d 0x166a30fc23f1c22 0xf3c84946938822 0xe4c81e8b729123) (w 0x2f4c43e87dd0eba 0xd5435285410e1e 0x35322a0c59f0e96 0x209244bc1171662)) (q (w 0x1ff43f284391b0a 0x20962088613108e 0x39aa0adc04b02b5 0x3dc477748b78796) (w 0x220c1e78a6b203a 0xe2c1c68e6f2126 0x424a46bc59f0a4e 0x56c640490187aa))) (q (q (w 0xacc59e887d0fca 0xe3a484c3cf0822 0x56e1aa839102b6 0xe521c7c3e51355) (w 0xe2c1c6839101e6 0xaa61aa82a881e7 0x5400c85710661 0xcc62e385c3001e)) (q (w 0x68a1f2c1691a09 0x4152015c59f0056 0x32423045718a66 0x244e72880008193) (w 0x8bc6e38db510c9 0x1d3c68d8f3490cb 0x4043f9804b144a 0x2c7c727826b04d2)))) (q (q (q (w 0xf3479680eb086a 0x285c34e404b8436 0x357c5b388348203 0x357c5b384ac84d3) (w 0xe447ff8f9e84d7 0x1fd45008a251412 0xe2c1c684330fe6 0x339234ec4110dee)) (q (w 0x316241ac51b0a2a 0x1bc079492587aa 0x3ce1ea8d3680df 0x146c28a8ed91d91) (w 0x3e0078d3a9283 0x24fa4a1c5e708fd 0x3cc4bc49459f9a 0x1a72079c6f711c2))) (q (q (w 0x2514494469d8672 0x34c17880a4928b 0x541af40a581b2 0x172482685b905e3) (w 0xbc600c82f086bf 0x20442dcc6890d59 0x33d479b49499a96 0x3cac56d81e69297)) (q (w 0x1744bc41e78372 0x3bf41c8494d92ee 0x253e20886ab0d4a 0x16a42328c431861) (w 0x12a3 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,8043739796118229385349),(3,1805979735667294212),(5,954862087519273109),(6,163),(7,8043730788922128744582),(9,73752776990681340564414612),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,1261025489527685125),(21,4612140935321905438775),(23,7674638256168252850309),(26,138555177050236),(27,8117414157133615939717),(35,36876037919385275184111641),(37,144296507045551177302638306354150819381277),(38,3136266277794537988117),(42,104465886683271),(45,113260906021007),(46,16979255381),(53,10330568516987066195975),(55,51513264173823492832552645276297535510),(58,4279989567306056674019465418129553),(64,421967749017621098016838501415330152333316),(76,4612122918174616887351),(81,67102135271651103778979985),(82,515044717463179285298995593348),(83,1062268018666978446357702549529),(84,123709823770784),(90,837764099563708551),(94,4612068860133533679645),(99,8412728729034286047332),(100,8412422442476639387748),(101,112710479126663),(102,63473172402019598830568598410757619756),(106,869299744127860893),(111,25388475337674377253666820),(112,170158797820741759823898041300432494010400),(114,12544200348019135275027),(115,10330469431197724491796),(117,28412155116929533650141204),(118,4612122915425703338009),(121,529896371009431421286923821081),(122,124807321936022),(123,7748727286984035891006530724184140),(125,168797668150216573936684183442075429158916),(128,274852008640747215059243237398),(129,436899745752399889),(131,10330361346456203501573),(137,11363649242107862032389),(138,702617622667501589),(141,1000287591745087701513855664160),(142,20771337599837721755763337266649415684),(143,2150145887743171632728846970822662),(161,1031423831812808851),(163,77379628146444925622624413),(172,37782068102216657152507933),(173,767548819398283230912360677397),(176,55314555074038114104254504),(186,118209782145156),(193,302088503004570593076265033749),(194,11843201538727830822919),(196,28412966863738020437499911),(202,138550613057660),(209,208915598712924),(210,3800452653286959759407),(215,549703714644382321117173522574),(216,114362364010629),(217,37782510914157413711216669),(218,1153060607929073883),(219,74960115813791545119973398),(221,9335178527112722612397),(231,84122774061188),(234,87971199115396),(236,959367338091946117),(237,87971199090820),(238,16711606324),(239,138552828133500),(240,11419342031400631746601832842664817802642496626710),(241,12544348973407935283220),(242,117108525670534),(243,557135284442527764463515500608),(244,1098995421160906885),(246,8458012418422712550114701357514758),(249,1121531011819643063),(250,4612122914324513988633),(251,37782510923167361879416857),(252,2150175607069490846926199471661060),(253,57126357077187554412101652),(254,28413151353713248545480726),(255,105015575634054),(256,4624867283151621425397077067096117),(257,309514329408655926586499080214),(258,4612122915425703165972),(285,64987105338097116107686033),(291,106113140965521),(294,309517049934625066598818816032),(295,2941237),(296,761199057473577093),(297,702645111263600673),(298,9445746396615620960409),(299,1153045214095057056),(300,1153045214363558048),(301,702645111599308821),(302,1441187618913198097),(304,1022569303526504009374862876676),(308,61964532525636311512653888),(309,7563894741332017692817),(310,10773348923201055662084),(311,10773348927599370608644),(312,115465033909150088096833618),(319,1062975419295572101),(321,810742502202318980),(322,1126023616599310493),(323,128462463042699176935047215),(324,1026919682631049348),(327,76171329678271034615693460),(328,106114214822033),(329,15237402456538739040278),(332,125908041408645),(333,1842030526073356337),(335,2398355975300804952081),(337,309518561313305554164122075180),(338,100067236438150),(340,130868618329269356340879401),(341,2031844),(344,1121513416545845272),(345,4612122903329062166566),(348,136349710696585),(354,37729248325347791434723999827214144285145443786756),(355,92919269892246),(357,10330469437794794242065),(359,959372834039341206),(360,3122248623636678210952499758036985970612707346),(361,5903665252851260752018),(362,563006582632669237),(363,6973432263148120498208),(364,102266259734690),(366,1387137825576951828),(367,19647332235249081842376729),(372,123709353992340),(373,118209648001177),(376,14631420108),(379,98967322140813),(381,918838238302544004),(382,138554371571901),(383,130302598029444),(386,99516540985495),(388,210013029539887),(390,8449478080004202184857),(392,1216014784571498502),(393,100617327526020),(394,118209782218905),(395,9076653868809681158276),(396,954862087518232597),(399,959372835784204340),(400,999899734335553686),(401,999920074092650643),(402,138550612819992),(403,954848891298914397),(405,1139536611954204825),(406,75264081870705454264778920),(408,9335065932723857768513),(409,1062275868051603612512635338784),(418,609133602755144512689226924182),(421,954819199652536341),(423,3209972179399069605907),(430,3925099952609621029030692009547774545323360284),(431,123709890871453),(436,1860055372963520599),(439,9298258017367942070405),(440,12987070831176628543513),(441,1866130252360779871084523250941964),(447,103366241058964),(452,1121500773102297238),(454,1491011),(455,1139533865390080096),(459,2535576055185145854442073225543724),(461,104465886920854),(465,2892057),(466,122105418914195276265070624),(467,309518258860444672981253660708),(469,1153045214564941969),(471,155039394127890),(472,11363577191111498047513),(473,4612172442924828983328),(474,544757998784288468788529217576),(475,1121522214182240320),(476,6510963000425403027725480324497428),(477,940927521757171778295085572116),(478,1139516821147631763),(495,28412966809682178847457300),(497,138555176222816),(498,118211393142937),(499,56497869158019043824780075127055523860),(501,1139514621721690274),(502,1139514621251829917),(505,139101174472756),(509,851279847053607069),(510,32039670540121858879045636),(513,11400650854583381794869),(514,1135012671898681519),(515,1135012671898640540),(525,869299743725289634),(527,8449478085502700003490),(529,4058720597063177322528),(530,77380587606841232384024780),(532,240180014953544966570481205268),(534,12544781373947744239636),(535,12214722614),(536,1441187618577653777),(539,1153060607929049303),(544,1013430876330262673),(552,6247705145133938837241673724141572),(553,32040223973969267557703684),(555,188022797295683),(556,77380587539282836839481501),(557,887298196832829572),(558,896305396087570564),(559,950348591616016516),(560,9798992004),(563,139102516387987),(564,29319661219429147002175496),(565,940932357460513302051048431620),(572,1031448024021835924),(573,1445708812538994720),(574,1031444175731146949),(575,29319919527919614054105110),(579,6490633545776819385620021253677088),(584,117661570228358),(596,15053020595190753755202),(598,923326993851793540),(600,932334193106534532),(601,9298154425229388644508),(602,4058720593213074628633),(603,1130538758951067816),(604,3800466176181140906009),(605,9335065929424517562561),(607,2515281262251981731508037960089628),(608,114860939934234693262360653),(610,1711436586065436741),(611,9076811512392852275335),(613,6267574085787558647063809985314860),(615,13758939272),(621,1098999269652930694),(623,1139536613564719249),(625,1062184593820167800035664404501),(627,14094897806459651350560),(628,3428106077404426905041380137689170),(629,2251609936497299083896645445173292),(630,16712122420),(632,851279296895164548),(635,4612172452821238980628),(636,12544348973408069525572),(639,12581242467601325924372),(640,7870337527507329603326250598998020),(641,2398346968101550194705),(647,12987070831176427241489),(652,8154023877266649817113),(663,1540282755445891091),(669,1139528367697264668),(670,29319919527907518755242016),(672,28082700128176773851061628745600638998),(673,1121513967912222806),(682,120960574849172),(685,1031445275242373267),(686,1130537661654278292),(694,122060220711062),(696,1098998719897116820),(697,123709488226454),(698,170157302256692433843703631796592034627590),(700,1711436584253612092),(701,1589788262325731348),(702,1531276106215890964),(704,118210453495986),(705,136904231616637),(706,71282386837639178132926644044307677188),(707,959366236701008005),(708,51343966905819920648634667916560080921),(709,609140252142318315476731732115),(710,58488567378209362856227501089109360644),(717,37781330218942909888503828),(725,7707872789508555420658668837773377),(727,37782842865465004040388637),(728,4612122919271846354961),(729,2515281262251981731506388558430236),(732,3579091732650393059360),(746,37782916796561983707258905),(747,1135030266232471708),(748,116010624778388),(749,1153045214564819104),(750,37783433354953239218593817),(759,262472306053458114634320543810),(767,123160269340877),(771,1153027620096893081),(775,5050852360841193180805575112884256),(783,123706400809113),(784,810733705035423879),(786,37782510954681564624494617),(787,16644866151),(788,1135044010664796373),(791,122113314174702019548717088),(792,1868003),(794,37782510923156367232901145),(795,1031448574247477381),(800,129757741613220),(803,3456759802112509794809503356636015011421011972),(806,4237620758465098451034516765774698018983116829),(807,3689691126248151072774),(809,945889556972060246200029601814),(817,25636462686),(818,1139547059931316288),(819,927853683961716870),(820,37782510945686460198985760),(821,1958062),(822,4612109404625479065625),(823,4501469476429635403846),(828,37783433323428041827393568),(829,12214255657),(832,1441205211435089937),(833,138554371571884),(834,1531277205459083284),(838,1720442134777831503),(840,136354543050768),(841,4611978785392207241236),(842,9002970478057132163219),(844,14094897808108918898775),(845,1139547059461554240),(846,309512213530271240344721235990),(852,114363101937799),(854,4058720597062372016160),(857,1022438075987951764),(870,29319845686869884097708052),(877,139103590695117),(886,139104933036225),(888,2097401),(889,1013431975707672733),(892,1139536064413335652),(893,1711436585125814331),(896,1121530457834831896),(899,2150158270771006118244576347389979),(904,1711436585126035516),(905,37783433354946639397535773),(906,63145470000283397004500115044417675293),(909,77380587570808036982833302),(910,9445872512250003554485),(911,16980549846),(912,1153060608667254972),(914,1540284404982276118),(915,1153060608197492941),(916,3914975527545191823955996246679692),(918,7748189982017836973216184903639094),(929,1751936540138848260),(930,626473226191728011716364353693),(931,1769950938648330244),(932,1787965337157812228),(933,4612100396326377136148),(934,14906410421716555046944),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,76171514145718916993065096),(939,15385147558008749203476),(940,15033213024),(941,29319845718413225780183072),(942,3547445),(943,4612122915425703477313),(944,19948751844240868136501252),(945,66498779238544706290983045),(946,1121499673456222355),(947,3318025),(950,3350797),(952,3579091732649453518865),(954,3481873),(955,3547409),(956,1769972931565568044),(957,1540282755446136851),(958,1121517267924459716),(959,10367633169960086642720),(960,2629943),(961,84628386433217748785111057),(962,3514653),(965,3449113),(967,3514649),(968,3547417),(969,932341890627543176),(972,11363757346091440709661),(973,3350811),(975,3416349),(977,16980549716),(978,3547421),(979,3318049),(981,1139547059999383758),(982,3252517),(984,105016045478050),(985,869298643609600052),(986,2031784),(987,1139548711078764750),(988,2398346975800010866708),(989,3547433),(990,14499618272979467206722),(991,1819512527936544817),(992,1783483730447679532),(993,14942340130748496445506),(994,1819512527466643500),(995,1842030525603495980),(996,218259904036963),(998,16913375373),(1000,1873533183275270176),(1001,37782326446705681499455508),(1004,51177427936563469212387987540404125700),(1005,2398324455052759318560),(1007,3137847),(1008,139104932864215),(1010,3547447),(1011,13023838211936405069853),(1012,307041168638461097597651427356),(1016,250093206785087918140614320157),(1022,3547457),(1023,1787984032748314628),(1024,3689691126247949647876),(1025,4611978784842451255318),(1026,14905446628856040898589),(1028,28412966742131483441569812),(1029,14906410421716555104288),(1030,3763487110841554223108),(1031,1878068121400131634),(1032,14610298737421724516418),(1033,125356540223542),(1034,1139547611432755381),(1035,756685010740740136),(1036,1026900988382969956),(1038,2793793),(1039,549700692219197857197966205078),(1040,10330613552982870114321),(1042,3428063972027663611969886082211872),(1044,16980582646),(1045,1153027619761283225),(1046,3514711),(1048,954846144130785364),(1049,119688268305299409180672066),(1050,1013429776953114688),(1051,140754199961781),(1052,118208238657671),(1055,1117016417478754461),(1057,16712122549),(1058,963850593599782998),(1060,14942245541958624911366),(1061,80273342496870),(1062,9298113844446847803421),(1063,4612068857384754651165),(1064,1135033015279624325),(1066,14905446626656480772125),(1067,1031424932129742981),(1068,1387141674538803220),(1069,3481969),(1070,4462608014786254092587878518456456),(1071,8228238765904430227589),(1072,123708212650120),(1073,4612176960270029594628),(1074,99516071182481),(1075,138546787311701),(1076,125908377272456),(1077,1139534415213011092),(1078,136354073264332),(1079,6752237998240103989380),(1081,3800466176182080241686),(1082,11843372695856515293204),(1087,3137857),(1088,4058707070319363227680),(1091,8412679184489173270660),(1096,37782510945686460199002165),(1097,720662262310944901),(1099,349851649756769387491013422907773229088797),(1102,4612140917727907209264),(1112,3579060199205053571094),(1113,10939588632),(1115,2251609936497299061378097418289205),(1118,1914090322020401200),(1119,77380587633871626778149068),(1126,4612149924927296208944),(1129,1121517267924459668),(1131,37782510923167362550521884),(1141,28317776302989068642130713966038496449290116964356),(1144,9298258017367942111428),(1146,1121518367436087446),(1147,3579091711206292111377),(1148,9224227824150620070045),(1149,1098977825887781011),(1150,815235655193903188),(1151,123709823836305),(1152,37782510945686460199002141),(1153,7859069664260307075112),(1154,125908847075538),(1155,1540298698364862486),(1156,20771155055677826996024050055479754773),(1158,309516142797443911269879291952),(1160,7121298999746992775313),(1161,1121499673254854708),(1162,1031445275242807444),(1164,84122774044726),(1165,4612122915424159850521),(1166,968374537346662550),(1168,968382783818088601),(1169,138555177042112),(1170,4612077878328575631385),(1174,9150544413602230616196),(1181,12618009843414642122777),(1184,8302016733900568805522),(1185,3579082729298824790038),(1186,9298023796647515365416),(1187,810733703222796349),(1188,8032096675654161888419171390701600),(1189,479135186863242093145582478421381026463748),(1190,1139528367697559616),(1191,495441593105834006),(1192,4612235513112969232461),(1194,122060220833975),(1196,1153058410314301492),(1198,96725429056282854917668884),(1199,136904298963105),(1206,117110270566547),(1210,170982246170686),(1217,210014103412795),(1221,77378373722796522057474193),(1223,1008899235800883296),(1225,3579051200253008257049),(1227,27808430103891370167156756),(1229,15384967400829514850324),(1230,56494056015493839418056447216622551044),(1231,869296994543485073),(1233,136349240836228),(1234,869299193029730365),(1235,14647012062339038109700),(1241,262472608100405034161413668908),(1254,1010265462141159845005101645856),(1259,15089828501747556081668),(1271,12618036870511105556559),(1272,210015110283326),(1273,1540282755446382614),(1276,9335174032859211759703),(1277,11363577188362450542617),(1278,210015110357086),(1279,3383639),(1280,3383607),(1282,18740379584583234373206036),(1283,25691961310803128658108438),(1284,3416445),(1285,37782916796576829731733536),(1286,37783433354953239219109968),(1287,4612172460519766794272),(1288,32154218092819401747196446038640175946032054583300),(1289,210014909030462),(1290,136354543165644),(1292,1013431976714248337),(1293,125909249466501),(1295,1396149973036736534),(1297,1531274456680013844),(1298,3383679),(1299,3137917),(1300,4612109403525766094877),(1302,954847243776589908),(1304,117110136447109),(1305,11363757328498918924313),(1306,11363487112521276694553),(1307,11363568183911840456729),(1310,1157562001754161216),(1311,210013231112254),(1312,123705327009928),(1313,106115691282594),(1314,106113140965512),(1315,990909030104211609),(1316,16980582625),(1318,1121530462936154166),(1319,176478999003198),(1320,125908377272518),(1321,136350247157824),(1322,2531613),(1323,11437445226701668032534),(1324,5192923325414011220622115417260184),(1326,4501469478079372591136),(1327,139104933036257),(1328,140754200477909),(1329,3449141),(1330,689133215487361088),(1331,26296424243129542303227924),(1332,17181360182),(1333,3416405),(1334,15302656096),(1336,3514721),(1338,436900845264027665),(1339,819747495520755752),(1340,1878030185027371028),(1341,210015110414430),(1342,3449173),(1343,1866192158128120523177374324523020),(1344,15302197288),(1346,14094852763866106617878),(1347,74356059173768746019111074),(1348,1589803657367797780),(1349,1099002018432434381),(1350,210015110414398),(1351,702645111599407137),(1353,16712106199),(1354,14899929223),(1355,1720442134173589559),(1356,1720443783441031223),(1357,30527775292244086355132436),(1358,76473007717332334281031812),(1360,1099004218327728261),(1362,135802303979668),(1363,869296994543542434),(1365,1441187618577842208),(1366,292764215905984532),(1367,8264843959344669401113),(1368,11363577185613537116185),(1369,33248928320056223494045713),(1370,6198795141428650868776),(1371,123709353599109),(1372,16712106167),(1373,1121514517668749490),(1374,633901772974222057192153088024),(1375,16912449577),(1376,262470492037476332793191841836),(1377,140754200461527),(1379,140754200461495),(1380,1098981675319402643),(1381,117110606307475),(1382,968383332164452484),(1383,1117016417277452433),(1384,16980582593),(1385,9445872513898734166197),(1386,64078713818876617916153884),(1387,13023815693936053395461),(1389,1013415480079679516),(1390,100615851286676),(1391,106115154387079),(1392,9445872513898734067869),(1393,1139527814249865237),(1394,106690655276233193636855816),(1395,707149264069992583),(1396,210013633888318),(1397,1139527817807241364),(1398,860288146155643045),(1399,3416373),(1400,1153060607593439420),(1401,2793781),(1402,135254360342663),(1403,1139532766214004893),(1404,100617059377302),(1405,29319845709414273399390228),(1406,3514709),(1407,9297843613625530097688),(1409,1153060607593250925),(1410,1031448024155627655),(1411,8301994186211859808392),(1412,436899197338763296),(1413,116010759012502),(1414,1121522216397611177),(1416,1531270607113969684),(1418,869294244422164616),(1419,84122774044758),(1420,703187724824897537175839735820),(1421,1720443783642538031),(1422,118208439959606),(1423,2398346975799809458208),(1424,3121461),(1425,37783433305389451108917273),(1426,4612122896731656658969),(1427,4612122897831369613337),(1428,1391681012522254396),(1429,11806353092075787296797),(1430,2398346975800010735636),(1431,1711436584387518493),(1433,16712122581),(1434,117111746961556),(1435,1445688469291941908),(1436,84122707067025),(1438,208915598639164),(1439,12986944728738600034321),(1440,106390084249001693230407705),(1441,136348636086288),(1442,3121463),(1444,4612122919272450531357),(1445,188022595969046),(1447,4612100385331395133472),(1448,720662262310830213),(1449,1396146124611772457),(1451,125909249728676),(1452,1400688211777126460),(1453,37783433305389451108974621),(1455,841892317581220102634742194196),(1456,3449175),(1457,96718677692073663508422681),(1458,12987070831177568067609),(1459,923325895078453383),(1460,1711498158918287452),(1461,9298258017367942070468),(1462,1135037411916849288),(1464,37783433305410893599178784),(1465,1387141674270367780),(1466,1878069772278399036),(1467,32040297760945562395926534),(1468,16711868629),(1470,139102919516317),(1471,4340851632354503067912448912916500),(1472,1396149973036736550),(1473,7047205728644210851872),(1474,1724931989905834064),(1475,4612122915425703395350),(1476,26297272838396777641328665),(1477,1135033011521355909),(1478,12544222866021097578525),(1479,92368640942129),(1480,1387199404939059250),(1482,15301640233),(1483,140754200477925),(1484,15033172009),(1485,1026920778988101686),(1486,19647332235247982129479712),(1487,19647332235247982129446932),(1489,37783433354935644885319712),(1490,37783433354935644281241632),(1492,1711436586065338413),(1493,8191322748762079862938),(1494,1153027619291414685),(1495,3579091711206292094993),(1497,11806353092076122742801),(1499,4949474988139360190908788021829652),(1500,114860497212360430753120276),(1501,4612100396326712680473),(1502,1531305793096949828),(1503,8265082710607388680327),(1505,76171514123198172359172303),(1506,869298093987987519),(1507,475423382946137693177195593753),(1508,37783433354950489835978772),(1509,15200680126069894455316),(1511,1116972981131706408),(1512,1711436584052219964),(1515,18135916674775919785852948),(1516,123314344747336099095494722),(1517,11363577184513824161817),(1518,9076897063191639670932),(1519,3579060199205053530137),(1520,1265547233580154912),(1521,66498779337645340180627590),(1522,864776896871931929),(1524,26297162157928485549711380),(1525,125359358795872),(1526,1540284404713824326),(1527,7674566190327542120583),(1528,139102919499972),(1529,3800421137435417001991),(1530,27808430166941764950343700),(1531,619044981234851520566003335322),(1533,4612100385331260874784),(1534,14227767337),(1535,10330424401798990340103),(1536,869299194305052817),(1537,9298258017367942021316),(1539,1098995421160382485),(1540,1819512527936544812),(1541,69219342060625074274320518),(1543,19647258394216945212899336),(1544,15385147574503235821645),(1545,16712122597),(1546,8215069155850157857294708054753286),(1547,29319661129369800717606937),(1548,62870636653085369849487502),(1549,1878069769794920477),(1550,963862685744357416),(1551,990909026278645893),(1552,15790975927630359339028),(1553,136354743509033),(1554,1139527817807241369),(1556,84122707042440),(1557,10201374744),(1558,86321931665556),(1559,999887088206897294),(1560,1711436586065633372),(1561,7084369465202650300469),(1562,1711436586065240109),(1563,92919471218836),(1564,11806208975238779371537),(1565,4612077878327770497053),(1566,19647332212727234408218646),(1567,1013430876867526816),(1568,4503172834296305406182343509754001),(1570,19647258394216945212899348),(1571,11806479192864883712025),(1573,1585320400316006429),(1575,68725181423645),(1576,77378373754332164943773841),(1577,1026906483859988508),(1578,12544348967910376710169),(1579,4612068869480053448724),(1580,4612077878328240087065),(1581,1121514516997537945),(1582,210014909030494),(1583,66497856833787026402918545),(1584,1108009218089869510),(1585,1117010917370028164),(1586,4612068869479717904409),(1587,3468402264857574031380),(1588,869298643609600157),(1589,1107994922022486151),(1592,91819959591047),(1593,136903896260761),(1594,1153045213960839328),(1595,1153060607928934560),(1596,16912449637),(1597,9445746396066401747101),(1598,87971467567237),(1599,1711436586065633340),(1600,1396151622304178198),(1602,1153027619626958993),(1603,1153027620096721041),(1605,15053020599039849799746),(1606,9224227824150620029085),(1607,103366240837765),(1608,14227988564),(1609,117661972086867),(1610,959370086870941849),(1611,124807187701924),(1612,124806717800596),(1614,1013430327111630998),(1615,136905774383158),(1616,62870636630565721706995752),(1617,14020088513048594579485),(1618,1932061834005872648),(1619,1107986125795221654),(1620,11275116584),(1621,1071978770998018193),(1622,118211594346631),(1623,125355600699432),(1624,1121500773102297223),(1625,1139516821281816738),(1626,2031657),(1627,1441220604597608465),(1629,100616052613268),(1630,1134992874849968189),(1631,138003139313814),(1632,1441187618913329184),(1634,118209647976595),(1635,1116998822943662096),(1636,1026926828717899792),(1637,25994340335139282386731012),(1638,4612122919274463871008),(1640,1396149973036507155),(1641,1121502422369714326),(1642,1121518367436087494),(1643,16644866089),(1644,9445872513898264404125),(1646,9003002017000365400221),(1647,936862535100989575),(1648,139102516822221),(1649,136354408882380),(1651,1098981675453816980),(1652,1153045214564942031),(1653,7674638256169058181253),(1654,115464148366350408420343854),(1655,62569032400989367489888392),(1656,65893984233300869403254917),(1657,53199119357155448965939336),(1658,1585320400853245984),(1659,3137817),(1660,12987070831176964505632),(1661,208924121587772),(1662,208915598712892),(1663,14020660528483909926972),(1664,117108257243269),(1665,208915598762076),(1666,118211393142934),(1667,1711436584052031547),(1668,9150521906049991196817),(1669,136353871487108),(1671,7933032305682778603656),(1672,9298280535366078922948),(1674,10330559509787811454981),(1675,6896281739058667973788143892611076),(1676,77380587498732848476881044),(1677,210013029621815),(1678,9002898420463094104198),(1680,6641530511650326749316),(1681,8117436690524915531916),(1683,210014103363639),(1684,14647097636781151133702),(1685,547232368000732618430704918670),(1687,981902929958592674),(1688,12986944728737727643665),(1690,9150584977888808198276),(1691,36876296074709370749034521),(1692,1153045214564884685),(1694,1139547059999326365),(1695,6752228993240006836326),(1696,1117010918779699332),(1698,16643825705),(1699,4612122918174616682528),(1700,14942340134597927993410),(1701,14610298741271156064322),(1703,1004420928095387712),(1704,12987070831177568526368),(1705,12987070831177568362525),(1706,3813571725788089097428966604677465285943738412),(1708,2398346975800010866710),(1709,7859209291242790887558),(1710,118211795656837),(1712,8080520668986196787340),(1713,135254360342735),(1714,113812742217864),(1715,1026937276561686660),(1716,13960265861),(1717,73752592523240603670225044),(1718,117111143178387),(1719,29319919527918515347783700),(1720,16711868597),(1721,112713230590085),(1722,4501501003276764282912),(1723,4612149942521629999136),(1724,9298280544713135882432),(1725,6493974569610130817159),(1726,117654522871849),(1727,9187577547977009832093),(1728,11437445232199360462895),(1729,3456759802610970293228846808983953707041439748),(1731,12544240884268098854917),(1732,14020088513050138124341),(1733,1153045214095073440),(1734,140752589545625),(1735,67102983767830900373586054),(1736,37782953658532082238308398),(1737,87971199090833),(1738,66800826099900788803485832),(1739,122609909424262),(1740,1121513419298078868),(1741,99516540985477),(1742,756688860172288040),(1743,1139527814586015897),(1744,1139534415078654100),(1745,262474421489161483201370275844),(1746,16912449632),(1747,1108009217821393049),(1749,29319919527919614859411478),(1750,9076622340863711936647),(1751,702640713217089569),(1752,9335047913923944972316),(1753,37782510954692559136620573),(1754,815239503753126021),(1755,7010550965915685666961),(1756,9924825746548594450498),(1757,84628386433217747979804692),(1758,7342560826347343609896),(1759,1867817),(1760,950348592085876873),(1761,6198826668829361446952),(1762,10738671751),(1763,10268844167),(1764,6678478047391455019048),(1765,968361891083649159),(1766,529889116310689490254967406624),(1767,87971199090823),(1768,33249039131141550303870998),(1769,309514329740872988338164072470),(1770,549699785008252249069883342980),(1772,462804790350093481308189430282135533568004),(1773,106393368089208984949096488),(1774,1098999269652930707),(1775,13960249415),(1776,122113314174702019414515744),(1777,1108003720128938134),(1778,6678478045741919027240),(1779,7859128219301800099880),(1780,5111771404078734205488185505808549),(1781,1153027618351849617),(1783,12544200348022960726041),(1784,122060220457095),(1786,7121298999747663904913),(1787,1153045213960446097),(1789,1031423832416821381),(1790,29319919527921814218211350),(1791,4612122917624860639254),(1792,1031427680908771462),(1793,12617964804669589348377),(1794,1387141674270367764),(1795,1396151622304153622),(1796,18135842874288826065534996),(1797,1098999269653364869),(1798,1121517267790217349),(1799,3579051193653321211926),(1802,125908847091925),(1803,84628017354219986402648089),(1804,6936846558568276579038940627583052),(1805,12544222866020157857817),(1807,135254628819094),(1808,1135042911152996548),(1809,120960574529669),(1810,1013431976714305681),(1812,1013430876867518624),(1813,125908377288852),(1814,981899629007347752),(1815,106113140965524),(1816,8449559153044570308740),(1818,896304297314295944),(1819,210013633888339),(1820,14020088513048594620445),(1821,129757741752484),(1822,11437373174605322559513),(1823,1108003719927685270),(1824,1013431976714281105),(1825,36875853429412795251048468),(1826,1139534415212847257),(1827,139104932782273),(1828,9003074083390563582116),(1829,1098995421161300116),(1830,237502900961340),(1831,19647332235249081641074710),(1833,16711950529),(1834,1544801748974714930),(1835,1108007568822427798),(1836,1099008066820137156),(1837,125908376821907),(1838,4612149924927161950256),(1839,1108007568553951367),(1840,16980582615),(1841,9187478468785342161058),(1843,9076798001593970114695),(1844,1153060607929073821),(1846,8296352310013454361379438493581316),(1847,14093875475599671697463),(1848,1010265461440143036156815343645),(1849,14429511775),(1850,139102651064525),(1851,1585320401456799761),(1852,210013633863767),(1854,138003609215111),(1855,135805055705252),(1856,15101255815),(1857,210015110283343),(1859,125908847075476),(1860,16711983287),(1861,125909182669013),(1862,67),(1863,123708817047688),(1864,125908376780947),(1865,53171269989667405922270528087676682269),(1866,1108009217821393103),(1867,9335083943273740705945),(1869,1013396238090027156),(1870,114362498228377),(1871,56497869158021764166160151371535556628),(1872,1013431976714698905),(1873,7932955736241568268438),(1875,123707340431513),(1876,120960574726291),(1877,1139534415078768836),(1878,1121513417351659673),(1879,108312164221061),(1880,16711852215),(1881,1031424932129833108),(1882,954862087519248519),(1883,92919471218838),(1884,1031424932129874068),(1886,1139547060267884750),(1887,959381083127947397),(1888,15089733919008555704326),(1889,9298280535365206507668),(1890,134705074331846),(1891,1031441426616467592),(1893,15385147574503101579341),(1894,262470492037476332793527459884),(1895,126045163959114853190877234),(1896,15369674915),(1898,15089819494550180372486),(1899,37781330218940160975044630),(1900,123709689569415),(1902,122060220211335),(1903,968373436425642131),(1904,15385147558008279416877),(1905,13960249479),(1907,8301994206003068993669),(1908,1764733055693061634021262897496068),(1909,12618036868861837647879),(1912,959366237774938265),(1914,869299194304995473),(1915,125908511531156),(1917,37782732284083602010316825),(1918,1400686561704026167),(1919,4949474988139360298996830359486549),(1921,1720443784045273175),(1923,1720443784515035223),(1924,8449478080004202184840),(1925,136353803935839),(1926,210023565738031),(1927,210014103625815),(1928,262472003526792244406432153644),(1929,1008890439305035872),(1930,14094852772111974023247),(1931,139104865665236),(1932,1585320401457225760),(1933,1013409433303359641),(1934,136905573056566),(1935,1116979029519540358),(1936,252559716987521837668862312452),(1937,53497365864910494728634388),(1939,210469454010749894714980565017),(1940,96768365985945),(1943,3579060199205053571097),(1944,1720435537305329726),(1949,549495783079452719),(1950,122060220588179),(1951,4650222659586080175621638772194707298239266894),(1952,96768366002309),(1954,954848886466486293),(1955,119687567288493311217205314),(1956,120960574496901),(1957,990909029970133125),(1958,11437373172956055117849),(1961,12953264263),(1962,87971199082632),(1964,210015110357054),(1965,16711983319),(1966,2535563672459985595237813312790574),(1967,968361891083747475),(1968,959354691828908165),(1969,15237433991081509568537),(1970,945862663575195233759448121438),(1971,1099008066820259877),(1972,1720442135247331383),(1973,1108003718585311410),(1974,1108003718115508287),(1975,959354691829022867),(1978,340322912878049595222002457726033773895814),(1979,1265564827444174880),(1980,12282175633),(1981,123707340300424),(1982,117661570228375),(1984,102770058275970783923052564),(1985,15301697639),(1986,15089914069593136472110),(1987,10330559516384881221654),(1988,4612122914324849532953),(1990,58337201673477412225163406),(1991,135802303979684),(1992,1711473419906539573),(1993,17614360255194815450199068847160803372),(1994,247614304797877565876598923268),(1995,11363649248705133256724),(1998,1012719580079057849254460727304),(2000,9335047910075655233576),(2001,1098995421160874117),(2002,940927525594490895379565289492),(2004,1121517267790217412),(2007,106113677393944),(2009,104465886945415),(2010,999917328736501895),(2011,119860593524838),(2014,10200883224),(2015,981897982156013608),(2016,1153045214095073473),(2017,6715299436706505596949),(2018,76473708738658527365038268),(2019,14020088505352482988085),(2020,170980971102270),(2021,14905446628856040955950),(2023,118207768854673),(2024,8264952076524132671509),(2025,5756032705080064180249),(2026,87971199090704),(2027,810733705034899477),(2028,8412399899736201928725),(2029,8412526029114077519893),(2030,88520954478620),(2031,7895967656007152246870),(2032,756693258352263196),(2034,1139528367697477686),(2035,11806479192865823432752),(2036,1031427681043259561),(2037,105015642783906),(2038,10330613552982870097937),(2039,125358553489492),(2040,1067465824917815432),(2041,1121512867729563732),(2043,136903426236500),(2044,11363649248705133297709),(2045,1008906931979452512),(2047,210014908694575),(2048,11363685274753373192237),(2050,136351724003460),(2051,1116978479696093205),(2052,77379554359468629844836509),(2053,14227906644),(2054,76170776127303093832450181),(2055,959372834844680345),(2056,13023838211936069525533),(2058,136349710737540),(2060,118210453250184),(2061,37781330218939061262123040),(2063,3579060210200840953881),(2064,477895938368190719628946841733),(2065,1116971878934913049),(2066,74961075454363176883257360),(2067,6308091860250353609142682482032660),(2069,1139536611954204808),(2072,11363757328497979400217),(2074,1008928926104912016),(2075,8412404431376664789092),(2076,1026937277165666436),(2077,77682819061745439835922596),(2079,864775251229179968),(2080,1031448024021442708),(2082,135805055565988),(2084,76171329678278180971454628),(2085,1108009218089869462),(2087,8449613206687674122437),(2089,1720442132025958439),(2091,9003002017000365203609),(2092,1121522215592165524),(2093,138553766936679),(2094,4058720597061365383200),(2095,227806659927573427674333478929),(2096,136897519943744),(2098,117660898623622),(2100,17614299400537759427590288122937810964),(2102,129757741392005),(2103,9298280545261885071573),(2104,1117016417277452494),(2105,7895909108658213396501),(2106,9298258017366935437508),(2108,15827743311141397766173),(2109,135805055344773),(2110,841829452995864751357164568580),(2111,99516339626118),(2112,1139528367697231896),(2113,1139528367697362984),(2114,100067437764742),(2115,819748051920945286),(2116,73752555629771149290963079),(2118,2535563671855448907461402672087084),(2119,563003285574426644),(2120,1585320401322582033),(2122,959350843269759108),(2123,959354691829022854),(2125,210015110283311),(2126,1117016417478811854),(2128,139104932602039),(2129,123709488275639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695798 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ddc406810f0af9 0x29f46688395009e 0x21c443b87e50526 0x2a9a027c15310fa) (w 0x8ac5218449191a 0x3e00a800e8527 0x15f62f085971bf9 0x203607f810f1bb1)) (q (w 0xbc24a9c3cd05bd 0x2e7a4abc5bf0ba6 0x99479049958782 0x2e7c5ce814b021a) (w 0xe2c1c684111c9e 0x1734178426586aa 0x10444a945cd8b76 0x95a4e0c97911c2))) (q (q (w 0x2c8438842578472 0x23844a386731466 0xdb44e289791376 0x1bdc77e8c8093bf) (w 0x27ae28d82f093cf 0x33e2389c6730e25 0xe8c848457b8af6 0x35824facfed0747)) (q (w 0xf3c34949f78456 0x3da443f8b629407 0x3d9a50bc6f70822 0xf3c5d1901b0ce2) (w 0xc3c0a78264943b 0x285c15984111c9e 0x9961aa8221079e 0xace3868b211c09)))) (q (q (q (w 0x38f44f3869716b1 0x1bdc0a983cf1ab2 0x4241ed82b28d2f 0xf64800870c93cf) (w 0x11cc72c8904942f 0x19c42c885ad12c2 0x220c5048d890e1e 0x30cc4ad86f718ba)) (q (w 0x3a24000896911b2 0x288672986d1161a 0x256c4b383d519f9 0xf6c6518cfe9457) (w 0x1b944218b330002 0x229a515c6f71456 0x24c04888c904ba 0x28dc18a88c8945f))) (q (q (w 0x31ac27d85490922 0x28bc250849f08c6 0x44d785ad022e 0x2ccc30b86190d6e) (w 0x327c3788ab91086 0x27f44bf8969197a 0x1ff43ae8a2514fa 0x28ac43e887110ee)) (q (w 0x177c01a8a211ca6 0x28de5138cfc9457 0x210c4a38a3993fa 0x236c47388e50dca) (w 0x177c5108a2b11b2 0x26ba510c0351ca6 0x239c51482df0562 0x416a8411128e))))) (q (q (q (q (w 0x16b4314897685bf 0x282467e870f12fa 0x236c4fe83db1106 0x394c00082df12fe) (w 0x25f216fc0350dee 0x28a64bf89478cae 0x3a7475b90391ef9 0x2c340498d9b148e)) (q (w 0x1b5437786bd1ae2 0x28ee32b88c69457 0x1fc44f8ea90035 0x120424f8d690122) (w 0x54c4a789f30ad2 0x1a1c51d843101e6 0x22145b0888b0ffa 0x274a00dc6f7152e))) (q (q (w 0x28ac00d8cbd19fa 0x28a454b88831412 0x35c430b86150c32 0x1bdc16f86f1161a) (w 0x288401a8e530bbe 0x115c0a881ec8037 0x26ea079c11113e6 0x3d6c4b144578bee)) (q (w 0xdda22bc4571d12 0x33fa079c11101e6 0x259a2b4c9611d12 0x1b4c5998ab920de) (w 0x33f422b80f30ad2 0x22143ae8a0916c2 0xd42ef888b1106 0x127c5b3849081e7)))) (q (q (q (w 0x9745178fb7114e 0x1ff42fb85f90be6 0x3a244e98cfd10fa 0x177c0798c5d12d2) (w 0x1bc430c86170036 0x259a079c0350dee 0x2c3455c8f1d1472 0x177c07980010daa)) (q (w 0x38d474e40f3806a 0x28e446344578126 0x115c45c88c91d12 0x3cc37886170c32) (w 0x3ce00d80350bbe 0x29322b4cf1b0001 0x436a8b0d1572 0x3ce01a80f3079e))) (q (q (w 0x256c510ce89128d 0x3ce0798e5312fe 0x125c250807f0921 0x17cc41a82f108de) (w 0x394c4be85f70bf2 0x17e6729897f0cae 0x28ae0008b0d128d 0x292e463866d1375)) (q (w 0x195c464866d1379 0x15a45868d711496 0x2a62525c5df0002 0x115a51bc3cf146e) (w 0x115e378823f0c2e 0x3e40889041135d 0x10442cd89d31192 0xf3c51b845705aa)))))) (q (q (q (q (q (w 0xd42ef85f91496 0x1bba00dc0f30036 0x338445f40f38d7a 0x38f22fcc90508af) (w 0x6a51bc4111f92 0x1874778401b9492 0x1bbc00086bd148e 0x259c46386f105aa)) (q (w 0xac432b86d31572 0xf8a158c7090c52 0xac630082b11492 0xb540008b0d1475) (w 0x1b4451d461d9192 0xd4464861d0e02 0x3a9c4b3461d9492 0x8cc48c8eb68e03))) (q (q (w 0x1c0632b870110a2 0x195c4d68e3911c9 0x15a44418b0d1412 0x1c0416a8f690002) (w 0x15a601a86f70d0e 0x452082330609 0x3ada380c093060b 0xc548324a4b83aa)) (q (w 0x514640803d12d2 0x3adc7aa8eb50292 0x8cc1b68093186e 0x16b459e887d0fca) (w 0x1c041e7861f11ce 0xd430e8569135e 0x251a01ec2b11492 0x30dc7aa814510a2)))) (q (q (q (w 0x2924049897f0466 0x28ac30f836d1ca6 0x251a0a2ce5312fe 0x29240a28b3320de) (w 0x394c01e897f1176 0x51639981b4807b 0x6d673185b51a5d 0xac6369812b11f5)) (q (w 0x12822b4c5c51bb9 0x8dc2908623085a 0x13fc32b8a2f114e 0x444339825d09ee) (w 0x2c42216c3cf0fea 0xdf41bb870d0c72 0x10b45778a6b1412 0xf3c37b842d8222))) (q (q (w 0x1bcc05482f089ef 0x164411684ff850a 0x282460d8b3d11ca 0x31c259461d879e) (w 0x188c0bd849109aa 0xe7c7d984a1093e 0x10242908091046e 0x220c12e872b114a)) (q (w 0x1a1c4b3861d0fea 0x1b4427b89d305aa 0x1abc35886b50d6e 0x12ce01a83cf0dee) (w 0x274c26ac2d512cd 0x14e40b9856e89ef 0x8dc28c86228c3b 0x8c06145198a42))))) (q (q (q (q (w 0x1eb427284ef04da 0x29ec1be85790952 0x28243ba87c70f82 0x10342098a2515de) (w 0x1fd43fc86770cea 0x9741d988cd0fe6 0x146444c821d067a 0xa9c16a868712d6)) (q (w 0x9b61c683cf0222 0x444136869312d1 0xf400d842d079e 0x12cc55c83cf0dee) (w 0x9b601e801b006a 0x10444a98e690a75 0x2ae437486e31fca 0x6c13686cf0e66))) (q (q (w 0x2b0c4a6426d807a 0x363a1d9c6cf0e66 0x23fc37980a90cce 0x236c56d81491d02) (w 0x220c3f28c1b143e 0xaf2216cf591116 0x82c05d805b0636 0x19cc4be405b8cce)) (q (w 0x236c5c5831b93ce 0x5cc230805b0016 0x20d4630904b092a 0x60431180a90a36) (w 0x16e47f8e8106da 0x16b41ed8b291465 0x1bdc1aa8adb092b 0x15cc0a48a1e8967)))) (q (q (q (w 0x10b4445835f0fca 0xd5424a88db1eb2 0x35a4230442d8dee 0xd7c74a84890a72) (w 0x10b4204805b0c36 0x1b8c37484b31d02 0x1bdc1aa849511b6 0xecc01a8ab912b6)) (q (w 0x364202dce5312fe 0x7f45e484e10bd6 0x1bdc088859106be 0x10140f341fd8a4e) (w 0x1640bf80e90176 0x20d40d6820b0412 0x7f431180a90a42 0xdb40c08409082a))) (q (q (w 0x256c4bc815312e6 0x16c56d89791df6 0xd5479d849511b6 0x1bdc4bf8ab912b6) (w 0x16672983b3006a 0x25fc02c86d1128d 0xf400d826d1ca6 0x195c023896680b3)) (q (w 0x164405440478dee 0x13c3798fb70346 0x239c2f6822d050a 0x24944a884110cda) (w 0x11c4ee89d312d2 0x26f2023c6f70a4e 0x16e4dd804f8cae 0x1ae435e8a29008e))))))) (q (q (q (q (q (q (w 0x2ae452486ef006a 0x436a8b0d1ae2 0xf4729801b00b2 0x26bc5868fee808f) (w 0x237c1e68a6680b3 0xf8c3998e690632 0x3a244b084110d2e 0x25dc300900b135a)) (q (w 0x16602c80011ca6 0x258205dc4111dad 0xd40bfc2d51fe6 0x1b8c6b8800114be) (w 0x25dc4d780591352 0xf4729801b008e 0x2a2c00681b4808f 0x166369853119aa))) (q (q (w 0x204c76182991ba9 0x6b63698ab912d2 0x104471e895311c1 0x16ac43e87e5035a) (w 0x171438480590302 0x16d417884fd0a2a 0x3b320d6c0010b82 0x17ac53386770cea)) (q (w 0xb7c1ed810913ce 0x26044bc895b11b6 0xe3401e8001035a 0x6c02c86d31572) (w 0x171472986f70e12 0x17042da82f109c2 0xd4415e41ad808e 0x101c17a80a5054a)))) (q (q (q (w 0x366468e82b10926 0x6b45188d5b0962 0x1c243698ab91ca6 0x122c28a85c5001a) (w 0x17042da82f109fa 0xc6c46d41ad808e 0x257c0d641b592b6 0x79e12e8898835b)) (q (w 0x79c1aa8e3d13bd 0x2cf443e87fd0fca 0x1bdc38481b5079e 0x9b61098fd283fb) (w 0x2fea14cc81312d1 0xefc14c8a2904da 0x12c40fe80011596 0x29446b4809100fe))) (q (q (w 0x343698ab9093e 0x6c423041fd8b22 0x122c0d685350a9a 0x16d4178851503fa) (w 0xf472985c50b82 0x6b600d804700b2 0x2cb40d8c65712d1 0x3e41e784f704da)) (q (w 0x42ab8905036a 0x1fc2308ea90a6a 0x6d637b808b0122 0x241425085351281) (w 0x284a0fec4731d16 0x104421a87f3144a 0x31fc4e942b18dee 0x10d43fa8a090562))))) (q (q (q (q (w 0x9b2158c4110dee 0x2392136c20f1c4a 0x32f41ea82df8cae 0x1c2414c826d0562) (w 0x2ae40da81fd1452 0x6d6729800d0da6 0x26f2136c6d31afd 0x13dc0d882d50d2e)) (q (w 0x7f413680011452 0x2adc6ee846100fe 0x394c00681ad036a 0x1643698ab9007a) (w 0xbc202cc01b008e 0x170c0a28d3919d2 0x1641f181458e66 0x6e00d8601008e))) (q (q (w 0x11e1788ed90d51 0x3e3c237871705f9 0x1b4413c90450c7e 0x16660986bb0de2) (w 0x6b60498a2d15a9 0x130439284151f25 0x23040a98f4d1276 0x29c45978c35035a)) (q (w 0x22243f28a0916c2 0x179c4458883110a 0x26a44d58f071e76 0x26bc4d88c9112c2) (w 0xa4a0d6c6f7071a 0x1d2c5db83bf04ea 0x3b424a811111c2 0xd542cf86f7001a)))) (q (q (q (w 0x292c11e88e0836b 0x167c04c426d9186 0x2d6c12f8f288133 0x230c525826d088e) (w 0x1b441aa81b50132 0x1aec35c86f11eb6 0x1bdc609907b0d7e 0x29ac6088dd88133)) (q (w 0x12142418119020a 0x3c1c337908f1106 0x258c21785e70a4e 0x18cc04c8f1d12d6) (w 0x3d6c744838d0da2 0x39542b240998dee 0x409c1c986510c96 0x263c4628fd102a6))) (q (q (w 0x272437b8c4f11c6 0x149c00083551396 0x6b404c89651372 0x304c39a907b03be) (w 0x18cc00d86f11eb6 0x2660008e89071a 0x236c45d903f058d 0x25ec1db8c4f03ee)) (q (w 0x6b6744895b12ee 0x1c240d6907b1af1 0x3d6c4a641ad8da2 0x404c81ad130e) (w 0x9c202cc0590036 0x28a204cc9ff144a 0xa4445341ad80b2 0x29c41bc909104be)))))) (q (q (q (q (q (w 0x30c443e887b0eba 0x27244f186f70b3e 0x1cd400d83550cae 0x6d608881ad0de2) (w 0x25a478e81f31379 0x1cd463c80ed0cae 0x1bc400d81b50eb2 0x29c02741b5835a)) (q (w 0x21dc43d8a2514fa 0x1d642cf8c3110e2 0x46b881df0dee 0x1bc439a801b036a) (w 0x423a053d00b035a 0x1bdc2cf85270306 0x10244d288a48307 0x21ec7ac90910e1e))) (q (q (w 0x29ac57e8a25107a 0x148a0dac6f71036 0xe41df88e50e52 0x125425e82010076) (w 0x218c84384a10a82 0x259c00e808b08a6 0x5240b98abb1032 0x3b142b78e5f0912)) (q (w 0x3d6434685df0812 0x1bdc4ea800d13fa 0x1adc35a8d710002 0x60c4dd86e30dde) (w 0x271c39a89db13a6 0x14a435586f10036 0x4084064403b88c6 0x33244528af50522)))) (q (q (q (w 0x29c4597909111ca 0xec44188891412 0x1ad40da81e30a96 0x35c437780011fb6) (w 0x167c0c189bb0dc6 0x271c4d689db13a6 0x16400d8181014e 0x6b43788735001a)) (q (w 0x29e04990188077 0x179c84780f909d1 0x24c05389bb0a4e 0x1bc439a89db0b3e) (w 0x29c02740c9918e 0x289453886991856 0x167c385887110f6 0x32463c86f70ce6))) (q (q (w 0x6b4378873500b2 0x402c4d6403b8076 0x164536803b014f 0x26cc356403b8036) (w 0x1662088687034a 0x2252064c6a71511 0x388a0d2c521196e 0x304c65741ad8ba2)) (q (w 0x7ce179827e836b 0x7de017831d0cd5 0x16ec36c8f750aad 0x398449f42018e06) (w 0x9c61f8800084db 0x9fe00083551645 0x417a148cb97195d 0x3a52149c5270216))))) (q (q (q (q (w 0x1092158c6e30a62 0x3d6c65742f5895e 0xc665c289fc85fb 0x14a443c8c8b1179) (w 0xc6e2cf8bc90e16 0x322c535852903c5 0x35244fe83191106 0x1f2c19f831b0cea)) (q (w 0x3cec3e387c50ef2 0x24e449586870dee 0x4442cf89370856 0x24cc0fa83c907b2) (w 0x12dc47c431b9ca6 0x249c37284211bea 0x23cc0fa83bf0636 0xc6e44a8e531266))) (q (q (w 0xfc41b1841d1919 0x60c5498930867f 0x235418d80010daa 0x24cc49b8215043e) (w 0x373c40b431b9ca6 0xd4658a812f191e 0x22546da8dc708c1 0x1d941a888d50432)) (q (w 0xd461078e531266 0x371c6da812308c1 0x235410c889510ca 0x394c499835107e2) (w 0x83c63e4351841e 0xece07c908e86bf 0x66c0908dc508c1 0x23541af820f1b3a)))) (q (q (q (w 0x22d41a88001189e 0xbf449b431b8636 0x1a1c37b8d75183a 0x394c499859f126e) (w 0x6bc69542fd8636 0x37ac44a420b8416 0x2b0c60e431b91e6 0x24cc49b85130632)) (q (w 0xbf449786d31ca6 0x371c4818fd486a3 0xc6c46a8215116a 0xbf44978e531266) (w 0x16441a88895041e 0x30640598fbe8637 0x21a8c5cf0b7a 0x85459788b5192a))) (q (q (w 0x5a4167435f841e 0x87c18c88b5183a 0x394c49989370a26 0x376a1dbc2fd125e) (w 0x22541a885051786 0x173c2de8fbf076e 0x2824538835f11aa 0x10fc7ac88831112)) (q (w 0x23cc204843d1486 0x394c4998709126e 0x164410782fd125e 0x36f46ca431b8636) (w 0x3b0c52881290276 0x14145048c31126a 0x307478383191106 0x24dc34387091262)))))))) (q (q (q (q (q (q (q (w 0xd462e785910dee 0xd445e185fd0415 0xedc7df88950166 0x24cc47985cf0b7a) (w 0xbf449787091ca6 0x82e18d8591041e 0x22546e389031b85 0x235410a8219116a)) (q (w 0x24bc72989330416 0xed2105c20f05fa 0x32ba18dc8b50262 0x24dc3848b351d86) (w 0x24bc2398cae86a3 0x12621afc93705fa 0x19bc24080791c5a 0x154c4988c1d0a4a))) (q (q (w 0x205c1af877d2112 0x22541a8813b027a 0x377418d8181043e 0x1b4c7298933126e) (w 0x83c37b82fd125e 0x307c6ce431b8416 0x371c481819b0342 0x85410c88b5112a)) (q (w 0x83c105831b11aa 0xbf44978e531266 0x11846ae827e8417 0x5a40b98927116a) (w 0x1b8c2988e5f02f6 0x35d42ef8c1d11ea 0x1a1c49988d50b4e 0x335213fc6f7126e)))) (q (q (q (w 0x35d42ef8c1d1a5e 0x23cc2c885cf0b7a 0x1bdc49b86871266 0xbf4497820b04fe) (w 0xda43c3431b9ca6 0x5240bc818b1262 0x2b47c68ca086bf 0x29742828513112a)) (q (w 0x24cc49b88f3183a 0x14c457a43699ca6 0x1a1c1af83690dc6 0x22d407c86f7126e) (w 0xd4409d88170262 0x9fc18d8ddd1266 0x24bc3698e530416 0x7dc22f420b85fa))) (q (q (w 0x358c65580b30a72 0x23cc7df8d2f0bfa 0x16ec17a41f79c5a 0xbd63528d7484ff) (w 0x179c0a982151ba1 0x82c568893e85fb 0x2ad46dd88b48637 0x5a4717435181f2)) (q (w 0xda60988b3486bf 0x47e14a8297023d 0x1cb21dac48907c9 0x24f21dbc9f11d9a) (w 0x4441f343e58636 0x180c34f870a87e3 0x28244ff89070ace 0x3802202c7890f0e))))) (q (q (q (q (w 0x3e449a8043077e 0x241c38644078002 0x1fcc3fa89ff1412 0xf3c203441d8876) (w 0x544202818b083a 0x1a8449b86570442 0x24da024c0490d3e 0x1240c78405090a)) (q (w 0x36f2024c22102a2 0x1b1c24b84a10c6e 0x1b7423985530a6a 0x19bc2378dde831f) (w 0x2a42f986f71f7e 0x25140ac44058c46 0x101e384892911aa 0xf3c20ec13d0001))) (q (q (w 0x10964948709128a 0x1d82216cd710001 0x6440718045003e 0x1e9458c81cb0316) (w 0x1cfc148442f8f22 0x1b8c300831b126e 0x29c460e8b648523 0x17945b2443d8ff6)) (q (w 0x1e443bf8ac1108e 0x54c20583510afa 0x10241838cb1124e 0x169c21e84350876) (w 0x379c45a88d504a6 0x24ac2128ab5027a 0x24c418d89291272 0x23521a8c0010a7e)))) (q (q (q (w 0x1b945ee443d966a 0x10fe0a48153124e 0x1b4c72586bd1085 0x12f414883510002) (w 0x7c3a44447927e 0x2c640a8814d1e8e 0x1e140c5819116ca 0x1d5c6108789107a)) (q (w 0x328222fc5a70212 0x1d2403688951c5a 0x8a45f744b19256 0x141406088950142) (w 0xca42588f470c22 0x12bc25e89391256 0x306033814d0086 0x1aac01189ef0589))) (q (q (w 0x1d5c1bb837d0b2a 0x1fd44ff8aef1412 0x1f02162c3cf0fe6 0x1d741bb82dd06ae) (w 0xc1c06084b1108e 0xb145b1843b0652 0x117c46a84af126e 0xc6c49483cf0442)) (q (w 0x10c4958939097a 0xc1c6aa40c1829a 0x2d8c21d86ab06ae 0x1fec1bb895d0b2a) (w 0x1e3c577875713fe 0x8841e787890f0e 0x62c060819085bb 0x4ec094881705ba)))))) (q (q (q (q (q (w 0x117c46a8b3501f2 0x24dc49c892b0442 0xc6c49483cf097a 0x179417087068183) (w 0x2c640e583070bc2 0x1e1421a843b1aa6 0x1d5c61087f5107a 0x2352170c3cf0b4e)) (q (w 0x24e449582e106d2 0x22d418d8929097a 0x19a449443078182 0x10f42d384b18636) (w 0xc1e498830701f2 0x392c6ee8d9d00e9 0x225409885cf000a 0x83c10d822311aa))) (q (q (w 0x111c06088b5060e 0x24a449f88f30da6 0x24c425784ab0636 0x367459c40058522) (w 0x12ac57384911ae6 0x88c44a821b11aa 0x1d6148831b1252 0x372411389451a8d)) (q (w 0x24bc49f859f0636 0x1d41488931000a 0x2fcc69440c18002 0x36ac4938f4706aa) (w 0x24e4495814902ce 0x1d2c7f0819b0a4e 0x24a406083cf189e 0x167c49b84bd0636)))) (q (q (q (w 0x24c4002892f127e 0x2d0203ac0750522 0x15944ff883b0092 0x3fc6d18f470e92) (w 0x2fd46ff8dab021e 0x8845e386d5087e 0x24e44958075116a 0x24dc25e831b1252)) (q (w 0x24bc49f859f0a4e 0x1261488931000a 0x20f41108c1d1aa1 0xc6c494868514d6) (w 0x4bc00040759262 0x167c2938b7e8183 0x1d2a183c0f91262 0x4bc000843d879e))) (q (q (w 0x22d4183821b11aa 0x167c02480f900ea 0x24fc1488005125e 0x354a002c31b1252) (w 0x23544a2821b0c9a 0x27bc21e8001025e 0x1ff44ff883d10f6 0x208c40d8a6b15fa)) (q (w 0x24ac293859f0d0a 0xc6c4948937127e 0x130c0e6404981f2 0x308441e87850c26) (w 0x169c10d82e10eae 0x2ad4212813111aa 0x24e44958049125e 0x3e418d8929127e))))) (q (q (q (q (w 0x38fc2fd8fbe8093 0x240c72f816d05c3 0x249a183c92f0a62 0x167c3078407880e) (w 0xc6c49488d50436 0x40978447928a 0x1b8c183859f087a 0x24a449f80491262)) (q (w 0x12607c80050636 0x5e40bd8de5080d 0x123c6f28446825f 0x387c7df85fd0ada) (w 0x24fc7c48001025e 0x12445a8221000a 0x4be371831b1252 0x14c437182e111e9))) (q (q (w 0x249c05d800085c3 0x5240bc817b1bce 0xc6c494822105c2 0x1449f812f125e) (w 0x2002c049116a 0x10bc43e412f8712 0x1fd441e87150a1e 0x169c22f8757094a)) (q (w 0x130c1a841798442 0x169c0bc81cd0c26 0x24a411089391256 0x1d449784251262) (w 0x1e243cf831b01f2 0x1d5a0bcc791108e 0xb763c482dd0b46 0x4f4251817911a9)))) (q (q (q (w 0x24ac16e800106a2 0x24c449489371272 0x3e403a892f084a 0x168c5c1413d8636) (w 0x1bdc00083510712 0xb8c201895c82f3 0x120c01183a685bb 0x302456082a30e9e)) (q (w 0x168c162843b05ba 0x351c20684130b2a 0x307437b81790c6a 0x54c0a8814d124e) (w 0x4f40c581910292 0x24c403a892f084a 0x3e449b89391256 0x1418d89290442))) (q (q (w 0x1649f8049116a 0x387c7df8d2f1a09 0x19d4505404991e6 0x17f47df40758a1a) (w 0x5e61b28000827b 0xa8e36980f30aad 0xb1623f84850ae9 0x167c49785910545)) (q (w 0x224416ec93f000a 0x24fc1488931124e 0x88445a800502c2 0x24a41118895041e) (w 0x36d46ce41618636 0x140b080010336 0x22d41118895041e 0x58618d89290442))))))) (q (q (q (q (q (q (w 0x3843068c111079 0x24e44958c1d0dee 0x24c418d8929126e 0x24fc14882dd02c2) (w 0x66c2c38d9c81c3 0x2fea170c0010342 0x249c17082e3879e 0xc6c4948fe11976)) (q (w 0x12c2183c92f0372 0x24c449f82dd02c2 0x307416243518522 0x22d41a88001087e) (w 0x38449786d3060e 0x24dc18d89291256 0x24fc00282911262 0x2cba002c16105ba))) (q (q (w 0x3732070c9fd144e 0xb740b0831b128a 0x1649f8291000a 0x58649b86e50369) (w 0x6d6411887d1771 0x16b40da87a50399 0xb761c08000858b 0x2183c3850001)) (q (w 0xfbc00043518706 0x4de09b800086cb 0x21c0c3870001 0xdb40a0437f86fe) (w 0x4e609c80008283 0x2093c1270001 0x4ac00041238246 0x4ce09980008257)))) (q (q (q (w 0x209fc13f0001 0x1b8400043838daa 0xe1e36f8000870b 0x213bc2770001) (w 0xd8c000436186c2 0xe261f4800086c7 0x213cc2790001 0xa04000427d84fa)) (q (w 0xa0e1b682828503 0x2144c36d0511 0x291c00043a787fe 0xfbe570800087d3) (w 0x21ffc7550001 0x20dc00043fb87f6 0x101e64780008807 0x21f5c3eb0001))) (q (q (w 0x3144000442f994e 0x117e64b8000888f 0x2247cc990001 0x1c7400044af998a) (w 0x12ce67380008963 0x225bcd190001 0x366c00044bd990a 0x13a6569800089cb)) (q (w 0x227bcdfb0001 0xdb471844fd91fa 0x14666ae80008a1f 0x229cceb90001) (w 0x50c000453b9d66 0x15065f180008287 0x22a6cead0001 0x36d400045659dbe))))) (q (q (q (q (w 0x15d66ad80008acf 0x2005c36d0015 0x3e3c00041d983b2 0x161e42b80008af3) (w 0x22cac36d1fa1 0xdb47eb45ab9e12 0x183e7f480008b77 0x230dcaa50001)) (q (w 0x2b24000432b8656 0x18d681580008c3f 0x231cc36d1539 0xdb452c464b9436) (w 0x19461b68d208c9b 0x37a2334cea90001 0xdb4278466b86da 0x1a366b6800089e3))) (q (q (w 0xbda349cacb0001 0x107c00042f786da 0x1a5e6058000883f 0x188234cd07f0001) (w 0x3804000462186da 0x1aa648e80008d3f 0xcb20cac1950001 0x1764000432d86da)) (q (w 0xbae175800086db 0x2192c3250001 0xc3400045d98d2a 0x1a5640a8000861b) (w 0x236accdd0001 0x10fc000433f867e 0x151c3558bda8003 0x211221fc0250046)))) (q (q (q (w 0xbc20b8c17702e2 0x360a0bbc5bd0b9e 0x2e4471545bd821a 0x195c4dd46df96ae) (w 0x26ec2398e208dc3 0x1c244de85cf0cae 0x1c0623986e08dd3 0x26f435e86e91f52)) (q (w 0x1c1e32d89308dd3 0x26f421586e90076 0x1c5456889c48e2b 0x271459289b88e2b) (w 0x238437887350e72 0x1f6a38ac3550e2a 0x33d238ec295065e 0x17a46a48bd915ae))) (q (q (w 0xf047c2874f00b2 0x52c0a78aad1f96 0x281c58481111e4e 0x26bc02e89bc80b3) (w 0x1e475f89a28e53 0x1cb643a8cc08e57 0x9723aac51513d5 0xf3c10e833d0772)) (q (w 0xd8c1c483808773 0x31ec838862a8713 0x38aa3accd8b107e 0x15c2ba86970d8e) (w 0x1d9634684970942 0x15643bcc7cd1c91 0x268c140813f0082 0x123c32145598d1a)))))) (q (q (q (q (q (w 0x14142899024891f 0x1dfc7c688aa8eff 0x1e7e115891f0a26 0xe1203ac5a300e9) (w 0x39d472589ed164e 0x23b44e1853119c6 0x268c24684968f97 0x27b4593812b0a32)) (q (w 0x15444e18e7509a2 0x1f2c2a8c9c319c6 0x388c49647cb91da 0x205612584e48fb7) (w 0xeee5778a090775 0x125c310803108b9 0x7f474385351282 0x7f6745890508e6))) (q (q (w 0x17c448b8e6313c1 0x3a47da884a8c43 0x12247a586af0aae 0x15cc28a85f51d2a) (w 0x188417845158a62 0x3ea44f045158a2a 0x1456298851508da 0x1454310ce150c4d)) (q (w 0x206623685311f52 0x3d2409288b308b9 0x3dd400c445d8302 0x5042b9856d002e) (w 0x1abc35c8e0b0ca2 0x5200bc8190a62 0x562468573193a 0x642f880171cad)))) (q (q (q (w 0x4433480e90ae6 0x146423040179032 0x383431346699d02 0x14c400b86690282) (w 0x127200bc5151c2a 0x117422d8de30326 0x3d2440c8531098e 0x14540c088b3024a)) (q (w 0x116c0b680148327 0x22cc0c986af0aa6 0x14c40c08f49024a 0x268a00ac8190a2a) (w 0x4a471186e31d02 0x11820c9c015002e 0x388c0948193098e 0x20642988015002e))) (q (q (w 0x11d446989a2802b 0x155c35784c70aaa 0x5e40c8531002a 0x17c472b80f10b1d) (w 0x1ac474a80170032 0x206400a85570d5e 0x11cc60140158a62 0x2784762865713b2)) (q (w 0xac42fa8e950d76 0x14c400682f11a5e 0x542e085b50b86 0x75427e819a802b) (w 0x219a00bc4e51b8a 0x9242b3401980ba 0x64e1ed8ca281e3 0x33ca08ec6890239))))) (q (q (q (q (w 0x92616688ab198e 0xac65778a6b1f01 0xb3603e816d0331 0x116e09681210959) (w 0x1bc437487351389 0x26ea22ec9a91666 0x97c6c190591ff2 0x2cb41ba80f9021a)) (q (w 0x26344df86871306 0x393c0a58b1f052a 0x289450089bd06aa 0x10d43fa8aef0fe6) (w 0x367c46182210822 0x25e400d89b91216 0x1b4c55c896308ba 0x122c528445d9352))) (q (q (w 0x12b66be893088eb 0x1902263cab912c5 0x12b44dd44fd84f2 0x12b64e18181007a) (w 0xffa28ac7071379 0x271416a81431fbe 0x258c4bc87330d76 0x3a242a186f10dde)) (q (w 0x180425686d10a2a 0x10f20a1c9c3137a 0x1cfa1ffc59f1212 0x270c37887090286) (w 0x195c19589ba895b 0x9e4370432b937a 0x41ec58b82c68a87 0x195c44b89bb11c2)))) (q (q (q (w 0x26f437786f10822 0xd540a189b91386 0x27144bc871f0656 0x3a5c37042c7895a) (w 0x12b44e282c71352 0x3a2437042c7937a 0xb1c4b189bd0657 0x304c02d42c79386)) (q (w 0x94484344ad9386 0x57c58b81651fbe 0x12b44e186e51d6e 0x94628a82c70462) (w 0x21a2163c0c10341 0x12b672d8ed11b82 0x159e1ed85a70ead 0x127426984f3001d))) (q (q (w 0x1b1c23986dd0c7a 0x396c7688dc10a66 0x337c17844ad895a 0x11cc74585c11db2) (w 0x396c230807d120a 0x163e36e84ad1f46 0x2efa2dac51719bd 0x396c230858f09e6)) (q (w 0x241426886dd1f46 0x118403e849d095a 0x12b436e8fa31cb6 0x86430944d188e6) (w 0x134425044f38a26 0x11cc72d846100fa 0x1f625686dd1f46 0x3a256c3db1a8d))))))))) (q (q (q (q (q (q (q (q (w 0x2f5a007c5350a66 0x194c13044d182a6 0x179c0a98f631276 0x16aa130ca2513fe) (w 0x4ac4d1453380fe 0x12b20ecc53903b2 0x8c4eb44ad8b4e 0xbc426f873c8a73)) (q (w 0x3a2c2e28df70882 0x8744e788ed1156 0x233c4c282210426 0x268a220c20f00fa) (w 0x1b7455b85691dc6 0x273c745875508e6 0x194e32d893c8ad3 0x5044d185330f69))) (q (q (w 0x14d431b807d1da2 0x1b742a985550d8e 0x18de2b4844108e6 0xd3471582f70ef1) (w 0xbc2ac8d9501a6 0x11cc36e8009010a 0x1104215869b041e 0x42740598e8b0eaa)) (q (w 0x84445589cf0c6e 0x1f4467856911da 0x11846178e90805f 0x2cc01780a500f2) (w 0x18dc2e0909d142a 0x15a447682111156 0x233c4e78e8b0eaa 0x3a42017c20f00fa)))) (q (q (q (w 0x1e42da40a58252 0x13ec395849881a7 0x145c0598d09035e 0x136c5b3800e835f) (w 0x2940d781770aa6 0x83c23986dd1da2 0x23b410f88ab0882 0x1f4467802f042a)) (q (w 0x27fc5128a84805f 0x143c0e88552835f 0x11cc36e84f5040e 0x268a0e8c13b083a) (w 0x81e094813b08ea 0x81a17bc51308d1 0xa9c05b805303a2 0x4a409d8bcf1346))) (q (q (w 0x7462e890748253 0x12ac09485551c56 0x9c2094c4730dba 0x268c0f5807f09e2) (w 0x2d5c31e803309ba 0x1b7448a86b3001e 0x4a40bb855b08e6 0x1b6c3358b5683d7)) (q (w 0x1fc02b84730dba 0x5dc2ad813b1346 0x15e0f5841d0252 0x1b7402b863916d5) (w 0x268c03f841d08e6 0x5dc2ad81eb0276 0x1b1c48240578252 0x15e094817700ae))))) (q (q (q (q (w 0x27b4094c3cf0e59 0x3e45e785910ba2 0x29471581e90aa6 0xbc23986dd0d8e) (w 0x17445b541eb930a 0xa9c5e7855b0b9e 0x18f401982f90506 0x11cc36e81eb16ae)) (q (w 0x38ac59a81d08067 0x1b74019841d0aaa 0x8ac02b403388e6 0xbdc5a140338066) (w 0x424033802f196a 0x1f4467803311da 0xefc0a98c0e80af 0xcf45e785d912de))) (q (q (w 0x1fc045827903b2 0x233c36e893d1686 0x746033802f00fa 0xb2c06281c12121) (w 0x1fec3c5877514e2 0x144c19c87f70ff2 0x6fc57290908383 0x3120dfc5130386)) (q (w 0x27d43c681c50eea 0x70412e81bf0322 0x28420dfc3390a26 0x41c0c8806b1896) (w 0x1fdc3fd878b14e2 0x37434983bf1982 0x22ac04280791346 0x14fc4c281d1037e)))) (q (q (q (w 0x19c01789e51342 0x1f4467803311da 0x4ac247406b80ae 0x14cc04582791346) (w 0x15c0358cb507ca 0x15e23986dd1da2 0x12243d58b2513d9 0x270c1aa85510ada)) (q (w 0x159c44189fc80d7 0x38fc2ef87ab13da 0x27844b786e71a6a 0x11cc34680e900d6) (w 0xcc476807d119e 0xc407c85311c2a 0x1ae02b89c31dee 0x32b476e87cb12dd))) (q (q (w 0x14c4018806b08c2 0x15c4e18ef71c2a 0x15e019807d119e 0x1d92035c41f0735) (w 0x11cc76880310282 0x3a2c3aa803300fa 0xa3a042c057139e 0x1b7404284791b42)) (q (w 0x21602b89cf08e6 0x19c0178ca51841 0x164403e88cf0212 0x27b41ed86dd0aa6) (w 0xcc47685351d56 0x273c23980850d1a 0x16ac3da403380ae 0x118202bc0331da2)))))) (q (q (q (q (q (w 0x21677b85190256 0x3a2c06ec7550ec9 0x25ba074c4731da2 0x3e42928b0b17d2) (w 0x18403185550aa6 0x270c01784730dba 0x120403e88cf1c2a 0x1acc29a8696820f)) (q (w 0x3b4408385750a82 0x134c5b6410788e6 0x6fe23984fd0c6a 0x1ed20e0cbdf12dd) (w 0xcc239849b037e 0xce43ad4107820e 0x270c13c83bf127a 0x14c42a7836d06a2))) (q (q (w 0x273c01786dd0d96 0x164402b898501d2 0xefc3ad41bf820e 0x70436e836106a2) (w 0xce40838591005e 0x3a44e78057130a 0xb420e0c07d119e 0x1fdc33a814d0f16)) (q (w 0x311c2ea853d188a 0x16d42e689ed07aa 0x27d447689a31156 0x3e420e813f0256) (w 0x27944d084730382 0x3a44e78033005e 0x1f446781070b22 0x15e02b89850672)))) (q (q (q (w 0x23b44b785511529 0x3bdc042841d195a 0x1f446780571386 0x6fc08380e9139e) (w 0x18d426c8b6c80af 0x41c02b893d09fa 0x35da02bc03308e6 0x1d5425040e98bce)) (q (w 0xcc23989cf1d16 0x4ae244849c820f 0x11cc4f080e91386 0x27b40838033005e) (w 0x255209fc1770b22 0x3a44fe89c30bbe 0x2894702896f13c2 0x2cbc43e88710eba))) (q (q (w 0x4fc476810907b6 0xbc03e88cf0b22 0x4fe4f6810700ae 0xefc204873b028d) (w 0x25bc0a984d1140a 0x156c09d846115be 0x159c7d288ed130a 0x18040178aef1412)) (q (w 0x233c083805713da 0x1ed470a89c300fa 0x4fc23986b301f2 0x62c29c89cc8277) (w 0x4ec3c4883d0322 0x27b401789e51342 0x233c0838e151386 0x2d5c35980f900fa))))) (q (q (q (q (w 0x4ee09f847304be 0x12ac26984911d8d 0x401407a414796da 0x10840a3863d20da) (w 0x385401984730dba 0x3d20a3c7b5027e 0x41b413a90051fd6 0x1b74768863d1c76)) (q (w 0x268a0dfc7b508e6 0x23b407c855b1716 0xf3c2c4903106fa 0x233c4d08147130a) (w 0x41c02b89e500fa 0x4fc70a89c313da 0x6fc338813b0f6a 0x2e8c3df8ba4828f))) (q (q (w 0xdd408686a70e9e 0x26141e7858906fa 0x19c40a3804315be 0x1ed44f289a1037e) (w 0x1f44678107069e 0x38544e189ed0276 0x51e0178057027e 0x13443eb810d0b09)) (q (w 0x16320dfc34f16e6 0x863c78a710042 0xe4c1bc830b0b79 0x843f187d7143e) (w 0xd3c0df83c907b2 0x29e2010c15306aa 0xe4c48a87dd01f2 0x845f982970a4a)))) (q (q (q (w 0x51c4b7835502a6 0xbc4f289a10276 0x233c083805713da 0x38544e189e100fa) (w 0x4341ef4021827e 0x158c3528a5c8277 0x1414308883b13fe 0xbc09d84811d8e)) (q (w 0x15c4f081070066 0x116209dc07d119e 0x25bc57c8adf0e82 0x3b4409d814902a6) (w 0x41c300807d119e 0x842e8855b1346 0x4ee4f08653003a 0x158209fc7c71ce1))) (q (q (w 0x141476384811c6e 0x27fc51288470c22 0xcc01787870f22 0x30020a3c9e1020e) (w 0xf344c2834d0842 0xebc62e41bf877e 0x29c40e38e710f36 0x1f3c3eb8a250f0a)) (q (w 0x1b445581bf06fa 0x6444b78023003e 0x27944d081471c2e 0x23b4329810d0006) (w 0x41c46789e10276 0x179c03e802f00ae 0x1944687413b820e 0x38543d585d10912))))))) (q (q (q (q (q (q (w 0x7409d89c31dee 0x15c019807d08e6 0x4ac3d5413b8042 0x8401984731c2a) (w 0x51e24089428257 0x16440a380331d8d 0xbc083812b1386 0x179c3438a84828f)) (q (w 0x20ec0dfc9ff144a 0x16440a385050c26 0x270c4f08107005e 0x179c54241478256) (w 0x1e1a0e0ca2513fe 0xbc0e1c18b037e 0x4ac4e189e1020e 0x7160a4807d119e))) (q (q (w 0x3c644448f0f0b65 0x158c6d5883b105a 0x21cc2f38687035e 0x42448a8525038f) (w 0x5240a381c501f2 0xbc4f289a10a7e 0x15c4f081070e12 0x270c03e88cf0042)) (q (w 0x145c17841478256 0xb2405188aa838b 0x12e422c8e7712de 0x180476887410bce) (w 0x4ac4e189e1020e 0x20ec0a3807d119e 0x28e01085d1130a 0x330412e81511dd1)))) (q (q (q (w 0x4241e6818b0322 0x26844c280a311da 0x233c09d8057005e 0x1fcc09589c300fa) (w 0x275c0c540a38f0e 0x268408485e71ce2 0x4ec02b802f13ca 0x4ac4e1807d119e)) (q (w 0x74641d8787020e 0x1d8c23080af0f3d 0x137c120857705e2 0x18444558507097e) (w 0xfe42f3860d1cee 0x74447685d10ab6 0x268429f883b0146 0x1c24019802f13ca))) (q (q (w 0x1f44678021020e 0x28e0a3812b1386 0x25bc17880b90e89 0x19f457b822b041a) (w 0x3d9437a840902a6 0x1a1c62e8f31035e 0x1b742e883f90bce 0x13340e440b9944a)) (q (w 0x216c40886a30b4a 0x210418489ef0f4a 0x322c35283af108e 0x3c3c62e8e7119da) (w 0x1fbc3cb85e70d0e 0x275c3a780070e92 0x26840a8814d02a6 0x4240df842b13ca))))) (q (q (q (q (w 0xbc76880b911da 0x15c4f081070276 0x270c03e88cf0042 0x28944ff81470256) (w 0x6fc08340b98146 0x28c09589c313c2 0x3c3c19987fa828f 0x179c0e8c6870e9a)) (q (w 0x5440a689d70e9e 0x289405c8985028e 0xbc4f289a10146 0x270c4f081070276) (w 0x1f446780570256 0x27940e889848147 0x1d3c3a98a25005e 0x3bac4d0813b0a5e))) (q (q (w 0x177c02b89e113fe 0x41c09589c30146 0x148a05cc07d119e 0x126c49e84f51dea) (w 0x12041818cb30cb6 0x10240a985610832 0x3cc40d786a50dfe 0x18042ff868718ba)) (q (w 0x28944ff85df1386 0x1d243f680b90856 0x3b444ff8eeb0a5e 0x4ec01989a108e6) (w 0x233c01089e1020e 0x177c09589c300fa 0x15dc17840b98146 0x14fc0dc84df0b66)))) (q (q (q (w 0x50448a413b8e12 0x44004813b001e 0x164403e8d9709f6 0x141428385ff1d8e) (w 0x3c6473b86111156 0x177c05c883b0c1a 0x1804010812b0146 0xbc0198057020e)) (q (w 0x1f44d088cf13ca 0x22d411780168023 0x10d425c8895079a 0x14fc4938a770d02) (w 0xc6c494821b126e 0x28d40974017927a 0x1a9c3ae81bf0292 0x35d4423883b0812))) (q (q (w 0x1a1c10d860d0846 0xce2fd813c805f 0xcc17882010ad5 0x23cc6708d6315ea) (w 0xce49e86e30a62 0xcc14880151265 0x21f461a4033927a 0x1bdc3ae84cb00af)) (q (w 0x2e6599893c8147 0x235420e85c50545 0x1b944938d3705aa 0xc6c49488b50172) (w 0x24f449b86870dee 0xb5409b82e08173 0x24dc7588233124e 0x2e449e831b1252)))))) (q (q (q (q (q (w 0x1b544a086228173 0x15c42e28ddd045a 0x2e42128945079e 0xc6c49486d311e6) (w 0xd205cc709127a 0x2e649e80b9028a 0xf0c402832f0235 0x141c3e1880b07a2)) (q (w 0x86c3f9883b0c22 0xf3459b874c820f 0x27bc09787c30212 0x52435386a50812) (w 0x28940d78c5d0e5e 0x16942cb810713fe 0x12e44938687005e 0x24c449b892b1272))) (q (q (w 0xc6c494821b0066 0x3ac449e402f927a 0x222c3fe8016820f 0x3074498893715d2) (w 0x29dc05c89330066 0x24f418d8929020e 0x23544798d9e802f 0x2e44998005002e)) (q (w 0x12e445a4107927a 0x24a449b8927020e 0x24cc01989310636 0x3ea2083c93d0172) (w 0x2a0423984ed0a1e 0x174408386e5035a 0x24cc002801711aa 0x36c200bc93d0172)))) (q (q (q (w 0x13b4499832d005e 0x5c2ef86e514be 0x24f403e88b508e6 0x28dc06e8932805f) (w 0x22d401789270972 0x23cc239807d17e2 0x24c418d8929126e 0x24f400b85df0066)) (q (w 0x24f2017c937195e 0x185c0c740338de2 0x1449980330c2a 0x24d400b893d005e) (w 0x149c20240179952 0x8dc47f85211262 0x222c3fe825d112a 0x282459e859f1266))) (q (q (w 0x5c49789fd1106 0x3046c98b8e805f 0x8fc49382d51cba 0x24cc01788b51d12) (w 0x2cf42d688d50b3e 0x24bc4fe88831412 0x373c34f402f802e 0x304a019c23f0182)) (q (w 0x17cc02340b98c36 0x225413580791c82 0x249a023c8f30862 0x14499804703ba) (w 0x2e409386990e12 0xf3c01988b5045a 0xbc49983bf128a 0x1c24494893d000a))))) (q (q (q (q (w 0xbe4fe888b0ffa 0xbe017820b1279 0x24c4023cf5b1279 0x24bc01780190173) (w 0x56a017c937002e 0xb5427640dd8222 0x24a449b892f0032 0x24c400b893d0636)) (q (w 0x5844934107808e 0x188a083c93d020e 0x1af427f411b8eaa 0x8b42ef81070d72) (w 0x420c49e80051266 0x41e0178047002e 0x22d411981a50c45 0x21dc3fe8a7d18aa))) (q (q (w 0x25142d6870f10fa 0x24cc37b810711aa 0x24f418d80051252 0x11c49890830032) (w 0x5c497802f0bbe 0x11e4928018805f 0x45c083c3cd1659 0x2dc032412b924e)) (q (w 0x1c24136893c80cb 0x180401785d72106 0x1fd424340b7802e 0x39cc11481f6825f) (w 0x16440818423112a 0x2dc2e985bf0442 0x420c34386e3005e 0x24f449b8005002e)))) (q (q (q (w 0x29dc0bd80488277 0x420c2e986e30276 0x5c05b893d000a 0x3a2449e4005805e) (w 0x2de46b80188093 0x30425782cd102d 0x4ee0b482271126 0x4ec1ff8fa1127d)) (q (w 0x2dc498802f076a 0x24bc0dc8049124e 0x1600288b5002e 0x24bc744812b0859) (w 0x86c841893d002e 0x5c00288d50bae 0xe02002c601005e 0xf944944049977a))) (q (q (w 0x3e40004005800a 0xcc45a89f30a8a 0x2cf41df8945079e 0x22145358a0916c2) (w 0xbc2c88c5d1106 0xc6c494852700ba 0x24f436886f7126e 0x24bc00c80051266)) (q (w 0x282479f4001802e 0x1600c852714d6 0x220c5098e8914ed 0xbc2c88633000a) (w 0x6437b831b1252 0x42f685eb126e 0x2e400b892f127a 0x5e382833e8003)))))))) (q (q (q (q (q (w 0xcc2000c0011501 0x9fc178402f8b6e 0x31dc2e1807d04aa 0x26d2019c7370496) (w 0x50a05cc7370de2 0xcc05c812b80ba 0xc6a019c12b0f46 0xcc467801b1f7a)) (q (w 0x10dc6c58abc8067 0x6c32d831a8173 0x39147d780b88257 0xce39b86010066) (w 0x12ea05cc7371f81 0x2e639b80b904ae 0x2e605c8e531e2d 0x256421586010cc9))) (q (q (w 0x1cdc27487090d72 0x193209dc0b90b86 0x8e4315413d9d16 0x170c39b827f0eaa) (w 0x5020a1c0b90db2 0x25046748cd910be 0x3a1c09e86c30a6a 0x50c76889051d16)) (q (w 0x60405c85c30276 0x2019c7370066 0x1c0c39140b98cb2 0x147c56782fb05fe) (w 0x2e02068c0d901a2 0x105c5008a2520a6 0x5a46cf8f168277 0x196c000413d923e)))) (q (q (q (w 0x516603870e8287 0x1d0a0a3c60f0001 0x23ba0adc14b029e 0x14020b0c327109a) (w 0x15ec423815b0eba 0x4441c5838d0c26 0x69638a8962831f 0xf9a0d7c2f51add)) (q (w 0x1fd43fb8a6b0f16 0x88408881af090e 0x9e42bc8c1283a3 0x13e28a804f1376) (w 0x304a0ecc5431379 0x195c4dd863f0d76 0x13c38b81d9137a 0x13e36785150de2))) (q (q (w 0xac40d78c4b025d 0x2ccc4d485a10fce 0x26f4343898d137e 0x94446181090442) (w 0x258a097c3bf0dca 0x230c0dc812f1382 0x1172097c42b04a2 0x14541aa84111e4e)) (q (w 0x9444618221009e 0x3d040888f2283b3 0x944461804f08ba 0x44470441eb8a2a) (w 0x5240f5817083ef 0x7644b1829d15f2 0x88409788e107da 0x145412888c31216))))) (q (q (q (w 0x692097c3bf009e 0x69639a86eb158e 0x230c367812f12f2 0x26e2097c04f04a2) (w 0x4be28a812f0036 0x94446186cf0349 0x2f640e841a5809e 0x7644d48f8519ea)) (q (w 0x2bbc53889c10dbe 0x26344df87f50ff6 0x8841aa871d0d0e 0x944461801b1372) (w 0x25e435e86bb137a 0x74628a804f034a 0x1c8c4d4863b1f51 0xafc41285910b3a))) (q (q (w 0xca435088a10122 0x7445558681090e 0x26344df905d0bd2 0x88409786870d9e) (w 0x26e432b89bb0822 0x13c0d289790036 0x26f412888c30a2a 0x26ec60986bd0d72)) (w 0xdc9bd0cae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1376296),(2,1032478868691268590847188967502),(3,1805979735667294212),(5,954848893111279669),(6,163),(7,117112150016204),(8,16644874453),(9,73752776990681340564414612),(10,15101255893),(11,1139516821147459636),(12,8322211925),(13,1139547609284395063),(16,138555109974229),(21,4612140935321905438775),(23,1139534415615606849),(25,16980385985),(26,138555177050236),(27,8117414157133615939717),(29,136903426121792),(30,136904298536984),(35,391859901187727385),(36,6896623436806820511134950149881908),(37,144296507045551177302638306354150819381277),(38,3136266277794537988117),(42,104465886683271),(43,1945623766688505901),(44,9683596967738638911770524447672299038766514044953),(45,15302574166),(46,16979255381),(50,7637843850511506276487),(53,69218124440399974285623348),(55,51513264173823492832552645276297535510),(58,563003284903133216),(62,15369674905),(64,421967749017621098016838501415330152333316),(66,1031442526463115316),(76,15237573611468668723282),(81,6267574085787558647063809985314869),(82,125908376854675),(83,15302557780),(84,123709823770784),(90,837764099563708551),(91,3579060210200840953884),(92,11275133029),(93,4611978782643293782038),(94,4612068860133533679645),(96,86321931657268),(99,8412728729034286047332),(100,1589838292453859348),(101,112710479126663),(102,63473172402019598830568598410757619756),(104,2821381868268127356707595703803203007013781636),(105,113812608000135),(106,869299744127860893),(110,93694924242954495960981525),(111,25388475337674377253666820),(112,4612149942521629679645),(114,12544200348019135275027),(115,10330469431197724491796),(116,4612149942521495740448),(117,28412155116929533650141204),(118,4612122915425703338009),(120,1013394038529761332),(121,16712106195),(122,124807321936022),(123,7748727286984035891006530724184140),(125,168797668150216573936684183442075429158916),(128,274852008640747215059243237398),(129,436899745752399889),(131,2398324456700952944660),(137,11363649242107862032389),(138,702617622667501589),(141,1013431976714780832),(142,20771439044076714507358899009688223748),(143,17614360242809067532637432951517421589),(145,84122639949876),(147,86321663205428),(148,37782326356629839856009236),(149,136904298733671),(153,84122639835188),(155,117108257234996),(156,86321663090740),(157,1860053720004730927),(158,1139547055703924887),(159,58488181990143065298188617976775966749),(160,5756068780064155664437),(161,1376359),(162,940908182191144301352672788501),(163,1031427681042202664),(172,37782068102216657152507933),(173,14351864157159685283844),(176,1135023664799686749),(184,963870935705747542),(186,118209782145156),(187,121510330744989),(188,12013690932),(191,75263454253504502883164213),(193,4612149942521160179737),(194,11843201538727830822919),(196,28412966863738020437499911),(199,1393932703973687962780995878808659251452649476),(201,14020088513048594522141),(202,138548733771828),(209,208915598712924),(214,139102516387973),(215,33249039131141550169653268),(216,12214640694),(217,37782510914157413711216669),(218,15938549880221713530900),(219,74960115813791545119973398),(221,9335178527112722612397),(223,1860043277463117846),(224,1860047125753815062),(225,31133418915257762346876948),(226,119860794851473),(227,168797668353058003854129197123626290348054),(231,84122774061188),(234,87971199115396),(237,87971199090820),(238,16711606324),(239,138552828133500),(240,11419342031400631746601832842664817802642496626710),(241,12544348973407935283220),(242,117108525670534),(243,96720780832567248749510681),(244,1098995421160906885),(246,8458012418422712550114701357514758),(249,1031432078687051909),(250,4612122914324513988633),(251,25691887514817985297719318),(252,2150175607069490846926199471661060),(253,57126357077187554412101652),(254,567044548187584237018620821557),(255,105015575634054),(256,626464763342024317485643481222),(257,309514329408655926586499080214),(258,4612122915425703165972),(285,64987105338097116107686033),(291,106113140965521),(292,614076596539639133972722679824),(294,309517049934625066598818816032),(295,2941237),(296,14362550358),(297,702645111263600673),(300,1153045214363558048),(301,702645111599308821),(302,1441187618913198097),(304,124825169935404168776982532),(306,309515841156424429559739752473),(308,61964532525636311512653888),(311,10773348927599370608644),(312,106115556941876),(315,92919806599220),(316,125905424130100),(318,125905692565556),(320,125905155432500),(321,774711505958502453),(322,1126023616599310493),(323,128462463042699176935047215),(324,1026915284114505781),(329,27808503967427209403219985),(332,15302311990),(333,1842030526073356337),(335,2398355975300804952081),(338,100067236438150),(340,130868618329269356340879401),(341,2031844),(344,15384998935372755279892),(345,37783433354932895636430868),(348,136349710696585),(354,37782068079683264107937804),(355,720662262310830132),(359,959372834039341206),(361,5903665252851260752018),(362,563006582632669237),(363,6973432263148120498208),(364,102266259734690),(366,1098981675118133300),(367,125354795393052),(369,4612100385330925314080),(372,123709353992340),(373,118208238657588),(376,14631420108),(382,33249039122131600122552345),(386,123705326895156),(387,1098976176620339252),(390,8449478073406662582324),(392,1216014784571498502),(393,100617327526020),(394,118209782218905),(395,9076653868809681158276),(396,4612149942521629999184),(399,959372835784204340),(400,999899734335553686),(401,999920074092650643),(402,138546787024920),(403,954848891298914397),(405,1121513967241191510),(415,1126006022265348148),(418,609133602755144512689226924182),(421,954819199652536341),(424,1098981675118002228),(430,3925099952609621029030692009547774545323360284),(431,118210453250196),(432,12282388532),(433,12550823988),(434,106115557072948),(436,117111746961561),(439,9298258017367942070405),(440,12987070831176628543513),(441,1866130252360779871084523250941964),(447,103365100077108),(448,9002857882567748780084),(449,16712114228),(450,16443416628),(451,16443547700),(452,9002853371271070253108),(454,1491011),(455,1139533865390080096),(459,2535576055185145854442073225543724),(461,104465886920854),(465,1265564827779276817),(466,122105418914195276265070624),(467,139100905775156),(469,1153045214564941969),(471,155039394127890),(472,11363577191111498047513),(473,671105070465212501),(474,14430101657),(475,63473172362401890795986598423542865964),(476,37782916652440197487820817),(477,126035128867268016761905172),(478,1139516821147631763),(497,138555176222816),(500,990909030103982132),(501,1139514621251829812),(502,1139514621251829917),(503,9445872513898733871156),(504,56497869158019043824780075128464867353),(505,139101174472756),(509,851275997957562420),(510,32039670540121858879045636),(513,140754199961652),(515,103363288014900),(525,869299743725289634),(526,117108525670452),(532,240180014953544966570481205268),(534,16711868468),(535,1107986125392363572),(536,1441187618577653777),(542,4612100396326712680468),(543,841892317138354110433968857093),(547,77378373754321719448969268),(552,6247705145133938837241673724141572),(553,32040223973969267557703684),(555,633901773896676366566597238994),(556,77380587539282836839481501),(557,7563894739682481840262),(559,124807187562548),(560,9798992004),(563,139102516387987),(565,940932357460513302051048431620),(573,1445708812538994720),(574,1031444175731146949),(575,29319919527919614054105110),(579,6490633545776819385620021253677088),(584,117661570228358),(586,37783433251346255580471321),(596,15053020595190753755202),(598,4612122915423555682333),(599,118208037281844),(600,9445872512250003554356),(601,1098981675453546548),(602,4058720593213074628633),(603,77380587498732847335899188),(604,3800466176181140906009),(606,1153027618351751220),(608,114860939934234693262360653),(610,1711436586065436741),(611,1121530461995843638),(615,13758939272),(616,26296350433634148407255060),(618,68915486895883278216601653),(621,1098999269652930694),(623,1139536613564719249),(625,1062184593820167800035664404501),(626,87971198967860),(627,14094897806459651350560),(629,2251609936497299083896645445173292),(630,16712122420),(633,1585320401322614801),(635,1031422181739896884),(636,12544348973408069525572),(640,7870337527507329603326250598998020),(641,2398346968101550194705),(663,1540282755445891091),(669,1031424930988851252),(670,29319919527907518755242016),(678,1121513416210718772),(686,1130537661654278292),(690,968361891083739188),(694,122060220711062),(697,123709488226454),(700,135802303840308),(702,3579078225696647258134),(704,118210453495986),(705,136904231616637),(707,1031424930250530868),(709,609140252142318315476731732115),(710,58488567378209362856227501089109360644),(711,125909182619801),(714,8264825944947502260245),(717,37781330218942909888503828),(727,37782842865465004040388637),(728,4612122919271846354961),(732,3579091732650393059360),(733,702645110458195989),(742,139103053717710),(747,1135030266232471708),(749,1153045214564819104),(750,37783433354953239218593817),(759,262472306053458114634320543810),(764,77380587633871626241220818),(771,1153027620096893081),(781,135802303709236),(782,135254830145683),(783,1098981673708707892),(784,1117013668297089127),(786,37782510954681564624494617),(787,16644866151),(788,1135044010664796373),(791,122113314174702019548717088),(792,1868003),(800,129757741613220),(803,3456759802112509794809503356636015011421011972),(805,125909249073204),(807,3689691126248151072774),(808,5756068781163868618805),(817,25636462686),(819,927853683961716870),(822,4612109404625479065625),(823,4501469476429635403846),(828,37783433323428041827393568),(829,12214255657),(832,1441205211435089937),(833,138554371571884),(834,1531277205459083284),(840,136354543050768),(842,1139547611432755252),(844,86321663098932),(846,309512213530271240344721235990),(847,1031427678694064180),(852,968374536339898420),(854,4058720597062372016160),(870,29319845686869884097708052),(874,9003002017000365203508),(877,139103590695117),(886,139104933036225),(888,2097401),(889,1013431975707672733),(892,1139536064413335652),(893,1711436585125814331),(896,963887431466934358),(904,1711436585126035516),(905,37783433323421442005942301),(909,77380587570808036982833302),(910,3800322043399872307232),(912,1153060608667254972),(914,1540284404982276118),(915,1153060608197492941),(916,139102583947366),(929,1751936540138848260),(931,1769950938648330244),(932,1787965337157812228),(933,4612100396326377136148),(934,14906410421716555046944),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,15101280465),(939,15385147558008749203476),(940,9445849982156366151837),(942,3547445),(943,4612122915425703477313),(944,19948751844240868136501252),(946,8449568166841968508980),(947,3318025),(950,3350797),(952,3579091732649453518865),(954,3481873),(955,3547409),(957,1540282755446136851),(958,1121517267924459716),(959,74959894790674969426403409),(960,2629943),(961,84628386433217748785111057),(965,3449113),(967,3514649),(968,3547417),(969,932341890627543176),(972,11363757346091440709661),(973,3350811),(977,16980549716),(978,3547421),(979,3318049),(981,1139547059999383758),(982,3252517),(984,105016045478050),(985,869298643609600052),(987,1139548711078764750),(988,2398346975800010866708),(989,3547433),(990,14499618272979467206722),(992,1783483730447679532),(993,14942340130748496445506),(994,1819512527466643500),(995,1842030525603495980),(996,218259904036963),(998,16913375373),(1000,1873533183275270176),(1001,37782326446705681499455508),(1004,51177427936563469212387987540404125700),(1005,9150575969586484781190),(1007,3137847),(1008,139104932864215),(1010,3547447),(1012,307041168638461097597651427356),(1016,250093206785087918140614320157),(1022,3547457),(1023,1787984032748314628),(1024,3689691126247949647876),(1025,4611978784842451255318),(1028,28412966742131483441569812),(1030,462804790350093481308189430282136003452934),(1031,1878068121400131634),(1032,14610298737421724516418),(1033,125356540223542),(1034,1013416029299187764),(1038,2793793),(1039,549700692219197857197966205078),(1040,10330613552982870114321),(1044,16980582646),(1045,1153027619761283225),(1046,3514711),(1048,954846144130785364),(1049,119688268305299409180672066),(1052,118208238657671),(1060,14942245541958624911366),(1061,80273342496870),(1063,4612068857384754651165),(1066,14905446626656480772125),(1068,1387141674538803220),(1069,3481969),(1070,4462608014786254092587878518456456),(1072,123708212650120),(1073,4612176960270029594628),(1077,1139534415213011092),(1078,136354073264332),(1079,6752237998240103989380),(1081,3800466176182080241686),(1087,3137857),(1088,4058707070319363227680),(1091,8412679184489173270660),(1097,720662262310944901),(1102,4612140917727907209264),(1112,3579060199205053571094),(1113,10939588632),(1115,2251609936497299061378097418289205),(1118,1914090322020401200),(1119,77380587633871626778149068),(1126,4612149924927296208944),(1129,1121517267924459668),(1141,28317776302989068642130713966038496449290116964356),(1144,9298258017367942111428),(1147,3579091711206292111377),(1151,123709823836305),(1152,37782510945686460199002141),(1158,309516142797443911269879291952),(1160,7121298999746992775313),(1161,1121499673254854708),(1164,84122774044726),(1165,4612122915424159850521),(1168,968382783818088601),(1169,138555177042112),(1181,12618009843414642122777),(1187,125357211312192),(1188,8032096675654161888419171390701600),(1189,479135186863242093145582478421381026463748),(1190,1139528367697559616),(1191,495441593105834006),(1192,4612235513112969232461),(1195,139103053660317),(1206,117110270566547),(1210,170982246170686),(1221,77378373722796522057474193),(1225,3579051200253008257049),(1226,19647332230744382502076436),(1227,27808430103891370167156756),(1229,15384967400829514850324),(1230,56494056015493839418056447216622551044),(1231,869296994543485073),(1233,136349240836228),(1235,14647012062339038109700),(1259,15089828501747556081668),(1273,1540282755446382614),(1274,3579082704007037354001),(1275,8080543202377496428684),(1276,9335174032859211759703),(1277,11363577188362450542617),(1278,210015110357086),(1279,3383639),(1280,3383607),(1281,562985691240636436),(1282,18740379584583234373206036),(1283,25691961310803128658108438),(1284,3416445),(1285,37782916796576829731733536),(1286,37783433354953239219109968),(1287,4612172460519766794272),(1289,210014909030462),(1291,114859316620756203868667949),(1292,1013431976714248337),(1294,40546099102825851546246362724536041504),(1295,1396149973036736534),(1296,1121501872613285952),(1297,1531274456680013844),(1298,3383679),(1299,3137917),(1300,15302393920),(1305,11363757328498918924313),(1307,31133308234811464044945433),(1308,563006585048907836),(1309,125354526957592),(1310,1157562001754161216),(1311,210013231112254),(1312,123705327009928),(1313,106115691282594),(1314,106113140965512),(1316,16980582625),(1319,176478999003198),(1321,136350247157824),(1322,2531613),(1323,11437445226701668032534),(1326,4501469478079372591136),(1327,139104933036257),(1328,140754200477909),(1329,3449141),(1330,689133215487361088),(1332,17181360182),(1333,3416405),(1334,15302656096),(1336,3514721),(1338,436900845264027665),(1341,210015110414430),(1342,3449173),(1343,1866192158128120523177374324523020),(1347,74356059173768746019111074),(1350,210015110414398),(1351,702645111599407137),(1354,14899929223),(1357,30527775292244086355132436),(1360,1099004218327728261),(1365,1441187618577842208),(1367,8264843959344669401113),(1368,11363577185613537116185),(1369,33248928320056223494045713),(1371,123709353599109),(1373,1121514517668749490),(1375,16912449577),(1376,262470492037476332793191841836),(1382,968383332164452484),(1384,16980582593),(1387,13023815693936053395461),(1390,100615851286676),(1393,1139527814249865237),(1396,210013633888318),(1397,1139527817807241364),(1398,860288146155643045),(1399,3416373),(1400,1153060607593439420),(1401,2793781),(1402,135254360342663),(1403,1139532766214004893),(1405,29319845709414273399390228),(1406,3514709),(1407,9297843613625530097688),(1409,1153060607593250925),(1410,1031448024155627655),(1411,8301994186211859808392),(1412,436899197338763296),(1413,116010759012502),(1420,703187724824897537175839735820),(1421,1720443783642538031),(1422,118208439959606),(1426,4612122896731656658969),(1429,11806353092075787296797),(1430,2398346975800010735636),(1431,1711436584387518493),(1433,16712122581),(1435,1445688469291941908),(1436,84122707067025),(1438,208915598639164),(1439,12986944728738600034321),(1441,136348636086288),(1442,3121463),(1444,4612122919272450531357),(1445,188022595969046),(1447,4612100385331395133472),(1448,720662262310830213),(1449,1396146124611772457),(1455,841892317581220102634742194196),(1456,3449175),(1457,96718677692073663508422681),(1458,12987070831177568067609),(1460,1711498158918287452),(1464,37783433305410893599178784),(1465,1387141674270367780),(1466,1878069772278399036),(1467,32040297760945562395926534),(1468,16711868629),(1470,139102919516317),(1472,1396149973036736550),(1475,4612122915425703395350),(1476,26297272838396777641328665),(1478,12544222866021097578525),(1482,15301640233),(1483,140754200477925),(1484,15033172009),(1485,1026920778988101686),(1489,37783433354935644885319712),(1492,1711436586065338413),(1493,8191322748762079862938),(1494,1153027619291414685),(1495,3579091711206292094993),(1497,11806353092076122742801),(1499,4949474988139360190908788021829652),(1501,4612100396326712680473),(1506,869298093987987519),(1508,37783433354950489835978772),(1509,15200680126069894455316),(1512,1711436584052219964),(1516,123314344747336099095494722),(1517,11363577184513824161817),(1519,3579060199205053530137),(1520,1265547233580154912),(1522,864776896871931929),(1525,125359358795872),(1526,1540284404713824326),(1528,139102919499972),(1530,27808430166941764950343700),(1531,619044981234851520566003335322),(1533,4612100385331260874784),(1534,14227767337),(1535,10330424401798990340103),(1540,1819512527936544812),(1544,15385147574503235821645),(1545,16712122597),(1546,8215069155850157857294708054753286),(1547,29319661129369800717606937),(1551,990909026278645893),(1552,15790975927630359339028),(1553,136354743509033),(1554,1139527817807241369),(1556,84122707042440),(1557,10201374744),(1558,86321931665556),(1564,11806208975238779371537),(1565,4612077878327770497053),(1566,19647332212727234408218646),(1567,1013430876867526816),(1568,4503172834296305406182343509754001),(1571,11806479192864883712025),(1573,1585320400316006429),(1575,68725181423645),(1577,1026906483859988508),(1579,4612068869480053448724),(1580,4612077878328240087065),(1581,1121514516997537945),(1582,210014909030494),(1583,66497856833787026402918545),(1585,1117010917370028164),(1586,4612068869479717904409),(1587,3468402264857574031380),(1588,869298643609600157),(1592,91819959591047),(1593,136903896260761),(1594,1153045213960839328),(1598,87971467567237),(1599,1711436586065633340),(1603,1153027620096721041),(1605,15053020599039849799746),(1606,9224227824150620029085),(1608,14227988564),(1609,117661972086867),(1615,136905774383158),(1621,1071978770998018193),(1622,118211594346631),(1625,1139516821281816738),(1626,2031657),(1629,100616052613268),(1630,1134992874849968189),(1631,138003139313814),(1637,25994340335139282386731012),(1638,4612122919274463871008),(1640,1396149973036507155),(1641,1121502422369714326),(1643,16644866089),(1648,139102516822221),(1649,136354408882380),(1653,7674638256169058181253),(1655,62569032400989367489888392),(1656,65893984233300869403254917),(1658,1585320400853245984),(1659,3137817),(1661,208924121587772),(1662,208915598712892),(1664,117108257243269),(1665,208915598762076),(1667,1711436584052031547),(1668,9150521906049991196817),(1669,136353871487108),(1672,9298280535366078922948),(1674,10330559509787811454981),(1675,6896281739058667973788143892611076),(1677,210013029621815),(1681,8117436690524915531916),(1683,210014103363639),(1684,14647097636781151133702),(1687,981902929958592674),(1688,12986944728737727643665),(1694,1139547059999326365),(1695,6752228993240006836326),(1696,1117010918779699332),(1698,16643825705),(1700,14942340134597927993410),(1701,14610298741271156064322),(1703,1004420928095387712),(1708,2398346975800010866710),(1713,135254360342735),(1714,113812742217864),(1715,1026937276561686660),(1717,73752592523240603670225044),(1722,4501501003276764282912),(1725,6493974569610130817159),(1728,11437445232199360462895),(1729,3456759802610970293228846808983953707041439748),(1731,12544240884268098854917),(1734,140752589545625),(1736,37782953658532082238308398),(1738,66800826099900788803485832),(1739,122609909424262),(1745,262474421489161483201370275844),(1746,16912449632),(1747,1108009217821393049),(1750,9076622340863711936647),(1751,702640713217089569),(1753,37782510954692559136620573),(1755,7010550965915685666961),(1756,9924825746548594450498),(1759,1867817),(1762,10738671751),(1763,10268844167),(1765,968361891083649159),(1767,87971199090823),(1769,309514329740872988338164072470),(1772,462804790350093481308189430282135533568004),(1774,1098999269652930707),(1776,122113314174702019414515744),(1777,1108003720128938134),(1783,12544200348022960726041),(1784,122060220457095),(1791,4612122917624860639254),(1793,12617964804669589348377),(1794,1387141674270367764),(1795,1396151622304153622),(1796,18135842874288826065534996),(1797,1098999269653364869),(1798,1121517267790217349),(1799,3579051193653321211926),(1802,125908847091925),(1803,84628017354219986402648089),(1804,6936846558568276579038940627583052),(1805,12544222866020157857817),(1807,135254628819094),(1808,1135042911152996548),(1809,120960574529669),(1812,1013430876867518624),(1820,14020088513048594620445),(1822,11437373174605322559513),(1823,1108003719927685270),(1824,1013431976714281105),(1825,36875853429412795251048468),(1826,1139534415212847257),(1827,139104932782273),(1830,237502900961340),(1831,19647332235249081641074710),(1833,16711950529),(1840,16980582615),(1841,9187478468785342161058),(1843,9076798001593970114695),(1846,8296352310013454361379438493581316),(1847,14093875475599671697463),(1850,139102651064525),(1851,1585320401456799761),(1852,210013633863767),(1854,138003609215111),(1855,135805055705252),(1856,15101255815),(1857,210015110283343),(1860,16711983287),(1861,125909182669013),(1862,67),(1863,123708817047688),(1865,53171269989667405922270528087676682269),(1869,1013396238090027156),(1871,56497869158021764166160151371535556628),(1872,1013431976714698905),(1873,7932955736241568268438),(1879,108312164221061),(1880,16711852215),(1886,1139547060267884750),(1888,15089733919008555704326),(1889,9298280535365206507668),(1893,15385147574503101579341),(1894,262470492037476332793527459884),(1895,126045163959114853190877234),(1898,15089819494550180372486),(1904,15385147558008279416877),(1905,13960249479),(1907,8301994206003068993669),(1909,12618036868861837647879),(1919,4949474988139360298996830359486549),(1921,1720443784045273175),(1923,1720443784515035223),(1925,136353803935839),(1926,210023565738031),(1928,262472003526792244406432153644),(1929,1008890439305035872),(1930,14094852772111974023247),(1931,139104865665236),(1935,1116979029519540358),(1939,210469454010749894714980565017),(1943,3579060199205053571097),(1944,1720435537305329726),(1949,549495783079452719),(1950,122060220588179),(1954,954848886466486293),(1956,120960574496901),(1958,11437373172956055117849),(1961,12953264263),(1962,87971199082632),(1964,210015110357054),(1965,16711983319),(1966,2535563672459985595237813312790574),(1967,968361891083747475),(1968,959354691828908165),(1973,1108003718585311410),(1974,1108003718115508287),(1975,959354691829022867),(1979,1265564827444174880),(1980,12282175633),(1981,123707340300424),(1985,15301697639),(1986,15089914069593136472110),(1987,10330559516384881221654),(1988,4612122914324849532953),(1990,58337201673477412225163406),(1992,1711473419906539573),(1994,247614304797877565876598923268),(1995,11363649248705133256724),(1998,1012719580079057849254460727304),(2004,1121517267790217412),(2014,10200883224),(2017,6715299436706505596949),(2018,76473708738658527365038268),(2019,14020088505352482988085),(2023,118207768854673),(2026,87971199090704),(2028,8412399899736201928725),(2030,88520954478620),(2034,1139528367697477686),(2035,11806479192865823432752),(2037,105015642783906),(2038,10330613552982870097937),(2039,125358553489492),(2040,1067465824917815432),(2043,136903426236500),(2045,1008906931979452512),(2047,210014908694575),(2050,136351724003460),(2051,1116978479696093205),(2052,77379554359468629844836509),(2053,14227906644),(2054,76170776127303093832450181),(2055,959372834844680345),(2056,13023838211936069525533),(2058,136349710737540),(2060,118210453250184),(2063,3579060210200840953881),(2065,1116971878934913049),(2067,6308091860250353609142682482032660),(2074,1008928926104912016),(2075,8412404431376664789092),(2076,1026937277165666436),(2077,77682819061745439835922596),(2079,864775251229179968),(2082,135805055565988),(2084,76171329678278180971454628),(2085,1108009218089869462),(2087,8449613206687674122437),(2091,9003002017000365203609),(2093,138553766936679),(2096,136897519943744),(2098,117660898623622),(2100,17614299400537759427590288122937810964),(2105,7895909108658213396501),(2108,15827743311141397766173),(2110,841829452995864751357164568580),(2112,1139528367697231896),(2114,100067437764742),(2118,2535563671855448907461402672087084),(2119,563003285574426644),(2120,1585320401322582033),(2122,959350843269759108),(2123,959354691829022854),(2125,210015110283311),(2128,139104932602039),(2129,123709488275639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695798 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5438e841100b1 0x6c263404f8442 0x944461401b8d9e 0x4be099835e80b3) (w 0x9420d2c2bf0001 0x135c7f8412f825e 0x76613c800083a3 0xc1a0f5c8b3122d)) (q (w 0x268a103c12302f2 0x82e11888390aca 0x5b60b1816d1345 0x10b4128812f0415) (w 0x13e400c412f84a2 0x1fd43538b748417 0x111a117c4351c9e 0xfcc118891f0e76))) (q (q (w 0x8642d382d68473 0x27b4138812f11da 0x8e4455412f87e6 0x247c1b28a43025e) (w 0x8c40ed412f8c02 0x8e420381a08473 0x139423042398462 0x20540ed42559b9e)) (q (w 0x1bc409741db8496 0x4bc37889ce825f 0x2762097c23903b6 0x57c12a41db8022) (w 0x8e409784450336 0x195c01d89d8825f 0xc3409781370856 0x8e60c088b30286)))) (q (q (q (w 0x212a03dc07b0001 0x4bc09981231ea6 0x11ac27c412f8472 0x3b545358a09100e) (w 0xc6424288830a1a 0x167c293866f18ba 0x423c08c85e70dee 0x752099c12f1d1a)) (q (w 0x4540cd823998fa 0x934847820f01f2 0x4bc746813313ba 0x4ce215803a822b) (w 0x4545cc42558a7e 0x45672982550002 0x20e4230845b1ebd 0x6040f5823d18fa))) (q (q (w 0x95e32e89d283d7 0x196c473871313a5 0x31cc1da82f103d6 0x1bdc000812f06aa) (w 0x45412882551eb6 0x95637b819283d7 0x316a135c3db109d 0x94429f842b0076)) (q (w 0x7ac7ad8299022a 0x276a08ac11504a2 0x14fc7ad803b0172 0x10ac4f1801904a2) (w 0x45400c82511c8e 0x391c5bc89b68077 0x1f482d40b98076 0x2b4405c81df13c6))))) (q (q (q (q (w 0x26bc09981428173 0x164482b403b8076 0x2824597870b11ca 0x195c4e38f071106) (w 0x2e437b86d3025e 0x1af4729807d0d0e 0xec5bc82511666 0x2cbc80788e4822b)) (q (w 0x271c78388831412 0x2de412881150ce6 0x2e4097807d1ca6 0x381208ac6870076) (w 0x4ce5778a09028a 0x50a0a2c07d12cd 0x4d40ea4115822a 0xec4538fd5048e))) (q (q (w 0x169c59f41438462 0xf432e800083ab 0x50c0ea89c9007b 0xf6c67e887b14e2) (w 0x274c05c812f0302 0x2e608a803b00fa 0x239c11e8239059d 0x2e608a803b0172)) (q (w 0x27242f38b7904a1 0x1f44e980b9007a 0xee08a803b0302 0x2009c1310025) (w 0x4e41c040b98576 0x39d41008d2e822b 0x2dc20a1c48d0a62 0x37a0eac5a7042a)))) (q (q (q (w 0x25d450f40df8052 0x94c55788c483d7 0x6542938c568403 0x6564d5838f1372) (w 0x8e644682211145 0x91e10e82231189 0x94e4768213119d 0x5c2136c36b0779)) (q (w 0x91c11c417182f6 0x91e3af80188473 0x1b52102c2050031 0x316400c4279870a) (w 0xa3e608801884ff 0x2a1a148c2411315 0x3b400c42a386c2 0xae015801881db))) (q (q (w 0x162a15dc6e51b59 0xf3c1dd40ef81de 0xb2e2f384e2857f 0x62166c3cf0b35) (w 0x8d442e424d849a 0xb5e289877085a3 0x202170c6d908ad 0x8d4620408184c6)) (q (w 0xbd6088906884c7 0x9a217bc2210851 0x43c21f42698452 0x21ec293907885f7) (w 0x64e00c86f70326 0x217fc3470001 0x9cc00043078692 0xc261a0800084e7)))))) (q (q (q (q (q (w 0x2186c34d0001 0xd0c00042af855e 0x23604680008637 0x2048c0910001) (w 0x21c00040938126 0x20e0418000810f 0x203bc0770001 0x9dc000407f80fe)) (q (w 0xa7614e800084ef 0x213ac2750001 0x22c000427b84f6 0xa8615080008117) (w 0x215bc2b70001 0xaf400042b5856a 0xa0e15382828003 0x332153c663076d))) (q (q (w 0x640e340cd8cc2 0xe1c0ec8642838f 0x18f417c8282857b 0x1f44bb42838c86) (w 0x240405b432d92fa 0xcce14e8c688663 0x108458e839b0892 0xde21a0c38b02f6)) (q (w 0xd0e086818d0046 0xd1e2078be11f39 0x69c2538d171001 0x38c02280070f2e) (w 0x182c284809a800f 0xff40038d4b0586 0x2bf470d8b8d0992 0x1d244fd87690fae)))) (q (q (q (w 0x6440228ccb0e86 0x44480882b10f12 0x29544fd400781c6 0x1140038ccb039a) (w 0x44415887890322 0x1aac53f400781c6 0x8c012801f06e6 0x29f45318b5e803f)) (q (w 0x7c00381cb0f42 0x44415887890322 0x3a7c2f48730800f 0x2d4c5c08451061e) (w 0x28045128a7d14c6 0x105c088879d0f42 0x264c264894881c7 0x215420b87531916))) (q (q (w 0x105c58487490e9e 0x7361e383d70f82 0x28945c0830f0e61 0xfc4411881b0fca) (w 0x69c25384a50afe 0x44407181cd0392 0xf5c3e084170f2a 0x2fc30540e3878e)) (q (w 0x2fe3b58d4b0136 0x72405f84c30c25 0x208c53587a5107a 0x38c35283af0a8a) (w 0x1e541eb81110322 0xc3c6a58730817f 0x2e0432384650d4a 0x28941bc8e1b171a))))) (q (q (q (q (w 0x1e1c5778a6b1402 0x1ea420b80bf0f12 0xd544d3815b0f82 0xf1c088814b029e) (w 0x2bcc6c340bf87ae 0x1a071c3550226 0x139a003c215017e 0x3b343528a25108e)) (q (w 0x11943c3879107ae 0x3e1c0fb8a0717ea 0xd540718007132e 0x25fa05fc2150216) (w 0x2482085c8c90076 0x67478f848d0542 0x3812089c09302de 0x2cdc6f041c9879e))) (q (q (w 0x9ec23b900c839b 0x2bac65687da83ef 0x26a2161c5310ba2 0x40141cd430f8bee) (w 0x267c5e243498542 0xd361a983630722 0x14606d805101ad 0xe626e80390c89)) (q (w 0x118206bc0871dcd 0x5ae7aa819f02d6 0xe6a1a7c07b2031 0x73a1afc2a102fa) (w 0xaec23041cf82ca 0x378a15dc6cb0a6a 0x23c2029c48d00a6 0x11cc60987650d76)))) (q (q (q (w 0x1ec532436b870a 0x5661ea815886db 0x11821b9cf6102d5 0x6947aa8c7104f6) (w 0x2874194820f0002 0x104437b8355121a 0x359c01f849c875f 0x69414586550902)) (q (w 0x1b1c14143b78002 0x25ec08388e28507 0x307c23043bb8076 0x119c2e881a11b9e) (w 0x27444718fdd0262 0x25ec59683cf079a 0x65447143bd8076 0x2e20cac0f90182))) (q (q (w 0x21e1c1a5210a 0xe861cd83a115da 0x6a40d580b508c1 0xf0a05ac209041a) (w 0x4194757803f02ce 0x26049855f0012 0x3a241508eb1110d 0x4c41dd403f8126)) (q (w 0x3e40498d670a9a 0x11cc1c7873e8413 0x674107849d0412 0xf0c02f8c7100c6) (w 0xec05c803f12ca 0x6202fc6f10126 0x304c4d586bb075e 0x264436881d900fa))))))) (q (q (q (q (q (q (w 0x24c01d897b1392 0x8262af800900be 0x67417682890329 0x124403180610002) (w 0xec4bd8d672072 0x672030c05f0126 0xef20cac1371e26 0x37140ce820f01f2)) (q (w 0xbb400082a502ca 0x1840ca82890592 0x17c04989650412 0xe82030c55f0012) (w 0x184372886f007e 0x243c049800900be 0x28a004cb990abe 0x76429d403f8d0e))) (q (q (w 0x2600489ce80bf 0x35ea030c3c910b1 0x1b944fc416580ee 0x8261d080b8832b) (w 0x3ea2164c2a100fe 0xa0e36984730506 0xd943d9829d0545 0x171c2db82f08547)) (q (w 0x27c183830085db 0x9d431f436584ea 0x11821d0c6d70cfe 0x6921d7c07b010e) (w 0x1aa2179c2f305f2 0x26e20bec2a102fa 0xa6c25440098012 0x28405782f08537)))) (q (q (q (w 0x1182028c05101b2 0x74c0b282d10106 0xc34224826303ae 0x8f45a840a18482) (w 0x74e3aa8c3e815f 0x8fc0498c7d02d5 0x75e33f836482d7 0x18fc23186c90091)) (q (w 0xb1a024c3870c82 0x2f440f14263847e 0xb1e2cf8a6b1412 0xad2168c09304c5) (w 0xf0a17cc3990f62 0x1182031c0b900c6 0xd961868ceb00a2 0xd941ccc51d0389))) (q (q (w 0xeee186891086cb 0x21dec3bf114e 0xc3404883bb0666 0xc3404881a48667) (w 0x113c184900887a3 0x2446243df848a 0xf9e26782f087cb 0xeba1fcc3bf0775)) (q (w 0x36a0afc1a102be 0x36e114809f060e 0x399a1fed0911141 0xffe0068461159a) (w 0x9c4202c6990d3d 0x256c09788b8880f 0x106609788c6881f 0x25f220fc3c91a0d))))) (q (q (q (q (w 0xf3c15444198832 0x22c13d81a48553 0x109627082f08847 0xc5a214c13508c1) (w 0x10841af417582ea 0xd7e13a81a4862f 0xde61bb87e906f1 0x16e221bc3571329)) (q (w 0x1b9c414443f8bd2 0x2204283829a8883 0x10dc07588b70d5a 0x110408988ce81d7) (w 0x2bbc53582fa888b 0xbdc1a387f5134e 0x204414d8ac10c5e 0x16742c98bd90f86))) (q (q (w 0x3c9c1e58111086e 0x73217bc3550442 0x114a0e6c7c31f0a 0x17a40754347805a) (w 0x4442ce859305ee 0x37217bc4110442 0x37620884350f02 0x266c1be8f97068d)) (q (w 0x3e143e8834795de 0x16742c98bd91582 0x3745964435886e 0x164c0e68bd881bb) (w 0x10fa0e6c3550b3a 0x164c7c28ac11916 0xf041e584110b3a 0x1fe430188bc888f)))) (q (q (q (w 0xcbc34584391102 0xefc3908671088e 0x27942c8841101ba 0x2c0c35144479342) (w 0xc0c345885b07da 0x121c21a829b0ff2 0x3ac21b85e90c06 0x342ce85930b22)) (q (w 0xd143658ea287db 0x1164393829d19c6 0x340bd8b7d0dce 0x4441f684090556) (w 0x1d04223896f088a 0x180421585910abe 0xf9a1a2c9a113ca 0x4f411d8b7d076a))) (q (q (w 0x8845a188ab119e 0x4f600683450446 0x3e143a683470fe9 0x164c5ec87c31582) (w 0x398409e423b8b3a 0x5242ef81ea827b 0x1bd465f8e7d0822 0x37741708acd12de)) (q (w 0x440d684db0586 0xb863a0800d0a62 0x18042158591136a 0xbc21a2c13d0f46) (w 0xf9e0068d2f1aca 0x26bc32b8f5b1359 0x4f41a28b7907db 0x338c0a18d40827b)))))) (q (q (q (q (q (w 0x50e2988e751c16 0x195c0ed4345801a 0x26d221ac9e103b7 0x23b42d087a3068a) (w 0x4f6730813d0b22 0x3be178863101dd 0x2ec312810d03f1 0x8841e78411165a)) (q (w 0x7e60988c2c8177 0x25bc656896d08c1 0x342c0fc88cf0176 0x26844f285911c46) (w 0x14c42d388ed0b46 0x4f44f6859f136a 0xcd401488ea8177 0x36045b981c90816))) (q (q (w 0x1f943ae8b630876 0xa61aa83cf0ffa 0x7e6300842b1245 0xe7a05dc13d0176) (w 0x347f582d906ce 0x26d40108cd6827b 0x17ec17843458e12 0x398c3be846d1ac6)) (q (w 0x102e00686e30a62 0x1cfc32e8b971359 0x180420587090856 0x2ec2cf83450dc6) (w 0x4c446443458b22 0x4c4472440b91ce 0x17f48274437918e 0x27840088c22888b)))) (q (q (q (w 0x115e32d80ba888f 0x177c53a445993c2 0x119670a825688bb 0x25a4191841108b9) (w 0x3f3c65d82d3114e 0x444464822702d2 0x1684473859101f2 0x8ec26f842485a7)) (q (w 0x2ebc2068413114e 0x1684473859d01d6 0x164c32e89d30442 0x1b6a075c9dd1332) (w 0x15b42b78d2f0d8e 0x19744e980eb0bbe 0x1b8c17b896902f6 0x239c5be899913ba))) (q (q (w 0x732075c00d0b42 0x28045128b53147e 0x104419c84390fe6 0x3f3c065845a839b) (w 0x25a40e68223114e 0x5a41da8d3f05e2 0x2df407588c9044e 0x26bc2d088e705a6)) (q (w 0x277405d859108ca 0x11644cc834513c6 0x3ac44b340bb801a 0x2ee22b80ba81d7) (w 0x1b8c5bc8a5f1355 0x11144e341cd8176 0xf8c1e789c91472 0x398c3be85f70bbe))))) (q (q (q (q (w 0x387c08d423b801a 0x2584187822d02f6 0x26ac371855f05aa 0x7341f1823b135e) (w 0x75a0e6c0bb0b22 0x2e5c4e341d78802 0x1b8c215873f0cae 0x8ee05d8e611392)) (q (w 0x1b8c0bd904b0ea9 0x2e52169c5f70c46 0x2a8217bc65d1eb6 0x2e6c187c6d104f6) (w 0x14dc14283b90d82 0x3a043aa889908c2 0xb5445c8fc31c82 0x17dc31186e30c3a))) (q (q (w 0x280a191c22d05a6 0xc8c46489690222 0x1182169c22d05a6 0x31f441c83239eaa) (w 0xb4c11f83458126 0x39841f1823b05ee 0x73605d8591039a 0x38fc70a846d01dd)) (q (w 0x383436986510282 0x1b8c298877d11a6 0x5066098fee81df 0x4f2077c0ef07d9) (w 0x3d41cd83a1053a 0x2cb4220896481eb 0x8042d683cd07c6 0xf8a11dc5bb11c6)))) (q (q (q (w 0xb7a11dc23b0fc2 0x16b447382d39826 0x2ec2c880ef0476 0x26aa077c1cd0dc6) (w 0x11f44e9423b96f2 0x1df432e85f50be2 0x8ec32d89af1cc6 0xebc6e543a1801a)) (q (w 0x298409284610c32 0x14c473188d31c1a 0x26ba1f6c00d0dc6 0xf8c1f6817f82fe) (w 0x8ee11d83a10fc2 0x238c2d6882907c5 0xf447243a18dc6 0x3d6c3f083e30b5a))) (q (q (w 0x3bc0c0823b0742 0x3be05d8591039a 0x46a0e6c0151369 0x46e2fb822d16fa) (w 0x3bc2c880bb139e 0x273c11687588477 0x3bc11d873d0176 0x1ae4142423b8856)) (q (w 0x7321d0c5372096 0xfb64f681cd8b5a 0x25ba200c0ef1969 0x42412990a3020e) (w 0x2762206c8ed119e 0x22c32b80410072 0x2b3469789e108e2 0x1fd4577837d04be)))))))) (q (q (q (q (q (q (q (w 0x74c11b88ab04ba 0x15bc82586b50d8e 0x1b9c0bd8f3d0ada 0x10340058b2d12de) (w 0x233c0848253079a 0x2e00685f711da 0x164405d89cf0476 0x6da01cc0ef0802)) (q (w 0x26d2020c14902de 0x6de07c811710d6 0x74a200c4351369 0x25bc373904b0466) (w 0x188a209c3cd165a 0x104c10782170d22 0x6dc2fb84010082 0xe411d88ed0b22))) (q (q (w 0xfb405d80ef139e 0x3bc4e7823b11da 0x9a41f340398176 0x3be3718b968177) (w 0x6de4f1859f135d 0xde211dcaff1181 0x1ab442384170eba 0x7fa1bcc3550c22)) (q (w 0xeec15b81a500ee 0x27ec55883bf04be 0x93c1db4077861a 0x7fe048830d00ee) (w 0x93e0db8c1320b5 0x6dc127859f0281 0x1841ec8ac0836f 0x1b8c0db40619c0a)))) (q (q (q (w 0x27247ad8bea836f 0x39845bc81b7049f 0xede3438378836f 0xb621f3cce30169) (w 0x6ea1f6c0b104da 0xd9c14e82d91966 0x5ec2c0839b0d8a 0x50a209c00d0842)) (q (w 0x16440a1c00d0db2 0x33dc6934425836e 0xb9401183e10322 0x4444fd8ab108a2) (w 0x2d2011c7eb0f5e 0x269c16d801d1486 0x349c7c387c50292 0x2804512878f050e))) (q (q (w 0x8c3e787d50fae 0x3411583550d0e 0x352c429865f0047 0xe44c285df1a92) (w 0x23b42ce89a113ca 0x338a143c6330b42 0x2044455802309be 0xedc28385130f86)) (q (w 0x1c244d089e5130a 0x8e31988ed0222 0xf9a143c605050d 0x137c6788a4302e6) (w 0x2d0c0eb830d06ca 0xa1c011821f1156 0x26141158b7d13c2 0x164c46787090072))))) (q (q (q (q (w 0x26d42d088ed0b3a 0x340db89cf084a 0x8c209896e8047 0x6dc01c89850b22) (w 0x1dfc06d83ec8047 0x22ac5a1830d1a12 0x3411585050a26 0x6dc01182aa81b7)) (q (w 0x1002011c1b7196a 0x26d2143c9ed0b3e 0x8c14342db888e 0xd02011c1b7139e) (w 0x90462f41b78456 0x734476424187ea 0xe44c2803313da 0x1eb422841cd8046))) (q (q (w 0x1b041b78d0a850f 0x14dc14283a10d62 0xcc2c886f303a6 0x73401c8985048a) (w 0xefc15942e58046 0x2eac685896f006e 0x1bcc0e986670742 0x1bdc2c88e811c52)) (q (w 0x19cc4da8111048a 0x261401989ed13b2 0x73400a82e50072 0x8c2fb8023119e) (w 0x74e3458396839b 0x8e0118e530399 0x25fc172cf5b128d 0xdbe60989468683)))) (q (q (q (w 0x73401c80230681 0x382c1a790948047 0x26d43d185310aae 0x23b411e8344839b) (w 0x8c2c881cd0b42 0x27b44e78039130a 0xeba0e6c9e10cb6 0x8c0d0819b02c6)) (q (w 0x1b744ec8d4502c7 0x14c4098823d0aae 0x167c2d389b511da 0x8c2c889cf039a) (w 0x42520e6c039130a 0x67a1a0c34f01ae 0x4b478f816d00f6 0xd044da85ad11da))) (q (q (w 0x39144f6824b02c6 0xe44c28023039a 0xb940854163996a 0x8c0b1803b0302) (w 0x1c0c540238072 0xe64238ad70f22 0x2fc003852917e9 0x1e084821501c6)) (q (w 0xe608482150071 0xb6405fc26d08c1 0xa9415a827504f6 0xc3406c80b1015a) (w 0x22ac5a18505046a 0x1c848861313b2 0x2794011855f0072 0x341c582151342)))))) (q (q (q (q (q (w 0x360c0168ab08073 0x14ac1eb8aef1402 0xe601c840081b3 0xbfc139808b0349) (w 0x5d41b3829d05b2 0xc5c21085810736 0x25bc00686e702f6 0x23b44e788cf0072)) (q (w 0x278431089b48073 0x26c2bf8db881c7 0x144c17380270396 0x36cc3e987a50a1a) (w 0x38c0da81b3058a 0x8c01c89ed07b6 0x273c10a89a113ca 0x9e46788ed0212))) (q (q (w 0x9c01c84350bad 0xe62e88142804f 0x342c04e808319dd 0xc3411580b3041a) (w 0x29ac68b85008107 0x17a40a7815b0eba 0x1b34423883d15ae 0x276088861306f2)) (q (w 0x90416c8a431b6d 0xd940b981a904da 0x27410f88ab1686 0x1a1c1158b7d01b6) (w 0x10ac4d089e50046 0x273c00687090372 0x233c0138039136a 0x24412440e393c2)))) (q (q (q (w 0x22ac05980831486 0x36c2fe809d043e 0x279401186870456 0x1c240dc842b1342) (w 0x233c4e78039136a 0x9c0718d3d13c2 0xc2409e4039801a 0x1b9c0db817b05fe)) (q (w 0x9c01c808392de 0x33d456b818e8073 0x35d42f18d491916 0x19c45e540db8dee) (w 0x9d404f8a250602 0x11342048a431eb2 0x36c10f88ab061a 0xf644ec87c70f8a))) (q (q (w 0x7d432b83bf0792 0x3cec21a89b50222 0x279401189e10d0e 0x3411586f71342) (w 0xe44f680270e76 0x9c04188cf139e 0x105420b80d8804f 0x38245fa87890f0e)) (q (w 0x854707818b140a 0x1f0201cc3550212 0x41a06cc3c907b2 0x233c11088cf0212) (w 0x174436c82e081b7 0xb8c4f640e3930a 0x233c110802301c6 0x38e4e78027130a))))) (q (q (q (q (w 0x26844f2804f13c1 0x36c47680e3136a 0x273c0138985119e 0x208c3ae87d8809f) (w 0xcd41978045003e 0x10ec073819107e2 0x184c3fa87890a0e 0x26d480882b119ea)) (q (w 0x8c1e68109086a 0x233c11089a113ca 0x29c4243860c803f 0x21f443d850d0ffa) (w 0xf3c3398fc71416 0xb0c00889ed13b2 0x8844d089e50046 0x183206dc9cf130a))) (q (q (w 0x211c3a68cf51a92 0x38e3c787910ff6 0x1cc535883d2121 0x1d440ae800301ca) (w 0x2672039c0450ece 0x1fd45778a6b05f6 0x3e1c02280730e9a 0x44411080e30322)) (q (w 0x7c47680db136a 0x8c2af804f12de 0x9c4c289a113ca 0x7e65a89cf119e) (w 0xc02013c00d190d 0x1ffa022c09f04ea 0x68c26280d9005a 0x282409d8ab10a96)))) (q (q (q (w 0x1e243c38aef14d6 0x13e088874b0dee 0x1d243d380690449 0x278479d80d90f8a) (w 0x15142a5852b004a 0x1bdc30089a113ca 0x1d2c1ec83c9189e 0x26d401188cf0222)) (q (w 0x261401989ed002a 0x68c1434073803e 0x4ec43d834301b2 0x208c40d8afd0eba) (w 0x1bdc0c6818b00e6 0x13c1aa81110e96 0xcc4f68015136a 0x2794467801f130a))) (q (q (w 0xe84436404f8046 0x13c0a480738ae6 0x23b412285f70de6 0x27b400a89b5189e) (w 0x20c00f89850066 0x544da8c4f11da 0x7c4c2803313da 0x15cc82582f0809f)) (q (w 0x19040f986828107 0x11dc13d80db8846 0x39604581f681c7 0x290a083c00d05b1) (w 0x345d64143801a 0x57600683fa82b7 0x31a20b1c00d0f65 0x34659416d801a))))))) (q (q (q (q (q (q (w 0x5d600683ea82e7 0x34ba0c7c00d133d 0x3420d41a9801a 0x6d60068fea8367) (w 0x35aa0dbc00d103d 0x3414841cd801a 0x7de0068f8c83e7 0x398a112c00d0f61)) (q (w 0x3406a4241801a 0x92600684bc81ab 0x1d920fec00d03f9 0x34009426d801a) (w 0x1ae006806a8027 0x2d2143c00d1599 0x341ef40b5801a 0xa9600683328523))) (q (q (w 0xbe2050c00d0141 0x341a642b1801a 0xb16006836a8587 0x13a006c00d0545) (w 0x10344da404f996a 0x233c00f84111e4e 0x13c47683cd04a6 0x3af2151c96f06aa)) (q (w 0x7c005817b0ae6 0x3daa005c2a3009e 0x25bc20483530dce 0x1bdc1718b4f092a) (w 0x94c00589ed079a 0x7c00a89b511da 0x2e011804f119e 0x7c08dc5cb0235)))) (q (q (q (w 0x1cf43ac417b8016 0x1fd412e88ab0486 0x5ec4f683cf0eae 0x444027842b0046) (w 0x233c00f8015136a 0x4062005ccb50016 0x7e00589850126 0x196c00f404f996a)) (q (w 0x10d406e89b4803f 0x3761e6821b0abe 0x4f417982750c81 0x8244ec829d08de) (w 0xed470f886d0cae 0x2c049816f0dce 0x13c06e896f13c2 0x278432d88ed139e))) (q (q (w 0x1d743cc896e809f 0x27b412a887d062a 0x2c4c28e450496 0x22aa06ec015136a) (w 0x85c2fb8ebd1432 0x10459689ed0ae6 0x26d408b800b05aa 0x13c06e83cd002a)) (q (w 0x3a82020c9e111da 0x5ee00585f71d7a 0x31742ef82330bb5 0x95437b8871144a) (w 0x2c0bd89ed0e7a 0x544da89e10856 0x20c28d857301ba 0x25bc373800b02de))))) (q (q (q (q (w 0x106476804f0082 0x112a027cc4f13d9 0x4841d740838286 0x1c6a06ec19f0336) (w 0x21b4090828703a2 0x2df40cc88931a7a 0x27b41138169076a 0x24c089896f05aa)) (q (w 0x1d0432d80410016 0x7e4f0801f0856 0x5a42fb86f300e5 0x2c020801f047e) (w 0x274c01c88e48017 0x7e46389ad13aa 0x56c11582ff0105 0xeec02281428083))) (q (q (w 0x256c5cd8899061a 0x104450240458ce2 0x20e16a88b880e7 0x3932089cff712c1) (w 0x48620883cf0552 0x358c6a785cd0481 0x5a6371853119c2 0x15bc363830f128d)) (q (w 0x2720b7c97f0dc6 0xe2c1c6821f0a26 0x27405d889a813b 0x52401c88db16fa) (w 0x1874230808b02de 0x1c241c5838d152a 0x1a1c0b489771302 0xe637186ed12fe)))) (q (q (q (w 0x2f9444d84df1451 0x177c6a781af043e 0x5a44bb81110072 0x22ec4bf897b0d0e) (w 0x229a01cc6e30dda 0x1d7453880772122 0x26bc0d1887d10f6 0x239c7ad8b3313a6)) (q (w 0x42c4bf89e3164a 0x2ee1aa838b0dc6 0x27447781ff1159 0x276c4db862d000e) (w 0x27a43438f5b1666 0x1b8c2af88d1130e 0x1e05d838b071a 0xe3445280a1003d))) (q (q (w 0x231c101821f0716 0x97c13981430cae 0x11840a4808b0786 0x2bd41c5861d0ade) (w 0x2760168450803f 0x3f643d68ab10a96 0x68c20f87c1118e 0x29ac5048ee11a06)) (q (w 0x317444588830eba 0xd5479d801f0bbe 0x3d6c35a86f71fde 0x1c05d86e30dde) (w 0x195c5cb897c800f 0x1b8c05d80070e7e 0x1e127803916f2 0x1b8c376844112b5)))))) (q (q (q (q (q (w 0xe655d8968803f 0x1adc01c8abb1025 0x1c37186ef1eb6 0xe400f89228073) (w 0xdbc4bf4007800e 0x1e37180071ca6 0x23244f1826513a5 0x248c730800a803f)) (q (w 0x8c00580070856 0xb341a588c88073 0x2182050c41105aa 0x5044d740bb8122) (w 0x195c60988a48283 0x152423180bb114e 0x97408883770d56 0x29f443e875d0ffa))) (q (q (w 0xf8c1e78b3d10ee 0x231a0b4ca5f0c02 0x5020b7c03d1826 0xe400a816f02d2) (w 0x2c3718023000e 0x152c2628d48800f 0x2bf443e8a7b0f8a 0x1f5c3ae8a250276)) (q (w 0x1bdc1c5838d0f9e 0x2c17b8006802b 0xec6d3873e800f 0x1bbc36786b50de2) (w 0x1e00580070dc6 0x2e02080d50521 0x1c4f684351e2d 0x270c07684008047)))) (q (q (q (w 0x1d7402b4039800e 0x3cec17a80611d9a 0xda02bc1110dee 0x6dc08390050356) (w 0x10840b6844905fe 0xc842119004806f 0xde2ef80370612 0x11241cf82af2089)) (q (w 0x5241df84210736 0x158c1a981ed08c6 0x206c5b0880f0a8e 0x220c4428649090a) (w 0xdc4fe866f0132 0x27944d0805712de 0x44431986f70b22 0x16a400389c30a4e))) (q (q (w 0x16b447682450b32 0x26143848021136a 0x17b43374057939e 0x149c02b80618906) (w 0x1c4e18021136a 0x15e31386f70e12 0x2667a687df1519 0x233c01c805713c1)) (q (w 0x39b201cccb50046 0x30241a38267104e 0xdf414d8359119a 0xf3c01f83b106ee) (w 0x12a43e185270222 0xeac2ef8e18807f 0xee415f88ab104e 0x270c293811113ca))))) (q (q (q (q (w 0x26d47c489cf000e 0x21fc7f34057919e 0x390c1ab829b019a 0x19cc33b87c91812) (w 0x20cc3e1803f00ae 0x44429385a90b32 0x27944d08435136a 0x1c2439e86f70b22)) (q (w 0x1c4e183cf0856 0x15e01c8023119e 0xdf42b0802d1f29 0x44429389f31336) (w 0x31fc4ec8021136a 0x220c4428a0916c2 0x1a242f680a314f6 0xf3c37b80570946))) (q (q (w 0x268401c80230e12 0x1c4e188cf13ca 0x26d40888a22805b 0x3b3434580988073) (w 0xf641e485ed1e22 0x15c74182a680af 0x3b3c06c405787b2 0x7ac5a58417104e)) (q (w 0x17ac37b835502a6 0x37bc4da40998a5a 0x29f40ed80388147 0xe600389c310ee) (w 0xbfc0db80e32009 0x177c01b84490b92 0x10244b783030cb6 0x3d644fe80571b22)))) (q (q (q (w 0x206c4ff8a251e2a 0x149c2a289cf14a6 0x23b44da811101da 0xefc1ed86750042) (w 0x107c387870b13b2 0x27944d080390346 0x261437b8709119e 0x270c016802313c2)) (q (w 0x840514037800e 0x29ac50481a313b2 0xdc2968e791106 0x1c4e188cf13c2) (w 0x860118709005a 0xf3c59e803913c1 0x233c01680230042 0x8e358855c8043))) (q (q (w 0x1122016c30d0001 0x2b0201bc22b02da 0x37fc33c83d91eee 0x1bdc0a984d10316) (w 0x246c20a84170bce 0x1f8c4168eea8073 0x285c3e28d830e9e 0x3f413088710f9e)) (q (w 0x179c37b8355021a 0x15e48d8415082e 0x1f04604868f1565 0x28e03687490e9e) (w 0x28a032c48b00c9 0x4d480a406980d2 0x28e1188a450342 0x1c4f68f170126))))))))) (q (q (q (q (q (q (q (q (w 0x3560108985019b 0x1c4f684471e2d 0xa2c01640d581aa 0x104184816c805b) (w 0x28c010404182b6 0x13cc1e888aa81c7 0xb1c3e9883d04be 0x38c4da859f022e)) (q (w 0x26d209ac0210126 0x20ac0b6413b8146 0x323408341418c0e 0x26d416788ec82b7) (w 0x2e1c2f385b102d3 0x5b601080071386 0x5b20bdc0071e15 0x23c04488ab202a))) (q (q (w 0x1c4e18b870276 0x3dbc4d1408f8042 0x28c7a98089202a 0x23c06a40898462) (w 0xc240b9408f930a 0x65a051c44b089e 0x334010413b875e 0x8f41d98196819b)) (q (w 0x38c09a89b511da 0x24c0a480071386 0x23c4c280cd0042 0x167c2d38168819b) (w 0x27b40448f1681c7 0xdd209ac0070042 0xd540aa8d1b0102 0x22604480208103)))) (q (q (q (w 0x26d4342804d17d9 0x29f484d80810112 0x1f943ae89ff144a 0x1c3c43e887110ee) (w 0x179c09a86f701c6 0x8400389c313ca 0x3340478149130a 0x2c6c3ef8b528103)) (q (w 0x23e0a180b48113 0x149c84781891a51 0x2243e082db06aa 0x1cec0a0896f0082) (w 0x270c30089e51342 0x844c2817b000e 0x23b41ec83c90e12 0x20604080d507b6))) (q (q (w 0x12e20883550095 0x4c41b48023117d 0x276402588ed0ba2 0x27944d087410022) (w 0x20421586010042 0x27b43d18f170bce 0x22600389c30032 0x7241ba815701bd)) (q (w 0x222c05b875d1162 0x2241e78e6f1692 0x840c083550822 0x1c4e185e70102) (w 0x2de09284288113 0x59c113896d0275 0x33845fb40cd8262 0x2c2c3db81f103de))))) (q (q (q (q (w 0xa8403287ab0736 0x4942d889a313da 0x34041b9819d11da 0x88c12689b5019a) (w 0x179c04089e51342 0x59c04980071386 0x196044896f0042 0x59c0328c291155)) (q (w 0x84049808912de 0x27fc32c8e1880cb 0x11ec35585a50b2e 0x2ecc3f8853d0fe6) (w 0xf3410d85e7066e 0x2ce407c8a9a819b 0x444ec80cd1156 0x86c1e68193136a))) (q (q (w 0x19400389c313ca 0x25bc01081670102 0xae40cc40658112 0x59c4da896d0262) (w 0x13421e40cd844e 0x91c1e7859f170e 0x19447680cd0032 0x25bc01080071386)) (q (w 0x682026c0810112 0x425a032cdc7016e 0x35c125901506da 0x1340108985139e) (w 0x2614019804e8103 0x2044da804d139e 0x21c057404f91da 0x261412580dd202a)))) (q (q (q (w 0x13c02689cf0042 0x363463a886c809f 0x342040c23304b2 0xca419e88ab015a) (w 0x3d2407c80b70f72 0x1cf43d185c3039a 0x8cc1e6853f0102 0x273c010842b11da)) (q (w 0x9ac00c4081809a 0x270c0498081136a 0x25bc02780070042 0x4054583408191da) (w 0x273c01089b5156e 0x4b40724089809a 0x2de07c8a02815f 0x2bc80a80cd8336))) (q (q (w 0x17402689cf047e 0x8404980890032 0x270c4b7804f0102 0x3344b740af800e) (w 0x1344e78021047e 0x33f45a28e06819b 0x2764066814901a3 0x641e78355015e)) (q (w 0x20401080930112 0x13c00389c312de 0x2060498f7a809f 0x84027804d139e) (w 0x9ec74780da8043 0x2b40fb404d88ee 0x10cc43f8a8c809f 0x278432d80208113)))))) (q (q (q (q (q (w 0x42c0a989688043 0x9c1fb8142815f 0x3ac44b440278146 0x19604680648147) (w 0xd6404d82e706f5 0x1e6c3b681a70006 0xdc42798c4b1916 0x15fc2d383db042a)) (q (w 0x72c4fe8f59075a 0x1e945128a711632 0x21f4438887b0eba 0x26f44df898d165e) (w 0xf6c12888c3042a 0x1c00d89c50b4e 0x1c12890730042 0x211c331813e8007))) (q (q (w 0x1e1c3c8830b144a 0xf1c1eb8809140a 0x42460b81531c2e 0x256c39a8a688137) (w 0x3246ba40cd8042 0x1af42fc40c98c1a 0x3563678a610d72 0x3ea428e8517001d)) (q (w 0x195c4b384730942 0x226404880c90b22 0x3341e682d70cb6 0x25a44b889610d0e) (w 0xe3400c81090136 0x12c4e9409b8042 0x1ca4464810b00fa 0x841c6800713ba)))) (q (q (q (w 0x22ec32b832c8097 0x8400c86f10e6a 0x10445278b2a8193 0x12e02580c90d0e) (w 0x326465803b1301 0x12c468803b1245 0x512025c0210bce 0x25a44b088b90cae)) (q (w 0x179c04d80190096 0x19444d404b8006 0x83c39a88bb129a 0x234401d898680cb) (w 0x196c03286f08137 0x86c10c810b0136 0x84003804b042a 0x231c01d897c8097))) (q (q (w 0x25dc37689b680cb 0x3fda066c6e51d62 0x35e01080191d62 0x36e464807d13a5) (w 0x12e00180d70095 0x25da06bc5e701c1 0x12a06fc8c10076 0x42a070c003095a)) (q (w 0x38410a821b01ae 0xe02580030042 0x70a025c65b11cd 0x1bc439a88ef00ae) (w 0x237447381530096 0x428447740d791d2 0x3ac419380e881c3 0x35c46c80e111ce))))) (q (q (q (q (w 0x239c6098c5281af 0x35c46d40e38dca 0x239c25c88d881af 0x3ac446f40e581ae) (w 0x394092c01901d3 0x4d47c480e8826b 0xb7a06bc0d701ca 0x238400c88df00fa)) (q (w 0x39647388af000e 0x239c01d82d511b5 0x8445780e581ca 0x23642c1812481d3) (w 0x35c457803b01d2 0xc00388e10042 0xe4c3ef89fc81af 0x1cd414585e711de))) (q (q (w 0x24418686f10002 0x239c1aa81530096 0x7ea025c03b115e 0x237c7a2844904be) (w 0x3ac418683d1064e 0x1084071803b115e 0x223c02588d901c2 0x83c01d88af043e)) (q (w 0x3de407288d88077 0x2f9446d88af1b5e 0xc47080d70076 0x4182001c021000e) (w 0xd543c48aef1466 0x28f432d80268077 0x9e4bd89c907c6 0x280452b802d0725)))) (q (q (q (w 0x228c0138a330f9e 0x634107821100ce 0xd540a9803b1c2e 0x9e4bd89c90212) (w 0x26aa016d0a107c5 0xb41ed8eb104fe 0x9e4bd802712ca 0xf8a016c15300e5)) (q (w 0x9c0168965032a 0x1c1f289b90212 0x3ac44d5403b8042 0xb44b2803b189e) (w 0x238c08480270402 0xc00483e51372 0x2582001c021000e 0x17b46c8400984fe))) (q (q (w 0x27f473c8d270e1a 0x1f3c3ae8a2510fa 0x1a1c1aa8f3b06ee 0x6f42d740278dee) (w 0xb64b481211406 0x1ca201dca490041 0xec1f1404b8cb6 0xee01080030c02)) (q (w 0xe341ed8109004d 0x22ec01e832c80e7 0x256c4bf853f00e6 0x1cc61d897680e7) (w 0x394c4bc895b06aa 0x30ea039c021000e 0x35e4b489af06aa 0x25f44bb827f0079))))))) (q (q (q (q (q (q (w 0x3ac47448e5312f2 0x3861ed8021000e 0x192071ce5312fd 0x38403940658cae) (w 0x258a039c03b0006 0x1c12890731406 0x27742d7896881c3 0x61c0a981e681cb)) (q (w 0x1d5c033878f0fea 0x164405d84a11842 0x3a2c0fe84730eaa 0x195c26a40678302) (w 0x42410980e500ce 0x163c041406787b6 0x19c01e80db09aa 0xec010800301c2))) (q (q (w 0x38401d406780e6 0xb54004408380e6 0x26ba004c0d707b6 0x290205dc96904d6) (w 0x22e4049804d1232 0x135405d870905aa 0x20c004803d0176 0xec001802100ce)) (q (w 0x11c4d7400980e6 0xf6c13f8fee809b 0x2040b7404d809a 0x1b94003805b009a) (w 0x240108e891d62 0x26039803b0006 0x136109865b01c9 0x197402684d501b5)))) (q (q (q (w 0x1c2400180210c52 0x13600480730076 0x10f2016c9dd0059 0xb544b081170b5a) (w 0x1cc01d804d005a 0x3a244e9402d8012 0xb4004865d0cb6 0x4ac47340098042)) (q (w 0xb54473402d8042 0x1b94169404d91b6 0x84473804d11b2 0x24001802d0076) (w 0x2600d89c48007 0x25fc2e8873501a9 0x27c144401b93c6 0x136c7d4816508e6))) (q (q (w 0xf44186879302ee 0x8ac73b88ad0122 0x7a40a981c11076 0x26c4b886870bce) (w 0x1bbc51e87350d7a 0x6406686d30de2 0x34c178402d8036 0x11cc4a3403b97e2)) (q (w 0x39dc44d82690076 0x119c0a981bf1076 0x3092026c5e7130e 0x22ec033cb330d7a) (w 0x256c2e884db009a 0x6c016897b130e 0x6400186d3019a 0xb600380210012))))) (q (q (q (q (w 0x26dc4bb87350081 0x2400c8003005a 0xa016c0070042 0xb432d80210036) (w 0x6c02589b68037 0x840048019005a 0x3cbc4b4401b800e 0x19c464402d9d62)) (q (w 0xb64e489e3005a 0x6e40e18ae3038d 0x1e440348c148097 0x211c1e583c1074a) (w 0x1361108e7705ae 0x32c01d84731025 0x12c0a6804d1132 0xe3425c85e712d6))) (q (q (w 0x136c75882210086 0x712025c6d30ba2 0x1204451849f099e 0x20b43f98e030862) (w 0x253c3f18a0115ee 0x28dc0a98e3d0bbe 0x1fc02589650d0e 0x1c00485d109b6)) (q (w 0x12e0108eb10da6 0x12847d486c711e1 0x416c034c6d308e6 0x1ce36984db00fe) (w 0x79436685051dc5 0x416c2398ec301f2 0x54c03985910b9e 0x12c1f189710442)))) (q (q (q (w 0x2400d802d1d62 0x12e0108003000e 0x104470387df1e61 0x19c45c407386aa) (w 0x1ce34380728103 0x32c01d84731475 0x222c3fe8681111a 0x19c34384111e62)) (q (w 0x174475884db0102 0xc004802d0da6 0x1c02583e50042 0x57c06e402d8036) (w 0xb4491403b844e 0xb600d842b0042 0x17440d6828304ad 0xb401080030cb6))) (q (q (w 0x19e71182828097 0xb6016804b157d 0x1b4c2ab8e230575 0xd74306404b8262) (w 0x6fc0e3883b0a5a 0xc0dc88730bce 0x26dc39489891362 0x1c01080090032)) (q (w 0x75c0da40818442 0x13437c889f01ea 0x3f9437285e70cae 0x5240a9814d02a2) (w 0x1ca400d80030102 0x26ac4c489b1136e 0x840048019005a 0x26dc394865b000e)))))) (q (q (q (q (q (w 0x840048019005a 0x1cc394404d800e 0x2400c8113136e 0x372039c021000e) (w 0xc0398149044e 0x2400c89b72102 0x13432d8021000e 0xb44db87291356)) (q (w 0x1c01080090032 0x292401a401b8036 0x6e010801b005b 0xc8401b82ff0279) (w 0x26ea01bc4210456 0x154c2e786571c42 0x2ccc38086bd0e12 0x6c0018007137a))) (q (q (w 0x368a026c0210da6 0x54c49d83430e4a 0x1ce2f3852f06aa 0x19cc10f83bd0565) (w 0x11cc07c89d30072 0xe3437b8fa90aae 0x1af4758896913ba 0x4ca01cc6d30dde)) (q (w 0x20f43398d910132 0x179c37b8609141a 0xc3404887928103 0x13840408513114e) (w 0x8ac01c859102ee 0x1af42048417082a 0x2bc2f386ef03d6 0x27744e4897f12d2)))) (q (q (q (w 0x3ac41c686f70da6 0x22a41fc8cfa8073 0x287c03984091f22 0x204a039c70902a6) (w 0x244384859100d2 0x29c473b8eb11132 0x179c3438f071112 0x1c3c1df80448103)) (q (w 0x39dc03980810e16 0x28245b08a710982 0x22243f287910eba 0x3c1c4458883110a) (w 0x1a1c75886f70bce 0x1ce2398bea808b 0x173c32b8d11138d 0x1af438480731f52))) (q (q (w 0x11436986ef0d76 0x8400d80030072 0x1fc2304039809a 0x122c0bb40458116) (w 0x114034849d20ca 0x3b02026c473014a 0xf3c2688de1030a 0x3f4775858c80d3)) (q (w 0x13444178847021a 0xa611083cf0052 0x25a2039c00700b5 0x7e0c08709003e) (w 0x1f0c25480691025 0xf3c1108075071a 0x204a034c5e50bc2 0x7c7c180690052))))) (q (q (q (q (w 0x3ac4026838d00e6 0x1c240018021000e 0x259200fc01b0072 0x7c4e48eb105aa) (w 0x7e010801b0072 0x19c2e78e211825 0x1c2432e89d308e6 0x6c00180210cb6)) (q (w 0x102c01d401f803e 0xf92014c1b91192 0x7c00380590bce 0x231c21b803a8073) (w 0x19408540698372 0x1c24026801f00cb 0x1c01080030036 0xa451c806880e7))) (q (q (w 0x13401c8073079e 0x6c38480030042 0x42a014c007003e 0x8400f80290cb6) (w 0x197416a80da8073 0x7c014801b0072 0x1ce0a288b880d3 0x79409480d30471)) (q (w 0x5dc2e78ec301f2 0x231c23980670b22 0x2b7203ac65d0e12 0x1a403980750262) (w 0x8401480390cba 0x7e00f801b0006 0x6c00382d51379 0xe619589628053)))) (q (q (q (w 0x274a009c6d30025 0xa40a982d501a2 0x394c51483cf06aa 0x7c0038709009a) (w 0xa6400d80210006 0xc0038eb1009a 0xa6010801b0e12 0x8401480671b7d)) (q (w 0xa6001801f0b8a 0x840098e531175 0x4e0148003003e 0x1c758804d09a9) (w 0xf406d87090006 0xa400d8013003e 0x12c26a404d8042 0x36c0268067118e))) (q (q (w 0x6c0148013007a 0xc00f85c50042 0x7e07689ae8027 0x1d7441e807707f9) (w 0xe2c003882314d6 0x2f6c3d6809c8053 0x1a1c79d801501b2 0x44400389bd137e)) (q (w 0xf641e483550b3e 0x152c352865703ea 0x26f4001802903c6 0x4c4d4859f0222) (w 0x218a00ac0070036 0xdc3858171003a 0x177c2f485e31412 0x42440d78afb107a)))))))) (q (q (q (q (q (q (w 0xa94450821f0a26 0x167c37b86870842 0xc00a89630dca 0x26a408889bd0036) (w 0x196c01080070026 0x1c4dc89bd12f2 0x87c1dd889e802b 0x246c0e183bf0812)) (q (w 0x7c0a98989004e 0x26c400f805712ee 0xd7c4d640299312 0x24415286570366) (w 0x29c473b889f061a 0x1bdc2f38c5d1112 0x25dc0148961007b 0x4c00180ed003e))) (q (q (w 0x2ff200fc0150036 0x54009801f01da 0x3c44241866e803f 0x1bdc29385a9211a) (w 0x2f2433a8f108053 0xf241ec802918ce 0x149c37b80271e76 0x272c4c8802782a6)) (q (w 0xa64e481810b2a 0xc2422182ff02b5 0xc3c21186c10d92 0x3fec5f5804b8082) (w 0x108437285df006e 0x13601489651392 0x7466982c90625 0x12a42b189d70292)))) (q (q (q (w 0x19bc442848316c2 0x16a42cc804d13fa 0x1b9429389cb1322 0x272437b802912ca) (w 0x177c7fd8036803b 0x28944e389fd0096 0x15145e4881b0ce6 0x272437b8421003a)) (q (w 0x1b9429381810b2a 0x25ec32d802912ca 0x5400f89c91356 0x4c00d80030042) (w 0x28240d18dd8802b 0x220c286848514d6 0x41408c83190cde 0x423c2f380611e0e))) (q (q (w 0x167c29386f70d0e 0x4c06f80c90216 0x6c746800700b2 0x1c00a83e50042) (w 0x1bdc030803e802b 0x2eec2cc85a90a4e 0x842158582803b 0xa00ac01b002a)) (q (w 0x5401087390082 0x4c4d789770cb6 0x2e39c800a803f 0x37401d812d207d) (w 0x2e116800b1176 0x25cc00d802712b5 0x25e4088897f1302 0x1c01080151ca6))))) (q (q (q (q (w 0x28844bf401f803e 0x54010801f1ca6 0x5400180210016 0x7e32d80e28017) (w 0x2e00a80210016 0x1c4de82d50071 0x9e00d800b0042 0x37401d812d1231)) (q (w 0x3da014c8b9047e 0xafc37988271106 0x2a4142867305e2 0x8b435886b513a6) (w 0x25a464f86ef1d12 0xe344b5801c806f 0x11544ea801c8073 0x188c2ef866f1472))) (q (q (w 0x1ac435a82850eaa 0xe437286ef1d12 0x28437b8037045a 0x4442938181079e) (w 0x2eec2cc85a90b22 0x2dc0d0401d82fe 0x8fc0b5809312d2 0xb5401440379192)) (q (w 0x5ac0b74029806e 0x9c00e80290dca 0x5400980030042 0x125a00ec01b0016) (w 0xbc423780cb1b2e 0x229c2908e410be6 0x8b42c885030152 0x26bc4e98bbb0222)))) (q (q (q (w 0xf3c0098003000e 0x2c00e80150cba 0xe00e865b0036 0x46404481570239) (w 0x10446ac85a9020a 0x3a244b481211406 0xce41e789dd13a6 0x1640bf865b0cba)) (q (w 0x1c005801d0006 0xe009801b0042 0x87c19d85130189 0x1e4028400780e2) (w 0xe640c78ceb08c2 0x3c14282f08017 0x171417480a90046 0x1cec020400f845a))) (q (q (w 0x5618481068027 0x21424680530939 0x4400186e308e6 0xc16280108037) (w 0x76473f8c12803b 0x1f47de80218006 0x8400840238022 0x54c47b88a68043)) (q (w 0x7745f889690732 0x179c32d847304da 0x845248b990006 0x4400d80090046) (w 0x15e434a401b803a 0x41a00ec00307e6 0x117c31f40218712 0x2e411280548047)))))) (q (q (q (w 0x9e2013c2a1056e 0xb12014c0030b8a 0xc008801b0e12 0x118404383c28023) (w 0x133c06790348037 0x2e40318df1093e 0x24c175801b034a 0xc0ec8387040e)) (q (w 0x32d4467860100b2 0x233c0978984806f 0x642cf83308073 0xbbc17980228077) (w 0xc0ec81a5070e 0x26d401d896e8047 0xc01c80370022 0xbc42fe83fe806f))) (w 0x12dc35c867d0272 0xe9c1f78fc515e2 0xe600184af16fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,96768164429864),(1,53),(2,1032478868691268590847188967502),(3,10035465647803517247500),(4,136903559970902),(5,65893578449967244066832529),(6,9076667382909312073768),(7,123709353599124),(8,1876181),(9,9298276029015457505320),(10,869296994543566888),(11,1139516821147459636),(12,8322211925),(13,6715353517291604066344),(14,139104932602020),(15,136904297676841),(16,73750895238139336979546164),(17,125905692327976),(19,851280945893924904),(20,123709354033309),(21,454916894517534775),(22,16711950460),(23,1139534415615606849),(25,16980385985),(26,138555177050236),(27,1117018613883871256),(28,42540427928834510559392893604050796701),(29,436896998315532343),(30,288591518486423836535699097569478142394393),(34,9799016488),(35,391859901187727385),(36,841870561786871402707760619572),(39,7121240435907661799559),(44,14362001432),(45,15302574166),(46,16979255381),(47,1031424929914322984),(50,136904499003416),(53,8449478081103512387636),(55,51513264173823492832552645276297535510),(61,84121834545192),(63,9195020328),(67,84121834528808),(69,9195003944),(70,84122371432488),(71,67102504206531478458384516),(72,9731907624),(73,10268778536),(81,136903492681782),(83,15302557780),(90,67102393526067036201074820),(94,4612068860133533679645),(95,1139516821147271300),(96,86321931657268),(99,8412728729034286047332),(104,37782658398027015858307094),(111,1121512861085466648),(113,136904297988160),(115,10330469431197724491796),(117,1121521665835827254),(119,140754200338647),(120,1013394038529761332),(121,16712106195),(125,168797668150216573936684183442075429158916),(128,274852008640747215059243237398),(129,436899745752399889),(131,12483674284),(133,136896043286552),(138,73751411773994998611091508),(141,139103322169501),(143,17614360242809067532637432951517421589),(145,84122639949876),(147,86321663205428),(151,12953264180),(155,117108257234996),(156,86321663090740),(161,12953575596),(163,1031427681042202664),(172,4612068860133533548573),(174,103915527053364),(175,720660063153455144),(176,1135023664799686749),(177,106115557081140),(186,139100905914420),(188,12013690932),(190,968374534258720808),(193,4612149942521160179737),(209,208915598712924),(210,96768030212136),(212,119861197504711),(215,33249039131141550169653268),(216,12214640694),(221,9335178527112722612397),(223,1860043277463117846),(231,10268893316),(233,309518561423967999809823391788),(234,37783433305404295186980889),(235,9335083920729994043432),(236,125905154768936),(238,16711606324),(239,138552828133500),(240,11419342031400631746601832842664817802642496626710),(249,1153027619761135761),(252,138555176001601),(258,436896998315261972),(259,1098968479300739124),(261,1531277205459083332),(274,12819341489),(279,309517653216830649460676886550),(285,9298113859840010592280),(292,140750441553972),(297,1116978479695929377),(301,702645111599308821),(305,1013396238089912372),(311,10773348927599370608644),(312,106115556941876),(315,90718635196456),(318,125905692565556),(319,391859900852183065),(320,125905155432500),(327,1878068120661958733),(329,27808503967427209403219985),(332,15302311990),(333,262470492037476332793661702193),(334,100617059360808),(335,2398355975300804952081),(336,100616522227752),(341,2031844),(344,57733181580107307199561768),(346,792724804889280552),(350,1031448572635545640),(353,6288024878813300165131376854990870),(357,129661205300309603727384597),(360,1013396238089224232),(366,1098981675118133300),(374,139103322218702),(382,33249039122131600122552345),(386,123705326895156),(387,97318390079528),(388,106114751782952),(392,1216014784571498502),(397,97318524297256),(399,959372835784204340),(401,720660062146707588),(402,138546787024920),(415,1126006022265348148),(420,9150440845103512715304),(424,1098981675118002228),(432,12282388532),(433,12550823988),(447,103365100077108),(448,9002857882567748780084),(449,16712114228),(450,16443416628),(451,16443547700),(452,9002853371271070253108),(454,1491011),(455,1139533865390080096),(460,14631444625),(465,1265564827779276817),(467,139100905775156),(469,1153045214564941969),(481,819745301262811176),(488,106113879121960),(498,123159664394264),(500,990909030103982132),(505,139101174472756),(511,9076798001593969688708),(513,140754199961652),(514,1031427679298043956),(515,1031430428077113396),(519,819690320177823768),(524,1026875694917255192),(526,117108525670452),(534,16711868468),(535,1107986125392363572),(536,1441187618577653777),(538,2031829),(543,436893149622157344),(553,32040223973969267557703684),(559,124807187562548),(560,9798992004),(575,29319919527919614054105110),(599,118208037281844),(600,9445872512250003554356),(601,1098981675453546548),(602,4058720593213074628633),(604,3800466176181140906009),(623,1139536613564719249),(626,87971198967860),(629,2251609936497299083896645445173292),(630,16712122420),(635,1031422181739896884),(694,122060220711062),(697,123709488226454),(700,135802303840308),(702,3579078225696647258134),(707,1031424930250530868),(750,37783433354953239218593817),(759,262472306053458114634320543810),(781,135802303709236),(782,135254830145683),(783,1098981673708707892),(800,129757741613220),(805,125909249073204),(807,3689691126248151072774),(822,4612109404625479065625),(823,4501469476429635403846),(828,37783433323428041827393568),(829,12214255657),(833,138554371571884),(844,86321663098932),(846,309512213530271240344721235990),(886,139104933036225),(888,2097401),(893,1711436585125814331),(904,1711436585126035516),(931,1769950938648330244),(935,1823994134176776196),(940,9445849982156366151837),(944,19948751844240868136501252),(954,3481873),(955,3547409),(957,1540282755446136851),(961,84628386433217748785111057),(965,3449113),(967,3514649),(968,3547417),(969,932341890627543176),(989,3547433),(990,14499618272979467206722),(994,1819512527466643500),(998,16913375373),(1010,3547447),(1022,3547457),(1025,4611978784842451255318),(1030,462804790350093481308189430282136003452934),(1038,2793793),(1040,10330613552982870114321),(1048,954846144130785364),(1060,14942245541958624911366),(1102,4612140917727907209264),(1151,123709823836305),(1161,1121499673254854708),(1169,138555177042112),(1187,125357211312192),(1189,479135186863242093145582478421381026463748),(1192,4612235513112969232461),(1195,139103053660317),(1235,14647012062339038109700),(1274,3579082704007037354001),(1275,8080543202377496428684),(1278,210015110357086),(1280,3383607),(1284,3416445),(1287,4612172460519766794272),(1289,210014909030462),(1298,3383679),(1299,3137917),(1300,15302393920),(1311,210013231112254),(1316,16980582625),(1326,4501469478079372591136),(1333,3416405),(1334,15302656096),(1336,3514721),(1350,210015110414398),(1351,702645111599407137),(1365,1441187618577842208),(1387,13023815693936053395461),(1396,210013633888318),(1410,1031448024155627655),(1412,436899197338763296),(1433,16712122581),(1438,208915598639164),(1441,136348636086288),(1447,4612100385331395133472),(1456,3449175),(1458,12987070831177568067609),(1460,1711498158918287452),(1467,32040297760945562395926534),(1470,139102919516317),(1476,26297272838396777641328665),(1482,15301640233),(1484,15033172009),(1489,37783433354935644885319712),(1492,1711436586065338413),(1495,3579091711206292094993),(1499,4949474988139360190908788021829652),(1519,3579060199205053530137),(1533,4612100385331260874784),(1534,14227767337),(1535,10330424401798990340103),(1545,16712122597),(1557,10201374744),(1564,11806208975238779371537),(1566,19647332212727234408218646),(1571,11806479192864883712025),(1573,1585320400316006429),(1585,1117010917370028164),(1586,4612068869479717904409),(1608,14227988564),(1609,117661972086867),(1615,136905774383158),(1621,1071978770998018193),(1626,2031657),(1630,1134992874849968189),(1638,4612122919274463871008),(1640,1396149973036507155),(1643,16644866089),(1649,136354408882380),(1658,1585320400853245984),(1669,136353871487108),(1674,10330559509787811454981),(1681,8117436690524915531916),(1688,12986944728737727643665),(1694,1139547059999326365),(1701,14610298741271156064322),(1722,4501501003276764282912),(1738,66800826099900788803485832),(1746,16912449632),(1762,10738671751),(1763,10268844167),(1767,87971199090823),(1769,309514329740872988338164072470),(1793,12617964804669589348377),(1795,1396151622304153622),(1805,12544222866020157857817),(1820,14020088513048594620445),(1824,1013431976714281105),(1833,16711950529),(1856,15101255815),(1860,16711983287),(1865,53171269989667405922270528087676682269),(1869,1013396238090027156),(1880,16711852215),(1893,15385147574503101579341),(1919,4949474988139360298996830359486549),(1921,1720443784045273175),(1926,210023565738031),(1931,139104865665236),(1964,210015110357054),(1965,16711983319),(1966,2535563672459985595237813312790574),(1974,1108003718115508287),(2034,1139528367697477686),(2038,10330613552982870097937),(2047,210014908694575),(2051,1116978479696093205),(2053,14227906644),(2063,3579060210200840953881),(2065,1116971878934913049),(2067,6308091860250353609142682482032660),(2075,8412404431376664789092),(2077,77682819061745439835922596),(2082,135805055565988),(2084,76171329678278180971454628),(2093,138553766936679),(2110,841829452995864751357164568580),(2119,563003285574426644),(2120,1585320401322582033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695798 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4c6ca831d0041 0x6a41cc8cab0166 0x255c2e981d70452 0x2440ec838716fa) (w 0x352c69840218006 0x20847f689a701f6 0xc00b403f97fe 0x87c68a803e802f)) (q (w 0x5201fc59d0b26 0x1fc1b181a50046 0xe1c138840705ba 0x2a00ac00303b2) (w 0x8ac2578b7d002e 0x2da402440178006 0x8e0018a6b1412 0xe1c1bf845f1dfd))) (q (q (w 0x54c0f040418006 0x12e00186f713ca 0x16442cf803913d9 0x407c4e186010e82) (w 0x13600889b5130a 0xe426f8ce30041 0xffa010c00303b2 0x1aec36486c7022a)) (q (w 0xe600184af070e 0x20f45558cf50535 0xf142f480230fea 0x1bdc5fd8ccd077e) (w 0x40c455802113da 0x1d040ec89e5009a 0x2c2480f89c30c02 0x88400889b50822)))) (q (q (q (w 0x3a4a010c003130a 0x9467a8e1b103a 0x52c0a7876115ae 0x168411080e70322) (w 0x211c67a8e928047 0x8c3c787910ff6 0x141c21f40238442 0x401c2d081030046)) (q (w 0x1044584802111da 0x26d40c089850442 0x27b2010c9e50022 0x19c41df83f30e22) (w 0x118c15e864108be 0x20f45358a091c36 0xf442d088ab2122 0x444da801511da))) (q (q (w 0xe34010800303b2 0x252a010c96f006e 0x29c46688a3f1a2a 0x10c5008a250f16) (w 0x10143f987f70ff6 0xce42088aab1612 0x444da838d0442 0xc4b7803713ca)) (q (w 0x2ac1888f0c8047 0x342c04780430376 0x25469181390d32 0x1dd43b780c50186) (w 0x177c2f487bd144a 0x164c2ce87870f1a 0x27d47f68baf0b22 0x87c038833b0a26))))) (q (q (q (q (w 0x26d411580171156 0xc1d389e50022 0x1e2c420803e804b 0x25400387730eea) (w 0xab2003c5911a46 0x2ac160828d04de 0x1dbc6918d3d09c2 0x21243a380950f5e)) (q (w 0x1ddc5ff80c50186 0x424442387910f76 0x1c419d8513000e 0x3fc00b88ab043e) (w 0x261401280f9021e 0x27b44e183a70046 0x26d41c686330032 0x844b789e50022))) (q (q (w 0x2d3a003c003006e 0x8842088023077e 0x26d42cf803712de 0x13c22640178022) (w 0xa040a184611a16 0x8a4257827104fa 0x17ec00540238006 0x9c43608039067e)) (q (w 0x960018229095e 0x270c4558023176e 0xdc1c3908f13ea 0x1bdc00889b50b3e) (w 0x261430087090e76 0xc0108007002e 0x11bc67183fe8073 0xc1c386430c96)))) (q (q (q (w 0x1afc36486cb007f 0x12bc13883870702 0x177c52e404d8006 0x22ac05a851313c2) (w 0xa0401181431a16 0x1cec37b804d04fa 0xc11586010e12 0x27dc3e6863e809b)) (q (w 0x8c01283890016 0x8ac026821f1156 0x12c07c89c3095e 0x5c4c282710072) (w 0x1c384859f0e76 0x444da8601070e 0x6e401b802112de 0xe8c3c140078006))) (q (q (w 0x345462584528017 0x1e2c5388a3f1c36 0x1fdc3fd8a2514d6 0x2aac58487f30fea) (w 0x5e19c82150822 0x23b44f28633130a 0xdc4b78021000e 0xfa011c011136a)) (q (w 0x1afc36486cb02f2 0xfcc1c382dd0006 0x41a012c0031386 0x83405880ad017e) (w 0x278434381af0bbe 0x9f414081431a16 0x270c0118235004a 0x22ac10a801913da)))))) (q (q (q (q (q (w 0x401c47685a113ea 0x60400889b5000e 0x8e00180370042 0x16844fa82491155) (w 0x444da900711da 0x180439d80030302 0x23b400b89850e12 0x18cc00889b513ca)) (q (w 0x84003896f0046 0xec02c4007806e 0x2fec1df8040802f 0x76402040218dee) (w 0x40ec2bc40238006 0x13b435d865b03b2 0x26bc00183870de2 0x9600183250022))) (q (q (w 0x1c2400881f901bd 0x162012c007004a 0x1c01280191eb6 0x1cfc0778016806f) (w 0xdc384842b0c02 0x10b200bc007004a 0x1dec32740378006 0x3b2c5b084850416)) (q (w 0x220c442866f14d6 0x1bdc78185e7211e 0x3d6c02c80190a4e 0x9400b810b0c66) (w 0x3f944914017800e 0x1c3008011085a 0xc00b840f0856 0x960088bfc802f)))) (q (q (q (w 0x3d6c00884b91351 0x8201cc007002e 0x88480f80090b3e 0x5c7ad81d90072) (w 0x22010c003000e 0x196c01040098032 0x26bc80f89bc8043 0x1c0088f5b0042)) (q (w 0x60c0044021802e 0x25844b48f5b12c6 0x1c00b80110042 0x237c0b082fc8043) (w 0x747ad80151352 0xc0088c9103b2 0x444d789770cb6 0x228428981d4803b))) (q (q (w 0x541e883bf11c2 0x60c37b89790046 0x3d6c004859f03b2 0x319447340398006) (w 0x25fc64983bf04e2 0x167c37b80390046 0x740088f5b0012 0xc00380170042)) (q (w 0x1f8c16189128077 0xb2c11588a701f2 0x167c0a9800b211e 0x9c47ad8009137a) (w 0x7432d89dd12fe 0x8144de400b8006 0x3d6c32d825b151e 0xec00e81810016))))) (q (q (q (q (w 0x2e0108017000e 0x444b0803912d1 0x1c010800b002e 0x1e00589690cb6) (w 0xdfa005c00306a1 0xc20e40178006 0x860018122803b 0xe1201cc0030705)) (q (w 0xc1c3403b8006 0x1060018360807f 0xfa2025c00307e5 0xc0ae404d8006) (w 0x14600184ec809f 0x100a029c00302c5 0xc0ba40558006 0x186001842e80af))) (q (q (w 0x12c2031c00308bd 0xc25940678006 0x1c600184e480d3 0x13da039c0031225) (w 0xc2bc40758006 0x1e6001858680ef 0x187a03ec0030c35 0xc0ee407f8006)) (q (w 0x20e00183248103 0x49a042c003063d 0xc06040898006 0x2560018136811f) (w 0x1a6204cc00304e1 0xc078409b8006 0x1ae001806a813b 0x4ba04fc00303b1)))) (q (q (q (w 0xc13b40a18006 0x2a60018206814b 0x17a055c003028d 0xc168405f8006) (w 0x2be0018262815b 0x5f2058c0030609 0xc00640b38006 0x1260018048801b)) (q (w 0x6a001c0030831 0x27c01f80a9160a 0x1dc82490448037 0x27c01f80510d76) (w 0x1184010819a80a3 0x866e28071039e 0x562038cf5b139d 0x203205ac8ed04a6))) (q (q (w 0x1f748138a6b051e 0x54c5c48395090a 0x1ce07c8072816f 0x1c2005c0990015) (w 0xefc0114071800e 0x5447185ad04fe 0x26e44d589cf1246 0xe3c0ef86f707ca)) (q (w 0x2e640088071000e 0x18c31f4023800e 0x1c2c3878671077e 0x6c7ad88ce80c7) (w 0x1e4c017401b8046 0x22ac19488ff046e 0x94c2188aab1686 0x60401989850236))))))) (q (q (q (q (q (q (w 0x142c27780c2805f 0x25c28880c480e3 0x41f2038c0710bde 0x22ac19e807100da) (w 0x53c2b982ed11fe 0x1a9437e8e070292 0x33445098ae90d4e 0x28045128a6b0eea)) (q (w 0x94c3f987f50ff2 0x46c01788ed200e 0x27b401989850822 0xbe4f281810abe) (w 0x1ff412184311155 0x1cf405a888b0eb2 0x60421584111426 0x4112019c6f70e12))) (q (q (w 0x342c30e856d0926 0x3a041e1808b008a 0x27c01789fd0bbe 0x2784319838d000e) (w 0x3d6c00d8011136a 0x282403140458046 0x23b42d680451106 0x1bdc0198985002a)) (q (w 0x18cc4da89e1005e 0x1c1c68011007e 0x6c0118f5b013e 0x196c01b89e0800f) (w 0x24c0584007800e 0x1dc39990488037 0x304c37886bb208a 0x27c008803f136a)))) (q (q (q (w 0x14400d88ce805f 0xbc003805900ba 0x2478b401b8046 0x3d644f0403383be) (w 0x16b414940458822 0x541e888ed1156 0x28940224015813e 0x13c3418048808b)) (q (w 0xc6c18385910b92 0x2d0c45582b50756 0x1143f9881b0862 0x2d4384873d013e) (w 0x261433685df0302 0x440198153002a 0x2dc4f040459386 0x19b42f680450516))) (q (q (w 0x54c00a89850822 0xe3431989c313ca 0x1c01986f70036 0x144011802f0022) (w 0x4401780330e12 0x1ba00ac0070046 0xf4c00287dd0f12 0x52002c69d0b22)) (q (w 0x8fc010401b996a 0x229c0028e408043 0xa7c2ef85eb0bda 0x8446481530cda) (w 0x2f4208863311ce 0x196c4de89dd0672 0x5401280330dee 0x1600380110046))))) (q (q (q (q (w 0x8c00a801f0035 0x1b40c34005800a 0x2ea43e2811f0e9e 0x1e2c1c88cd10d4e) (w 0xa5414b8a011412 0x30f43f987f50fee 0x874401833d0872 0x5610b8c38800f)) (q (w 0x6e0028f5b12dd 0x6c4b78fe500a1 0x1433d80050022 0x1e40548460800b) (w 0x6e002809f007e 0x118200fc73f00a9 0x17c02080750112 0xc41584021800a))) (q (q (w 0xa74030839d18c6 0x27c02089ed00ae 0x14373805f0156 0xe7441882b08047) (w 0x104008829d00c2 0x1402f80ab013e 0x3d6c00889b4804b 0x28947b68f588063)) (q (w 0x1b9c0208b3d10e2 0x8c4f088ed0b5a 0x2cc0108f5b0062 0x8e00280ab077e) (w 0x15c01286e51369 0x9600880050156 0x14215801f1369 0x7e0178011004a)))) (q (q (q (w 0xa841a482250569 0x27c03c801b00f6 0xd22012c0050156 0x1d4027809b084e) (w 0x17c020804711da 0x270c002801f0156 0x3a2401288cf0046 0x20c4035401f800a)) (q (w 0x14c184829d056a 0x2ac04f801112ee 0x4600f800500be 0x270c467827f11d9) (w 0xefc4c280a10132 0x8c00f80050156 0x9fc46d40258022 0x25e400d80211176))) (q (q (w 0x94372800d004e 0xefc00f80230022 0x196c002809f0156 0x160028e8913c2) (w 0x29400b40118556 0x2a00bc09b08c2 0x42005c03b003a 0x6e002805b006e)) (q (w 0x13200fc00513b1 0x1bc435e807d0e32 0x1f459940219666 0xea41ee84ea8047) (w 0x19e46668d7508fe 0x8542d3857d1ba6 0x12d2012c6f70bce 0x8840a98bdf0202)))))) (q (q (q (q (q (w 0x9e208801b0bce 0xbe4da802b003d 0x231c010c0950041 0x844644031800a) (w 0x4404180310cae 0x840138a288043 0x140754021800a 0x9c32b80a2804f)) (q (w 0x42010c0110042 0xc6384873f0de2 0x2405340218042 0x84008801b0abe) (w 0x416a004c031000a 0x19c5994021800a 0x14010804b0e6a 0x1cd403386ec8043))) (q (q (w 0x844f1804b0063 0x860048011000a 0x23b2019c0a1119d 0x27944ec80250026) (w 0x8401981530e12 0x241c5838d0036 0x4e0028cd7000a 0x25bc04285dd11d9)) (q (w 0xcc009801f0ce6 0x1bdc004801b0bce 0x1403240138042 0x1afc00588e4804b) (w 0x6fc41d8b3316ca 0x10ac01285e713a6 0x195c473400b800a 0x26400e80228067)))) (q (q (q (w 0x19cc2ee80330047 0x54c37b85e70016 0x2362005c42b004a 0x19cc2ee80231d62) (w 0x9437b85e7004e 0x84009800b0856 0x26d2005c0090036 0x640ef804b0062)) (q (w 0x2c004801b0abe 0x3c0c0854013800a 0x68c4388a25119e 0x28421580030476) (w 0x408a001c0050e12 0x25bc4768a0f03e6 0x7c33985dd136a 0x1c242f3873b005e))) (q (q (w 0x2c00980030dee 0x274a00fc01b0012 0x8600289ad0306 0x8e010802b2015) (w 0x60c4b0803d11bd 0x1bdc01086730bba 0x4c00180230bce 0x9600d80090016)) (q (w 0x423c00680f900d1 0x944d78c9f12d2 0xc00f80230072 0x6c004800b0026) (w 0x10404c8072801b 0x26bc4b488e7211e 0x1774011800d0cb2 0xc00f80210ce6))))) (q (q (q (q (w 0x2400580130dee 0x14536801b0bce 0x260af819a8007 0x2e04a80030466) (w 0x3a6a006c01d001d 0x254004400f811e 0x3400140098466 0x3d645138e38801b)) (q (w 0x23944e989ad0822 0x4e00286f712ce 0x2ea40d186fb03a5 0x1fd45128a09151a) (w 0x7633986f70fe6 0x239200fc0051729 0x40148329188e 0xa2c59980910d7a))) (q (q (w 0x54c2188395114a 0x1ff43f2800b118e 0x292401a8f591116 0x259c20889d3003e) (w 0x1400d800313b2 0xc52484348003 0xc00488c88017 0x2e8a004c0010cae)) (q (w 0x34476825307aa 0x19cc37b896f0822 0xc300800b1b4a 0x3600481810002) (w 0xc01d80f30051 0x32f4109822e8043 0x10440a9865711ce 0x18046d286730036)))) (q (q (q (w 0x840d880238006 0x40058009001a 0x26d2000c0010cba 0x180400c8da51492) (w 0xa004c01b0006 0x21c81b400b815a 0x8fc057800f1b9e 0x1400188c7011e)) (q (w 0x340058c2a801b 0x2746e383228017 0x229c4648233011a 0x239c65e801d002a) (w 0x104432b89dd135e 0x6c400487090006 0xe34004800b0026 0xb400140098002))) (q (q (w 0x177c0638e408017 0x274c003866d114a 0x104400189d5135a 0x1e002801b02a6) (w 0x22145b08b771c05 0x1fc00b8fff0086 0x104437b83bf1eba 0x17ac2f6865713ba)) (q (w 0xa6a006c01b0cda 0x3444e80d106b6 0x19b44a885ed0bd6 0x195c4ee89af1926) (w 0x6c2af8153000e 0xe3414c86f70072 0x4008800b0012 0x11c46c4007800a)))))))) (q (w 0x1c009802312c2 0x24008800b0e12 0x7a000c0010036 0x251c000c0010cba) (w 0x440018e53000a 0xc008800101c6 0x404080108003 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h63 h64 h79 h92 h100 h108 h115 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u79 Z769 79),Z1546,Z2435⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,Z929,Z1765,(R Z2802 u120 120)⟩,⟨⟨Z465,Z3990,Z465,Z465⟩,Z1128,(R u101 Z1999 101),(R u57 Z3124 57)⟩,⟨⟨Z565,Z4073,Z565,Z565⟩,(R Z1336 u92 92),(R u37 Z2296 37),Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,(R u79 Z1585 79),(R Z2482 u108 108)⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,Z970,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,(R u85 Z1167 85),(R u100 Z2055 100),Z3208⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4097 u60 60),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1391 u92 92),Z2342,Z3454⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,Z817,Z1646,(R Z2590 u116 116)⟩,⟨⟨Z372,Z3929,Z372,Z372⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,Z1213,Z2126,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z689,Z4128,Z689,Z689⟩,Z1501,Z2366,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,Z894,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3951,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1079 21),Z1958,(R u121 Z2982 121)⟩,⟨⟨Z541,Z4054,Z541,Z541⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),Z3351⟩,⟨⟨Z717,(R (R Z4151 u60 60) u115 115),Z717,Z717⟩,Z1524,Z2383,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u79 Z773 79),Z1553,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u100 Z182 100),Z3885,(R u100 Z182 100),(R u100 Z182 100)⟩,Z934,(R u100 Z1796 100),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z471,Z3997,Z471,Z471⟩,(R u21 Z1133 21),Z2020,Z3158⟩,⟨⟨(R Z587 u44 44),Z4081,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1340 u92 92),(R u101 Z2313 101),Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u79 Z805 79),(R Z1601 u127 127),(R Z2486 u108 108)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3912,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z990,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨Z492,Z4019,Z492,Z492⟩,Z1182,(R u57 Z2070 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4114,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u21 Z1449 21),Z2346,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,Z821,(R Z1653 u92 92),(R u52 Z2597 52)⟩,⟨⟨Z391,(R Z3933 u115 115),Z391,Z391⟩,(R u85 Z1060 85),(R u37 Z1912 37),(R u121 Z2943 121)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,Z1220,(R Z2142 u58 58),Z3321⟩,⟨⟨Z693,(R Z4134 u115 115),Z693,Z693⟩,Z1507,Z2370,Z3540⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,Z901,Z1732,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3955,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u79 Z545 79),(R Z4058 u115 115),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u121 Z1277 121),(R Z2196 u59 59),Z3372⟩,⟨⟨Z721,Z4158,Z721,Z721⟩,Z1532,(R u63 Z2390 63),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R u63 Z1560 63),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u100 Z186 100),Z3898,(R u100 Z186 100),(R u100 Z186 100)⟩,Z945,(R Z1817 u115 115),(R (R (R Z2854 u115 115) u120 120) u127 127)⟩,⟨⟨Z475,Z4001,Z475,Z475⟩,(R u21 Z1143 21),(R u56 Z2027 56),(R Z3182 u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4085,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u79 Z809 79),(R Z1627 u28 28),(R Z2537 u115 115)⟩,⟨⟨(R u79 Z334 79),Z3920,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1018,(R u101 Z1894 101),(R u121 Z2931 121)⟩,⟨⟨Z498,Z4024,Z498,Z498⟩,Z1193,(R u121 Z2093 121),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z654,Z4118,Z654,Z654⟩,(R u85 Z1475 85),Z2353,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),(R u52 Z2604 52)⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u85 Z1065 85),(R u101 Z1933 101),(R u121 Z2974 121)⟩,⟨⟨Z521,(R Z4043 u115 115),Z521,Z521⟩,(R Z1232 u120 120),Z2161,Z3326⟩,⟨⟨Z704,Z4139,Z704,Z704⟩,Z1514,Z2374,Z3564⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,Z920,(R u100 Z1751 100),Z2753⟩,⟨⟨(R u65 Z443 65),Z3981,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1105 85),Z1983,(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨(R u79 Z550 79),Z4063,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1305,(R Z2220 u108 108),Z3385⟩,⟨(R u79 Z760 79),Z1538,Z2409,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,Z792,(R Z1574 u15 15),Z2471⟩,⟨⟨Z265,Z3902,Z265,Z265⟩,Z959,(R (R u100 Z1866 100) u108 108),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z479,Z4006,Z479,Z479⟩,(R u85 Z1157 85),Z2046,Z3200⟩,⟨⟨(R Z613 u108 108),(R Z4089 u115 115),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1384,Z2335,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u79 Z813 79),(R (R Z1631 u28 28) u64 64),Z2560⟩,⟨⟨(R u79 Z346 79),Z3924,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1038 u116 116),(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,(R u56 Z1200 56),(R u121 Z2106 121),Z3309⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u85 Z1487 85),Z2359,Z3514⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R u52 Z2651 52)⟩,⟨⟨Z404,Z3945,Z404,Z404⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u121 Z2978 121)⟩,⟨⟨(R Z533 u15 15),Z4048,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u57 Z1245 57),(R Z2167 u108 108),Z3333⟩,⟨⟨Z708,(R Z4145 u60 60),Z708,Z708⟩,Z1518,Z2379,Z3570⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3877,(R u100 Z174 100),(R u100 Z174 100)⟩,Z924,Z1755,Z2770⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z556 79),Z4069,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3403⟩,⟨(R u79 Z765 79),Z1542,(R u79 Z2417 79),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u79 Z770 79),Z1547,Z2437⟩,⟨⟨Z179,Z3882,Z179,Z179⟩,Z930,Z1782,(R Z2803 u120 120)⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,Z1129,Z2009,(R u121 Z3137 121)⟩,⟨⟨Z566,Z4074,Z566,Z566⟩,(R Z1337 u92 92),Z2299,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,(R u79 Z1587 79),(R Z2483 u108 108)⟩,⟨⟨(R Z296 u69 69),Z3909,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z985 u115 115),(R u37 Z1873 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z488,Z4014,Z488,Z488⟩,(R u85 Z1169 85),(R Z2061 u120 120),Z3209⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4098 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R Z1392 u92 92),Z2343,Z3456⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,Z818,Z1647,(R Z2591 u116 116)⟩,⟨⟨Z378,Z3930,Z378,Z378⟩,(R u21 Z1046 21),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨Z508,Z4035,Z508,Z508⟩,Z1214,(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨⟨Z690,(R Z4130 u60 60),Z690,Z690⟩,Z1503,Z2367,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,Z897,Z1712,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z417 1),Z3952,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z3028 121)⟩,⟨⟨Z542,Z4055,Z542,Z542⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),Z3352⟩,⟨⟨Z718,(R Z4152 u115 115),Z718,Z718⟩,Z1527,(R u63 Z2385 63),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u79 Z774 79),Z1554,(R Z2457 u44 44)⟩,⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,Z936,(R u100 Z1798 100),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,(R u21 Z1140 21),(R u56 Z2021 56),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4082,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1341,(R u101 Z2316 101),Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u79 Z806 79),Z1606,(R Z2487 u108 108)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z3915 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1001,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨Z495,Z4020,Z495,Z495⟩,Z1187,(R u57 Z2074 57),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z647 79),Z4115,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1456 21),Z2347,Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,Z822,(R Z1655 u92 92),(R u52 Z2598 52)⟩,⟨⟨Z392,Z3934,Z392,Z392⟩,(R u85 Z1061 85),(R u37 Z1913 37),(R u121 Z2944 121)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,Z1222,(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨⟨Z694,Z4135,Z694,Z694⟩,Z1511,Z2371,Z3546⟩⟩,⟨⟨⟨Z149,Z3861,Z149,Z149⟩,Z903,(R Z1735 u36 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3956,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R u121 Z1280 121),(R Z2217 u108 108),Z3375⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,Z1533,(R u63 Z2394 63),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,Z789,(R u63 Z1562 63),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u100 Z187 100),Z3899,(R u100 Z187 100),(R u100 Z187 100)⟩,Z953,(R u100 Z1848 100),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z476,Z4002,Z476,Z476⟩,(R u21 Z1144 21),(R u56 Z2031 56),(R Z3183 u58 58)⟩,⟨⟨Z593,Z4086,Z593,Z593⟩,(R (R Z1365 u28 28) u59 59),Z2330,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u79 Z810 79),(R (R Z1628 u28 28) u64 64),Z2541⟩,⟨⟨(R u79 Z335 79),Z3921,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1027,(R u101 Z1895 101),(R u121 Z2932 121)⟩,⟨⟨Z499,Z4025,Z499,Z499⟩,Z1196,(R u121 Z2096 121),Z3302⟩,⟨⟨(R u79 Z656 79),Z4119,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1478 85),Z2354,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2613⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2975 121)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,Z1235,(R Z2164 u108 108),Z3327⟩,⟨⟨Z705,(R Z4141 u115 115),Z705,Z705⟩,Z1515,Z2375,Z3566⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3874,(R Z164 u36 36),(R Z164 u36 36)⟩,Z921,(R u100 Z1752 100),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z446 65),Z3982,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨(R u79 Z551 79),Z4065,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1309 u28 28),(R Z2221 u108 108),Z3394⟩,⟨(R u79 Z762 79),Z1539,(R u79 Z2412 79),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z793,Z1580,Z2475⟩,⟨⟨(R Z270 u5 5),Z3903,(R Z270 u5 5),(R Z270 u5 5)⟩,Z962,(R (R u100 Z1867 100) u116 116),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,(R u85 Z1158 85),(R u100 Z2048 100),Z3205⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4090 u115 115),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1388 u92 92),Z2339,Z3449⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z814,(R (R Z1632 u28 28) u64 64),Z2586⟩,⟨⟨(R Z349 u69 69),Z3925,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1039 u92 92) u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z503,Z4029,Z503,Z503⟩,(R u56 Z1201 56),(R u121 Z2109 121),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z683,Z4125,Z683,Z683⟩,(R u85 Z1488 85),Z2361,Z3515⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z405,Z3946,Z405,Z405⟩,Z1076,(R u101 Z1940 101),(R u121 Z2979 121)⟩,⟨⟨(R Z534 u15 15),Z4050,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u57 Z1248 57),Z2168,Z3337⟩,⟨⟨Z714,Z4146,Z714,Z714⟩,Z1519,Z2380,Z3572⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,Z925,Z1756,Z2778⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z557 79),Z4070,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1313 u58 58),(R u37 Z2285 37),Z3412⟩,⟨(R u79 Z766 79),Z1543,(R u79 Z2421 79),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u79 Z771 79),Z1548,Z2439⟩,⟨⟨(R u100 Z180 100),Z3883,(R u100 Z180 100),(R u100 Z180 100)⟩,Z932,Z1785,Z2806⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,(R u21 Z1130 21),Z2011,(R u121 Z3138 121)⟩,⟨⟨Z567,(R Z4076 u60 60),Z567,Z567⟩,(R Z1338 u92 92),(R u101 Z2304 101),Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z801 u15 15),(R u79 Z1591 79),(R Z2484 u108 108)⟩,⟨⟨(R Z298 u69 69),Z3910,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z988 u115 115),(R u37 Z1875 37),(R u57 Z2924 57)⟩,⟨⟨Z489,Z4017,Z489,Z489⟩,(R u85 Z1170 85),Z2064,Z3210⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4099,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1393,Z2344,Z3458⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,Z819,Z1648,Z2592⟩,⟨⟨Z379,Z3931,Z379,Z379⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨Z510,Z4036,Z510,Z510⟩,Z1216,(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨⟨Z691,Z4131,Z691,Z691⟩,Z1504,Z2368,Z3524⟩⟩,⟨⟨⟨Z139,Z3840,Z139,Z139⟩,Z898,Z1729,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z421 1),Z3953,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z3029 121)⟩,⟨⟨(R u79 Z543 79),Z4056,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨⟨Z719,(R Z4156 u60 60),Z719,Z719⟩,Z1529,Z2387,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u79 Z775 79),(R u63 Z1557 63),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z184,Z3895,Z184,Z184⟩,Z941,(R u100 Z1800 100),(R u63 Z2823 63)⟩,⟨⟨Z473,Z3999,Z473,Z473⟩,(R u21 Z1141 21),(R u56 Z2025 56),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4083,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1358,(R u101 Z2317 101),Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u79 Z807 79),Z1608,(R u57 Z2490 57)⟩,⟨⟨(R u79 Z331 79),Z3916,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1010 u28 28),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,Z4021,Z496,Z496⟩,Z1190,(R u57 Z2076 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4116,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u21 Z1461 21),Z2348,Z3491⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,Z830,Z1656,(R u52 Z2600 52)⟩,⟨⟨Z395,Z3935,Z395,Z395⟩,(R u85 Z1062 85),(R u37 Z1915 37),(R u121 Z2945 121)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1225,Z2148,Z3323⟩,⟨⟨Z697,Z4136,Z697,Z697⟩,Z1512,Z2372,Z3560⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,Z906,(R u100 Z1749 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z440 65),(R Z3958 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1288,(R Z2218 u108 108),Z3380⟩,⟨⟨(R u79 Z751 79),(R Z4165 u60 60),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1536,(R u63 Z2399 63),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,Z790,(R u63 Z1566 63),Z2464⟩,⟨⟨Z247,Z3900,Z247,Z247⟩,Z954,(R u100 Z1851 100),(R u56 Z2862 56)⟩,⟨⟨Z477,(R Z4003 u115 115),Z477,Z477⟩,Z1154,(R u100 Z2042 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u79 Z811 79),(R (R Z1629 u28 28) u64 64),Z2547⟩,⟨⟨(R u79 Z343 79),Z3922,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1036 u92 92),(R u101 Z1896 101),(R u121 Z2933 121)⟩,⟨⟨Z500,Z4026,Z500,Z500⟩,(R u56 Z1197 56),(R u121 Z2100 121),Z3303⟩,⟨⟨(R u79 Z657 79),(R Z4121 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1482 85),Z2356,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59)⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R u121 Z2976 121)⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R u57 Z1239 57),(R Z2165 u108 108),Z3328⟩,⟨⟨Z706,Z4142,Z706,Z706⟩,Z1516,Z2376,Z3568⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,Z922,(R u100 Z1753 100),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z447 65),Z3983,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3105⟩,⟨⟨Z554,Z4066,Z554,Z554⟩,(R (R Z1310 u28 28) u58 58),Z2222,Z3395⟩,⟨(R u79 Z763 79),Z1540,Z2413,Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,Z794,(R u79 Z1582 79),Z2477⟩,⟨⟨Z284,Z3905,Z284,Z284⟩,Z967,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u56 Z2869 56)⟩,⟨⟨Z481,(R Z4011 u60 60),Z481,Z481⟩,(R u85 Z1159 85),(R u100 Z2050 100),Z3206⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4092,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1389 u92 92),Z2340,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,Z815,Z1636,(R Z2588 u116 116)⟩,⟨⟨Z358,Z3926,Z358,Z358⟩,(R (R Z1040 u92 92) u116 116),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z504,(R Z4031 u60 60),Z504,Z504⟩,(R u56 Z1202 56),Z2112,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z684,(R Z4126 u115 115),Z684,Z684⟩,Z1496,Z2362,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z406,Z3947,Z406,Z406⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2980 121)⟩,⟨⟨(R Z538 u15 15),Z4051,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u57 Z1251 57),(R Z2169 u108 108),Z3339⟩,⟨⟨Z715,(R Z4148 u115 115),Z715,Z715⟩,Z1520,Z2381,Z3574⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3879,(R u100 Z176 100),(R u100 Z176 100)⟩,Z927,Z1758,Z2796⟩,⟨⟨Z462,Z3987,Z462,Z462⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z558,Z4071,Z558,Z558⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3415⟩,⟨(R u79 Z767 79),Z1544,(R u79 Z2426 79),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z772 79),Z1550,Z2450⟩,⟨⟨Z181,Z3884,Z181,Z181⟩,Z933,(R Z1788 u36 36),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z470,Z3996,Z470,Z470⟩,(R u21 Z1131 21),(R u56 Z2019 56),(R u121 Z3150 121)⟩,⟨⟨(R Z586 u28 28),Z4077,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1339,(R u101 Z2307 101),Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u79 Z804 79),(R u79 Z1596 79),Z2485⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z3911 u115 115),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z989,(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z491,Z4018,Z491,Z491⟩,Z1180,(R u57 Z2067 57),(R u63 Z3225 63)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4100,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1447,Z2345,Z3473⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,Z820,Z1652,(R Z2593 u116 116)⟩,⟨⟨Z382,Z3932,Z382,Z382⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨⟨Z511,Z4037,Z511,Z511⟩,Z1219,(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨⟨Z692,Z4133,Z692,Z692⟩,Z1506,Z2369,Z3525⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,Z900,Z1730,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z429,(R Z3954 u115 115),Z429,Z429⟩,(R u21 Z1082 21),(R u37 Z1961 37),(R u121 Z3041 121)⟩,⟨⟨(R u79 Z544 79),Z4057,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3357⟩,⟨⟨Z720,(R Z4157 u60 60),Z720,Z720⟩,Z1530,(R u63 Z2388 63),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,Z777,Z1558,(R Z2459 u64 64)⟩,⟨⟨(R u100 Z185 100),Z3896,(R u100 Z185 100),(R u100 Z185 100)⟩,Z944,Z1809,(R u63 Z2824 63)⟩,⟨⟨Z474,Z4000,Z474,Z474⟩,(R u21 Z1142 21),Z2026,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4084,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),Z2325,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u79 Z808 79),Z1609,Z2511⟩,⟨⟨Z333,Z3918,Z333,Z333⟩,Z1016,(R u101 Z1891 101),(R u121 Z2930 121)⟩,⟨⟨Z497,Z4023,Z497,Z497⟩,(R u56 Z1191 56),(R u57 Z2080 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z651,(R Z4117 u115 115),Z651,Z651⟩,(R u21 Z1467 21),Z2349,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),(R u52 Z2601 52)⟩,⟨⟨Z399,(R Z3937 u60 60),Z399,Z399⟩,(R u85 Z1064 85),(R u101 Z1932 101),(R u121 Z2973 121)⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R Z1230 u120 120),Z2150,Z3325⟩,⟨⟨Z702,(R Z4138 u60 60),Z702,Z702⟩,Z1513,Z2373,Z3563⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z908,(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3959,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1104 85),(R u37 Z1973 37),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨Z548,(R Z4062 u60 60),Z548,Z548⟩,Z1294,(R Z2219 u108 108),Z3384⟩,⟨(R u79 Z753 79),Z1537,(R Z2404 u15 15),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R u63 Z1571 63),Z2469⟩,⟨⟨Z262,Z3901,Z262,Z262⟩,Z956,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u56 Z2863 56)⟩,⟨⟨Z478,(R Z4004 u115 115),Z478,Z478⟩,(R u85 Z1156 85),(R u100 Z2044 100),Z3199⟩,⟨⟨(R Z612 u92 92),Z4088,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1367 u59 59),Z2333,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u79 Z812 79),(R Z1630 u64 64),(R u52 Z2557 52)⟩,⟨⟨(R u79 Z344 79),Z3923,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1898 101),(R u121 Z2934 121)⟩,⟨⟨Z501,(R Z4027 u115 115),Z501,Z501⟩,Z1199,(R u121 Z2102 121),Z3306⟩,⟨⟨(R u79 Z660 79),Z4122,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1484 85),Z2358,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z403,Z3944,Z403,Z403⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R u121 Z2977 121)⟩,⟨⟨Z532,(R Z4047 u60 60),Z532,Z532⟩,(R u57 Z1242 57),(R Z2166 u108 108),Z3331⟩,⟨⟨Z707,Z4143,Z707,Z707⟩,Z1517,Z2378,Z3569⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,Z923,(R u100 Z1754 100),(R u56 Z2768 56)⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u79 Z555 79),Z4068,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3399⟩,⟨(R u79 Z764 79),Z1541,(R u79 Z2415 79),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,Z1584,Z2481⟩,⟨⟨Z287,Z3907,Z287,Z287⟩,Z968,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z484,(R Z4012 u60 60),Z484,Z484⟩,(R u85 Z1166 85),Z2052,Z3207⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4094,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1390 u92 92),Z2341,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,Z816,Z1641,(R Z2589 u116 116)⟩,⟨⟨Z366,Z3927,Z366,Z366⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨⟨Z505,Z4032,Z505,Z505⟩,Z1203,Z2117,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z688,Z4127,Z688,Z688⟩,Z1500,Z2365,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,Z883,(R u101 (R u65 Z1703 65) 101),(R (R u52 (R Z2671 u36 36) 52) u60 60)⟩,⟨⟨(R u1 Z408 1),Z3950,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),Z1957,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z539 79),Z4052,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1256,Z2170,Z3341⟩,⟨⟨Z716,(R Z4149 u115 115),Z716,Z716⟩,Z1521,Z2382,Z3575⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3880,(R u100 Z177 100),(R u100 Z177 100)⟩,Z928,Z1763,Z2797⟩,⟨⟨Z463,Z3988,Z463,Z463⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z562,(R Z4072 u115 115),Z562,Z562⟩,(R Z1335 u92 92),(R u37 Z2291 37),Z3417⟩,⟨(R u79 Z768 79),Z1545,(R Z2429 u127 127),Z3620⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
