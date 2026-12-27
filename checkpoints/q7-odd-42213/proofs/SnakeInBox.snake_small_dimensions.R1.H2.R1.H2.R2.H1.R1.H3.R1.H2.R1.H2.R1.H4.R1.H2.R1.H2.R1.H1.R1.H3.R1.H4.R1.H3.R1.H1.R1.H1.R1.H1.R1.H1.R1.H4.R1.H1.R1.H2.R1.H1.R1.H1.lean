import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 12819292335) (lf 141302345375905)) (node (node (lf 11342585993) (lf 1277980) (lf 11342585993) (lf 11342585993)) (lf 101716168319113) (lf 14631420108) (lf 15638241449)) (node (node (lf 6641530511650192507012) (lf 139654889193596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215841098488869093392) (lf 14698602707) (lf 1144052860663316666)) (node (lf 51131384602653) (lf 136901614280873) (lf 105181121531399715726917660) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 55531042021381) (lf 59930162274341)) (node (node (lf 113811198713999) (lf 126455917625396) (lf 113811198713999) (lf 113811198713999)) (lf 3288703013) (lf 15906611405) (lf 138554371571884)) (node (lf 10256777044238822162438) (lf 12148170899) (lf 117112082825364) (lf 1153060609606910140)) (node (lf 121508719730829) (lf 12685107379) (lf 121510330736797) (lf 3309863))) (node (node (node (lf 9597689991) (lf 92368640737296) (lf 9597689991) (lf 9597689991)) (lf 10846928735012546469894) (lf 56630687883271) (lf 61029942616135)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 14966989007) (lf 1007667)) (node (lf 118209782145159) (lf 846777897163571364) (lf 6376104027) (lf 140203773386943)) (node (lf 14966841499) (lf 4094074909) (lf 12913288357932669026382) (lf 3195197))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1035927981128999046) (lf 15637995657) (lf 1044962122311188646)) (node (node (lf 86321931657363) (lf 138553498501216) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 123709085573265) (lf 17181909176)) (node (lf 828750302635278484) (lf 105015777091735) (lf 68725987057755) (lf 3195139)) (node (lf 53328528744465) (lf 851282596235411612) (lf 17114587351) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 1144019321196298414) (lf 9445746397716005126304)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 8560118005452542083208) (lf 7315529805) (lf 68726792429645)) (node (lf 7822230220957683957892) (lf 97318457376912) (lf 1744981) (lf 68726792364093)) (node (lf 414364153214640140) (lf 1116994424628740264) (lf 139103322218715) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 810742502202318980) (lf 15369609413) (lf 486445941139210276)) (node (node (lf 26940249612297) (lf 116560447045686) (lf 26940249612297) (lf 26940249612297)) (lf 3020201997) (lf 1695823) (lf 61029808201775)) (node (lf 10268893319) (lf 837769598330101906) (lf 52232641470487) (lf 2089087)) (node (lf 8117414157133615939724) (lf 16845889723) (lf 9298167940976811278492) (lf 3244331))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 15503843527) (lf 56631493189671)) (node (node (lf 3422740499) (lf 139652204838996) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 16040714439) (lf 67076786634802)) (node (lf 17593863946248) (lf 846777897163456660) (lf 6376087579) (lf 1153061708313116862)) (node (lf 999887088542466190) (lf 8389107741) (lf 15101321435) (lf 3211583))) (node (node (node (lf 9731907719) (lf 1245208) (lf 9731907719) (lf 9731907719)) (lf 22542605918217) (lf 114362498449544) (lf 66527500755045)) (node (node (lf 117108525670547) (lf 136354743648356) (lf 117108525670547) (lf 117108525670547)) (lf 12819226767) (lf 15101206673) (lf 8523849851)) (node (lf 1270064574820999186) (lf 855785096552530086) (lf 53332555767885) (lf 3260675)) (node (lf 10805813401) (lf 1564735) (lf 53332690051105) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3293535) (lf 1089541) (lf 1089541)) (lf 10773348923201055662084) (lf 4094042145) (lf 6913040483)) (node (node (lf 112710479093893) (lf 123156577386536) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 7315628109) (lf 1639370194458083372)) (node (lf 47830433718291) (lf 3959857203) (lf 5704925252) (lf 68726725247036)) (node (lf 121506840682651) (lf 4228358203) (lf 139103053766813) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3162491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 15369543813) (lf 128108474179749)) (node (node (lf 114908697043081) (lf 126456051843126) (lf 114908697043081) (lf 114908697043081)) (lf 11879686309) (lf 6375989319) (lf 140203773452463)) (node (lf 118207768879239) (lf 4026966066) (lf 47834259308566) (lf 69827176546398)) (node (lf 12819112087) (lf 1548349) (lf 53332690034775) (lf 3178801))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 15503777927) (lf 468430992672604198)) (node (node (lf 10403094675) (lf 1753174) (lf 10403094675) (lf 10403094675)) (lf 3154436111) (lf 8781650092566125265038) (lf 1859795)) (node (lf 2147688456) (lf 30239992635415) (lf 14967070931) (lf 141304358969569)) (node (lf 999903581216882830) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3195205))) (node (node (node (lf 84122371432581) (lf 92369446043676) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277372964) (lf 127557309071496) (lf 136904835916005)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 6107603027) (lf 8523833403)) (node (lf 12550643867) (lf 855784546461073558) (lf 53332555702301) (lf 3350935)) (node (lf 15100813465) (lf 8523341879) (lf 53332488618016) (lf 3178833)))) (node (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (lf 125905692598437) (lf 4161142816) (lf 1876069)) (node (node (lf 9731956871) (lf 139649252048936) (lf 9731956871) (lf 9731956871)) (lf 1532077) (lf 15906513101) (lf 130307497500845)) (node (lf 47832446984211) (lf 3959840787) (lf 121510330785941) (lf 141304224653501)) (node (lf 103914654638229) (lf 4228341811) (lf 139103322218701) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3309947) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 125908377182341) (lf 1044961022799544484)) (node (node (lf 6493974569610265067656) (lf 139650191573046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 6375989263) (lf 131407076245678)) (node (lf 118209782145171) (lf 99517816152213) (lf 118211594469526) (lf 141304358985967)) (node (lf 12819062935) (lf 33539064504349) (lf 69825498701903) (lf 3162419))) (node (node (node (lf 22541666164743) (lf 92369177608216) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 127008023044231) (lf 127008828350631)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (lf 4058562945784431820814) (lf 1513254010252525584) (lf 2039929)) (node (lf 101715631349909) (lf 30239925518358) (lf 16846119067) (lf 141304291852512)) (node (lf 53328528777241) (lf 103915996946589) (lf 14967070935) (lf 3342661))) (node (node (node (lf 10268778629) (lf 117658213859356) (lf 10268778629) (lf 10268778629)) (lf 101716168335525) (lf 181425459019852) (lf 136904835915945)) (node (node (lf 99516339626117) (lf 2064508) (lf 99516339626117) (lf 99516339626117)) (lf 3288703017) (lf 12470404365078758055954) (lf 16980598971)) (node (lf 14698373275) (lf 101717107875993) (lf 68725718556701) (lf 3326217)) (node (lf 123705863938193) (lf 11732696719070832541742) (lf 123710025113761) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 140200551833775) (lf 1153045214564942032)) (node (node (lf 11342651529) (lf 136349911810076) (lf 11342651529) (lf 11342651529)) (lf 6789194545579406164104) (lf 1679437) (lf 16712016041)) (node (lf 7822122132367603810436) (lf 97318524493969) (lf 14430134419) (lf 2072701)) (node (lf 270233571774644236) (lf 136901614280857) (lf 105181121517887267174711324) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 1459212463857246212) (lf 486445941139456068)) (node (node (lf 11745222791) (lf 1474612) (lf 11745222791) (lf 11745222791)) (lf 4094042157) (lf 14832738445) (lf 1957999)) (node (lf 10268893331) (lf 12550856883) (lf 990909030104334484) (lf 1153060609606779068)) (node (lf 6936696433977169445004) (lf 16845873339) (lf 139103053717661) (lf 3326247))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 10847144907794660253702) (lf 1468220762757849094) (lf 61029942616103)) (node (node (lf 7674638256168252833928) (lf 1736788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 16040730831) (lf 811091)) (node (lf 7896026202252887867526) (lf 846777897163571348) (lf 8255152219) (lf 1153061709118554334)) (node (lf 12819030159) (lf 8389107765) (lf 12913288357382577635406) (lf 3277117))) (node (node (node (lf 9740061023700435124228) (lf 123155503644696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1035927981531652230) (lf 14027366537) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 15101206733) (lf 16712007864)) (node (lf 828746454143238280) (lf 101717107859607) (lf 53332555816989) (lf 3219847)) (node (lf 6509830169) (lf 1135011022429913244) (lf 17114587343) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 4228358193) (lf 1153045214564843680)) (node (node (lf 112709673787525) (lf 100066832859176) (lf 112709673787525) (lf 112709673787525)) (lf 8560118009301034123400) (lf 5436448781) (lf 68726792429613)) (node (lf 7822230220957885309060) (lf 97318323159184) (lf 51132995625029) (lf 68727664902236)) (node (lf 88521223397525) (lf 1116994424628740248) (lf 123709890977949) (lf 3293467))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 1026915284316102788) (lf 13758931077) (lf 130307497681061)) (node (node (lf 44533509398537) (lf 117659958689846) (lf 44533509398537) (lf 44533509398537)) (lf 7315234853) (lf 5436465223) (lf 1648378493358686254)) (node (lf 12282175639) (lf 1482805) (lf 52232641372183) (lf 69827243663455)) (node (lf 8117414155484147122316) (lf 12550824091) (lf 9298154428528259072156) (lf 3260715))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 13893165191) (lf 61029808136231)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 13893165199) (lf 2056419)) (node (lf 2147688470) (lf 1499191) (lf 14967087323) (lf 1148555359906676926)) (node (lf 999903581619568790) (lf 33538661785629) (lf 123710025162959) (lf 3277119))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 26940786663433) (lf 1044949476048404616) (lf 57731273498665)) (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 1008921229322190992) (lf 8389615707)) (node (lf 1270064576834273307) (lf 855785096552530070) (lf 68725987057749) (lf 3293443)) (node (lf 10805813393) (lf 4228341815) (lf 53332622934096) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 10773348927599370608644) (lf 34088887386144) (lf 194620404039779)) (node (node (lf 918820095555379332) (lf 125355600674856) (lf 918820095555379332) (lf 918820095555379332)) (lf 483375) (lf 3984911095072614285324) (lf 1639378441399271468)) (node (lf 30238247673863) (lf 3557187603) (lf 50583239802948) (lf 141304224768237)) (node (lf 86322065875085) (lf 4094124083) (lf 123709890928845) (lf 3227941))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 114909770817677) (lf 1490998) (lf 114909770817677) (lf 114909770817677)) (lf 12685025453) (lf 7449731143) (lf 131407143362735)) (node (lf 118209782161559) (lf 3557179428) (lf 51682885550102) (lf 69827176546366)) (node (lf 14966595735) (lf 4094124085) (lf 69825498701915) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 127008023109831) (lf 495453140528185382)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1712209) (lf 1859763)) (node (lf 88520954929301) (lf 34638307581975) (lf 16846151899) (lf 141304224751841)) (node (lf 1318945) (lf 103916399665309) (lf 15101321423) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 468396903785332744) (lf 647245) (lf 15638257893)) (node (node (lf 99516071190661) (lf 138553901154406) (lf 99516071190661) (lf 99516071190661)) (lf 3288719401) (lf 5704933395) (lf 13946306041455445753914)) (node (lf 14698127515) (lf 101717107974313) (lf 68725987057693) (lf 3178761)) (node (lf 15100813457) (lf 8523341871) (lf 141302345490653) (lf 3211601)))) (node (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 4026925088) (lf 59930162520133)) (node (node (lf 113809185431687) (lf 100067638165556) (lf 113809185431687) (lf 113809185431687)) (lf 1532079) (lf 14832738501) (lf 139104127393965)) (node (lf 47832446984199) (lf 11289668611578937106450) (lf 121510330671253) (lf 141304224522429)) (node (lf 121506840682645) (lf 4228341787) (lf 123709890863261) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3342715) (lf 2617434119) (lf 2617434119)) (lf 56627600613383) (lf 1026937276964839556) (lf 1062975421309026468)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 7449731087) (lf 139654017433774)) (node (lf 12282159239) (lf 103916265447589) (lf 122060220711062) (lf 141304358887647)) (node (lf 14966546583) (lf 68723570860085) (lf 69825364451415) (lf 3227955))) (node (node (node (lf 13745036271621) (lf 98966247473176) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298439) (lf 1035945575865442438) (lf 131407143297191)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 1513262256791076880) (lf 141303956185273)) (node (lf 101715094446217) (lf 34088551759894) (lf 9224371956933029675162) (lf 141304157634784)) (node (lf 2214830097) (lf 139100905971885) (lf 17114587355) (lf 3162439))) (node (node (node (lf 11342520453) (lf 123155772080156) (lf 11342520453) (lf 11342520453)) (lf 101716705222823) (lf 1695949) (lf 15638257833)) (node (node (lf 117108525670533) (lf 2080894) (lf 117108525670533) (lf 117108525670533)) (lf 26941055115281) (lf 14430150867) (lf 17114816731)) (node (lf 981886983818403986) (lf 136901614297257) (lf 68725718491165) (lf 3244301)) (node (lf 123705863905425) (lf 12819325111) (lf 141302345490593) (lf 3162451))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (lf 29139809902597) (lf 17114325175) (lf 1013431976714698912)) (node (node (lf 6198790635083801870468) (lf 138548935098396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 5436448837) (lf 1117020816129425576)) (node (lf 7822230220957885309074) (lf 97318390276241) (lf 14698569875) (lf 68727732019293)) (node (lf 414348759850500108) (lf 136901614182553) (lf 105181121531399715324264476) (lf 3326231))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 1459221259950268420) (lf 486445941139456036)) (node (node (lf 13892968591) (lf 138550545711156) (lf 13892968591) (lf 13892968591)) (lf 7315267629) (lf 15906480269) (lf 69826438291535)) (node (lf 100615582834835) (lf 12282388627) (lf 120960574849172) (lf 1139548160517701820)) (node (lf 8117288054694580748428) (lf 12819325107) (lf 139103053652125) (lf 3162411))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 10847144912192706764806) (lf 1468229558850871302) (lf 61029808365639)) (node (node (lf 1204243) (lf 136353669906516) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 14027448463) (lf 811059)) (node (lf 1253401) (lf 828761849185206420) (lf 6376087635) (lf 1153061709118554302)) (node (lf 14966513807) (lf 4094009373) (lf 123710025195735) (lf 3309885))) (node (node (node (lf 84122371432583) (lf 125354526933016) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 15637979273) (lf 1071983720075411622)) (node (node (lf 117108257235091) (lf 126459138850916) (lf 117108257235091) (lf 117108257235091)) (lf 11745419407) (lf 14027432081) (lf 140754200363192)) (node (lf 828750302635278472) (lf 100617327796375) (lf 68725718605909) (lf 3227907)) (node (lf 6509830161) (lf 1135011022429847708) (lf 9371954918371161194702) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 4228358177) (lf 1153045214430625952)) (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 6241755205) (lf 1639378441399468108)) (node (lf 1237015) (lf 1466419) (lf 50583239802948) (lf 68727664902204)) (node (lf 88521223397517) (lf 1116994424628641944) (lf 139103053766869) (lf 3326235))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 1026919682362613892) (lf 15369674949) (lf 130307766132933)) (node (node (lf 114908697059469) (lf 123157516910646) (lf 114908697059469) (lf 114908697059469)) (lf 7315365933) (lf 6376005711) (lf 1648386740299874350)) (node (lf 14429659287) (lf 33538661834789) (lf 51682885648454) (lf 69827243532351)) (node (lf 8117414157133615890572) (lf 16845856923) (lf 9298167940976408625308) (lf 3309867))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 15503909063) (lf 495453140528414790)) (node (node (lf 369322658980085779) (lf 125358687682646) (lf 369322658980085779) (lf 369322658980085779)) (lf 7449485359) (lf 16040845519) (lf 2056403)) (node (lf 1677901832) (lf 34638307680295) (lf 16846135515) (lf 141304359002361)) (node (lf 999903581619568782) (lf 68723570810925) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 10268778631) (lf 138548666662936) (lf 10268778631) (lf 10268778631)) (lf 26940786647049) (lf 127556637982856) (lf 66527500754985)) (node (node (lf 86321931657349) (lf 139653278580836) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 1728595) (lf 8389615675)) (node (lf 1270064576834265106) (lf 828762948696850582) (lf 53332555767837) (lf 3318163)) (node (lf 15100813469) (lf 8523341883) (lf 53332622934048) (lf 3293515)))) (node (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 4161241136) (lf 15504023779)) (node (node (lf 918828891648401540) (lf 1376296) (lf 918828891648401540) (lf 918828891648401540)) (lf 163831125229612) (lf 14027432133) (lf 139104127590605)) (node (lf 47830433718279) (lf 3959873587) (lf 6174711876) (lf 141304224768221)) (node (lf 103914386186381) (lf 4094124059) (lf 139103322218709) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (lf 56628003282983) (lf 117111747289221) (lf 1062977070778040516)) (node (node (lf 114910844559501) (lf 136351656640566) (lf 114910844559501) (lf 114910844559501)) (lf 11879686285) (lf 5302181903) (lf 140203773255855)) (node (lf 12282159251) (lf 4026966052) (lf 122060220809414) (lf 69827176415294)) (node (lf 14966841505) (lf 4094124061) (lf 53332690001999) (lf 3244337))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 118211393151111) (lf 128108608413863)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 4228243471) (lf 53331750412305) (lf 1728691)) (node (lf 101715094462613) (lf 34088551858214) (lf 14967070875) (lf 141304291885304)) (node (lf 18143888220177) (lf 139100906021045) (lf 17114603743) (lf 3260741))) (node (node (node (lf 9731907717) (lf 100066027552796) (lf 9731907717) (lf 9731907717)) (lf 468400752277372936) (lf 745549) (lf 128108608659625)) (node (node (lf 117108257235077) (lf 139653412798566) (lf 117108257235077) (lf 117108257235077)) (lf 26941189333009) (lf 6107619411) (lf 17114833147)) (node (lf 120407060603027) (lf 101717107974297) (lf 68725718556749) (lf 3211529)) (node (lf 88521223381137) (lf 69823216705591) (lf 123710025212065) (lf 3244369)))) (node (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 1613893) (lf 55531981545509)) (node (node (lf 11745239183) (lf 116560312827956) (lf 11745239183) (lf 11745239183)) (lf 12483674284) (lf 15906480325) (lf 138554371768524)) (node (lf 10256632912558071889926) (lf 12282405043) (lf 120960574963908) (lf 139104127525053)) (node (lf 103914386137229) (lf 4501284810151336230938) (lf 139103322218653) (lf 3227943))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 4058707078566841466894) (lf 1007715)) (node (lf 14429642887) (lf 103916265447573) (lf 999917328870719638) (lf 141304358887615)) (node (lf 12819062927) (lf 68723570860061) (lf 69825364418639) (lf 3309875))) (node (node (node (lf 22541666164741) (lf 100065759117336) (lf 22541666164741) (lf 22541666164741)) (lf 819750800968704134) (lf 14027382981) (lf 1071984270166999238)) (node (node (lf 14161240211) (lf 1835104) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 15101206735) (lf 17181909224)) (node (lf 6789122479188201341064) (lf 101717107957927) (lf 1810525) (lf 3162371)) (node (lf 6509830173) (lf 139100905971869) (lf 140202699579599) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 125354795368476) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335497) (lf 1794253) (lf 16712016101)) (node (node (lf 117110136348821) (lf 138555109113976) (lf 117110136348821) (lf 117110136348821)) (lf 3288702993) (lf 14698586323) (lf 17114816699)) (node (lf 1286173) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3211543)) (node (lf 1008894837687255184) (lf 140200551866551) (lf 141302345474257) (lf 3342675))))) (node (node (node (node (node (lf 141838207991812) (lf 3293533) (lf 141838207991812) (lf 141838207991812)) (lf 55528894308389) (lf 17114325167) (lf 1153045214564941984)) (node (node (lf 9887797121270329483268) (lf 139648446742556) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 6241787981) (lf 1941613)) (node (lf 7822230218758660702340) (lf 97318457409704) (lf 981902380739747986) (lf 68727731888189)) (node (lf 414364153214640154) (lf 833265998702641304) (lf 123709890978005) (lf 3162395))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 14295867589) (lf 468429893160960036)) (node (node (lf 927837190414786694) (lf 139650057355316) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009381) (lf 8707854109071898083468) (lf 69826438291503)) (node (lf 118207768879251) (lf 12550824083) (lf 1761367) (lf 1153060608667254972)) (node (lf 8117414157133615939732) (lf 12819325083) (lf 9298167940976811344028) (lf 3195179))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (lf 10847144912193109417990) (lf 14430101703) (lf 61029808365607)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 14966972615) (lf 679987)) (node (lf 18143619768329) (lf 846776247694688404) (lf 8255168603) (lf 1153061709118423230)) (node (lf 855771900466610318) (lf 8389107757) (lf 140202833862875) (lf 3162431))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 26940786663461) (lf 127557309087940) (lf 1908841)) (node (node (lf 99516339626131) (lf 1867876) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 123709085556881) (lf 2056315)) (node (lf 828750302635262088) (lf 105015642742935) (lf 51133398294557) (lf 3252619)) (node (lf 10625756950164750401552) (lf 1135011022027194524) (lf 1843297) (lf 3195211)))) (node (node (node (node (lf 9798992004) (lf 3244383) (lf 9798992004) (lf 9798992004)) (lf 55528894275589) (lf 4228259873) (lf 1859683)) (node (node (lf 112710479126669) (lf 117659019165736) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 7315497029) (lf 1639378441399468076)) (node (lf 30238247673875) (lf 3691421747) (lf 6174711890) (lf 68727664771132)) (node (lf 103914654638235) (lf 1116994424494424216) (lf 121510733455517) (lf 3293473))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 1026919682631049348) (lf 14295801989) (lf 130307766132901)) (node (node (lf 97316510998665) (lf 125356540198966) (lf 97316510998665) (lf 97316510998665)) (lf 3984766962290204639244) (lf 7449747535) (lf 140203773452495)) (node (lf 100615582834823) (lf 32988906012708) (lf 51682885648406) (lf 69826438225983)) (node (lf 10805797015) (lf 9224227824150620029082) (lf 1826911) (lf 3326251))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 14430036103) (lf 495453140528414758)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 16040714383) (lf 2056371)) (node (lf 17593863946248) (lf 34638307680279) (lf 14832853147) (lf 141304359002337)) (node (lf 999903581619536014) (lf 68723570810909) (lf 15101321431) (lf 3178821))) (node (node (node (lf 11342520455) (lf 139648178307096) (lf 11342520455) (lf 11342520455)) (lf 57727649128457) (lf 127557309087880) (lf 66527500738601)) (node (node (lf 99516339658901) (lf 1884262) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715618958) (lf 5839167571) (lf 8523833435)) (node (lf 10537361555) (lf 855785096552431766) (lf 68725987057741) (lf 3326211)) (node (lf 10805780625) (lf 4228309039) (lf 53332622835744) (lf 3342667)))) (node (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 4161241120) (lf 15436906723)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 14832771277) (lf 139104127590573)) (node (lf 47832447000599) (lf 3691405331) (lf 121510330785989) (lf 141304224653533)) (node (lf 121506572230797) (lf 8254890043) (lf 123709890928797) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3277179) (lf 2617319431) (lf 2617319431)) (lf 30239321546759) (lf 125907840311429) (lf 1062977070778040484)) (node (node (lf 114910844690577) (lf 138550679928886) (lf 114910844690577) (lf 114910844690577)) (lf 15906250925) (lf 7449862223) (lf 139654017630414)) (node (lf 14429642899) (lf 101716973740181) (lf 122060220809366) (lf 69826371108926)) (node (lf 10403111055) (lf 8389107771) (lf 69825498701911) (lf 3309873))) (node (node (node (lf 13745036271623) (lf 85772107743256) (lf 13745036271623) (lf 13745036271623)) (lf 127005875364007) (lf 127007486173319) (lf 131407143526599)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 53331750395921) (lf 137454121795762)) (node (lf 101715094462601) (lf 34088551858198) (lf 14698569883) (lf 141304291885280)) (node (lf 2214830105) (lf 139100906021021) (lf 140202699612375) (lf 3293509))) (node (node (node (lf 92919001325701) (lf 116558702215196) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 745551) (lf 16712016103)) (node (node (lf 117110136316053) (lf 2031736) (lf 117110136316053) (lf 117110136316053)) (lf 3288719377) (lf 5839151123) (lf 16980599003)) (node (lf 12550627475) (lf 136901614297269) (lf 51132995575837) (lf 3293449)) (node (lf 123705863938201) (lf 69823216672815) (lf 141302345490641) (lf 3260753)))) (node (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 55531042086981) (lf 57731139018789)) (node (node (lf 13892722831) (lf 123157382692916) (lf 13892722831) (lf 13892722831)) (lf 1417261) (lf 13758931085) (lf 130307430383788)) (node (lf 10256777027746147745798) (lf 12550840499) (lf 120960574963860) (lf 1153060609606910172)) (node (lf 121506572181645) (lf 12819341499) (lf 139103053717709) (lf 3260711))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 56630687948871) (lf 1892455)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 14027448519) (lf 1007699)) (node (lf 14429905047) (lf 101716973625493) (lf 1794139) (lf 140204578824383)) (node (lf 14966546575) (lf 4094074925) (lf 12913153249393756520526) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 116558433779736) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 13356277897) (lf 1071984270166999206)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702671) (lf 14027448465) (lf 140754200363192)) (node (lf 720660063086346376) (lf 105015777091751) (lf 53332555817045) (lf 3187075)) (node (lf 2214797329) (lf 139100905906333) (lf 14967038159) (lf 3227975))) (node (node (node (lf 10268844169) (lf 126454307012636) (lf 10268844169) (lf 10268844169)) (lf 128105521160359) (lf 1794255) (lf 136904835899561)) (node (node (lf 117110136283269) (lf 139654620758136) (lf 117110136283269) (lf 117110136283269)) (lf 3288670225) (lf 14295916691) (lf 16846119099)) (node (lf 51131384569883) (lf 101716973658265) (lf 105181121531399715726983196) (lf 3227927)) (node (lf 1351717) (lf 17114325179) (lf 141302345474209) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x240e21f85b50a59 0x3e411083d90691 0x241e18e836a920b 0x242607c821b0691) (w 0x14ba485c6e90e69 0xaec0d1490d89de 0x1afc286490f8572 0x1afc39a49118e16)) (q (w 0x73c02784d09227 0x245616e82e10ba6 0x3a48bc67b08d5 0xcc248cc06d00f2) (w 0x177429a491b861e 0x19443628358923b 0x24862b785ec923f 0x248e02c805d000d))) (q (q (w 0xa541fb823306a9 0x1d9c3c887a90422 0x1c3ae87650ebe 0x249e17680a6924b) (w 0x197a494c54b0901 0x45c0a5492b8da6 0x24be3668742925b 0x1cd4498c6c106ad)) (q (w 0x24d62e484809267 0x1b1c29749378ba6 0x24ee074800e9273 0x24f628e851f005a) (w 0x1c7c49fc6cd0a3d 0x250e18783569283 0x143a4a2c6f50e3d 0x4b429b494789de)))) (q (q (q (w 0x5bc07381a29293 0x2536094800e9297 0x111c29d494f8246 0x10bc29049518b96) (w 0xcc24aac0ff12a7 0x256636389578782 0x256e192832302f5 0x5923cfc8290f3d)) (q (w 0x1844326495d83e2 0x258607b851e92bf 0x1c8a4b1c8350fcd 0xf6c39149658dea) (w 0x1b724b3c74f0dea 0x113c02949698e9a 0x25b6202836e92d7 0xdaa4b7c6830dc9))) (q (q (w 0x1a0431a4971880a 0x25d6226866092e7 0x14da4bbc44d0a71 0x1afc39849798b9e) (w 0x14724bec52d12f7 0x1bd4390497f884e 0x260e18e89709303 0x17844c2c44f0a75)) (q (w 0x262610a829c930f 0x25924c5c3f10e69 0x1df408e498d8e9e 0x26460f481c6931f) (w 0x264e43980f710ed 0xd524cac77d023d 0x1492168c2d505a2 0x7a40e442d5884e))))) (q (q (q (q (w 0x26661878332932f 0x266e44d80f71151 0x1e0a4cec6830dc5 0x1b3c390476d8eda) (w 0x229c07b88c88f07 0x228c07b88c2933f 0x1eb440987ec9343 0xdb24d1c29508f2)) (q (w 0xc841a149a5849e 0x3a4d4c0eb134f 0x12ec4be49ab81d6 0x113c00744b5896a) (w 0x25f62b681848977 0x26b62ae83b10e45 0x1eba0c2c1850306 0x147a3d7c2950ee2))) (q (q (w 0x93c1b749af89f6 0x26ce1ee87229363 0x57a4a4c5e11291 0x20bc3bf49b583d2) (w 0x3bc078889c8eff 0x168c28f49939326 0x163c2d08480936f 0x22241bc889a9373)) (q (w 0xdfc1ba888a9377 0xde443a49bb9376 0x125423749bd90e2 0x1dc43c249bf88da) (w 0x2706158829c8f0b 0x14924e1c44f0a71 0x271621385a101d2 0x271e2d186f51365)))) (q (q (q (w 0xd0a4e4c325001d 0x9241b749cb87ba 0xff61fe829c939b 0x273e1a386d50a45) (w 0x1b7a4e8c21d085a 0x15ac43649d38e9a 0x275e1c086de93ab 0x1c9a4ecc5fb0e45)) (q (w 0x13bc28849db8d0e 0x277e2e2898493bb 0x1cd24f0c5cf0a75 0x1b541b649e38dde) (w 0x279e37b855a93cb 0x14424f4c5910901 0x1eb414a49eb8d8e 0x7c42ea860a8f5b))) (q (q (w 0x19ec129828a93db 0x27c62ce89b293df 0x94422889c906d9 0x14140ba855a9393) (w 0x27ce489852e82eb 0x3a4e5c31d1395 0x1c3a4fac12f024a 0x24f24fbc573079e)) (q (w 0x3fc4d5493d9372 0x11c4010834693f3 0x14942cf849707ca 0x13fc240800f084e) (w 0x1b5a4fdc6d509fa 0x120419089fd8a9a 0x147c2178427001e 0x27ee4fc89fb0a42)))))) (q (q (q (q (q (w 0x168421380fb0a49 0x13f427f8481001e 0x168416a49ff927a 0x280e27e84811403) (w 0x109c23884970a49 0x13f427f84811232 0x15343a58756940b 0x109c240854b0b1a)) (q (w 0x281650285210a3e 0x281e07a80e5001d 0x1fc0af4a05940a 0x2524366874a9413) (w 0x1ba43874a0b8bc2 0x217c1be88a8941b 0x284638a86d6941f 0x3a509c3f106a9))) (q (q (w 0x285e0768a1581c2 0x246450cc0ed02cd 0x246250dc12513ea 0x286c0b2816101c2) (w 0x287624e86a09437 0x131c50fc5550bc9 0x2812510c1cf038e 0x196c32a80510892)) (q (w 0x288e2168638940b 0x1b5a512c4fd0901 0x3f45014a278dfe 0xa5c14d89fb127a) (w 0x1b8c1c0837704ba 0x27ee3638330927b 0x280e23c8963104d 0x7fc1384a298d56)))) (q (q (q (w 0x284c360898a9457 0x1bd43a14a2d8b6e 0x28c64178764945f 0x1a82519c0070f52) (w 0x28d631a8639057a 0x28de1ea83db0539 0x1c518ca310fd1 0x7ac4ad4a3988f2)) (q (w 0x28ee1b581cf03a2 0x263a51ec01b04e5 0x1d8e00387610ec6 0xcba4c7c4391469) (w 0x20bc3f44a3f861e 0x28c651884789483 0x14b2521c31d0689 0x16442ad4a458b6e))) (q (q (w 0x1a5431a4a4782e6 0x292e1f884189493 0x293619386f90dad 0xd52527c6c506a9) (w 0xf7c14e4a51861e 0x16944f443d787ae 0x295601684a694a7 0x102252bc2070c4d)) (q (w 0x29660e781c9074e 0x37a3b7c7710edd 0x1b0c31147718642 0xae414e4a5b8a1a) (w 0x241c1a2834307f6 0x39c0074a5d863a 0xc8c36b4a5f81f2 0x143420e863494c3))))) (q (q (q (q (w 0x269e07389a694c7 0x9c2532c0e71395 0xc8c14e4a67840e 0x29ae07c89ca94d3) (w 0x1c2a536c4ef0a59 0xfc45284a6f8dd2 0x29ce2b6850e94e3 0x17b253ac69b0539)) (q (w 0x16bc2b58a7783c6 0x29ee1e1891a94f3 0x1c3a53ec3c30661 0x9ec12e4a7f8786) (w 0x1bf414e4a8185b6 0x2a1608b85329507 0x14da543ca2d1165 0xe044514a898bb2))) (q (q (w 0x2a363748a7e9517 0x2a3e3b38765000d 0x72a548c1e302a1 0x13bc5224a9382e2) (w 0x113451688d0952b 0x53a516c2311166 0x1ebc4164a9780be 0x2a6e086814a9533)) (q (w 0xdaa54ec48f0e15 0xd0254fc25714d2 0xea436b4aa1863a 0x95c14e8a9f0646) (w 0x2a96126829c9547 0x2a82519ca330529 0xddc5214aa78446 0x7fc20e86389553)))) (q (q (q (w 0x2ab636083309557 0x15ac53fca7f0786 0x1ea63d48294955f 0x11e2558c6bd0c45) (w 0xf4c14e47e98fd2 0x1afc38743d387b2 0x23b255ac50d1567 0x23e255bc8eb0e9a)) (q (w 0x2aee47d8ab98e9a 0x176c55ec1730ab5 0x15b428a4abf8df6 0x2b0e01583429583) (w 0xca2562c2b90685 0x23416240db81b6 0x2b261bb8aa0958f 0x248a565c171075d))) (q (q (w 0x241a3b2c7670eca 0x1a5c31b476786ee 0x2b3e3608734959b 0x1d740034ad19426) (w 0x15b42f6475d8ebe 0x2b4e08b85308ebf 0x1d2a56ac10d0a65 0x13bc5694ad7880a)) (q (w 0x2b6e2b5894695b3 0x1d2a56ec56b0a1d 0x1d5a56fc6fb0bb6 0x2b6c4684ae18bce) (w 0x53a571c44d11f2 0x1c0c55d4ae58226 0x10f42778a4515cf 0x2bae0b9848095d3))))))) (q (q (q (q (q (q (w 0x11345718ae911a1 0x2bb637a874495d3 0x21a446881171165 0x2a5447d4aef889a) (w 0xd7c576843d11a2 0x2ba436f865b15de 0x2a56226865515c6 0x14c2571c1e30295)) (q (w 0x2a540a54ae989de 0x221a54ac86903c6 0xfb454c4aef94e6 0x1cc439a82d70d56) (w 0x2bce32a86dc95e3 0x230a57ac30f06b1 0x1540a74af7952a 0x2bee4bf848095f3))) (q (q (w 0x2bf636b86f70e2a 0x10f457e84ed1489 0xd74226844911a2 0x2bdc32c86550dc6) (w 0x2a1c4684afd95e6 0x2aec57e8a2c950f 0x24f2516caf30e06 0x14432c86550892)) (q (w 0x14c43638358927b 0x2bfe21c863895fb 0x230a580c6c70a61 0x1c3249eca95127a) (w 0x5bc0d34a958786 0x27fe02889fe9607 0xcc4582c6c10e1d 0x2c261868330960f)))) (q (q (q (w 0x2c2e27e86fb0dae 0x2bf23c3c8330f0d 0x29ec4594afd822e 0x113457e88d4961b) (w 0x21a4118843d161a 0xdaa57ec8b3145a 0x10e42924b0f861a 0x28b651688f89623)) (q (w 0x2c4e44785b71131 0x2c5627f83250dad 0x3a458bc16f01bd 0x2c6e27f83251633) (w 0x228a58ec3ff0e95 0x228a57ec93d15fa 0x28c4491493d927a 0x109c2408b0b1626))) (q (q (w 0x122c26985b508e2 0x17b402a81110a92 0x52c0c381890be2 0x19642b988d102a2) (w 0x78c57e837b089a 0x1b8c22483c310d2 0x220449e8af70caa 0x28b457b844913fe)) (q (w 0x626095815c830f 0x1b8a2a4c0710175 0x19540c3865986fa 0x24f60b981a69247) (w 0x195436e8a871575 0x248e1188923089a 0x7224ffc1e902c1 0x1c0c5704a2d81a2))))) (q (q (q (q (w 0x2a643554a319246 0x2bde1c286e2950f 0x281257ec4fb0a6d 0x1b5a585c25d05c6) (w 0x20321d6c3ad0756 0x170c4b1c47912c6 0x152604485489627 0x29a58ec6fd1639)) (q (w 0x20c0b34b1f85ca 0x248a591c3851643 0x248e46884ef15ba 0x106a592c10d0a61) (w 0x28144614b2785fe 0x1441c2825d05c6 0xd2c49181870bce 0x1b8a502c6550dc6))) (q (q (w 0x2c2c5074b298caa 0x2814594837d070a 0x61c0a285e700a2 0xb8c50549239246) (w 0x1b8c1be838504ba 0x1954518892300a2 0x1b8a0c3c1870cb6 0xe0c45149238706)) (q (w 0xf8c14c83e6940b 0xf9e374898a87c7 0x61c36e4a0b8b6e 0xddc36f41878caa) (w 0x1b7e2e786048cab 0x106a507c1d71259 0x1d4446e4a318786 0x61c57988fb1617)))) (q (q (q (w 0xf240eb841a95e7 0x2c8e0f48b229653 0xf3c595c5790e1d 0x2cbe3628624965b) (w 0x15e44a34b318666 0x2cd605281cc9667 0x143a59bc09d0181 0x18543304b398af2)) (q (w 0x14d259ec6711677 0x2b0c5644b3f8b96 0x171429a4ac3863a 0x4e40074b418a02) (w 0x2d162ea87469687 0x1b8a3e8c8350fa1 0x1441b64b478cfa 0x16ac3014b49809e))) (q (q (w 0x2d3626486ba9697 0x2d3e35286a71345 0x197a5a8c6c30ca1 0x19dc3714b538c2a) (w 0x2d5e171825e96ab 0x5925acc54f02f5 0x2d245ab4b5b808a 0x4cc29c836d06d6)) (q (w 0x59c010834496af 0x138c3064b5d81e6 0x1c825b0c59916bf 0x1e450c4b638d0e) (w 0x1a8c21e866496cb 0x59400f816096cf 0x2dae33886e296d3 0xbba5b6c0ef0691)))))) (q (q (q (q (q (w 0x95c1b44b6f813a 0x2d465a8853096e3 0xd225b9c41d0c4d 0x9725bac01f0042) (w 0xb8c1b38b77809a 0xa7415d80c296f3 0x270616e89c096f7 0x14825bec0470cc1)) (q (w 0x1b4c1a04b7f81ee 0x1dbe3b780069703 0x239a5c1c5cd0a75 0x2740e74b858cde) (w 0x2e2604c80c0970f 0xf921fec40307f9 0x89c1a24b8b8536 0x2e3e3518744971b))) (q (q (w 0x1d145c8c2e706d1 0xdb25c9c6f50806 0x2e5618e890705c6 0x193a5cbc6f9053a) (w 0x11442374b998c22 0x2b1656283449737 0x21425cec5cd0a6d 0x17fc0b34b9f85fe)) (q (w 0xdbc17281ce9743 0xff44834ba38802 0x2e9e01381ac974b 0xc1a5d4c6110ca1) (w 0x2e5452e4bab8562 0x2eb604f84d094bb 0x2ebe18e8b93146d 0x2e25d8c42d0455)))) (q (q (q (w 0x1b5a5d9c0450092 0x1341b44bb581aa 0x2ee62ca851e976f 0x1cca5ddc2b70c6d) (w 0x29043e94bbd8dd2 0x25c2520c42508f2 0x1d1a5dfc31d0256 0x2f06541829d07fe)) (q (w 0x2f0e4408b3911f1 0x2f1601382bb0455 0x2c7a493c4cf124d 0xeac06d4b1f8092) (w 0xeae1ba8bbe81b7 0x27ba4c3c13d130d 0xddc56149ef80de 0x15260fa85489587))) (q (q (w 0x12d25dfc37b1339 0xb7c48a44b58b7a 0x1dae3b58006922b 0x1a3b0c761000d) (w 0x1e9414a40078ed2 0x1e963d382948ed3 0xc6a14ac7ab0529 0x1ef418d47a78f76)) (q (w 0xc6e3dc831a8f57 0x11e23dcc7e508f1 0x1fac23c47bb8fce 0x1f963f684788f7b) (w 0x13e223cc7ef08f1 0x1fec27c47e78ffa 0x1fae40b861289f3 0x184a3f6c81b0c25))))) (q (q (q (q (w 0x205430947ef9032 0x1fee41b86f28c27 0x1bca3fec83b0de5 0x20c437948159072) (w 0x1f1e41987c68de7 0x1f6a3ccc8330f31 0x20cc40547db9066 0x1da641987689017)) (q (w 0x1ee218dc8330635 0x20cc27c47b99066 0x184e419861289f3 0x1f02379c8330de5) (w 0x20d440047c1906a 0x205e41a881e9003 0x1e923b0c8350ec1 0x20d43dd47a5906a))) (q (q (w 0x1e4e41787928f77 0x1f4a3cec82f0f39 0x20bc3ef47d3905e 0x1e9e41787a68fbf) (w 0x1f523f5c82f0fd5 0x20a43fb47d59052 0x1e41480068fef 0x1ef214ac8290529)) (q (w 0x204c3bb47bd9052 0x1e2e409878a8eef 0x1f5a3c7c8130f1d 0x204c3f047d79026) (w 0x1fe640987f88fc3 0x2042403c813100d 0x204c3b548119026 0x1f9640987e48ed7)))) (q (q (q (w 0x1e323cbc7cd0f2d 0x1f343d1478d8f9a 0x1de63e687788f47 0xcca3e6ca9f06dd) (w 0x81c59848138d8a 0x13fc217800e9033 0x165428f85251037 0xf041e18884903f)) (q (w 0xc4c1888a329053 0xcd41988205105f 0x2b14010822a9063 0x9443304833868a) (w 0x20de2e88480906b 0xb0439148398b8e 0x1b3454fc69f1077 0x250428f8525093a))) (q (q (w 0xac41174b318b2a 0x94c33d89ef0512 0x2b141f28342978f 0xdaa1f2c6cf0dfa) (w 0xf0420d46fd87fa 0xa9424789a29793 0x3a5e5c6250c4e 0x86c1a24bcd825e)) (q (w 0x23ba5e8c31d179f 0x2a7c38f4bd38cd2 0x2f5627f800e953f 0x127454f4bd792c2) (w 0x16544a286f50a3a 0x2f6e378898a97b3 0x6b25eec02b0681 0x13c451c4bdf978a)))))))) (q (q (q (q (q (q (q (w 0xaf434f4be189e6 0x2f9602c8be097c7 0x28ca5f3c9eb0661 0x1d1a5f4c2350476) (w 0x8c41384beb8dea 0x2fbe0878a8e97db 0x5a24f1c5b313c5 0x1b3c3924169818e)) (q (w 0x23404783470d3e 0x14e25f8c1ad178a 0x8e45cc4bf38d9a 0x1c3c0812097eb) (w 0x2fde18f8aca8f03 0x2fe60a7835304e9 0x1bdc2ec8501148d 0x140c09b80de948f))) (q (q (w 0x39c0b7832117f7 0x143c02e8be497fb 0x52a5f2c56d02a2 0xc5c1ab4bff821e) (w 0x2a6a601c10f1803 0x157c2864c0583a6 0x30262d985ec980f 0x91c1384c0b8abe)) (q (w 0x303e2f08bea981b 0x1202608c55d13b5 0x1b1c1ab4c138bae 0x305e30d86c8982b) (w 0x1f0a60cc6f90e45 0x3a60dc3d1052a 0x158c6044c1d826e 0x307e158822a9813)))) (q (q (q (w 0x188c31282090845 0x147a611c6bd1843 0x178429a4c2581fa 0x2fe43b287a8984f) (w 0xf1420c83eb07de 0x19423b2cbff0836 0x112c2344c298472 0x30b62d18c249857)) (q (w 0x2472617c4a10e45 0x167c4bf4c31888e 0x30d607f851e9867 0x177c61bc5d90901) (w 0x30ee36083549873 0x30a61ec23706b1 0x2e2261fc08900ea 0x137c0614b8980d2))) (q (q (w 0x310604480750902 0x310e04c808d0171 0x1204272808b0185 0x140c280800f00ea) (w 0xb9412f865b0a7a 0x73c3a58099013e 0x4fc2f0840506e2 0x2fbe0898bee8117)) (q (w 0x53a4c2c13d1309 0x15ac2f84c4584d6 0x270e09e89c2988f 0x9dc314805d0845) (w 0x312e2ef853a9893 0xef4626c6ed0e1d 0x30fc5c4800e877b 0x313e09e800e9713))))) (q (q (q (q (w 0x5045a14c51826e 0x309627d8c249687 0x314e16582cd0e65 0x315616582cd0e6d) (w 0x1ee462bc4f10a1d 0x12242568693103a 0xa940f185f10bda 0x316e3dd87f298b3)) (q (w 0x317662d82ff09b1 0xd241a3831d0719 0x53c01d827298bf 0x315c62e4c6180b2) (w 0x12b462c8a5b083e 0x315e0f185f10bda 0x14e262ccc5b09b1 0x20743494c5b827e))) (q (q (w 0x318e1528c5d8f72 0xb2c1648c3b18a5 0x319622685349877 0x1202633c2a50d25) (w 0x10045b74c69888e 0x31ae57e88c296df 0x18a4636c26d02a1 0xbfc62c84850912)) (q (w 0x2faa637c4ad0b66 0x4fc6354c71880a 0x31d62d788b318e7 0x31de0a7826b06b1) (w 0x1d8463cc05d02a1 0x1b1463b810f0226 0x1f4440b8c671842 0x170a3f9c4d90fe6)))) (q (q (q (w 0x43c0898761101a 0x18a4362820918ee 0x11d424284890c46 0xbfc2568c750fe6) (w 0x17b42f88c5718de 0x1e9c3d447f383c6 0x1aac3994c218732 0x31be362865098af)) (q (w 0x1c4263ac6110d91 0x31ee3458c778546 0x31f6344841f14b5 0x1eb463fc7f909b1) (w 0x31361db8c4c9903 0x1a242428ab10e15 0x2ac42568c809563 0x31ec1798c4d0be2))) (q (q (w 0x29dc3f982ff03c6 0x2ac601e86508fe7 0x31ee16682c91731 0x2f82640c6110c49) (w 0x320e2878515083e 0x12c4642c4b70c99 0x2ac601d8ab0990f 0x108a3daca8f0f69)) (q (w 0xfa41aa4c89890a 0x323630886229917 0x1362647ca37068d 0x18a2648c47708ea) (w 0x1c8a649c48d0922 0x318a64ac3470d9e 0x78c6364c978922 0xfb44138c569933)))))) (q (q (q (q (q (w 0x320435e89a30f76 0x3264413cc930c4a 0x1fcc2a085b9192e 0x209262bc2f905e6) (w 0x278a64dcc670f5e 0x327664d8c9707da 0x189464086bd15e1 0x326c3124c9d993a)) (q (w 0x1cdc39883ed0d7a 0x32642438c9d095e 0x78c3f98c570bde 0x1cd262bc2f905e6) (w 0x32761f68c998de2 0x2ac264fc44d0cb9 0x32041234ca18c22 0x22c0f588809947))) (q (q (w 0x1bd44288c730ada 0x23e418e82f111f6 0x178447d408b9166 0xbfc132808b194b) (w 0x542045cc570fe6 0x1eb41f5835504d6 0x209463386250d8a 0xbe4179876f0ed6)) (q (w 0x52c0878c791926 0x1fcc0458c6d18c2 0x12bc398408b83c6 0x1c32135c5b90bde) (w 0x105a62bc68b0546 0x268c3848ca787da 0x78c1358c6d104e 0x315c62985610ade)))) (q (q (q (w 0xbc00748278dd2 0x15ac6528c6a98af 0x209c0f1814b021a 0x2b92045c7f30116) (w 0x22c47347f380b2 0x209e065850e8117 0xfe2572c2a518ed 0x1e943e48c6d84d6)) (q (w 0x106c20c83911346 0x32963ad874698ef 0x221c46480fd18bd 0x32a42f08c6a9953) (w 0xfcc167827103fe 0x9940a2810d18ee 0x52c20c841b0762 0x15cc383841b078e))) (q (q (w 0x31de20d856f0ac2 0xab41388c611945 0x1f2c3d2879f0406 0x308c135479f8f92) (w 0x158c2b887e50d26 0x1efc3e7881d07a2 0x1e7c1fc87690f5a 0x308e20c841b0722)) (q (w 0x312412387a30fb1 0x9c46498c611902 0x106c6118203055a 0x82402e82769847) (w 0x150464885ee8413 0x121c2e185ee9947 0x201c651858308e6 0x1f0c3e2880b0fee))))) (q (q (q (q (w 0x25da2e1c3d10f7e 0x178463947f789f6 0x10641f988b311f6 0x202e1958c771846) (w 0x43c611c26906b1 0x1f3c3b58c49062e 0xf1c10487690f5a 0x52a624c56f0e12)) (q (w 0x31ce101827106a6 0x312463987650b85 0x2fe41f783f100be 0xe44195880b0fe6) (w 0x1eea2e1c41b0832 0x3184123879b18da 0x9c464086250d7a 0x1e7c60d8203055a))) (q (q (w 0x15b42b4856b0722 0x3a3b2c32b0abe 0x23bc440825b01f2 0x52c086837118be) (w 0x22cc3ae831d018a 0x2e643df805903fe 0xb3c1e8815104e2 0x5143b2828f05ae)) (q (w 0xfa41d882650656 0x82420d84190722 0x22c2e1856d0ad6 0x1f0c63983d08ecb) (w 0x1d945ff87f3000e 0x8242e1856b0ada 0xcac20d84190722 0x3fc00740078116)))) (q (q (q (w 0x1e0f180068b87 0x1cd23b2cbdf18bd 0x4fc1b8479f87d2 0x1f0e02c8c828f7f) (w 0x202e242848914b5 0x14342a386210e15 0xec5478be10fd2 0x53c13b8275104e)) (q (w 0x151e2568c790f86 0xe4416782031835 0x106c20c827704ea 0x12b42a387c317ca) (w 0x31e42f885ed1016 0x209e2dc87348a8f 0x17b42d78a9b18d5 0x1bc43994a5b800e))) (q (q (w 0x148424d85a897bf 0x22c195854697cb 0x214a003ca5b000e 0x1a045c83f0b46) (w 0x2442003c8e703c6 0x1a422a3c4850912 0x268a52dc7e51046 0x1be45654bf98912)) (q (w 0x1e5c280069893 0x1eb2630c3b7194d 0x317a635c2f305f2 0x1062636c0fd07ba) (w 0x1c4684c7387e6 0x2e260f58b88800f 0x1c4263bc3f9082d 0x1743e14ca38d12))))))) (q (q (q (q (q (q (w 0x329e3e583f88f87 0x32a622781410a71 0x268a655c3b5082d 0x13c42864cad993a) (w 0x32c637c8724995f 0x14ea003c00711ed 0x1aaa659cc511872 0x13ec6324cb59056)) (q (w 0x32de351873098cb 0x32e6086843d0a75 0x17b265dc44d08dd 0x2b0c1154cbd895a) (w 0x1c3a65fc3771542 0x1f92660c5730792 0x1fa2661c5b90b66 0x301a662c5b90b66))) (q (q (w 0x1a8c39b4c0789e2 0x33263088c28998f 0x4fc4b84ccb8cd6 0x333e3a68980999b) (w 0x17b2668c31d1999 0x135c2f84cd38ad6 0x335e2b985ec99ab 0x3366086843d0a79)) (q (w 0x336e29e86d10cc1 0x33761a38bc50345 0x1134632873b0cc5 0x338627d895499bf) (w 0x338e272842b08e1 0x339657e8ce11839 0x10f42268ccb11dd 0x33a626f848099cf)))) (q (q (q (w 0x17c425687c302a1 0x230c55c856b0bda 0x113429d47c391ce 0x261c67287c299d7) (w 0x14d23e1c0070bc2 0x31a2672c4470bbe 0x2bf429c8555084e 0x3ac09b80df0a42)) (q (w 0x11ba676c4fb0642 0x137c2374cef80d2 0x2fc42d28481088e 0x33c61ee807501f2) (w 0x33ce4df843b08d9 0x1c67ac3771165 0x33e660e853899ef 0x270c6768ce1001d))) (q (q (w 0xfc44994ced89f6 0x1974173825c9267 0x291c6784cfb8cc2 0x14042404cf183d6) (w 0x338e03a8ce299fb 0x21441328cf11101 0x2ff44404cf1801e 0x2b8636d8ae119e2)) (q (w 0x113c679806910a1 0x140c67c4cf18012 0x2b044614cf9801e 0x33e403a846d083a) (w 0x33fe67388e699f3 0x33c4570885119f2 0x1b6c3e18cf719da 0x26fc27546db800e))))) (q (q (q (q (w 0x13042374ae188de 0x8c2334cf195c2 0x10ec2334cf988de 0x14ec086814e9a03) (w 0x33fe2f08cff00be 0x33fc17f8a4b11f5 0x148236dc6db19ee 0x1b6c6684cf781d6)) (q (w 0x2a841ee810299ff 0x16943924d039552 0x2b1415e84810206 0x177c681822b0572) (w 0x32a429d86cd0a02 0x97c028800d0012 0x1d5c09f8b9506da 0x179c0a2831d19fe))) (q (q (w 0x1b6c371867704ca 0xd0a67fcced000e 0x16bc3af4bdd97ba 0x4dc5fe85371102) (w 0x16bc5684d038a06 0x113c09e853b1a0b 0x23ec1f88239001e 0xc345ee4d079166)) (q (w 0xfc420b8a130762 0x23bc11c8d031a0e 0x19dc46188b311f6 0x1b8c6768cff0f86) (w 0x1c9236dc0070db6 0xbac35c47c3857a 0x33fe5f58a2f19db 0x1b82617cc2f199d)))) (q (q (q (w 0x33d600386db19ea 0x239c2f08ce70a69 0x1a8c5fa4d0399ea 0x239c47785e1125e) (w 0x1b7433b86671a06 0x340e67a80070db6 0x14ea5b1c3b116c5 0x8e41ad810d19ce)) (q (w 0xfc411c8d0507e2 0x33d447388fb11de 0x1b6c36e86771a06 0x50429d4007800e) (w 0x140c00746db889e 0x33d6374873099cf 0x2dc2003c1e3000d 0xf4c1a14b718802))) (q (q (w 0x1c4684d0381fa 0x341e26186ba800f 0x1b22684cc7b0831 0x321c2f74d0b8a8a) (w 0x343601f8442990f 0x1a4421287d71045 0x1a2420f89109a1f 0x32f665e85f09a23)) (q (w 0xd52689c055050d 0xd6268ac3ef047a 0x1dac5f78d17847e 0x193268cc7ad0f52) (w 0x321c68dc4af0956 0x30400e80be990f 0x347e17e841a9a3b 0x1c42690c24906d1)))))) (q (q (q (q (q (w 0x175c29a4d238d0e 0x349e21085149a4b 0x1ca432e8af30cbd 0x34ae06c85069a53) (w 0x169e2d6847d0b4d 0x1da42d6c81d0d21 0x30400e80969a5b 0x7743af4d2f817e)) (q (w 0x34ce07783429a63 0x174c69ac4dd0c15 0x72417480a69a6f 0x1d4c37040a78396) (w 0x34ee3a886e09a73 0x94251819f012d 0x9605d80c1056a 0x59a04bc4c708b5))) (q (q (w 0x2762251c07901e6 0x16bc29645f58bea 0x34f62ca852493b3 0x2df24bcc12d12f1) (w 0x1140b14b7d808a 0x4cc29b4d3f86da 0x4cc4f285389a83 0x3516036800e9a87)) (q (w 0x7bc6a3c12902c9 0x48c0074d4980ca 0x35362d789849a97 0x8aa6a7c55d0bd9) (w 0x59a318c02f0c62 0x2ec26a8c1610086 0x1f3c2124bb1885e 0x249c3a54d538eba)))) (q (q (q (w 0x355e562822a9aab 0x1c926acc4b30889 0x1b3c6aa4d5b8d2e 0x19740c3865e9aab) (w 0x19c430a86349abb 0x27416d80b89abf 0x2e461758b909ac3 0x4d46b1c13b001d)) (q (w 0x359e27d85389acb 0x2cf25d8cbb10a49 0x2edc3b34d6984b6 0x13412f4bb7863a) (w 0x19c430a8d5c9ad7 0x12d625a84bc9adb 0x147225ec44d08cd 0x2e445414d6f89f6))) (q (q (w 0x35c61fe87490e8e 0x14726b9c0270171 0x2ec41a24d75885a 0x35e616d825e9aef) (w 0x2a9a6bdc5950e4d 0x3e45c64aa787b2 0x35fe09d836c9afb 0x36060d981bb0349)) (q (w 0x360e2b085b10bd9 0x2b961e38ae50835 0x15162a085450a1d 0x147a6c2c6150dad) (w 0x5426c3c51d005a 0x7640a54d8983b2 0x286603b8a189b17 0x73a6c6c5b71a61))))) (q (q (q (q (w 0x36463a48d8f85da 0x364e07d842f0a49 0x18126cac1f30c09 0x7c43034d9789d2) (w 0x1abc224865c9b33 0xdfc10e83489b37 0x367e27d89489b3b 0x1d226d0c4dd0c09)) (q (w 0x10b42904da38ba2 0x369e15e82289b4b 0x1d226d4c6330a45 0x11342364dab8baa) (w 0x36be2d187249b5b 0x27c2680ccf91a01 0x1a543924db18dea 0x36d61c2899c9b67))) (q (q (w 0x3b40d6801d02bd 0x36e603c815e9b6f 0x28226ddc4470a71 0xe0c1a14a0983de) (w 0x7bc03e815c9b7b 0x37063a68bea9b7f 0x14826e1c6770db9 0x147a6e2c51f0936)) (q (w 0x1ecc1804be597ca 0x37261e184169b8f 0x26fa6e5c2ff0831 0x1b726e6c44d0cee) (w 0xfc43994dcf8cfa 0x374e33886dc9ba3 0x182a6eac7510db9 0x13c29b4dd783e6)))) (q (q (q (w 0x13ec4e14dd98a6a 0x376e24e869e9387 0x1aea6eec4fb1bb1 0x130467e4ddf899a) (w 0x11bc4df85390a76 0x33f63308045009a 0x11ba6f0c04d0a71 0x7b43034de39a0e)) (q (w 0xc3c1f883569bcb 0x37a62e986029bcf 0x250469e862d0db9 0x1d0c67687469283) (w 0x37ae187895699db 0x5ea6f6c4fb1865 0x26da6f7c6f90ab2 0x37ce27d8df181e2))) (q (q (w 0x1c8a6fac44f137d 0x177c4c24df78d9a 0x37ee0ed84189bf3 0x198248ac9150181) (w 0x37f6228861504a6 0x181a6ffc6871b5d 0x75c20b4e018eaa 0x38162e789849c07)) (q (w 0x11a2703c4e30c09 0x1492704c4e30852 0x383607b8e0b885a 0x38244a889df0901) (w 0x277e0368131089e 0x3692704c2c30d41 0x185431c4e0f89fe 0x384e0eb814a9c23))))))))) (q (q (q (q (q (q (q (q (w 0x279a70ac5d30c09 0x74c5b049e78b8a 0x38661f884149c2f 0x147470dc6cd0e3d) (w 0x379a70ec4950932 0x17546eb4e1f822e 0x388616086a09baf 0x1c42711c6790dc5)) (q (w 0x140c4bb4e258786 0x113467e8cfa9c4f 0x3bc0b04cfd8cee 0x38ae30a8cfc9c53) (w 0x11ba716c42d08cd 0x77420b4e2f8892 0x1b426084689c63 0x35ba719c1310a76))) (q (q (w 0x14045444e35885a 0x38de28085369513 0x1b4431c8da70c69 0x38e61e084169b4f) (w 0x383a71dc2510511 0x1b40b24e0f81ca 0x34fa71fc12f1c7b 0x10141b84d3f825e)) (q (w 0x390e0f2841a9c83 0x1942722c2d30d59 0x1d343704e478462 0x392e2ca851c9c93) (w 0xd12726c25106d9 0x7c40b04e4f81ee 0x8c01681629ca3 0x1140238d429ca7)))) (q (q (q (w 0x395e2d786049cab 0x1c9272cc67d0cb1 0x20c0b24e5b8aba 0x397e036895c9cbb) (w 0x8a2730c79d048d 0xdcc1a14e638576 0xdcc10e8a429ccb 0x39a603a84689ccf)) (q (w 0x119c67c849d0875 0x39b649c83589cd7 0x339a5fbc3ff17ed 0x339e29d853708b2) (w 0x1aea737c0ed001d 0xc7c1a04e7185c2 0x150423c4e73843a 0xbc1144e758922))) (q (q (w 0x194416982409cef 0x185441a4e798c9a 0x2eb626f8bac9cf7 0x32c273ec1470bdd) (w 0x2ad2658c29d07ae 0x3ac3b84e7f8ad6 0x33c5164e8189fe 0x162428089e6945b)) (q (w 0x28dc6ad829c93cf 0x5ea6adc40107f6 0x138c24043a7874e 0x2bb2742c4dd1d07) (w 0xe7c14e4e8787fa 0x1c8c38f82c11d13 0x34c19b83289d17 0x199c5118b84866f))))) (q (q (q (q (w 0x9c00e82829d1b 0x20be4178330803b 0x26d2692c5011a49 0x1ba44fb49b58252) (w 0x3a3e03f815c93ef 0xc3c189801b0ec5 0xa1a748c331066a 0x3a4e0398217060a)) (q (w 0x19b4477844d1675 0x14ea74ac667170a 0x19d473d4e978266 0x25fe2c9897e9cf7) (w 0x3a6617684cf0d71 0x46c1ac803f0a61 0x3a7625584449d37 0x3a7e1f885b713e5))) (q (q (w 0x2f3a750c7e51029 0x173474b4bcf81fe 0x3a961e484169d47 0xb741424ea783ae) (w 0x3aae200836e9d53 0x14ba5a9c25716a5 0x1fe4415497b92f6 0x1cc413586ab09b2)) (q (w 0x78c2f785ed090e 0x17c0a84ead8b6e 0x3ac636a83449d5f 0xe32759c2231599) (w 0x13ec6d24eb584ca 0x3ae63bc80609d6f 0x14f264fc615193d 0x3af63a58ebb8d9a)))) (q (q (q (w 0x3afe37485b70e61 0x572760c6910e19 0x148a761c12f00d6 0x11443304ec5885a) (w 0x10f45924ec784a6 0x11c2764c4ed164b 0x3b3631a8ecb8932 0x1b8a767c4990c69)) (q (w 0xec44ed4ed186f6 0x1294161869e93b7 0x3b56041815c9da7 0x34e276bc37b12dd) (w 0x1b342914ed986fa 0x3b762ea86069db7 0x57a59bc303166d 0x13043064edf8106))) (q (q (w 0x3b8e24385829dc3 0x2912772c5b714ed 0x3b9e13584ab0d7e 0x17ba774c3231595) (w 0x10f42364eeb89a6 0x389e0938e269ddb 0x3822777c4e9187d 0xddc5db4e09894a)) (q (w 0x3bc61b98bd0976f 0x2e625d4c6691751 0x19a46504ef38cd2 0x387624b8e1c9deb) (w 0xf92761c3791d85 0x19a464043e58dea 0x34462ba8d109def 0x2f1a617c6f5185d)))))) (q (q (q (q (q (w 0x1d3c5ec4bc78012 0x3be60ef8dca97b3 0x35da77dc1d90ebd 0xa5c1854d77958a) (w 0x2c08543098612 0x19ac5fa4105820a 0xc2e3a68c2e8217 0x31f25e3c06f178d)) (q (w 0x121c4054bf58aea 0x151e2ba85469017 0x30be236802d19e5 0x11e263ec2071331) (w 0x295a77ec55f0ad2 0x1b346d44a578c22 0x168c3918727192a 0x148a6d4c0fd07ba))) (q (q (w 0x1c9c36682bd1bb6 0x3f41ee89b3192a 0x19a452b4c958b46 0x3b4e76981ac9dff) (w 0x31ec1384f018e4e 0x3c1610783329e07 0x3c1e11d805904e5 0x1b5a784c74f145d)) (q (w 0x1fe44114f0b8c2e 0x3c3e24e87269e1b 0x14c2788c3770dc1 0xc02789c4f70222) (w 0xe4c1aa47b58f6a 0x293c3274f158722 0x532527c2cd0596 0xeac4804f17822e)))) (q (q (q (w 0x3c66452886d116e 0x14ba699c37f1a65 0x49c0074f1b8222 0x240844f1d8262) (w 0x10fc51c4f1f801a 0x243429681111e43 0x1eec40685c09e47 0x20364fc851e8b83)) (q (w 0x73c0e881e902f5 0x11e42b2850c9e4b 0xd62793c76f1aa6 0x1432794c119062e) (w 0x3b52795c575153a 0xa841094f2d86fe 0x49c07181609e5f 0x3dc6ab8e4e9e63))) (q (q (w 0x3cce35886629aaf 0x1d2a79ac7390dad 0x1a8c1774f378d62 0x188c15586929e73) (w 0x3cf63618f3b8c4e 0x28ba770cee10c0d 0x17443044a2f8e9a 0xc747324f3f89ba)) (q (w 0x3d060ef8d1e9ccb 0x3a2259ac4071669 0x6940d382e9057e 0x47a15fc1cb132e) (w 0xba61ab83550076 0x265e02680510a75 0x2c2e7813719cd 0x2d062268b409d13))))) (q (q (q (q (w 0x1cc2734c42f1cd1 0x1cca7a1c6ef0b76 0x1f8c22249319262 0x16ec2de89a29e8b) (w 0x3d2618883309e8f 0x3d2e27384e10901 0x148a7a6c74f18e1 0x121c2f64f4f8da2)) (q (w 0x19fc76844878bde 0x3d4e217846c9ea3 0x90a7aac10d0a5d 0x22da7abc76b0f42) (w 0x20127acc86d06f2 0x3d767718f5b8f7a 0x9027afc673193d 0x268a7b0c76b0f42))) (q (q (w 0x2d5217ecc5905fa 0x19d432f4f6386fa 0x198a7b2c61504a2 0x2d543fb844d06c6) (w 0x123c3494f678cee 0x81c3088a570c4a 0x1b3c124836c9ed3 0xa727b5c7251962)) (q (w 0x1b3c37c836d0492 0x1dce3ae87729edb 0x1dac3ca4f6f80c6 0x1e741204f718422) (w 0x16f439b4f738f52 0x3dde2db85ec9eeb 0x1b2464185431d41 0x16c42af85ec9d43)))) (q (q (q (w 0x1fec2db87369ef3 0xfac63547fb8d92 0x335a7bdc4170836 0x1b143274cd783ba) (w 0x4e429b4f7d86b2 0x126c7874f7f8a06 0x3e0610383329e1f 0x361c00f849708d1)) (q (w 0x3a7c1c4271b8a 0x19ec32f4f8580f6 0xb040d64f878da6 0xdd45ca4f898586) (w 0x1ee43ff857c9f17 0xa5c14d83e09f1b 0x329e14a8ca69f1f 0x19827c8c3731541))) (q (q (w 0x1fa27c9c25308b2 0x1aaa7cac5b50b62 0x92453446ab859a 0xdec1b7836b14d3) (w 0xdbc53486fc9f2f 0x3e662bc8b0694d3 0x2e3607983751719 0x14927cdc3fd0e95)) (q (w 0x11a27cec42f01ea 0x3e7e2178525003e 0xd5a7d0c373179d 0x11127d1c30f022e) (w 0xdb27d2c7e90fbe 0x33c0b34fa78266 0x8e45284fa982ca 0x3eb608d8a389f57))))))) (q (q (q (q (q (q (w 0xdaa7d7c23904e9 0x59a6b5c3691ad6 0x3dc5904fb181ea 0x3ed621e86629f67) (w 0x2b527a2c76f1e89 0x2b4a56ac371087a 0x18d27dbc3590d8e 0x14ba73bc6371cee)) (q (w 0x1345ad4fb98232 0x49c072816296b7 0x3ef609981649f77 0x3efe027804b14b1) (w 0x3f0601680d1001d 0x14ca7e1c1e31495 0x285c0af4fc58b6e 0xdd46ab4fc783ea))) (q (q (w 0x1d8c2984d57863a 0x3f2e2568a389f93 0x305608b8c1515a5 0x20c7e6c12b12b9) (w 0x3f46095836e9f9f 0x2dcc2914fd386f2 0x3f56040847096e7 0xd6a7ebc31d06d1)) (q (w 0xab43124fd98a56 0xefc3d74fdb854e 0x3f7e77e8fdd8766 0x3f8603b821b0511) (w 0x3f8e188831317d1 0x284a7f2ca8f1989 0x268a637c23918de 0x26527f3c3b7078e)))) (q (q (q (w 0x9da4cac3170ec2 0x4341b84fe9840a 0x1dcc0304feb87d2 0x110408d8b508ee7) (w 0x3fb60f1841896a3 0x1c2a7f7c7930f51 0x2d127f8c6eb0aca 0x4b429d4b45880a)) (q (w 0x3fd617884189fe7 0xfc46378fd915a1 0x1446f04fd98472 0x3fde61781629bc3) (w 0x1cda7fcc6e90e19 0x2d3a7fdc5b707e2 0x7fc19a4ffd8ac2 0x40062db85ea9fff))) (q (q (w 0x7c40968b6919cd 0x4016103832ea007 0x2a12803c4ed0a1d 0xc541aa4a858b6e) (w 0x16e43528730a013 0x32be2b28caea017 0x9ca806cbe90ca1 0xbe413b500f8c96)) (q (w 0x4d458c50118406 0x53258cc4ff064a 0x11045d450138222 0xfb45ef50158476) (w 0x40663d386c8a02f 0x1daa80dc2d30f5d 0x1dba80ec15100ba 0x241a80fc111022a))))) (q (q (q (q (w 0x10744ee502186e6 0x40963ad8744a047 0x24326e4c1e31b91 0x543b75027822e) (w 0x40a60a88111022a 0x45c01c80371f6d 0x40ae27486089f6f 0x1e6a1cdc39b02d5)) (q (w 0xfa420b502d8f4a 0x40c67a08062a05f 0x2bf2816d02d0485 0x1d6c3a45033827e) (w 0xfcc1f687aca06b 0x40e60ed8416a06f 0x59a81dc4ef1e55 0x12cc23c503d8046))) (q (q (w 0x2c4607d8b10a07f 0x4106230845f0c79 0x3cb2821c23106b5 0xbfc5e4504581de) (w 0x412635e864ea08f 0x3352825c5b11345 0x46c5474cd58ade 0x10541338a50a09b)) (q (w 0xb3c16b864ea09f 0x414e07a8162a0a3 0x2c5a82ac267065d 0x7946e55057864a) (w 0x255c3638a72a0b3 0x16408a814ca0b7 0xe401f8274a0bb 0x407c298905f888a)))) (q (q (q (w 0x41863dd84790fba 0xfa477c809910a1 0x114412d837100a6 0xc7407c80e7001e) (w 0x41961e29036a0c7 0x31ac39b90678836 0x16f42968c9d0966 0x44408a84790ed6)) (q (w 0x75c47d814b203e 0x2f0c440898d0ace 0x239c434842120c6 0x1b641c688dd112a) (w 0x1444246855d067a 0xeba834c4ef0a1e 0x12040b786ff07f6 0x27c00783d3053a))) (q (q (w 0x41ae18e8099013a 0x14c27a6c5d51e99 0x6c13b506d9f4a 0x2cae1e48b2aa0df) (w 0x41ae046808f20d5 0x5bc58f8eef001d 0x39040e581cf04b6 0x23ec2ea8eef880a)) (q (w 0x11dc259858119ea 0x20240f6905f0952 0x2434296901f0fc6 0x144424688dd0c7e) (w 0x41c60be84ef0a1e 0x16f447d81ed1ddd 0x16bc2a290610952 0x123446e863f20e2)))))) (q (q (q (q (q (w 0x3bbe277850f0a22 0x41c64c6903711f5 0x4541d883c50ed6 0x52c20c841b0222) (w 0x3bbc5e1888103ae 0x143c2ae88dd063a 0x30fc8354eef89de 0x41ac6478bc2a0d7)) (q (w 0x30c0608bc5013a 0x3bbc5cf84e903e6 0x239c43485110842 0xc7427788dd112a) (w 0x1b641c69069178b 0xfec5bd8aa0991f 0x214451b84e903e6 0xfa48318ef91786))) (q (q (w 0x22cc4838bc5172a 0x13bc46e889510d2 0xf4c1a44b7b991e 0x323e3a78bea978b) (w 0x407c3b784410a61 0x124172825e9ddf 0x7b47208405039e 0x1f5c81b8f74a0c7)) (q (w 0x1052834c4251482 0xe4e3d583990726 0x41ae43a8e41110d 0x2e645d484b30d59) (w 0x20b46338ef704ce 0x3272839cc7b104a 0x1a943d684790b76 0x319c77b82671732)))) (q (q (q (w 0x3bbc3b5882520e6 0x319e80a82f305f2 0xe4c2c085430d91 0x41d6777876b1012) (w 0x12c483bcf5b0b01 0x44448685310a8a 0x143c246832b20ea 0x184427785110842)) (q (w 0x10fc6425075a02a 0x3bbc642c4791e46 0x1a2c77b4eef89de 0x41e611a82691346) (w 0x2e641388203169d 0x1b2418c907920f7 0x12c42e086110dd2 0x444809890d0a62))) (q (q (w 0x184427785651dde 0x407c6425079a02a 0x41d40eb85670296 0x1234308901520f2) (w 0x13bc28884210a1e 0x418e2ea9062990b 0x18a83ac4b319e9 0x318c77b507d83be)) (q (w 0x14c413685450962 0x319c0889013121a 0x1444210850f091a 0xc643644c6389de) (w 0x12c477b8bcb0e0a 0x404c486853104da 0x318c2b28eef0222 0x143c2468611202a))))) (q (q (q (q (w 0xbcc27785110842 0x319e64288ee98c7 0x319e6338c6311dd 0x407c2a288090b01) (w 0x144424685310a5a 0x1602642c4ef0a1e 0x420682f907f88ee 0x1b2416787070829)) (q (w 0x1dac3cd8393048e 0x9dc08a861d0ec2 0x13bc809814d04ea 0x202484050838842) (w 0x12c483050818fc6 0x420480f890d0a8a 0x143c288848d190a 0xf14838508189de))) (q (q (w 0x106420d88f90762 0x52c08881150ed6 0x143c2ae908103ae 0x9c2838c8dd09de) (w 0x1c1c11886c90c3a 0x1dac20d8e410726 0x4440a3908191f6 0x12c4259890d19ea)) (q (w 0x13bc28884210a1e 0x4202842c0591166 0x14b408881470b7a 0x16483090850a62) (w 0xc7483890830aca 0x143c246832b1166 0x18fc27785110842 0x160423b8444828f)))) (q (q (q (w 0x9cc310870ca0e3 0x1e6c3d682470dda 0x45420887610ed6 0x1084809814d02a2) (w 0x3212809c2f305f2 0x75c3f1880920e2 0x5340a88115203e 0x13bc2878511091a)) (q (w 0x2dec02a901320e3 0x319c31f814705e2 0x14442108619028a 0x7cc306414789de) (w 0x1af43088eac96f7 0xf441478fdb07f2 0x78c7f6841b0722 0x17bc74e852c98cf))) (q (q (w 0x12346338c631f2a 0x17c287856d0ad6 0x407c3f18a8f02a2 0x1dac3e287610f92) (w 0x78c0a581150222 0x319e27785110842 0x418274ec4b10f71 0x3a743ff858120f2)) (q (w 0x1444210850f091a 0x319c258854509de 0x3ab46318fa49d5b 0x1514258805903ae) (w 0x2434298814d0296 0xcac6338147021a 0x13bc288850f091a 0x44408a8eee828f)))))))) (q (q (q (q (q (q (q (w 0x12340eb85670296 0x318e277850f0a22 0x2f7a0a3c1471129 0x3ab681b85bd0d56) (w 0x3bbe2b286eb0e1d 0x17b4255855f0fd1 0x13bc2f7852d090e 0x3bf440585f0a027)) (q (w 0x2a3c80985b51f2a 0x41860f18115203e 0x7b41ee859d0ec9 0x41e6345870c8ecb) (w 0x28e611c8f291471 0x12342108fb71f4a 0x143c2888f170a8a 0x24342778ad30962))) (q (q (w 0x12c47a25081822e 0x51c8408894a107 0xe661cc87aa828f 0x9cc13b82c9048d) (w 0x321474e87fea10b 0x144424685450b02 0x3bf2642c4ef0a1e 0x16d40a58e9da03e)) (q (w 0x421e277850f0bd2 0x407c3b780590299 0x14c40028444a113 0x1eec80f90890fba) (w 0xfc139508b88f2 0x7541cd80cca11b 0x1dbc0318c03062e 0x3edc23c878d0ef2)))) (q (q (q (w 0x3c5c2a2848d0842 0x12c42878511125a 0x45c48684ef15a6 0x42463ff8580a11f) (w 0x454849c1111aa5 0x390447d5095891a 0x1cdc84bc8b3063a 0x9dc118864b081e)) (q (w 0x5400d8c7904e6 0x75c2c050999aa6 0x20043f0844508ee 0x42140f1879b0f42) (w 0x425400a801b18f2 0x13bc29687032132 0x4540888117021a 0x1bb47605099891a))) (q (q (w 0x1ee44d1881d1d83 0xc74720509b8aca 0x427e45b8901213b 0xbe420787372136) (w 0x104411882350c96 0x6c63c827304ee 0x123421f8d53002a 0x428e376870ca143)) (q (w 0x11143d284770b02 0x200440b87e10d22 0xb243cd87a105f2 0x9dc0f181d70822) (w 0x6c63c8273210a 0x42648509095002a 0x14b42878511091a 0x44408b810d09de))))) (q (q (q (q (w 0x91a400c90d022a 0x3cbc1098275051e 0xfe42095099a10a 0x84c148828f054e) (w 0x51c40044139e5e 0x425c2de87b89003 0x17a438185810ffe 0x1ee484d9090a143)) (q (w 0x1da40b4839ca137 0x1c34348881d0f0e 0x193484f86c50d7a 0x103c84d84b70b7a) (w 0x434850841105f2 0xb2411885e90a56 0x9dc139811703ae 0x424c63c80150036))) (q (q (w 0x14442a2905d091a 0x2004277850f028e 0x1eec2de9096a13f 0x43484f90850f36) (w 0x6c1398231022e 0x143c2469093002a 0x51c400854520ba 0x290284bc4ef0a22)) (q (w 0x14c40a684b100ba 0x14442a2848d212e 0x20040a384ef0a1e 0x20061db8ec0828f) (w 0x3f641ad82371e89 0x13bc29884b107e2 0x9cc79782749d83 0x425e2468d529e5f)))) (q (q (q (w 0x290284fc0151aa5 0x14c40a684b1002a 0x429600a8150a143 0x144428790870bd2) (w 0x1514850508789de 0x143c288848d121a 0x51c44a50a789de 0x24c4325835a828f)) (q (w 0x13a43aa8608a153 0x3d0c3258a66a157 0x42b664e8c6b0f56 0x81c19a83bf1ed1) (w 0x42be4b888a69ed3 0xc348568f691136 0x150c7a286110d92 0x3da63b5858108ee))) (q (q (w 0x206410387090669 0x3da4856c8a30e13 0x123408a8117021a 0x2094404850f0a22) (w 0x444277852d2112 0x243484a817d121a 0x42c6277850f0a22 0x31ac833d0670831)) (q (w 0x229a85acc9d2167 0x226c452889f1e9a 0x81c1e08334a16f 0x75c85a90b72173) (w 0x123408b810d1ed2 0x202408a876b0a1e 0x4442969089104a 0x3da62778511121a)))))) (q (q (q (q (q (w 0x3da4599870910e5 0x425485884ef0a1e 0x13bc2878511121a 0x104419a88a28e13) (w 0x5400d8c7904ee 0xe3c27785110e12 0x1c2636c8145028e 0x3da667a84b31345)) (q (w 0x318a844c43f1345 0x32142de908b0c22 0x143c2468545216e 0x318e84084ef0a22) (w 0x81c19a83c11909 0x424c8504c6398c6 0x15146319081a0ba 0x13bc2878511091a))) (q (q (w 0x13bc856850e98c7 0x318e0a3870918c6 0x144424685452101 0x1c2463184ef0a1e) (w 0x1eae3b587aa98c7 0x16f4374903b08f1 0x10c400750818b76 0x229c2de909aa117)) (q (w 0x25b40eb82f90822 0x151444d8145071e 0x12343848c791e2e 0x53408684210a1e) (w 0x9cc13b82c90462 0x51c27785110036 0x1c26631805d0db2 0x9dc38484110669)))) (q (q (q (w 0x17463c85110036 0x4252384c4ef18c6 0x1444486811718ce 0x31e2631c4ef0a1e) (w 0x4212631cc6303c6 0x1e6c79184ab1cfa 0x81c80f87611dfa 0x45408881170842)) (q (w 0x157c288852d121a 0x319e277850f0ad2 0x319c73ed09f1521 0x318c28785110ad2) (w 0x13bc4868111022a 0xcd2384c709210e 0x40fa631c3bf041a 0x40dc39a87370a86))) (q (q (w 0x225c1868a7c98cf 0x319a81fcf4d12e2 0x318c80f90938ed6 0x454088848d0842) (w 0xcd42068acea15b 0x54484a801b0666 0x40fc44c90ad213e 0x143c288848d071e)) (q (w 0x434277852d1112 0x45c44581150222 0x1b640a28147121a 0xb5c7b450958e12) (w 0x22427b4ccf51216 0x41f284ac709212a 0x14c40a6814b0072 0x40fa83ec779203e))))) (q (q (q (q (w 0x16f42988899021a 0x222c83e84790962 0x14442468421211e 0x151444884ef0a1e) (w 0x1b640a2838f212a 0x42c638481471112 0xcd40eb83c30b01 0x1ffc00a801b02a2)) (q (w 0x16f423c87b9203e 0x45c445903f1132 0xe3c85890a7021a 0x13bc2878511091a) (w 0x222484a85451122 0x1b640a281470e12 0x2a3c0f19012828f 0x44427785110842))) (q (q (w 0x51c843890d022a 0x243408881151cfa 0x14442468147210e 0x32d20a3c4ef0a1e) (w 0x184465ac4450fc2 0xfcc3b180c90d92 0xf439a8f431316 0x13bc2a184770a5a)) (q (w 0x39f6210890d028e 0x18420a9011206d 0x31ac85a81db0302 0x327423c87e50ef2) (w 0x41e61e39078a07f 0x40fe3dc903f2121 0x2da4848ce3f001d 0x9c284ac37503e2)))) (q (q (q (w 0x31ac12390b18406 0x319e64e87a118ce 0x241a85dd0951165 0x42ec45690bd86ea) (w 0xfa41f88763018a 0x51c81f84b31eea 0x14b401e848d021a 0x40fe210890d09de)) (q (w 0x1f7c0648c750889 0x12cc23c87e90ede 0x31d601e8cf50dd2 0x21a463a903f1145) (w 0x143c24681471cfa 0x1444210890d0a5a 0x1d3c6d84c7589de 0x218c437885710da))) (q (q (w 0x41cc1c94db190b6 0x1b24064876b0ede 0xf4420a43938c22 0xa4c14782cf07a3) (w 0x18417f8271048e 0x1e8c3bc861d210a 0x1f743f186c90f82 0xe4c7a284450192)) (q (w 0xe4e246852d007a 0x31ac138820307a1 0x8e4364834f062a 0x1dac7a287c50c22) (w 0x14b401e83930232 0x11dc2a185670aca 0x1084486814709de 0xe4e7a6885c869f))))))) (q (q (q (q (q (q (w 0xf46358840715d9 0x238a3e0c14710d1 0x2e923e2c8ad0756 0x259c4598ba586ea) (w 0x7c41ba8e289cfb 0x41ce45c8887207f 0x259c4f88ba510e9 0x434839874f0dea)) (q (w 0x39f447d50bb8aba 0x157408681471e32 0x12644f64e7d921a 0x1d3c37a871f153e) (w 0x2f0c30c88fb217f 0x1d743ff858102fa 0x12342ae8e7d0232 0xd3c3e08421007a))) (q (q (w 0x243463a850f0a22 0x228c46e84ef0a5a 0x22cc81f88809787 0x5cc7414e7d821a) (w 0x175407782bf0c0a 0x12a447d888103e2 0x39f408c876f08f2 0xf4246855d021a)) (q (w 0x108448684ef0a5a 0x73c74c874a9cfb 0x228a81fc4051d07 0x2ccc46e834f1cfa) (w 0x143c63a87c11786 0x1b221a7c4ef0a22 0x150c7a184450c8a 0x76c0304bc388ee)))) (q (q (q (w 0x160421f90b52132 0x1de44018bc31482 0x1f4c3cc87db0f2e 0x3243e787d90fae) (w 0xf42468d53084a 0x4646a94c758a5a 0x14b401e848d18ea 0x3e9263ac90d09de)) (q (w 0x290400a801b201e 0x39f62b28cf50966 0x403e07783751395 0x4222663ccc70cc5) (w 0x1ea43d382471786 0x1cda123c7a50f36 0x91c1f88fd91ab2 0x327417c8c6b0fc2))) (q (q (w 0x6c13b82730592 0x123463a8003002a 0x2434277852d007a 0x14b401e848d1cfa) (w 0x2572123c90d09de 0xf7402a887506ea 0x41cc324898d1e5e 0x29042a185670d92)) (q (w 0x1e5c2ae84ef087e 0x159e24684250fb2 0x1bcc20982931819 0x1b2485d82ff03b6) (w 0x42643f7847700c2 0x4342778567088a 0x3c6485b87d70192 0x1f1c01e8d530232))))) (q (q (q (q (w 0x1e5c3e787db0f32 0x123421287d90ef2 0x104e1d588ac8527 0x46485b82930f89) (w 0xa4e01e848d1aa6 0x4722b3c3510d91 0x13a44f646498eda 0x23ec47c874f173e)) (q (w 0x5400d827711ba 0x13bc296890d0526 0x84c1384293848e 0x10541fc828f059e) (w 0x1b24376870718d6 0x1f5c3e386130f2e 0x10fc06487cf0fb2 0x12345208d53084a))) (q (q (w 0xedc84d46f3807a 0x1e923e2c5651346 0x1e6c3e3c8171002 0xbe43e2843f210a) (w 0x6c13b82730592 0x1bcc3e2c48d002a 0x1bce2b2803d09de 0x427c11c8a3d1aa5)) (q (w 0x2e7c0778a088fb7 0x9dc451810d1102 0x46484f8d530036 0x91c1498b330de6) (w 0xf42878511091a 0x21a448684ef0a5a 0x4262123c147069e 0x1f3c3ec87990f2e)))) (q (q (q (w 0x19cc59d4293884a 0x1bce3b79092869f 0x179c2ae87591365 0x15ac436856d10ae) (w 0x17bc2078f748f2f 0xbcc4d184ab0966 0x8d44d14801993a 0x39843d44817887e)) (q (w 0x12cc7ba83f31367 0x200413a88171f4a 0x9ca4f6cc9d2022 0xfd41a987ad0406) (w 0x3bf42598f7507ee 0x27b408c876f0ed6 0x2434277852d007a 0xbe440049ed8abe))) (q (q (w 0x3f6c72180609003 0x41ec77e88170ef2 0x28f62af8611087e 0x1843bc877718cd) (w 0x17bc7ba81e507e6 0x28f47d284ab0966 0x14b401e8c9d1002 0x27b42af890d09de)) (q (w 0xd4c85887a880c3 0x3dd405483f707ea 0x3bf425584b30bde 0x4643b9876f151e) (w 0x14b401e89ed00c2 0x1084246890d09de 0x221c80788b880c3 0x1de61d588b28153)))))) (q (q (q (q (q (w 0x18924f6cf190152 0xe741aa86bd04ce 0x31ac2078411062a 0x28f61cb86c8873b) (w 0xd4430e87ad082a 0x9d413b823306a6 0x1dcc8088693073a 0x1e240b4901303ca)) (q (w 0x1dbc547876b104a 0xf424689ed0232 0x157c48684ef0a5a 0x184210856d0ad6) (w 0x1860a387c11146 0x29043c280030239 0x262c25981699dfa 0x12343cb86e70e62))) (q (q (w 0xe76394855f007a 0x12cc13983531ee9 0x427c6a98fa50036 0x1e1601e81190fb6) (w 0x5a62af848d02d1 0x10941498eb90fb1 0xa4c00a906e8527 0x240c25585ef03ca)) (q (w 0x1e1401e880102d2 0x13bc296848d0abe 0x15ac4f64293921a 0xd3c47747858ada) (w 0x6c139823111ce 0x4643ed909f1aa6 0xf421e848d0f0a 0x18443482931146)))) (q (q (q (w 0x2434277852d028e 0x13bc2878511048e 0x91e12d866080c3 0xa4e373879f06d5) (w 0xd3e4368375116d 0x27c2324c64918d5 0x1bd445688750e9e 0x1e7e4c688dc8f0b)) (q (w 0x1d8a400c0a910dd 0x27c629689ed807a 0xcd217ac2f50f51 0x2b3a59dc201077e) (w 0xccc19a82770816 0x123437980150036 0x11e2606c5111676 0x1cdc39a84b30dde))) (q (q (w 0x1bbc259907698cf 0x109263ac7350e6e 0x31d481b8d598fae 0x81c6a94e4392ae) (w 0x14b401e81191332 0x143c288848d121a 0xab43494e6189de 0x39f61038819066a)) (q (w 0x39864cc82051cc1 0x27c648684ef13e1 0x249618782011249 0x1084199831313e1) (w 0x3ae62778511040e 0x14b2492c2071249 0x143c288848d1c86 0xeec7b44e4389de))))) (q (q (q (q (w 0xc4c1988e430aca 0x814103820113e2 0x143c288848d0a5a 0xc4c60649f189de) (w 0xf44f88c0d8666 0x13bc287890d0a5a 0x27c60a380611cc2 0x1f92721c09900a5)) (q (w 0x2b3c39883990966 0x240c52043998d82 0x15a42af8fa49ed3 0x3dd425990689eeb) (w 0xf410282011ed2 0x157c288890d0a5a 0x13bc2878eb90ad2 0x14b401e850f181a))) (q (q (w 0x3d12606c90d09de 0x39846064eb98966 0x27c64f8814700c2 0x23b2606c4ab0bdd) (w 0x398645788d91e9a 0x3da601e82050ec5 0x27b400a864904ed 0xf47b483330622)) (q (w 0x13bc29685110c93 0x1e7c47d49ed921a 0xf0c1d888f90aba 0x20143ea84248f3f) (w 0x10927b4c48d0b02 0xcc2834c7a90fa6 0x143c4f683130f3e 0x27c40a3806109de)))) (q (q (q (w 0x15d42b287e88f3f 0xbd617d82f493db 0xbd4164877304e5 0x41fa17aca8f0f52) (w 0xbd413842fb88e6 0x8cc3d4447397d2 0x425c288477384e2 0xe5c3fe49f18a1e)) (q (w 0x8144cc506f8a86 0x13bc63e89f0a0e7 0x46c83dc11920e6 0x4226360870aa0ff) (w 0x1e7c486907f00c1 0x103430987fa8f3f 0x17bc3e787d50766 0x12ac25984250662))) (q (q (w 0x5a400183131206 0x13bc296803d0c92 0x5a62b4855f121a 0x24340b4803d20f5) (w 0x3fa20b4c4ef0a5a 0x1442309cd53213e 0x13bc28784ef02d2 0x13bc56e81470f3e)) (q (w 0x39f20b4c0610f3e 0x1084189876f104a 0x144419985690ad6 0x243401e82070a1e) (w 0x5a4277879f0a5a 0xff45f5406180c2 0x1bd438f88b30d2e 0x19263a788dc82d3)))))))))) (q (q (q (q (q (w 0x15742d78e6102d2 0xc44635479f91f2 0x13bc3cf850e8fab 0x12041eb8db28f3f) (w 0x5cc2678e990d62 0x7a40e581cf0e96 0x21a44598881080a 0x97a3fdc6f511ce)) (q (w 0x4ac4594db38092 0xcca3fdc7fb10d2 0x410286130faa 0x16d43f28a410006) (w 0x143c24685450f3e 0x18447d84ef0a22 0x1e7e37b84808c27 0x208c2da880705f5))) (q (q (w 0x324c3498c5d0782 0x20642a28b3b066a 0x1a4e10384ef0a1e 0x423262ecc711159) (w 0xd41394e618072 0x1a4e34980609cfb 0x3984298803b1cf9 0x184e34986129cc3)) (q (w 0xf044ab87d50829 0x1ef481b88050b02 0x144459d848d0fca 0x16dc2dd85bd0a1e) (w 0x184e277861300c2 0x23e4473816911f5 0xe4e1c9886e8d27 0x398a3decc5d11c5)))) (q (q (q (w 0x201631d87d5804e 0x317610083cb0669 0x108473a83130edd 0x143c28888190666) (w 0x12c47e44e63840e 0xccc73184210626 0x398e10384ef0a22 0x27c473ac1190199)) (q (w 0xcc474d907302fe 0x39f6277850f061e 0x39f47b485b51481 0x143c2888545091a) (w 0x184c03084ef20e6 0x16b2309c61318fa 0xcd41028b3b0eba 0x1da22d6c3310626))) (q (q (w 0x1a4413a881d05e6 0x12c429880350076 0xc4438685ad1482 0xcd419882050d82) (w 0x15142ba83c31676 0x16b6277850f0a22 0x1e3c3e581e718ed 0x208214ac7ad052a)) (q (w 0x1b2438686910fd6 0x184c2d680608f97 0x81c7308e628b5b 0x1840a384ef0b5a) (w 0x208611c86528c27 0x16b63098c7d0b59 0x3c64349864911f5 0x419a309c55d0b5e))))) (q (q (q (w 0x2f7a349c2ff03b6 0xbe4635864b206e 0x421413b82730a62 0xc00d8015023a) (w 0x1eec3be8a410f42 0x51c30985bd0fca 0x123403085450b5a 0x184e277850f0a22)) (q (w 0x1eee21287d70f29 0x14c401a803b1e5e 0x452080010962 0x1514246861318ef) (w 0x184277850f0a22 0x1fec40046138b5a 0x143c2ae856d1146 0x16dc78c85af09de))) (q (q (w 0x16b403081470c26 0x104e2098862828f 0xd3c309c12b1ca1 0x229443688b711c2) (w 0x398e39686c88ff7 0x28dc73ec6b11e11 0x237437a872311de 0x12dc41088fb0c92)) (q (w 0x3da62e085af0962 0x31aa600c1191801 0x5413b82f91d5a 0x11e4415876f0036) (w 0x30042de8c770fca 0x3ab67b483f11fb2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(14,6789194545579405975685),(18,66800826099900788803485832),(48,50779349004306307181355049),(69,8154420226473410658320),(75,1035950524204638342),(83,67102983767830900373586054),(84,76776124413265903276703772),(109,100067639189659),(130,954862087519273109),(133,495452590638030889),(163,3407751859117066822048974518009897),(180,77380661434350473758605366),(186,9224371956933029240979),(194,77380587633755065189351436),(195,1121523314164293729),(196,6789226065828122886280),(260,3837377657284981891077),(291,8560329705973257527431),(309,572024229395554336),(329,75866884406893704238850142),(330,20937288193504711689681254981092704272),(351,549711874266452900061037904020),(360,30239925592079),(362,120960574922900),(372,84023517582450822507331602),(378,17281140446292341691412265411371122692),(381,12839492374438441771036),(382,27203819665191653647720494),(388,11879645328),(389,1148557009912176828),(397,14351828127814722674706),(411,837771247731761301),(423,9297992278594801811480),(457,9335065894784531349528),(460,2576098779594782961546606078746642),(461,1270064577169817627),(462,22655293802982244864396244360796815091537029562391),(467,981889732597473426),(469,140200014946457),(470,124258908332187),(478,68725651234845),(488,1153061709319823535),(489,103915996954781),(491,139100905914525),(497,138551150149788),(498,9408969982265559056532),(499,69827377741879),(510,140200551833772),(521,9408848383420647522328),(569,17282053177007426723718187985863229444),(572,224306412503116),(579,53332622811168),(593,828761847977156741),(602,38387453479846891496267846),(605,118210855846020),(606,1044962121573073092),(636,14351972260597132320786),(674,6376087637),(675,68725181653069),(676,7674552683927042113669),(691,4501446951832280948759),(723,1135030266232471708),(726,50779349004302458756177961),(736,4649011904371877331020),(737,959366236432646278),(762,9335178524913900683425),(777,1013411083510292628),(792,1049447026616762533),(804,141304359002208),(810,1153058409375260853),(812,136904768413849),(841,1819524071197745169),(853,1648378493358686257),(877,122060220588167),(879,1013430876867526816),(889,2576098780501477326252078119567364),(894,9408668240540568223894),(900,50779349004302458756079641),(942,213856219611140),(943,436900846605959197),(944,216055242866692),(945,1992356458997280194564),(946,5132063716900431733985938865586324),(947,1121500773102297238),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,7748447747163028619411),(953,980479945325401194999694303268),(955,3318025),(956,140199880499254),(959,3252503),(960,3173083187703512612868),(961,1153060608666992819),(962,77078355872688551347273756),(963,3186971),(965,3318043),(966,3350811),(967,3318049),(969,3252517),(971,5152351084307246199882218994311192),(972,3186983),(974,3252519),(975,139105066926284),(977,3350823),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,17531416866987303042596868),(982,222105241501740),(983,224854020571180),(986,121332028120386467543837097988),(988,213861052039244),(989,1319609671501783044),(990,77380587516765934992490550),(991,968378385771675814),(992,6198790622437203173461),(993,9335178522162772680869),(994,93545605664988381443473181798442994119625301590851589),(995,14499703846869810921516),(997,2535603288657342554105222575570988),(998,8523251547150365327510),(1000,3219781),(1001,3252549),(1002,98967322140813),(1003,3318085),(1005,2109625644653816218670690182774790),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,15052948535398095282194),(1012,217709342736460),(1013,218259904036963),(1014,224307217989731),(1015,222108194734179),(1017,247720521641435143),(1019,127008023158934),(1020,3318097),(1021,76167787430466590010146840),(1022,15053110685878018850874),(1024,76776124413251055037677592),(1026,71335072983970160288530573),(1027,3318109),(1029,468429892288651341),(1030,990909030104211590),(1032,3318111),(1033,6644211748),(1034,14905536733288342437946),(1035,2089311044680134223620899460161575),(1036,486445941139087401),(1037,117112149942406),(1039,1139534415078260870),(1040,4058752127206894788649),(1043,572024229395554366),(1044,138548934582325),(1047,2213848004917117108228),(1048,2213848004917117394950),(1049,68915560935102388437680265),(1050,8560329705973257527465),(1051,1148541615004664012),(1052,140202833862860),(1053,9445872513899875238061),(1153,463924093772251215),(1154,828761848849604741),(1155,855785096552554646),(1156,6936804533563372576901),(1157,69827377741886),(1158,51682885672982),(1159,6383316631413488566420),(1160,563009333223923780),(1161,69825297276990),(1162,4564057206446336809721012212007047),(1163,8523332619641111781512),(1164,10268852361),(1165,4026982453),(1166,1148536116574019782),(1167,3837386676579804168214),(1168,563003286044123168),(1169,136904768397465),(1170,2576009637333004807194080471728132),(1171,131401304367238),(1172,122610379243724),(1173,1071984270166614182),(1174,47832447057945),(1175,1153061708313116883),(1176,572017629976780822),(1177,69825297047574),(1178,123710025089228),(1179,15101321420),(1180,51682885394454),(1181,959353042293014660),(1182,8117553784115428565140),(1183,138003474981012),(1184,633901773859715322775500136596),(1185,34088551882774),(1186,1153061709319864540),(1187,6174728277),(1188,140202162667673),(1189,6936791011218812985484),(1190,84122774159492),(1191,10268893316),(1192,123709488226454),(1193,117112082432133),(1194,117112082702469),(1195,3557179421),(1196,5570469917),(1197,981885336094474395),(1198,1013411081497002120),(1199,495453140528439366),(1200,990909030104211609),(1201,192970331111500),(1202,1153061709319733436),(1203,9408979012007419617453),(1204,140204713124072),(1205,7932847631706153353351),(1206,1148519072331514006),(1207,140754199969961),(1208,1148519072331612310),(1209,1062975421309026473),(1210,1044962122311327910),(1211,127008023134358),(1212,123709488251033),(1213,572017632124526614),(1214,3579051173862111920140),(1215,123709354033357),(1216,1153061709319864508),(1217,1148519072331636886),(1218,14899929223),(1219,17114521735),(1220,837769048171552933),(1221,69827176415287),(1222,1148557008301686972),(1223,76170886956420413016080517),(1224,7010469897823791005838),(1225,689132662241525788),(1226,25993934493259411985842180),(1227,122060220457095),(1228,3691421732),(1229,6715303975492518330420),(1230,16711614633),(1231,9371635122109512581172),(1232,84122639433780),(1233,3320765255823988736044),(1234,6789226075724801294471),(1235,846777897163399315),(1236,959370087072440467),(1237,959366236432547972),(1238,1153060609605738557),(1239,120960709206164),(1240,7010591510957722353799),(1241,30829748465705265861550086),(1242,707149264069918855),(1243,1139527817807241364),(1244,121510330744989),(1245,833250047327371304),(1246,6825997952930667626524),(1247,127557107761288),(1248,105015844151461),(1249,14430150791),(1250,117111746961555),(1251,9445881522746786488477),(1252,69822808715649119333564548),(1253,9334881264245931221140),(1254,7010591510958125162646),(1255,66498779274588898083504276),(1256,69219120699700039325655188),(1257,1148557009912398008),(1258,9297843613625530097688),(1259,1153058409375244457),(1260,122601385640006),(1261,1153060607592603709),(1262,5839167556),(1263,1031448024155627655),(1264,123709488152726),(1265,69825498669118),(1266,950360688727212182),(1267,1139534415481462938),(1268,1139532215585702045),(1269,5704810547),(1270,1783494178157273166),(1271,1040432680804884615),(1272,3689731665791421562884),(1273,572008835561537558),(1274,100615582834820),(1275,572025878662783005),(1276,117110136283270),(1277,5570527285),(1278,1017935026519163058),(1279,828748653367836820),(1280,117111746961556),(1281,201766424133708),(1282,136901614051380),(1283,117108257235078),(1284,84122707067025),(1285,572025878663061559),(1286,69827377725500),(1287,47832447033369),(1288,9482765988852080984242),(1289,69822679760934),(1290,707149264137011332),(1291,86321931657350),(1292,6789163015433608175749),(1293,828762947488817305),(1294,138554371514540),(1295,9371954918370892693659),(1296,628941247698974383220416757902),(1297,1044961022799683748),(1298,117112150016204),(1299,1017933926403367090),(1300,4095636601008770613294),(1301,743151116342337574),(1302,999887088206897294),(1303,1148557009912447198),(1304,68723033899040),(1305,2140029502323630850052),(1306,9298203974172413624516),(1307,139100905971886),(1308,2089311044680208033113542966165508),(1309,549711270910469350301679886478),(1310,441397847553171506),(1311,32989040255012),(1312,3689754181594427990020),(1313,828762948898160788),(1314,572010484829143110),(1315,139102919516317),(1316,9335097462319832735940),(1317,69822679744544),(1318,1139534964633067667),(1319,3837386668333064380454),(1320,34088551882790),(1321,139103053660317),(1322,71334740861516985945653381),(1323,3837386693623106936873),(1324,76774980719648480066453646),(1325,4021840617514677665836),(1326,828762948898046100),(1327,99516339626118),(1328,1126024165750956215),(1329,71335183677961888196108370),(1330,9334881264245931221139),(1331,3837377660034230853670),(1332,77076031591943567811354774),(1333,9334881264245931221125),(1334,51682885673030),(1335,69827377856604),(1336,69822679785510),(1337,53332018872349),(1338,1139541011611467950),(1339,53332622934041),(1340,1004371442890612761),(1341,8389058613),(1342,8389042226),(1343,8389361717),(1344,833265998501306502),(1345,140204578291884),(1346,4685909891719534927897),(1347,4095636594410358423596),(1348,14698602646),(1349,136901614182452),(1350,69827377725493),(1351,218254266122244),(1352,6509764616),(1353,8191210155471317213334),(1354,68727664902197),(1355,184665178586136593),(1356,201764276387884),(1357,10133700633),(1358,563017029805252677),(1359,9445872513899271258316),(1360,846777897297813668),(1361,571996610207115187458072174742),(1362,1040433780048076967),(1363,8449437548707872874653),(1364,1121496924677243028),(1365,1044961022798503973),(1366,8254881845),(1367,68725986992181),(1368,468430992672219143),(1369,68725651431484),(1370,563000536661000252),(1371,9482747975546707083364),(1372,141304358969468),(1373,141303955308668),(1374,9224371956933029675165),(1375,1148538865957093533),(1376,53332018757661),(1377,1121499673590669445),(1378,828761849185280148),(1379,71333560125763489279221905),(1380,1121499673590669476),(1381,9224227824150620029085),(1382,9335097462319832473764),(1383,69825297104947),(1384,572008833883758630),(1385,391858252256043033),(1386,60151070112832410555760727),(1387,1148555359906676919),(1388,391859901523484697),(1389,68725987008597),(1390,68725986992210),(1391,140203706245310),(1392,8560298169780749336712),(1393,6509764630),(1394,68725651120160),(1395,141304224751742),(1396,47834460635158),(1397,113263389155483),(1398,1153061709319880894),(1399,9371648620262064824402),(1400,4686022489958167199788),(1401,1121523314164293758),(1402,30240126844950),(1403,136904768299161),(1404,75318694191126),(1405,990911779084845262),(1406,122060220833942),(1407,8560320698775009263749),(1408,47833453846550),(1409,8117414157133615890579),(1410,68725651243059),(1411,68725651243061),(1412,12012978229),(1413,141304358969440),(1414,12214837301),(1415,855785096552300595),(1416,1031445275242373253),(1417,4649007398023202455628),(1418,1126024165952250003),(1419,7748434238013413949587),(1420,117110270566547),(1421,959367336481177747),(1422,140203706269883),(1423,113260906021007),(1424,828755250907390100),(1425,1121489226485145748),(1426,109411541114962),(1427,32988100558865),(1428,68722698199065),(1429,68727664713757),(1430,563017029335293981),(1431,486445941139071012),(1432,9445872501804441968788),(1433,68725315903517),(1434,9408839390520346411162),(1435,7674633757517434462344),(1436,68725181661213),(1437,3557138473),(1438,1121523316177813670),(1439,1013428127752904902),(1440,127008694296791),(1441,118209782145156),(1442,1153061709118447799),(1443,16711983288),(1444,896317493198864519),(1445,5192920848324896149781944565596316),(1446,139654017376430),(1447,38387490413869084560539692),(1448,3837386685925653004295),(1449,8781695141208258961583),(1450,16711999672),(1451,569517405582540486678446145689),(1452,995397782700515474),(1453,828754151395762311),(1454,6789217068524942598277),(1455,1153045214430601376),(1456,1153060607928934560),(1457,1153060609605869629),(1458,828750302903738501),(1459,1040455769877504071),(1460,828750302635278469),(1461,136904701681848),(1462,6936804533563037032601),(1463,8781474434586324025489),(1464,1040432681274720431),(1465,544758000333760900843413717028),(1466,846777897163235461),(1467,819750800968704151),(1468,105014636109975),(1469,1153045214430625937),(1470,1044962122310688903),(1471,959382182505652377),(1472,1022420481855627428),(1473,1148541614467629206),(1474,125352446599209),(1475,8191210148874247389329),(1476,936845490053595281),(1477,1135011021691650204),(1478,8449433044008532385925),(1479,1153061709118161007),(1480,1076461478293684399),(1481,77380661434325732129390767),(1482,828762948898250902),(1483,76473819184913246393303190),(1484,495453140528439334),(1485,1044962121102721159),(1486,1148541614467727510),(1487,9664077865),(1488,77681785940469776760602760),(1489,8191183131675536392342),(1490,9408663735841026416790),(1491,66497856797758229383905413),(1492,544992186539229222),(1493,97318457376933),(1494,1071978770998018193),(1495,77380661434328480975610037),(1496,8117526753722108256404),(1497,6494006103054195196039),(1498,1126024163603161235),(1499,1121500773102297223),(1500,1139534415078768788),(1501,8560320698772593418404),(1502,69827377872958),(1503,16711606441),(1504,1153061707238981804),(1505,6612379995671306050116424070217734),(1506,6789217066326187810964),(1507,8523422683936004055175),(1508,29140279623709),(1509,2109620692289712716710386317246500),(1510,824242854582960260),(1511,7859141737249454235781),(1512,6789226077374068719749),(1513,126451958227045),(1514,117112149426308),(1515,8117526758668903694468),(1516,9408979013657022865618),(1517,69825297080375),(1518,846777897163571333),(1519,69826370846779),(1520,3136320334185749331972),(1521,130307430383781),(1522,76170591758968490734878868),(1523,46733808074805),(1524,31131979875570177766735876),(1525,1153061709319749822),(1526,752158315597078564),(1527,1787959290313760772),(1528,42041460300838040539006814173208412305),(1529,138003139313814),(1530,563007134804648013),(1531,9408965480865357799581),(1532,32946549363266367393218604),(1533,968371786755506323),(1534,118209647976595),(1535,30238717452307),(1536,47832917008403),(1537,34088551653395),(1538,10805764121),(1539,53332421550148),(1540,572010485097168925),(1541,572010485097603104),(1542,436900846203625504),(1543,1153061709319692478),(1544,1153060605445120093),(1545,1148540514956067020),(1546,391851654649405465),(1547,4501496501875354673202),(1548,1153060607593251003),(1549,37478951172067865758367772),(1550,118207634522244),(1551,1026918033095172228),(1552,19042574141505591390339090),(1553,2029367050631890780169),(1554,990910129817165981),(1555,140202162667718),(1556,3837386691973973729321),(1557,936862535100989575),(1558,1139527817807437981),(1559,8560316187477793742984),(1560,140202162667727),(1561,139102516822221),(1562,990909030104211589),(1563,122609976590540),(1564,14967038156),(1565,69822679752751),(1566,247725470047715335),(1567,7674638256169058181253),(1568,65893984233300869403254917),(1569,53199119357155448965890183),(1570,1807965588250882678806),(1571,563003285440167968),(1572,9334908288592877338781),(1573,118211393142934),(1574,8389361723),(1575,118207634620548),(1576,14429642884),(1577,69827176046639),(1578,69825296998447),(1579,108312969494662),(1580,405368501919383568),(1581,118211594469559),(1582,29140078370845),(1583,74960337607122626161082516),(1584,69827377455136),(1585,6778429485),(1586,127008492937429),(1587,15053115172981817532478),(1588,119861197504711),(1589,222105241526313),(1590,626472621138346745410595561624),(1591,4685941425713019543593),(1592,1153061709319749815),(1593,69822209974304),(1594,2576173057811192995662985037332508),(1595,141574081916109480100317377962121032441863),(1596,22542136057861),(1597,468430992873758767),(1598,55529028624425),(1599,1824002384541089808),(1600,486445941273698340),(1601,3726656680789526233092),(1602,307038147467718293178695229444),(1603,3837386691975785865248),(1604,1459212464192790532),(1605,105007051849766),(1606,486445941273698372),(1607,1148557008301703358),(1608,184724061036560),(1609,468429892825489444),(1610,9445872501803636400285),(1611,4575283473772683313201),(1612,69825297104955),(1613,37480722140567033904218156),(1614,8523595835),(1615,1071984270167023831),(1616,468430992873545735),(1617,563005484933161020),(1618,77078319285482020820205758),(1619,4648863265240792809516),(1620,118211594346631),(1621,34088820146205),(1622,38386863166017186210103340),(1623,68725584339012),(1624,9335115471767049961629),(1625,118211191816324),(1626,4095636594411230838790),(1627,131400163344478),(1628,122060219670551),(1629,1044962121573073032),(1630,53332488609824),(1631,75264044833085625088704680),(1632,68727664812061),(1633,1824027674583752780),(1634,1783495277937418316),(1635,70126220825214540153864254),(1636,3837386693623241170985),(1637,463926291654434857),(1638,1148536114828992690),(1639,1148557009912430780),(1640,1148536114828992693),(1641,563003286044188704),(1642,563003284902903825),(1643,68725987065885),(1644,999917328869679127),(1645,70126220933327874010955926),(1646,4624854909797813294788254985568404),(1647,77682892794679637919309990),(1648,118211795656837),(1649,127557107327109),(1650,14430126287),(1651,1040453574142902404),(1652,119860794851473),(1653,127008492937366),(1654,9445881521098660233422),(1655,1044949476047986823),(1656,8560298179126598172808),(1657,8560316187477793636484),(1658,69827377872990),(1659,959382182505652371),(1660,127557309087877),(1661,70126220951332925597876358),(1662,9187519004480523124904),(1663,9445881522747927675086),(1664,8560316187478465282246),(1665,7859141737249454276765),(1666,1004372540053184550),(1667,139654017458350),(1668,3837386693622704234528),(1669,549493036985049138),(1670,1468220762757849127),(1671,4021840609817492029444),(1672,68726255427661),(1673,8560081976655523119113),(1674,56628540227631),(1675,463901001544548359),(1676,2089231806845254059076751080964100),(1677,468430992672694351),(1678,7674638256168252850309),(1679,32988368994321),(1680,7010591510958326538409),(1681,130300517253180),(1682,140202431144134),(1683,55531511914501),(1684,9408961004756541432034),(1685,981902380739747991),(1686,4021840609816753848364),(1687,515044718053547161499015979150),(1688,53332622876701),(1689,6936791021115223023769),(1690,1153045214564835488),(1691,140752589545632),(1692,139104932864184),(1693,140204444491960),(1694,1139534415078654100),(1695,6789226075723727536263),(1696,999917328870596761),(1697,7932991765588678590617),(1698,84122438541444),(1699,828750302635163783),(1700,101165338599559),(1701,84122774061188),(1702,14429511775),(1703,121502545199136),(1704,828750302635262087),(1705,3689691126247949647876),(1706,77077212210583682084364422),(1707,68916630855267512113897604),(1708,1824012829767278596),(1709,76473782494107423842164917),(1710,9187550532977523703905),(1711,1121526065091354820),(1712,6457112614906776092808),(1713,100615448576132),(1714,12282159236),(1715,118211795796118),(1716,9187519006128649724039),(1717,69520245219352135872135336),(1718,1121527164602982497),(1719,120960709206212),(1720,77380661294714143680905388),(1721,53198824209243672341971077),(1722,125908847075538),(1723,66498779220541854063067284),(1724,1035925232349929606),(1725,9445872506202488479932),(1726,8449437547608159789189),(1727,828762948696850567),(1728,8228238735114278961292),(1729,563003285842878496),(1730,1126026915805282482),(1731,120960574963845),(1732,53328260309000),(1733,53328260309014),(1734,572010484829167645),(1735,8818543570815791923350),(1736,77380661294717441678770326),(1737,120960574529669),(1738,1013431976714698897),(1739,1013431976714305681),(1740,1153045214564941977),(1741,1148545463832297679),(1742,8449455562006065258644),(1743,140202162692249),(1744,1013431976714690720),(1745,9445881514501254799550),(1746,125908377288852),(1747,70126147096801536703266948),(1748,9445872502353392214173),(1749,1153061708313141438),(1750,1044962121572974728),(1751,9335178530960543547549),(1752,45943830283361617287807000),(1753,1035923583082487951),(1754,16711491737),(1755,66497856775238581711192197),(1756,720660063086346373),(1757,118211594543254),(1758,9187325324955051303060),(1759,6789163011584847675537),(1760,1148557009912316094),(1761,17181909223),(1762,117112082899092),(1763,14462468055461750177808),(1764,563003283896442905),(1765,34087612186641),(1766,1121523315238346888),(1767,17181909221),(1768,69827176546359),(1769,140754200355045),(1770,140204444549345),(1771,1153061707440586897),(1772,122060220809351),(1773,130307430326444),(1774,122060220833927),(1775,139654017573038),(1776,118211594215559),(1777,9372022477312031572104),(1778,1153045214564941981),(1779,69822679785494),(1780,1153045214430625999),(1781,3691421725),(1782,139102651064525),(1783,1139548704904274066),(1784,1139527817807241369),(1785,1139528917520195737),(1786,1044953324808372359),(1787,1153060607593439420),(1788,14430101639),(1789,34088081924113),(1790,1044962122512277639),(1791,9335178518314481852525),(1792,76776087821558519753834656),(1793,34088887230489),(1794,15101255815),(1795,1013431976714674336),(1796,16913375373),(1797,125908847075476),(1798,1031445275242569881),(1799,125908376821907),(1800,1044962122512498852),(1801,1946361878),(1802,1013430876397756576),(1803,1153060607928934433),(1804,69823015346224),(1805,1153060608667254995),(1806,1153060607123661005),(1807,572004985123282969),(1808,138554371571901),(1809,136904701313193),(1810,68726725247029),(1811,127008022667411),(1812,6789217058629136621718),(1813,9187519006129790566568),(1814,1044961021927227590),(1815,1044962121103302792),(1816,53330475188253),(1817,7933032305682778628231),(1818,125908847091925),(1819,122060489285782),(1820,34088417493021),(1821,70126220762173494038659208),(1822,828750302635278471),(1823,828762947488784519),(1824,1148518522240155798),(1825,7305658333200229924999),(1826,1648386740299874343),(1827,752158319288533062),(1828,140204713124024),(1829,1139534415078768836),(1830,8523224525002509721750),(1831,7859141737249454194841),(1832,1013411081497002132),(1833,887310291930628229),(1834,7932928714642126086279),(1835,1013430876397371487),(1836,136904567087257),(1837,1139548160517439581),(1838,828755250907390102),(1839,1013411081497002119),(1840,3837314625581896466439),(1841,4685914399718014181426),(1842,846777347407683732),(1843,1031424932129874068),(1844,959381083127947397),(1845,8744801651410431770822),(1846,423386197419933718),(1847,707149264137109638),(1848,139654017433777),(1849,8449455565305607004329),(1850,3210102794234831781907),(1851,71335183677961894102401192),(1852,727940178971584252433408524294),(1853,1040457421293019305),(1854,9408979015306290380975),(1855,563003285440069692),(1856,959366236768223379),(1857,77078245408419437501218966),(1858,15101280465),(1859,9445881522748464226476),(1860,127008694263955),(1861,9445872513898734149806),(1862,8338887678205421756457),(1863,6789122479188201341073),(1864,2545920927288229289990),(1865,8560068465856640852101),(1866,968365187470794793),(1867,999917328065290393),(1868,16040902799),(1869,391858251249369095),(1870,240188478356786131135161884676),(1871,572010484828921878),(1872,1405115744344913376794941379945371489070530564),(1873,9408852905718818726041),(1874,68723637747741),(1875,68723637723161),(1876,70124745022643199228035236),(1877,828762948495523990),(1878,1551050127435105524748415940494786810361559750230296395817),(1879,22542136057873),(1880,950360688592978068),(1881,9335097462319832539309),(1882,1116994424628510761),(1883,125908511531156),(1884,4095636590559383044100),(1885,1130525566690705558),(1886,77077802650529023699435670),(1887,572025879535558743),(1888,21103604038919223993065111063061741572),(1889,6752269527285920596103),(1890,1031445275242807444),(1891,1044962122310951047),(1892,116011832631383),(1893,1067480668794552456),(1894,8560320698774472654984),(1895,8560320698774741164228),(1896,136904768413865),(1897,71637267518359673010102420),(1898,6789163015433339715732),(1899,140754199961769),(1900,1139547610023387289),(1901,1130524467044843668),(1902,1153061707440685216),(1903,761196308224721044),(1904,1153045214430617760),(1905,105181121517887267174752284),(1906,572010485164728345),(1907,4685909891720273322016),(1908,9224227824150620070045),(1909,114905475432480),(1910,127556503273543),(1911,68725584339004),(1912,824258248953725061),(1913,544996034964398118),(1914,544992186538844167),(1915,544994935452770340),(1916,34087612129297),(1917,436900846605934617),(1918,1837521980522930254),(1919,4464575992129231691817),(1920,633901773084911518938060529812),(1921,31435871794148946349441060),(1922,55528894382085),(1923,3837386660635610390535),(1924,1148557009174143198),(1925,1126026365982359730),(1926,2990417),(1927,1153060606586691772),(1928,140754199961781),(1929,47833453633555),(1930,33539064520742),(1931,47832447000584),(1932,9297726534876007923736),(1933,423386199231766547),(1934,118207768879236),(1935,954862087519248519),(1936,255042852133805447216663412740),(1937,17115717215089039464917264092310323204),(1938,549711270910478341008260219022),(1939,2535548814157015163209898149330948),(1940,47832447107091),(1941,563017029335531597),(1942,6678482550991082406036),(1943,722988418703555085364703068164),(1944,7932928713543084351635),(1945,9408884439712303276198),(1946,9482775003198496850098),(1947,9408965504507206680751),(1948,7010555477762455486575),(1949,110016824845891428028088388),(1950,110016824845891427021455428),(1951,9445881507354093674656),(1952,32988368936977),(1953,69826371084375),(1954,3763487110841554223108),(1955,38386900045993434027507756),(1956,4027015221),(1957,123709689569425),(1958,140204712927415),(1959,1022438075987951764),(1960,136904567087273),(1961,1044952224826982533),(1962,83019436843090),(1963,30829305680793252013326340),(1964,9297992271997732044824),(1965,191870819483724),(1966,307037240588872628475169177628),(1967,130857387729111),(1968,16322195845417701916852228),(1969,136904701304985),(1970,1071983720276615337),(1971,9187550532426694041783),(1973,42041622560114869863118230785761714326),(1974,76473819184913245789298838),(1975,1475820599486753849348),(1976,30224768984008543076139012),(1977,17531416839961858464342022),(1978,30831187487404843432730630),(1979,572010485164728352),(1980,436899197473169440),(1981,1819487238497837088),(1982,4058752127205888016406),(1983,122060220588179),(1984,55528894382121),(1985,959382183109771397),(1986,92918531563654),(1987,1071983716921057446),(1988,8744747577974843482260),(1989,824258249356419222),(1990,29017651170518961356374044),(1991,103915929854108),(1992,846777347407683748),(1993,8560329705974398263431),(1994,1783478785128718412),(1995,9187334333253415149718),(1996,562996686692458525),(1997,9408965508355497320620),(1998,120960574496901),(1999,990909029970133125),(2000,7859137233649826865285),(2001,391847256133115929),(2002,3763541157889266212870),(2003,7932928714643804045465),(2004,828750302635253896),(2005,463904850171043881),(2006,222855504085979446974875844612),(2007,3837386668332997222408),(2008,7859141725702904152197),(2009,7859141737248850182297),(2010,1071984270166507591),(2011,391843405828792327),(2012,423386199232012307),(2013,7933059319581075726472),(2014,7932928714642595979400),(2015,76774980796214072717869191),(2016,108312298430598),(2017,572010482681380889),(2018,572010484829044758),(2019,5792966772360890876038),(2021,28715308994614063085436932),(2022,1013411083510292616),(2023,1013411083510423705),(2024,855785096552431769),(2025,855784545857093785),(2026,1044949475913965713),(2027,855785096552554662),(2028,4685941425714160394281),(2029,468429893160902701),(2030,224854221955118),(2031,29319882602901320837275694),(2032,70124486754712069675884677),(2033,31131795439656287464644612),(2034,38386973868998523199995908),(2035,4612091385279905505326),(2037,824256599484260375),(2038,53330475089945),(2039,161082346160172),(2040,68726725238869),(2041,122060220711065),(2042,11878776864),(2043,574473094822445782560559775880),(2044,69827377856572),(2045,572017632325853239),(2046,2576175538225075449395465706487852),(2047,11073454133),(2048,572010485164728400),(2049,8523409194030191804569),(2050,454896551270432809),(2051,14160724053),(2052,34088820334630),(2053,572024229798355023),(2054,2109625644049131898388847865774084),(2055,1139511323186667673),(2056,468429889603969032),(2057,14610258207224705490976),(2058,4464575992130506661895),(2059,8523726907),(2060,982961267046021349965711179794),(2061,1842033274382549031),(2062,14942047364883322912774),(2063,1842020078028251140),(2064,855784546662424726),(2065,13221158997),(2066,77078319285482021759746238),(2067,423386199433338905),(2068,15089828503397293301783),(2069,9445746397716004733073),(2070,30829748429675369062522886),(2071,12818284576),(2072,653650476290362128947812024324),(2073,122060220833975),(2074,77078319276469324007325886),(2075,222109872152620),(2076,34088887230481),(2077,563017029469773901),(2078,7268845915344198598789),(2079,77078245408419437031456918),(2080,1062975419496824969),(2081,91813382119446),(2082,6678482550991350866070),(2083,238713322386726929),(2084,554003234286264358),(2085,240189082819664412155060797484),(2086,14647106637931078631428),(2087,2287666511357753499685),(2088,468430992672546863),(2089,7859141721854412128389),(2090,2213848007116476194855),(2091,7748456756011550802067),(2092,53330475032593),(2093,53332018634781),(2094,47831507476487),(2095,98531291680769657035685929),(2096,2109620691987370612849340470935556),(2097,631418941572030871145016434838),(2098,1819524072674402333),(2100,30225949706245196432637956),(2101,53803323994527483543601180),(2102,252566972055261712116812529670),(2103,15053110685878018875453),(2104,307039960893341203269674926084),(2106,572025878461669447),(2107,37480242601799905253621788),(2108,68727664844845),(2110,15089828510544655753220),(2112,15053115190025522962517),(2113,3763563672035219521540),(2115,436901396496424985),(2116,68726725247027),(2117,125907303022726),(2119,3726634162789846155289),(2120,6789226065828122869892),(2122,8301859091417178226834),(2126,1148518522441482390),(2127,3689691126247949672454),(2128,2028476196176672308781893372026902),(2129,68726724984891),(2130,37935298846725),(2131,450407797197316118),(2132,4685936904520669257750),(2133,628949711434207393823413502097),(2134,172880225806060309890126654625872573833239),(2135,55617340021349719261298740),(2137,14905541200598582689821),(2139,6641395388264651079732),(2140,55528894308381),(2142,855784546662293654),(2143,9408979013657022922905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x398e18b8e631801 0x9cc22283510a61 0x1b243b7801b002a 0x16f427787ef1cc6) (w 0x6c00a82729cc7 0x228a7b4cf290ede 0x12342ae85451d5a 0x23e4277850f0a22)) (q (w 0x3f2625484809d5b 0x51a7f4c6970451 0x3ab603085ad1d5a 0x3b061f88c011d81) (w 0x3ab2833c3150d91 0x28f2756c2650e06 0xd343644a3d862a 0x28f463588150832))) (q (q (w 0x31dc3f78f7b1ed2 0x17a42b48efd0fca 0x16b4277850f0a22 0x16dc2da8703028e) (w 0x3ab413280610b62 0x17c42428d52869b 0x14442b487da902b 0x8e47948b510a1e)) (q (w 0x1c0c0a38ead069a 0x14c20a3c26509de 0x12c47d2434d888a 0x2d4637690668fb7) (w 0x3da43ef82391cc5 0x227c20988e29cc7 0x3ab609d836e8827 0x27b43f28c771cc5)))) (q (q (q (w 0x16ec2d684ef2102 0x1ba413280610b7a 0xeac4434e638aea 0x12c42e04f6990ea) (w 0x1f1c3be50678a62 0x1fac364411d823a 0x1f1e1db87070f52 0x1bb40f3878f18d5)) (q (w 0xd4c3e387cb082e 0x35643f741e786a2 0x41a21a8c7070d92 0x3241a88653046a) (w 0x12c425b85310ec6 0xf1c1db8c770b82 0xbcc17f829486a3 0x9c43dd8212852b))) (q (q (w 0x1e3c16789b28f1f 0x1f2c3768295082a 0x1af4687870c8f1f 0x10923c7c78f0c9a) (w 0x10541fc87c90fa2 0x1e3c148828f05f2 0x12dc29887630192 0xd4463b85c10962)) (q (w 0x151428887090b5a 0x15d45998adb00c2 0xa3e13284ef0a1e 0x14c417982f90239) (w 0x6c00a87c504ee 0x31dc5998adb0006 0x151428785750a22 0x99438480610b5a))))) (q (q (q (q (w 0x16f4520411d89de 0x1514288811d051e 0x13bc287857500c2 0xfbc3d6411d84ca) (w 0x16b463b89f0851f 0x170425885310232 0x2b6c2a285111cc6 0x994030850f0aea)) (q (w 0x79a148c11d09de 0x9cc17982f905fe 0xa4400d801504ee 0x12c425b85311042) (w 0x15142888e630b82 0x143c2ba8b3315b6 0x1c24030811d09de 0x51c47c411d84ca))) (q (q (w 0x205c781411d823a 0xb4c1678bbc828f 0x79e3748c5304e2 0x1b2418c81470f59) (w 0x184431287050d16 0x9ce3828c16828f 0x228a148c5410b81 0x4344598869212a)) (q (w 0xa4425885310826 0x16b438484ef018a 0x2b6c1328bf500c2 0xa52148c11d128e) (w 0x40643d44295a146 0xbcc14a83b70e0e 0x404413a861d0c42 0x1d8c01d80351cc2)))) (q (q (q (w 0xa442e084b10a62 0x1c242d684ef0842 0x150456d811d17ea 0x14441328061128e) (w 0x51c7d2429189de 0x1c320a3c0050fca 0x14c406482731fce 0x51e37481e7028e)) (q (w 0xc640648b4f20d9 0x187481b86c90e66 0x1ba427781470406 0x4745fa85bd0fca) (w 0x1413280610a82 0xa444a384ef0a22 0x1c341db87a6828f 0x398430e86210d92))) (q (q (w 0x51c2888421151e 0xa442de86e90fd2 0x18427789470a82 0x99408e8bf50b5a) (w 0x8e43ed41479666 0x1408c8f290a62 0x4740a38bf509de 0x79e13280610a82)) (q (w 0x2d44139c2f50ee5 0xa46547861b0d16 0xa42139ca8f04e5 0x9ca148c6211cc2) (w 0x1af438683b7078e 0xb62139ce610c4a 0x12e425b823307de 0x1dac4f687a918d6)))))) (q (q (q (q (q (w 0x3b048334295951e 0x18745a882950236 0x108414882730406 0x51c5fa870909de) (w 0x1842a0856b023a 0x14444a381e704ca 0x28e41a6414789de 0x1eb20f3c0050232)) (q (w 0xd6c101905f0596 0x398480a8531062a 0x2a3c08d8e9b046e 0x3e543f287df03ce) (w 0x1a7a0f3c5b50b62 0x6b439284a51f12 0x3da4139c6f507ba 0x3da407781e90152))) (q (q (w 0x15742b688a310d2 0x16b43848f19128e 0x16dc0a3811d0c32 0x79a054c26500c2) (w 0x13bc2868421083e 0x2a4132811d00c2 0x13bc21081e68523 0x2a408e826500c2)) (q (w 0x13bc28882910ad2 0x1c242d68f188153 0x1e120f3c265028e 0xa464008f69201e) (w 0xa56132870910d1 0x1a4c0ae81ef1095 0xdd4095887b1066 0x994456831d201e)))) (q (q (q (w 0x259c1fe874685eb 0x21b442e874f0dea 0xc6642d886310de 0x43447d89671749) (w 0x17021a8c4b10a62 0xa462a082910aee 0xc743a789671ae1 0xd4414843f986ea)) (q (w 0x13bc0f384131166 0x2a44a3855d0632 0x16b403085af028e 0x16b485b82650e12) (w 0x79e13280a9028e 0x229444280ef0ff5 0x1fc4ae429190da 0x15dc3f2869310a6))) (q (q (w 0x23841a7812b0522 0x16b4452886d116e 0x150405481470e12 0x99403085bd128e) (w 0x1d64391429183ce 0x10046f78a37069f 0x7bc04c81cf0392 0x38c079884b001e)) (q (w 0x15dc3f282f50d26 0x22b4807812b10f6 0xbd6394855d0db2 0xd4683b841f0a21) (w 0xdd418e88330311 0x3c6a488508313 0xdd40c480e301e6 0x1f9434981f11166))))) (q (q (q (q (w 0xa5417a83510aee 0x47430c85af09de 0x251c2a080a9028e 0x79c13280610b7a) (w 0x9942d688a30522 0x79e26e84808313 0x18120a3c14711f1 0x166424042919d0a)) (q (w 0x1d3c30342958b12 0x2fac2038bc085eb 0x216c437874f12ce 0x104e24c8a9e86a3) (w 0x1d3c38f81f10c12 0x23741a888fb0dea 0x157438485ad0152 0x47430c8147128e))) (q (q (w 0x2a613280610b5e 0x108420f8fad1d81 0x1842de85bb023a 0x99405483f11802) (w 0x18627785110312 0x1202054c43d0a61 0xc3c74d411d8b16 0x6262028a68828f)) (q (w 0x35540e743518256 0x4ac20289711b7e 0x101c14e450d9d86 0x186e5588e788b5b) (w 0x842349c0890061 0x1b0419747058c42 0xdd41b987c08e0f 0x1dce0f288548e13)))) (q (q (q (w 0x22cc3c2cad310d1 0x2c823c7c5c10962 0x18444b87c583e2 0x13bc25887848f8f) (w 0x1f2633a8e108f0b 0x1f2e1d983bf0f59 0x2c823e8c3c910e1 0x4d400747db83ee)) (q (w 0x1fbe383870e8fd7 0x1eec10848018c42 0x3c1e98908902f 0xda409d81350492) (w 0x28e618e840512e2 0x29a64af8e451751 0x22525a8c1df107d 0x18443134ba580c2))) (q (q (w 0x305e125828897eb 0x73a63bc4e90c15 0x101c6c84d0f9d32 0x356620387489aab) (w 0x1a7a6b8c1ed0c11 0x6b4392808d011e 0x43477685309b23 0x37be2038f369b7f)) (q (w 0x2202708c09f0901 0x1a8c3a44e45a0b6 0x35566aa8bc09cc3 0x398e0f481f110f5) (w 0x20fa74dcabf0901 0x268a760c1e903de 0x367444a4ec3877e 0x421c4344d9d84e6))))))) (q (q (q (q (q (q (w 0xb7c58f801c9e07 0x2242038b35039a 0x242401883d3032a 0x4a400780770436) (w 0x3bc0f48f2d0246 0x7644b888506fe 0xf7407781e91b39 0x1074781801d1102)) (q (w 0x16bc03084ef0a22 0x251c2b6856b0aba 0x3c1278368803b 0x29ac7c8821507fa) (w 0x299618e83dd14ca 0x1e3a6cec6810c79 0x251c2ba854109de 0x1234288478f91f2))) (q (q (w 0x2b6425890771e53 0x251c2a084ef1b62 0x1e142e04ad98e06 0x15044598ad90aee) (w 0x1e1600e878f128e 0x13bc3c7cf290b81 0x2b6600e89470a82 0xa426d8cf2d1121)) (q (w 0xafe15f8f2982e6 0x2ba4086855d0b5e 0x1840778db10962 0x12c4574810d1cc6) (w 0x3c035895c9b63 0x3cde07180f31e5b 0x21c443d837f0f8a 0x184574810d1b62)))) (q (q (q (w 0x744a38ad90962 0x259c6aa4ad98f0a 0x3da644b8db18e9e 0x3da41bf8db10f8d) (w 0x13bc2588531021a 0x3cb23e3c0610b5e 0x14c40868f6906fe 0x38c03085af0962)) (q (w 0x7c427787c701e6 0x15e42bb85c111ba 0x251c2a0855d15b2 0x105a3c2c785003a) (w 0x194c46d47c7876e 0x12dc1b4823104a2 0x2b662e084050962 0xc744a385410aea))) (q (q (w 0x18444887850e12 0x15dc56c4db1803a 0x36c44708a6510f6 0x1c2418e89470a82) (w 0x7403088910f0a 0x17042588ae894cb 0x15d42a08971021a 0x2b6618e8709128e)) (q (w 0x34826d8c10d15d1 0x7456c4d2187fa 0xfe43e04ad98f0a 0x2632796c061112e) (w 0x3da6442874f175e 0x75c0a5810d12e1 0xd2c18c8a391ed2 0xc667968709063a))))) (q (q (q (q (w 0x3c6251cc08302c5 0x2b6418c814507f2 0x251c2ae801d14ca 0x228c3c2834b0b5e) (w 0xf5c18180b8803b 0x2240d281ad036e 0x1d3c1eb89648633 0x1e161288e9887f3)) (q (w 0x23724d8c12f1361 0x39d2532c9470ad6 0x6c5478c010736 0x51c18783330a22) (w 0x429a1cdc78d09de 0x2b66847878d822e 0x23842d786490f79 0x184781886315b2))) (q (q (w 0x143444b47bd94ca 0x14360a288971eb2 0xc4c19883b31d41 0x14442108611151e) (w 0x2340b8829c9d43 0x3c0e1eb81ad034e 0x15a43f4839b1165 0x15042b685b51dfa)) (q (w 0x39ba78cc01d128e 0x25c428689b1064a 0x3d6409581e9080a 0x1d2a286c145112e) (w 0x10144b681cf0f0a 0xde437a812b03d2 0x18478c850d112a 0x3bf42b487e90736)))) (q (q (q (w 0x251c2b685410b6a 0x742d78a650f7a 0x1e164a3856d1102 0x3a6435c847f1e49) (w 0xa5c14c8251064a 0xd444b689710e96 0xde437a812b080a 0x22443de85af115a)) (q (w 0x29943c288e100c2 0x1e3e2a0878e86a3 0xbec404839b1005 0xe6e27785410f1e) (w 0x1e141a8830f12ae 0xd4600e894714ca 0x188415587910421 0x1b0400d870d0eba))) (q (q (w 0x4445f38331066a 0x2ba44348061022a 0x15042e084b10786 0x15d41a885e7003a) (w 0xe4c4364785928e 0x1da412282d88727 0x104420683bf0f32 0x12dc3ff83110c9a)) (q (w 0x204c19a84b10972 0x41dc2c081510666 0x123400a801b0002 0x1e141c98511190a) (w 0x251c2a0806109de 0x9161a885e7003a 0x21c25cc2f71791 0x5b40c182a9105e)))))) (q (q (q (q (q (w 0x6c547877b0f12 0xf040eb8f49066a 0x12c429881150222 0x13bc1c985110b82) (w 0x741a885e70a82 0x251c12285770af2 0x60e2f38e62810f 0x22c445786730c79)) (q (w 0x1c3432686870c42 0x107436086c503fe 0x12dc2888331066a 0x150427785c10962) (w 0x251c2ba83510bce 0x22da122c01d0786 0x16bc12282a985ea 0xd4404381830aba))) (q (q (w 0x3ca40e54245928e 0x4342ae85af080a 0x13bc2e084b10a62 0x21c0c185e70a82) (w 0x251c2ba824506a2 0x60c7a6850c8307 0x21c2d78061048a 0x2c244b8418386a2)) (q (w 0x21d41e182458256 0x221217ac061137a 0x60c43a82f51e9a 0x60e0438351003a) (w 0xbd604381f106a1 0x18444b8f4d1115 0xaa41bc82448a1b 0x15e417a83c10a1a)))) (q (q (q (w 0x15742d780870306 0x21e1a8801d128e 0x251c1cd801d14f6 0x7404383510bce) (w 0x1b2430e82108307 0x1dbc3ae87fd0f22 0xee40bf83cb1cea 0x266419885110036)) (q (w 0x51c18781830af2 0x184277801d010e 0x3e4200ec9470a82 0xfec14e4087843a) (w 0x184473c417f8802 0x7600e88fa8307 0x13bc80f90a50a21 0x17bc2558efc848b))) (q (q (w 0xc3472042a9848a 0x78c154850e85eb 0x13bc486852d10d2 0x409c43442a9803a) (w 0x187483786c886a3 0x6c4f8839b8ede 0xc3c48d85111332 0xcc4782839a8797)) (q (w 0x25b21cdc5110666 0x3b4070800f049e 0x8547c845779daa 0x18760f490448b83) (w 0x18408688951146 0x1dee154801d121a 0x28e12580a300a5 0x251c2b6877b1101))))) (q (q (q (q (w 0x251c2b588f88ef7 0x1a0475088e68f0b 0x134c255846b1f4a 0x14b421e85ef2026) (w 0x1e3e2778511083a 0x20c3c781d30aed 0xf408688b306f2 0xf2a2bbc4ef0a5a)) (q (w 0x15ac2af85770232 0x14b4486803d0ad2 0x744a3877b09de 0x1c9a154cba50552) (w 0xaa444043cb8572 0x2362154c9470ada 0x22ca2bbc89f1cce 0x74486810d1306))) (q (q (w 0x1e3e52f88568ef7 0x193c79386bd2075 0x1a8c008843f1de6 0x9443a5800f1142) (w 0x25b42028231049e 0x14b436783250baa 0x45408890b7215e 0x227c44d890d021a)) (q (w 0x74277877b10b6 0x22ca3bdc7c10552 0x1dec45187998e12 0x21ea3bdc01d06a2) (w 0x21c230ec8910c3a 0x15e473180611c52 0x3cdc0868a388f7b 0xafa3dec10d0f7a)))) (q (q (q (w 0xdfc43880ef0baa 0x18430e8e630f7a 0x15e42ae890d021a 0x120215fc8a3128e) (w 0x1ef62ed861d8bc6 0x28e23f4c74f11f1 0x2f3445b47fd86fe 0x17540f88d548fff)) (q (w 0x200e44b874f12ce 0x1842ae810d0ffa 0x434401837f1e6e 0x237448680610aba) (w 0x74154877b057e 0x17546cc4803928e 0x200c44f88a50e9e 0x1dec15f89470aba))) (q (q (w 0x27c215fc2a9003a 0xccc1cd877b8036 0x228650b8ed49007 0x6c386862113e1) (w 0xcd428886c10626 0xf41e184ef0662 0x1444401850e914b 0xefc106832e9007)) (q (w 0x259e15488dc841b 0x243429688a50726 0xe4e15f84ef003a 0x1dd43d684b900c5) (w 0x427c3b0876b18c6 0xc4419a81510036 0x12e64ab83c103ae 0x390413f827d08d5)))))))) (q (q (q (q (q (q (q (w 0x200c1868e8512e2 0x72c0b98511083a 0x22140f685d5080a 0x1f047a684ef087a) (w 0x14b4452803d021a 0x22cc486811109de 0x7415f89670726 0x12341c981110972)) (q (w 0xf4030850f0a22 0xafc48684ef0a5a 0x9fe00e8351003a 0x3a421a8c3251c99) (w 0x51473183938782 0x12e62778511007a 0x14323e0cb610901 0x2434277852d114a))) (q (q (w 0x143615f8967003a 0x260e0a28f591cb9 0x2d844dec5c70901 0x260c3a78f3f0c0e) (w 0x13bc287855d021a 0x14b445284b90a1a 0x259c13f801d121a 0x9fe15f84ef0552)) (q (w 0xe6c00d83bf1ee1 0xc3c08c89990662 0x2294287851104fe 0xafc486852d007a) (w 0x7600e806109de 0x3bf213fc56d110d 0x9160f185ed048a 0x20d2154c31d1c99)))) (q (q (q (w 0xafe33d8e4d0da6 0x420200ec01d11f5 0x18456c439ba03e 0x14361278eac8973) (w 0x229651b817f1399 0x1f84222496787b6 0xfc51cc2430f42 0x24c41ad864b05a6)) (q (w 0xfc42de84ef0a62 0x28e2532c061003a 0x2b44259864b05a6 0xf403083f10e6e) (w 0x7448684ef0a5a 0x13bc210907c9473 0x42042888c8580c2 0x16dc5d2857709de))) (q (q (w 0x35944524577803a 0x22967788e65158a 0x15dc4704d55863a 0x16dc5d287091aaa) (w 0x12e44564577803a 0x742db88630aee 0x355664290a08aef 0x40ec27790810b76)) (q (w 0x14446ccc01d0dd2 0x39be42e8e2989de 0x2e945e8cbd1001d 0x1c24737813b026a) (w 0x26945e84e759cde 0x1084220876f018a 0x399c18e886510ce 0x2e942888d990552))))) (q (q (q (q (w 0x7427785312102 0x269673787091cea 0x229618e88a510d9 0x2f4647589cb10f9) (w 0x251c2468d5508f1 0x742de85bb0a22 0x22cc38488a509de 0x22c24d2cba5134a)) (q (w 0x18e430786151cf2 0x1084457821d0d02 0xe6c3d18511083a 0x7403084ef2102) (w 0x42926aac1150a56 0x11e483b907d03ae 0x36664a38511091a 0x21944338ef50305))) (q (q (w 0xd240b889888307 0x7b45d183d3034e 0xe6c2108e6710fa 0x157484087a30306) (w 0x13bc4a385111666 0x15dc00e85af00c2 0x4341548e670a56 0x2e944598709134a)) (q (w 0x60c6cc88a48307 0x18427788b30e12 0x16f42dd85b7174a 0x45c4344183803a) (w 0x35fa0c1c18314ca 0x1e3c18e8709049e 0x42ac426439b90ba 0x36722bbc42111b2)))) (q (q (q (w 0x21c1d8870d0d0e 0x74c0ef8577043a 0x355480f801502a2 0x1ba4599839b1c52) (w 0x16bc39486d90e06 0x11e420e855d0b6e 0x16f42dd8947091a 0xe6e00e84ef0a22)) (q (w 0x21940678967010d 0x142400884210206 0x75c814814a8aef 0x16dc1cd907710d2) (w 0x16ec4a3848d08f2 0x7427785110b7a 0x194439585668737 0x183c30a88670c9a))) (q (q (w 0x2194340821d0c72 0x14ac08d876f0842 0xfc453284b91802 0x107424684790736) (w 0x13bc0c189470a22 0x742de85bb174a 0x398c1bf8b208307 0x2e9400e85b71666)) (q (w 0x1f14456439b8306 0x159e0bf8fd28973 0x39945628a370492 0x1fec25c837f063a) (w 0x51400e85b70736 0xe6e5d2818306fe 0x2ccc731909110e9 0x28dc04344b986fe)))))) (q (q (q (q (q (w 0x5fa395c8e511e6 0x26c47c887c5842a 0x19d414447fb946e 0x7c44c1496784a6) (w 0xdfc3fd498391c2 0x2696041895c8ff7 0x3c4d884010ff5 0x1fee1bf812b1306)) (q (w 0x7c44c1c0831a8d 0x12e43fd88ad001e 0xe6c07780e301e6 0x2e941bf801d0b6e) (w 0x1ff45d2439b8306 0x60c1cd8a65021a 0x2e8e7318e5c8973 0xa2446d860f1c8d))) (q (q (w 0x87434089670c72 0x3c035895d11b2 0x1dbc210841d06fe 0x251c288848d08f2) (w 0x46c25c80e301e6 0x2994600810d0a56 0x16f40c1839b07e2 0x7427785b70b76)) (q (w 0x4343fe4183974a 0xe6e5d28183121a 0x15e43fd89a51159 0x2434086837f1746) (w 0x183e6c688808973 0x38c07989470972 0x60c5d2839b01de 0x3241cc439b803a)))) (q (q (q (w 0x15947d286450d92 0x33d481d84b3128e 0x13bc296803d0dd2 0x28da064c01d121a) (w 0x39941ccc3e9139a 0x23944798c8518ce 0x399c24684ef0a5a 0x74486810d0552)) (q (w 0x5440eb8bd08973 0x2f0a3fdc0150842 0x41f43d58f230fc6 0x399c45284b90ff6) (w 0xf464e8ba500c2 0xe6c48684ef0a5a 0x251c24681830192 0x12e645989dd003a))) (q (q (w 0x23cc3958d5b1399 0x21a395c2a911ca 0x21b4432857707ba 0x1a3415745778842) (w 0x1b2418d8c21103a 0x103c3778f430c8a 0x31d483b83f3081a 0x10fc2bb815103ae)) (q (w 0x108400d80190e56 0x157464e84ef002a 0x6618e8293091a 0x3c8c1e2903120e1) (w 0x20243ba8bc30b02 0x1eac37987630fc6 0xf464e876f0ec2 0x21d2157c4ef0a5a))))) (q (q (q (q (w 0x18e40eb8b8107ba 0x22dc10e868102a2 0x12e400c88af10ba 0x434277852d174a) (w 0x108400a841d0736 0x3244a3848d055e 0x18400e8183121a 0x21a200cc79913ba)) (q (w 0xe6c48680190222 0x41843b140198306 0xe72064c4ef13e2 0x1b6400a84211522) (w 0x1e5c3848292855f 0x434394885d063a 0x32218dc6d9121a 0x6418d8111055e))) (q (q (w 0xf41cd89dd128e 0x60c48684ef0a5a 0x228c0c18a39003a 0x39ec5a68f648033) (w 0x9140f18c0c8193 0x10520c1c4ef0a5a 0xa72122c7330d56 0x3f3a157c17f1526)) (q (w 0x314c20a431b86f2 0x318c81b8f470737 0x18841558690873b 0x641e1870d066a) (w 0x1ba481d87e51046 0x277400e85bb0b7a 0xaac00d87048973 0x15de1e1870d066a)))) (q (q (q (w 0xc4400d839d0849 0xf044ab83350d82 0x1ee43e787e50032 0x742dd85bd091a) (w 0x16ec2db848d20ee 0x12e44ee801d0b7a 0x2d342008d8e873b 0x251a25cc8350cbe)) (q (w 0x1e4c2bb468d873a 0x12cc28886e913da 0x143c277852d19ea 0x6400e806109de) (w 0xe4c5d140618d1a 0x4341bc81450bce 0x2434277852d007a 0x15de4ee868d0032))) (q (q (w 0x54400d840d0669 0x42b4088909f13e2 0x1bce01e848d09de 0x179c2468c7510d2) (w 0xe4c3798ace8e0b 0x1c14384c03d12ae 0x13bc2968019003a 0x2774030868d121a)) (q (w 0x272415f45778aee 0x40dc5a787368e0b 0x1cac1df8e908e57 0x2282395c48d0fca) (w 0x31d41f481e91362 0x1d8e1bc855f10f6 0x1cae01e843f0e55 0x103412885ef11b5))))))) (q (q (q (q (q (q (w 0x1b041f4833106de 0x12ac25987310e6e 0xe4c3b1872b1f4a 0xde40a2848d193a) (w 0x2434296803d021a 0x1a3400c801d09de 0xe4e2bb89dd00c2 0x123443186f318e9)) (q (w 0x1cdc2068e908de7 0x3e9425584b30bde 0x1bcc2af81830e56 0xf42468c9d0e12) (w 0x18448684ef0a5a 0x27742bb83930032 0x251c459801d0d1a 0xa9c1084019974a))) (q (q (w 0x28e200ec3330662 0x13bc2878019073a 0x18607787da8033 0x197a0c1c12b14b9) (w 0x7dc0b04393969a 0x15de20e846a873b 0x2d32346c1150ed5 0x3e1c1b786f385d6)) (q (w 0xafe12882bf1c9a 0x1c26271842b08d1 0x1702395c48d20ed 0x1706200817f07a6) (w 0x23da3b1c6e91655 0x15ac7bb47758032 0x1e663b188808f2f 0x3a3d5c99d0ee9)))) (q (q (q (w 0x7323e7c0f301c6 0x1d344b247db9d32 0x24ac37988348ff7 0xdb4369836f0cf2) (w 0x1ff610c8acc8de7 0x208e14e8a8317ed 0x1822450c5d30901 0x175454f871f0932)) (q (w 0x2432452c6f50e9e 0x19c62149678b6e 0x27261ee8b6c80cf 0xa724f6c6970539) (w 0x28dc7398b81159a 0x1a04144828d05b6 0x208a51cc21d0106 0x1ac007482387a6))) (q (q (w 0x287431b4a6580ee 0x3bc5e24a1d8c72 0x2a4e6da87749523 0x21a25b6c06f182d) (w 0x1d344eb4a939526 0x2e061f9890a93af 0xd0c1a4831f1311 0x45c4b388dc9313)) (q (w 0x19e18280669747 0x23745d2c1e31259 0x2f1618683569787 0x14425e8c11712cd) (w 0x16dc2b48f230842 0x2fde0f184ef1ef2 0x23e2606cba511c5 0x1d4c4b74c1795ba))))) (q (q (q (q (w 0x162c2cd84809887 0x1eac1c088f698cf 0x1ad43a547ab8032 0x1eae3d588a298eb) (w 0x23ea642c59d1bc9 0x3e926aac8dd1a76 0xfcc1cd4d5b8072 0xe746a88d4a8737)) (q (w 0x3844c1800e9b1f 0x398c4408a191b1e 0x260e3d585e7165a 0x260e4c186e911f5) (w 0xf0c5f386210669 0x1ba438687ab1433 0x1eac1e1875111f6 0x363e48d88b2965b))) (q (q (w 0x29926ccc43d0a59 0x7dc0b2839d01c2 0x11c425f845a94cb 0x1a8c3314d9d88da) (w 0x1bce12886f29bcb 0x239c3ba8b2d11f1 0x38a648d88b6965b 0xa1a723c04f001d)) (q (w 0x25325ddc2191776 0x5fc7cb4e6f9f52 0x39d600d8be69ce7 0x2efc748cb0d0f55) (w 0x379c45b4ea18eea 0x24043d5810d177e 0x29944148e289dab 0x19fc3d583850cb2)))) (q (q (q (w 0x2efc70f88b694cb 0x240476a8a6510da 0x1eac3ba87511d42 0x79426c4a65965a) (w 0x38a6532875a965b 0x1d5a546c56b1519 0x1cf44954ea194ca 0x39361288e4d06de)) (q (w 0x237276acdb51c51 0x2abc3d54ef194ca 0x7a472e4ef19de2 0x2d265a4800e9e33) (w 0x391a726c6791c99 0x2c8c0678c2f01da 0x221428480830d06 0x221478c84ef14e6))) (q (q (w 0x299447084ef14e6 0x2c8e71483851de2 0x2a6a723c5b71575 0x2384591886d03c6) (w 0x2fda792ca651de2 0x17b40f1814b022a 0x1d2c3518b9897ef 0x25b44b882310d9e)) (q (w 0x3c8a793c5af080a 0x1434192800f0022 0x52c08a840512e2 0x13bc7bc85691e4e) (w 0x3934479850f03c6 0x13bc1bd8f251d42 0x2c8c43688eb1c52 0x39365328ef111c2)))))) (q (q (q (q (q (w 0x3934750c92d116d 0x2384591886d03c6 0x18e2591ca651de2 0x143436983252116) (w 0x62410c840512e2 0xb6c1314e4d8eae 0x3c8e118835884c7 0x21b40f18a9b1c99)) (q (w 0x2c8c33f837b1daa 0x299477888e11c52 0x3b545d2886c9647 0x3bc44708b23116e) (w 0x19d471d4a6594ca 0x38a626584689647 0xdc2726c67f0dc5 0x9440648ed58802))) (q (q (w 0x1dd45328ed69de3 0x276621e89d89e4b 0x260a793c12506d9 0x260e4348775070a) (w 0x2994794c38512dd 0x138c08e4f2d8eea 0x7b469b860b0c0e 0x13bc59c88570baa)) (q (w 0x4764c18f2d14ca 0x4744c1cf2910d9 0x3a4208ec77514ca 0x31dc4294e919e4a) (w 0x24340e981df0b5e 0x3b5c45b81170296 0x1dd4532811d1d22 0x31de2b58b06823b)))) (q (q (q (w 0x3a443ba8a651305 0x78c2db8bf69307 0x78c7928ea094cb 0x47474888e11306) (w 0x260e2208f20823b 0x2d3a5fbc43d1bc9 0x1b2c3fe4de58ad2 0x1442748c7251ed6)) (q (w 0x3a8619989f10036 0x1e426fec6811bf9 0x8442af816b0f0e 0x46406683bf0766) (w 0xcc4199850f0006 0x13bc539830f1d42 0x3c86181829c8f0f 0x143a792cfef0421))) (q (q (w 0x40da395c5110e56 0x108474e4f298ed6 0x3cb627785110a1e 0x24d279bc2f70831) (w 0xa3a7accc851a6e 0x16741fc428f87d6 0x3da634b898087f3 0x1dee5f3877b0669)) (q (w 0x23727b5c0130669 0x1dd408e8f778ea6 0x1c0c72387749f0f 0x3972723cf87023a) (w 0xe140418b651cde 0x221c737c86f03d2 0x36d44344fad94e6 0x1bce1bd86f29b6b))))) (q (q (q (q (w 0x22027e7ce471219 0x36347e7810d1e32 0x21a43ba83851f0e 0x4743a684ef1f5a) (w 0x3a4278ccf870eea 0x299447386971a9e 0x39cc47783df0d06 0x22cc440837b0de6)) (q (w 0x29cc08e87750e9a 0x52c086902709de 0x3c647c381e31c8e 0x1dd408e87031576) (w 0x387c5df88b28de7 0x29963ba87ab1526 0x1bcc3ba8ed71165 0x391e1eb87228eeb))) (q (q (w 0xcc2748c6830db9 0x16bc64249ad935a 0x37ac4438ed7a04e 0x3e8a78ccba511c6) (w 0x3c645f58f8787d2 0x1dd454990270b5e 0x1bcc08e87ab14ca 0x221c34189d2823b)) (q (w 0x16bc7c387468de7 0x35723bac6f5121a 0x81449247ab996e 0x29965aa887e924b) (w 0x1892549c3f11f55 0x2faa65bc611040e 0x1d1637a8745099a 0x3aba54bc1e1152d)))) (q (q (q (w 0xec419a4f1983c2 0x3eb6173836e9f0f 0x1dd262ecc5d1061 0x276c40c4775822e) (w 0x3da45e049db866a 0x3da65f58407146e 0x14427e7cacb0539 0x1c5c0d64fd38c3e)) (q (w 0x9e31c8635004e 0x14ba7f3c2ed1441 0x3b40134fef8236 0x3fa431c40278862) (w 0x89c31c4fe98c6a 0x13433050118862 0x40665c28894a027 0x1f22814c6b10cbd))) (q (q (w 0x3fa2818c431043e 0x157420e87250d96 0x4116076850f0a22 0x30462878c111031) (w 0x3f3a82fc4490cc5 0x1982830c37104ae 0xd74495829d1fce 0xc4c4f84fe78646)) (q (w 0x27748528d52a0cf 0x266430f89dc9aa7 0x40a2837c01920db 0x2922814c29d154a) (w 0x1ff47b64a498852 0x5fc8304f6d8d96 0x41c61038334a0c3 0x3202774cee90539))))))))) (q (q (q (q (q (q (q (q (w 0xec48384c818cd6 0x41de1f88416a0e7 0x11cc83dc3130665 0x189c21083bf0766) (w 0x11ce3358611040e 0x304633584ef1821 0x2fa43b58c6b14cd 0xefc1d981150222)) (q (w 0x10840f190710296 0x19ac30882070c4e 0x291401e847297d3 0x2fa4103833509de) (w 0x18da239c5b7121a 0x21ea5f4ce770572 0xac431b507d83ae 0x1644392507f9cee))) (q (q (w 0x8c45fb50818dee 0x1cc41f68b4e97ef 0xffc2d650858e6a 0x16b6046817e87ff) (w 0x1b82843c20711cd 0x422e43488b306fa 0x251a846c2c30345 0x1bd447d508f8aba)) (q (w 0x1b2c37387aaa123 0x41cc60888ee8f57 0x2202608cdc311ce 0x424e46e907394e6) (w 0x24d284ac1ed0c19 0x321449acd3716c2 0x1ae45764c8583da 0x425e2d78c7095db)))) (q (q (q (w 0x2a7a6f4c4dd1bd1 0x304444a479f8f3e 0x2ec16f83069823 0x3a7284cc0c305bf) (w 0x41c24080110952 0xb0c0d480d102e6 0x514284869f1f12 0x5fc3e64e9d8aba)) (q (w 0x3a7634d8e9ca137 0x16dc74e87ab0e49 0x1b4c7f34e9d8aba 0x32c27f3d09b02fe) (w 0x41841b8871304ae 0x149c74e817f1fce 0x4342ae874d0ea6 0x3f9e26a85ee9d3b))) (q (q (w 0x7ac830cf1910a1 0x22cc83883b11d3a 0x78c0a5902711ce 0x41a74ec5b714ee) (w 0x6a406881731882 0x7ac34d82b70586 0x310633b8e9c81a3 0x11ce473847311dd)) (q (w 0x3d8c2394c419882 0x239c4348c7d1166 0xdf4095816488e7 0x11ce62084729d3b) (w 0x2372620c76b0f95 0x11ce3a98ae708e6 0x2372573caef11c5 0x11cc5738aef8c1e))))) (q (q (q (q (w 0x30443a6875309de 0x1ef46384473912a 0x27b637c89ec8f7b 0x3ba2573cdcf08e5) (w 0x3046392869702fe 0x3ba63818abb15cd 0x3d8e34a85a50e3d 0x1b9c3d5908511dd)) (q (w 0x428654988ee8f57 0x20c2851c1151219 0x249419750a587e6 0xb1c80e87caa157) (w 0xec41df87ab1822 0x78c53b85690aba 0x259c7bc81110ef6 0x396443481e32146))) (q (q (w 0x19f42db861909de 0x3a823d5cd8d1102 0xc3c4b38fef0232 0x186427787ab1166) (w 0x1d4c46e88950b6e 0x11ce2398ee915ce 0x181a3d5c059029d 0x24d669b8295126a)) (q (w 0x268a239c4731145 0x27b43934ae78622 0x2bb24f6c3d70e46 0xe7c1f04aed8e8a) (w 0x104e209871e9dd3 0x2b327bcc2571da9 0x27b21e5c6970796 0x1ac45a94fef8b3a)))) (q (q (q (w 0x1c641ef8e76a147 0x4ac6878ad6a15b 0x23c2534d0f880a 0x1a5421485a509ca) (w 0x26f64de8606a15f 0x41a858c201065d 0xaec0d681a902de 0x2b361ef8acd044a)) (q (w 0x37606e85570a0d 0x155e1918a61075e 0x2e327d0c31d1f41 0xde44d84b8d863a) (w 0xaa61b982a89363 0x2cd252bc66b14ad 0xdfc7f04b358bc6 0x1861bf80609fc3))) (q (q (w 0x326a85ac1fb1b2d 0xdfc7d94c9b854a 0x3ebe3368fae9f67 0x400a51cc37f1471) (w 0x8f452750038b9e 0x42ee3358a66949f 0x32da149c6cf0525 0x55c6df4cb78cd6)) (q (w 0x43061ee89a69b7f 0x148c31982bd1bb5 0xd0c36787250daa 0xf7407e83490b46) (w 0x32566d48c948c67 0x19a6d4c039213d 0xf3c7cc406783d6 0x30461eb8c109bb7)))))) (q (q (q (q (q (w 0x35fa18cc1eb0631 0x1d4c6e14d7f84b6 0x427e1c18b549f33 0x3a2a861c74d1b85) (w 0x23ea5f5cbeb1cfa 0x10146b54e7da186 0xc741bb874d1726 0x2e4e73e847311f6)) (q (w 0x1bd454f8e171259 0x373c4a3855d0e9a 0x21a4459874d1786 0x39225c9cb9311f6) (w 0x11cc47d8b930706 0x2f0e2ea8f689727 0x32fa70bc6770ca9 0x17b46b6855d0f86))) (q (q (w 0x2a8439b82930d46 0x2e5448383e9146e 0xddc0f1814b021a 0x35fc3c747c38b6e) (w 0xddc6c688571396 0x363453249cb863a 0x18fc1bb89cb201e 0x3ddc70b47c38f86)) (q (w 0x1f0e2398b930f86 0x420428382930dad 0x149c30b8cbf057a 0x40c51b8aa10b6e) (w 0x29742848145001a 0xc741b6825f0012 0x5fa081c377172a 0x28dc55081030446)))) (q (q (q (w 0x52c0868b950ece 0x183a081c37703c6 0x40e0818869201e 0x40c1bb8d3911b9) (w 0x40e5c984730f86 0x259c307cf9911b9 0xd6a3e1c8b3022e 0xfc446d89cb8472)) (q (w 0x21fa532c11712ce 0x1d4c76b89cb141e 0x1f0c08b83f114ca 0x427c43447c39166) (w 0x1cae2dd872a9397 0xc344ff810d06ad 0x21a41c180ef1b7a 0x34e457783f107ba))) (q (q (w 0x22cc3e188690706 0x22542398b930206 0x11ce1bd88b28207 0x11cc3818abb12dd) (w 0x1d3460647c38206 0x227c3ba88e292df 0x21a43bac96f174a 0x25be3e18103070a)) (q (w 0x40c4b787531d21 0x29cc73786f292df 0x274c621877511c6 0x1a0c27787c312de) (w 0x2ed40d546f38206 0x1ec007816f064a 0xb0c142828d049e 0xf7c39282b7057a))))) (q (q (q (q (w 0x16dc30c86170526 0xafe394810d057e 0xafc4738f6d1821 0x15743418e73052e) (w 0x16dc0a5810d14ee 0x3634459888103c6 0x1be43fe829c857f 0x22b23bacc110d96)) (q (w 0x310c15f87c3977e 0x1bcc0818db508e6 0x24d40e9892c857f 0x259c70f889f0ea6) (w 0x41b43c34473822e 0x259c08d8265023a 0x24d61c28868823b 0x47449a8f770dc9))) (q (q (w 0x1bcc15f84730d06 0x23ea08ec8a30206 0x220215fc68313ae 0xda42f6856d0b82) (w 0xe04459831d04a2 0x1a7c23e8d2a88e7 0x157437c8cb10dae 0xdb42f689c105ba)) (q (w 0x1bc1278bb70516 0x21c00782150c2e 0x29ac1ee90c11f22 0xc741c085270a12) (w 0x17043af88808b83 0x78c2db84731166 0xe0462182bf0f86 0x40c08e8db50d06)))) (q (q (q (w 0x40c15f811c88e7 0xe046218ba2857f 0x47423982bf1b6a 0x7a450d41038206) (w 0x7c469b87c0823b 0x40e08188f6857f 0xdc2239c2510971 0x131435d44b98d9e)) (q (w 0x14c051846f0cc6 0x155a051c45104a6 0x28dc0bf829d0df2 0x18547bc8eb3098b) (w 0xaba2e0c673063a 0x1202372c17f170e 0x1abc5d646f39b42 0xc7c81447c18bc6))) (q (q (w 0x272469982150da6 0x5cc0e5431f87ba 0x24d677089bc8f87 0x215a4b7c5d11a69) (w 0x2cf24dec1dd03c6 0x53a4e4c45104b2 0x2fc24e9c05f03be 0x19cc85149d787ba)) (q (w 0xff430a8557053a 0x178c2038c7493ff 0x286e038815e941f 0x185433886af1a51) (w 0x29de270860894cb 0x1f022aac5550349 0x28dc4c447c18892 0x224433688da9313))))))) (q (q (q (q (q (q (w 0x2e1e336889495df 0x18548088d650b81 0xe3480c8b8711de 0x1b642848527071e) (w 0xe3608180190cce 0x1cc439b840d1559 0x291425584b30bde 0x251a556c4ef0b6e)) (q (w 0x13bc297803d1eea 0x13bc2db8a45155a 0x2b445fb8736955b 0x1202568c5b7148a) (w 0xf5c4ff86972102 0x29ca4ffd0a30dea 0x16240b44b9389de 0x23743a784810b8e))) (q (q (w 0x366c4ff88811726 0x185452485090a4e 0x23bc1a590190cce 0x5a60818019170e) (w 0xf044ee8aab0669 0x1982555c0190cce 0x181c12b85af1b32 0x6433384ef1fde)) (q (w 0x2e8e2ce86150206 0x9e01390231fd1 0x22040fb8ba30cce 0x2ab446e86151556) (w 0xdd40b488a311f6 0x40645c388ef071a 0x2e8c85681030032 0x2374555888103ee)))) (q (q (q (w 0x228c0b488fb155a 0x18541c6866706ea 0x6480c8b8711de 0x366432e4ba38206) (w 0x208c6f786b10b5e 0x2e8c1c48eb309de 0x2e1c47786150db2 0x23ec37a86672032)) (q (w 0x13bc83981030032 0x23743a78bc2976b 0x406447d8bb51787 0x645d186d90712) (w 0x6ec5044bb58206 0x69c0d68095216a 0x7c407783dd0b3a 0x16242e48606812b))) (q (q (w 0x298a15fc1f1057e 0x37ea531c55d0e2e 0x42d25f8c851173e 0x38525f8cbf1126e) (w 0x2fc444a4c0d89ba 0x25444082bf14c6 0xfc456888dd012b 0x404475988b3176a)) (q (w 0x18545248ba30712 0xe3480c8b8711de 0x6433386d909de 0x19bc457438d8206) (w 0xfc45684a639116 0xf4484789ec9747 0x22045c388ef2032 0x2ed608180191726))))) (q (q (q (q (w 0x199c5da8719004d 0x22cc5d2886903d2 0x2e1c477861502d2 0x645c988812032) (w 0xae484040278206 0x9c31b8e770902 0x366c5248b931102 0x2e1c47786150cce)) (q (w 0x9e08180192032 0x2aac44083d107f1 0x2e1c47790190c2a 0x23743a781030032) (w 0x1f32013c8a3004e 0x1984175843d1b62 0x64333825716a6 0xafc43441698c2a))) (q (q (w 0x5a445983f11f46 0xe343338fef0796 0x23ec55688dd0b3a 0x18540138aab1102) (w 0x40644518b8711de 0x304215fc1030032 0xe3434b871302d2 0x220455688dd0b3a)) (q (w 0x23ec15f88a31556 0x23bc80c8615004e 0xafe0818019170e 0xaec56690450359) (w 0xafc31b8e770572 0x199c277850903da 0x23ec55688dd0b3a 0x18540138aab1102)))) (q (q (q (w 0x40644518b8711de 0x3a8215cc1030032 0xfc418781471802 0x9c47d82b91166) (w 0x406430c84ef1146 0x3a013c1030032 0x1ac432e82b988a2 0x13bc83990c11046)) (q (w 0x18548088eb3071a 0x23bc47d86672032 0x40c00c8027170e 0x6480c88fb1786) (w 0x170215fc0270206 0x2e8c29788b3021a 0x13bc28485270b6e 0x40645c388ef0cce))) (q (q (w 0x40c15f80270032 0x149c0b484c48797 0x9c759838d0a12 0x40645c388ef0c2a) (w 0x5a608180190cce 0xfc43c6809510d1 0xf2c46e81691166 0x9c7599011057e)) (q (w 0x186447786151492 0x199c2779019170e 0x156a013c1030032 0x19a447a409582f2) (w 0xfa439b416991da 0x198c36986a306e2 0x14bc21e810d0cc2 0x14b215fc5b7148a)))))) (q (q (q (q (q (w 0x12ac796438d8c82 0x54452285ef1b52 0x52c2f681110ad2 0x16dc27781e313ba) (w 0x28dc60c829c8797 0x44417a880287f3 0x13bc0a5810d022a 0x43412882a91146)) (q (w 0x23ec496814b1166 0x9c38181e30796 0x2f4c47342f590d2 0x23747a688fa898b) (w 0x40c00c84c505ea 0x1c4e36587228b83 0xfa42c085bb159d 0x43480f83711012))) (q (q (w 0x16f47a24581861a 0x14bc57480390f1b 0xc4c1e08581029a 0x187c2108333066a) (w 0x18fc38185c111ce 0x9c262825105ea 0x21a4288850f091a 0x160608184ef0032)) (q (w 0xbac6838055122d 0x2ba421e8663029a 0xaa41b4810d1e9a 0x16044518373063a) (w 0x13bc1288511083a 0x237443480270cce 0x40c00c84c505ea 0xbd456c88b285eb)))) (q (q (q (w 0xbd6434802704ca 0x38ec14582b10acd 0x131412880830cce 0x40c00c82f506f2) (w 0x51c3c342b1804e 0x2a22b3c4ef20de 0x1074750846d0232 0x13bc4ee906f028e)) (q (w 0x228c18780190cce 0x22cc17a80270106 0x41ca054c1030562 0x13bc5d188fb063e) (w 0xac445984c50cce 0x9c17a80a906fe 0x2692158c1030032 0x1074776431f821a))) (q (q (w 0x6433389dd15d2 0xdfc15888dd063e 0x40c17a80830152 0xc8c81440a9804e) (w 0x9441fe83690da6 0x32617580c88563 0xd2c835837113fe 0x39ec7b284c904a2)) (q (w 0xccc81488a685eb 0x15b417a830d0646 0x18d428781ff0d2a 0x107408682bf0f92) (w 0x142429389dd15d2 0x18543fe825109de 0x10f408180190cce 0xbd605480271cf6))))) (q (q (q (q (w 0x1dd218fc17f06e1 0x43bd87cb058e 0x240c52087e50006 0x64333909311de) (w 0x2774246855d004e 0x1864277850f0abe 0xbd445181030152 0x16061f48ff485eb)) (q (w 0x237217ac2f511b9 0xbd445188b30ace 0xbd601382650206 0x103456785bd0e55) (w 0x354c3bd88fb03ae 0x4540888f4d1d42 0x2a430c8703214e 0x13bc287848d0bce))) (q (q (w 0xc6c434456793ba 0x228c17a80270ace 0x10943eb828e85eb 0x6c1df848d1802) (w 0x266448d850f1d42 0x13bc187814713ba 0x2a430c88a31166 0x3aa41b4414785ea)) (q (w 0x1c6438e83f90492 0xdcc18e821d0c7a 0x21a217ac08707b6 0x107428843f98106) (w 0x9c33384ef05ea 0x40c00c81470152 0x2b6451c88688207 0x51c054802704ca)))) (q (q (q (w 0x326a013c1031166 0x81c4ed40a98766 0x51e01388c28207 0x3fb22b3c6dd11ed) (w 0xecc1df8c6b206e 0x417402e876b066a 0x78c103907b02a2 0x1cae088814a8b83)) (q (w 0x170647d85c111cd 0x20ba3bac4ff162d 0x1e1e6318335041e 0x23dc3a685c11129) (w 0x23da2b3c5671146 0x1d4c36e45c18c1e 0x159e2b385c08f93 0x24da2e0c67711ed))) (q (q (w 0x74c30686071c3a 0x17042b347cd8b2a 0x170637b8a9e8acf 0x2ec22b3c56710d1) (w 0x3fa415e87170056 0x10b451186dd0c6a 0x185401388c31007 0x34f22b3c5670ce2)) (q (w 0x10b45118fe90056 0x23da481c6150ce6 0x167c24045678ace 0x13fc4db49178b1a) (w 0x1a472149a581d2 0x96c228813b13b7 0x3fa40158ba693ff 0x168c339842d1446)))))))) (q (q (q (q (q (q (w 0xac2924aab8c2a 0x2b3621c8aff155b 0x17b458bd09711f5 0xcd25c9c55d1dca) (w 0xa4a5d1c41b04da 0x1bd447d8ba78b6e 0x2e4c5d183b10e46 0x228c0a8814b021a)) (q (w 0x168c4b288b89727 0x1f2c43a841907e6 0xec41d983c118d6 0x1745d181110ed6) (w 0x22a482e81510296 0x25960138b931136 0x3b942f690971131 0x1bd441d89449727))) (q (q (w 0x1c8c160871e9077 0x157441d8899174e 0x52c086909b1726 0x1b641c789651116) (w 0x1d2a4b2c1e30ace 0x221c2d784050d5e 0x2e4e2408ee50bda 0x16bc1b5895b0395)) (q (w 0x256e0a585ed021a 0x256c0fe8e111475 0x16bc0a5810d0bce 0x38e4453495b8bda) (w 0x256c51dc3e9080a 0x168c2c685b71726 0x1c540a385ed0b3e 0x1c5636c838f0aba)))) (q (q (q (w 0x96c4adcd87001d 0xdac1b786d5064a 0x1d625dac6d9071e 0x2fc65da8bc3880a) (w 0x3066439881910f9 0x310e451881911cd 0x32c634b8c75a032 0xcc44514cbf8d0e)) (q (w 0x1b3c65f87250762 0x426c5e1836b061a 0x4344b285e70e2a 0x159c36c838f0296) (w 0xcc41f48b0e8e2b 0x1c5444a4965882e 0x2c3e5558c748e2b 0xb3c5318a67115d))) (q (q (w 0x31ac0f584191556 0xf041d987cb10ea 0x226c4458ba30762 0x1740888a638ed6) (w 0x41740a8814b108a 0x1c5444588a91e32 0x276a38ac567004e 0x1c524edc25b08a2)) (q (w 0x276c007471583c6 0x2f0e0d680fb1557 0x31ca38ac71510d1 0x1f2c4648c7585e6) (w 0x22f43b58ba31e9a 0x16542748b7a997f 0x2e8a5bdc8e310aa 0x16542d1887b0782))))) (q (q (q (q (w 0x1a5c1378c429a57 0xdb41f48aa30832 0x1b34367868706d6 0xec438987230e4e) (w 0x17465f8d2b1746 0x444086838f004e 0x225436c8151022a 0x2c6c07d800e84df)) (q (w 0x215444389db103e 0x10145da4c438eb2 0x34ac5d183c11886 0x7b45874bb58db2) (w 0xa4c39286871102 0x7b46cb4b0f8782 0x2204699c8511887 0x2e8c1e08b0f0b5e))) (q (q (w 0xe3c5da87290eb2 0x1b640138cbf1a56 0x2c3c1d88ba2961f 0x444086805f00ba) (w 0x22541378151022a 0x9be45185670e2a 0x17c02e8a631089 0x444137888b1152)) (q (w 0x159c0a8814b006a 0x19bc40c426f804e 0x27b439388bf0d0e 0x21dc14b859d07be) (w 0x222e45e81d72136 0x1b3c1b68cb11545 0x1c4c39186870d9a 0x20ba531c5951af6)))) (q (q (q (w 0xdac1f4841505e6 0xcc419a830d040a 0x2cec46e8a630762 0x222e36c838f1116) (w 0x1b6443d85a317e1 0xccc608908694c7 0x96c1b6830d0d9e 0x2340d680fb001e)) (q (w 0x2c6c84d829710a2 0x2202587c8811547 0x165484d8b0f07be 0x74c0ef81d714c6) (w 0x222c46186d9071e 0x9bc013905d0e2a 0x2f0a587c567021a 0x2e8e58d83df011a))) (q (q (w 0x165484d884310e6 0x227444f81df03ae 0x9c38a810d161e 0x74c2b386d9071e) (w 0x71405d4b0f84de 0x1674007902b0112 0x222c43b813b026a 0x22f442381d709d2)) (q (w 0x417413781d30e2a 0x2c3c0a6805f00aa 0xf5a5dac567004e 0x148c0d686d516e2) (w 0x168c217808901f6 0x2f0e425887b1aca 0x306400780fb1f11 0x1a1c15e86971d1a)))))) (q (q (q (q (q (w 0x1b3c37c8b71053a 0x16546bd87130e46 0x24e43c6853097e3 0xec419886c70626) (w 0x4d47a68b7b17e2 0x75c5e1863f0276 0xe3c38a8bb51116 0x17c82e826f03a6)) (q (w 0x9c587814d00ba 0x12023c6c5670db2 0x34404f810714aa 0x6b405d817302de) (w 0x3461ef808d0352 0x3c04482df187d 0x34484d813b026a 0x75c27488770b3a))) (q (q (w 0x74c01388bd108e 0x165402f8aa281a3 0x298c440909b07be 0x74c36c838f03ae) (w 0x3c07d881e820f 0x22407d81ac85bf 0x24e484185309117 0x21f252ac6c70626)) (q (w 0x4d416f4a639206 0xccc1038a630276 0x75c0838bc314aa 0xe3c38a878d01a2) (w 0x15482e826f03a6 0x2c3c0a6805d00be 0x3462b386d90c7e 0x24dc29784ed1865)))) (q (q (q (w 0x165427486050b5e 0x34444e889f1086 0x1c54587814d00be 0x34613781d3004e) (w 0x41e2ca8ba32135 0x5cc0db8f4b0175 0x3ec02a81a505bf 0x4346b2814d0112)) (q (w 0x16544208871020e 0x223444881df03ae 0xe3c013871501a2 0x9bc0e985670db2) (w 0x41e102876a81a3 0x73a068c0d11165 0x222c0074205813e 0x19cc511426f9636))) (q (q (w 0x130406045678c2a 0x21a238ac09f039e 0x19e476840d181a2 0x210604083188f1b) (w 0x222e068878d11ed 0xa7252ace71050d 0x222c4594a6385ba 0x20d47bc8b4c9117)) (q (w 0x1c8c38986cf0cbe 0x341c32f4aa384a2 0x2e8e0bf84b8961f 0x6b439280291db5) (w 0x16540f680fb1da6 0x9ac1f98ec2976b 0x1afc27a89130662 0xafc64e84870d8e))))) (q (q (w 0x26b42f64bc38b6e 0x31c472085af061a 0x4345e188c90dea 0x227445e81e30296) (w 0x3b94443489d804e 0x26b62ae85a310f6 0x75c7098feb082d 0x5441788d129787)) (q (w 0x1ccc4714bf18836 0x4340a581e3081a 0x1a8c5a682eb0972 0x1c4c373865f106a) (w 0x26b612889ad0e46 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8412530502476195242009),(12,66527433515093),(14,10773348928149529100292),(18,66800826099900788803485832),(19,16979255381),(48,1013409433303359641),(51,779215654804922503),(67,1031427681043259561),(69,8154420226473410658320),(74,9224371956933029675195),(75,1035950524204638342),(81,76775349875203586548367495),(83,67102983767830900373586054),(84,37480722140568683440119854),(100,76775608129653606582771881),(104,76473081297127651217694774),(109,100067639189659),(110,117661972979867),(129,77380587498686663618895913),(130,954862087519273109),(131,14942101413027458990086),(133,495452590638030889),(142,101167351963801),(163,16980279383),(180,9371981942711529709673),(186,9224371956933029240979),(191,12819292332),(193,828762948898070676),(194,77380587633755065189351436),(195,1121523314164293729),(196,9408668240540165546134),(243,123709689569484),(258,8191286718314249896081),(260,3837377657284981891077),(262,55528894382125),(290,110621398517228526578942012),(291,8560329705973257527431),(305,1035927981732978822),(309,572024229395554336),(311,4462657532086368816146313326502022),(313,631425893006340754539971584148),(319,9371648620262064889941),(327,222105577119788),(328,1013431976714780832),(329,9261094287949012394078),(330,139103322218702),(340,1040432131384615062),(343,67102135280663800793243798),(344,77077581330115492394139817),(348,127006948868228),(351,574474000446755190729370951762),(360,30239925592079),(362,120960574922900),(367,557121380504181488981495611528),(372,84023517582450822507331602),(378,76473118411307575621886121),(381,12839492374438441771036),(382,27203819665191653647720494),(388,11879645328),(389,1148557009912176828),(396,5131994374424067021061754945863813),(397,123707340431513),(399,824256599887757462),(411,837771247731761301),(422,98531217826241567279726598),(423,76776124724066510945616060),(424,8523224525001905586323),(454,4095650118955552137298),(457,76775349875234925918404774),(460,626454788412605287701530460223),(461,69827176136751),(462,8301863581822666064020),(467,981889732597473426),(469,140200014946457),(470,124258908332187),(478,68725651234845),(485,572010484829167641),(488,1153061709319823535),(489,103915996954781),(491,139100905914525),(497,138551150149788),(498,9408969982265559056532),(499,69827377741879),(508,11342520344),(510,140200551833772),(511,17114325164),(521,9445872513899271258321),(569,5152306513329557715096040509800598),(572,224306412503116),(579,53332622811168),(593,828761847977156741),(602,38387453479846891496267846),(604,1130507972356915350),(605,118210855846020),(606,1044962121573073092),(610,126459139006569),(636,14351972260597132320786),(646,855785096552456327),(674,6376087637),(675,68725181653069),(676,7674552683927042113669),(682,67405731997284298554245260),(683,619038331847659695132846284983),(691,127008962683044),(699,1044949476047913029),(704,12819243040),(723,1135030266232471708),(726,860288144678985869),(736,9445872501804106473676),(737,959366236432646278),(762,9335178524913900683425),(775,139104932913248),(777,1013411083510292628),(781,727940178971584252433408524311),(782,140202699604172),(792,1049447026616762533),(793,1139527816062607517),(804,141304359002208),(810,1153058409375260853),(812,136904768413849),(838,14942254526617757040644),(841,59243416400319521383055493),(853,1648378493358686257),(877,122060220588167),(879,1013430876867526816),(882,67102135271650004267352209),(889,8302034753247484936352),(894,9408668240540568223894),(898,8523224525001905586308),(899,67623992074276),(900,1013422629388877957),(905,1153060608063275196),(906,62568921720526574835605640),(917,47830903496723),(930,1153061709319626942),(942,213856219611140),(943,436900846605959197),(944,216055242866692),(945,69827377668125),(946,5132063716900431733985938865586324),(947,1121500773102297238),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,7748447747163028619411),(953,1143993478645817377),(954,7859114702455671259283),(955,3318025),(956,140199880499254),(957,30226281806186418341560326),(959,3252503),(960,3173083187703512612868),(961,1153060608666992819),(962,138544975372373),(963,454896551270400006),(965,3318043),(966,136904701305001),(967,6678405983748827086872),(969,3252517),(971,4686035998007800537120),(972,85770430816341),(974,3252519),(975,9445872501804106367180),(977,3350823),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,184665178586136583),(982,222105241501740),(983,224854020571180),(986,121332028120386467543837097988),(988,213861052039244),(989,1319609671501783044),(990,1153061709319602359),(991,968378385771675814),(992,140203236384913),(993,8191340761509778399382),(994,860288146289795237),(995,68723637968928),(996,139104932921569),(997,222105442885678),(998,1153060607928999969),(999,99516071190662),(1000,756690507694317608),(1001,3252549),(1002,98967322140813),(1003,3318085),(1005,8818579617206003564698),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,15052948535398095282194),(1012,141304358772860),(1013,100615448477828),(1014,224307217989731),(1015,563000534983155748),(1017,247720521641435143),(1019,127008023158934),(1020,3318097),(1021,1148557009912299708),(1022,9335097462319832473769),(1023,76167972019532010070442038),(1024,37782953708079374922121269),(1025,626472924070994128540091711656),(1026,71335072983970160288530573),(1027,3318109),(1029,468429892288651341),(1030,990909030104211590),(1032,3318111),(1033,6644211748),(1034,247617327702713385267551584260),(1035,30225949706237499448532996),(1036,486445941139087401),(1037,117112149942406),(1039,1139534415078260870),(1040,4058752127206894788649),(1041,1148517422460141725),(1043,572024229395554366),(1044,138548934582325),(1047,2213848004917117108228),(1048,2213848004917117394950),(1049,68915560935102388437680265),(1050,8560329705973257527465),(1051,1148541615004664012),(1052,140202833862860),(1053,1153061709319733421),(1056,626464157034187868781952508037),(1093,76473081297118852977188918),(1102,348491185268498708603981707115363337691161),(1104,123710025187532),(1106,9408979013657022922912),(1153,76473081517835373134643368),(1154,828761848849604741),(1155,855785096552554646),(1156,6936804533563372576901),(1157,69827377741886),(1158,51682885672982),(1159,6383316631413488566420),(1160,563009333223923780),(1161,69825297276990),(1162,4564057206446336809721012212007047),(1163,139103053717710),(1164,10268852361),(1165,4026982453),(1166,1148536116574019782),(1167,3837386676579804168214),(1168,563003286044123168),(1169,136904768397465),(1170,314454301432251563378183651334),(1171,131401304367238),(1172,122610379243724),(1173,1071984270166614182),(1174,47832447057945),(1175,1153061708313116883),(1176,572017629976780822),(1177,69825297047574),(1178,9445881507354093650080),(1179,15101321420),(1180,51682885394454),(1181,959353042293014660),(1182,8117553784115428565140),(1183,138003474981012),(1184,633901773859715322775500136596),(1185,34088551882774),(1186,1153061709319864540),(1187,6174728277),(1188,140202162667673),(1189,6936791011218812985484),(1190,84122774159492),(1191,10268893316),(1192,123709488226454),(1193,117112082432133),(1194,117112082702469),(1195,3557179421),(1196,5570469917),(1197,990909030103924870),(1198,1013411081497002120),(1199,495453140528439366),(1200,990909030104211609),(1201,192970331111500),(1202,6789226060324322844704),(1203,572010484829167638),(1204,140204713124072),(1205,7932847631706153353351),(1206,1148519072331514006),(1207,1153061707440578720),(1208,1148519072331612310),(1209,1062975421309026473),(1210,1044962122311327910),(1211,127008023134358),(1212,123709488251033),(1213,572017632124526614),(1214,3579051173862111920140),(1215,123709354033357),(1216,1153061709319864508),(1217,31133160660864922755940356),(1218,14899929223),(1219,17114521735),(1220,9334881263145949929620),(1221,69827176415287),(1222,1148557008301686972),(1223,76170886956420413016080517),(1224,7010469897823791005838),(1225,689132662241525788),(1226,25993934493259411985842180),(1227,122060220457095),(1228,3691421732),(1229,6715303975492518330420),(1230,16711614633),(1231,9371635122109512581172),(1232,84122639433780),(1233,3320765255823988736044),(1234,139102516387987),(1235,846777897163399315),(1236,959370087072440467),(1237,959366236432547972),(1238,191585146768088823415248485648817197706758715301134361),(1239,120960709206164),(1240,855784545856987271),(1241,30829748465705265861550086),(1242,707149264069918855),(1243,1139527817807241364),(1244,121510330744989),(1245,833250047327371304),(1246,85772108308513),(1247,127557107761288),(1248,105015844151461),(1249,14430150791),(1250,117111746961555),(1251,9445881522746786488477),(1252,1121523316177625223),(1253,136904701288472),(1254,7010591510958125162646),(1255,66498779274588898083504276),(1256,69219120699700039325655188),(1257,22541666271249),(1258,9297843613625530097688),(1259,5132014196879385307516004908302481),(1260,122608901873746),(1261,1040432129304043655),(1262,5839167556),(1263,1031448024155627655),(1264,123709488152726),(1265,69825498669118),(1266,950360688727212182),(1267,1139534415481462938),(1268,1139532215585702045),(1269,5704810547),(1270,9445872502353861918877),(1271,1040432680804884615),(1272,3689731665791421562884),(1273,572008835561537558),(1274,100615582834820),(1275,572025878662783005),(1276,117110136283270),(1277,5570527285),(1278,1017935026519163058),(1279,127005875118215),(1280,117111746961556),(1281,201766424133708),(1282,136901614051380),(1283,117108257235078),(1284,84122707067025),(1285,572025878663061559),(1286,69827377725500),(1287,140204511453359),(1288,9482765988852080984242),(1289,69822679760934),(1290,707149264137011332),(1291,86321931657350),(1292,563009883583717429),(1293,5903647236803349586053),(1294,9298203974172413362340),(1295,9371954918370892693659),(1296,628941247698974383220416757902),(1297,1044961022799683748),(1298,117112150016204),(1299,1017933926403367090),(1300,4095636601008770613294),(1301,743151116342337574),(1302,999887088206897294),(1303,1148557009912447198),(1304,68723033899040),(1305,2140029502323630850052),(1306,9298203974172413624516),(1307,139100905971886),(1308,1139536611954204825),(1309,7047480493853359996957),(1310,441397847553171511),(1311,32989040255012),(1312,3689754181594427990020),(1313,828762948898160788),(1314,572010484829143110),(1315,139102919516317),(1316,1139538264443338957),(1317,69822679744544),(1318,1139534964633067667),(1319,468430989786751023),(1320,34088551882790),(1321,139103053660317),(1322,628945781834912238386288033928),(1323,463926291520200745),(1324,76774980719648480066453646),(1325,4021840617514677665836),(1326,828762948898046100),(1327,99516339626118),(1328,1126024165750956215),(1329,105015844151468),(1330,1148554809681158351),(1331,3837377660034230853670),(1332,906210194384796718875747663942),(1333,9334881264245931221125),(1334,51682885673030),(1335,69827377856604),(1336,69822679785510),(1337,53332018872349),(1338,1139541011611467950),(1339,77379554490089513927573649),(1340,1004371442890612761),(1341,8389058613),(1342,8389042226),(1343,8389361717),(1344,833265998501306502),(1345,140204578291884),(1346,4685909891719534927897),(1347,4095636594410358423596),(1348,14698602646),(1349,136901614182452),(1350,572025878663045173),(1351,218254266122244),(1352,6789217066326187810969),(1353,572013781216305193),(1354,68727664902197),(1355,436871705521209361),(1356,201764276387884),(1357,10133700633),(1358,563017029805252677),(1359,9445872513899271258316),(1360,846777897297813668),(1361,42540448223624421556536233460097163414),(1362,1040433780048076967),(1363,8449437548707872874653),(1364,1121496924677243028),(1365,8523220003258792812676),(1366,990909029164556421),(1367,68725986992181),(1368,468430992672219143),(1369,68725651431484),(1370,563000536661000252),(1371,9482747975546707083364),(1372,141304358969468),(1373,141303955308668),(1374,9224371956933029675165),(1375,1148538865957093533),(1376,53332018757661),(1377,1121499673590669445),(1378,828761849185280148),(1379,71333560125763489279221905),(1380,1121499673590669476),(1381,9224227824150620029085),(1382,8560320698775479427205),(1383,69825297104947),(1384,574473998380409084108373213239),(1385,391858252256043033),(1386,60151070112832410555760727),(1387,1148555359906676919),(1388,391859900516728857),(1389,68725987008597),(1390,68725986992210),(1391,140203706245310),(1392,8560298169780749336712),(1393,6509764630),(1394,68725651120160),(1395,27203708975707367282163756),(1396,47834460635158),(1397,113263389155483),(1398,9445881522747927412910),(1399,8486511172590022500448),(1400,4686022489958167199788),(1401,1121523314164293758),(1402,30240126844950),(1403,136904768299161),(1404,75318694191126),(1405,990911779084845262),(1406,122060220833942),(1407,8560320698775009263749),(1408,47833453846550),(1409,8117414157133615890579),(1410,68725651243059),(1411,68725651243061),(1412,12012978229),(1413,141304358969440),(1414,12214837301),(1415,76775349875234926589493414),(1416,1031445275242373253),(1417,4649007398023202455628),(1418,1126024165952250003),(1419,1153060605109715039),(1420,117110270566547),(1421,959367336481177747),(1422,140203706269883),(1423,113260906021007),(1424,828755250907390100),(1425,69823915520293541906776200),(1426,109411541114962),(1427,32988100558865),(1428,68722698199065),(1429,68727664713757),(1430,12396648911232129663009),(1431,486445941139071012),(1432,9445872501804441968788),(1433,68725315903517),(1434,1148531716178313370),(1435,7674633757517434462344),(1436,68725181661213),(1437,3557138473),(1438,1121523316177813670),(1439,1013428127752904902),(1440,127008694296791),(1441,118209782145156),(1442,1153061709118447799),(1443,16711983288),(1444,7342632904285098229892),(1445,5192920848324896149781944565596316),(1446,139654017376430),(1447,38387490413869084560539692),(1448,702640708921819161),(1449,8781695141208258961583),(1450,16711999672),(1451,569517405582540486678446145689),(1452,995397782700515474),(1453,828754151395762311),(1454,6789217068524942598277),(1455,1153045214430601376),(1456,1153060607928934560),(1457,1153060609605869629),(1458,828750302903738501),(1459,1040455769877504071),(1460,828750302635278469),(1461,136904701681848),(1462,8560118008751278293127),(1463,8781474434586324025489),(1464,1040432681274720431),(1465,544758000333760900843413717028),(1466,846777897163235461),(1467,819750800968704151),(1468,105014636109975),(1469,77380624540853523803013136),(1470,1044962122310688903),(1471,959382182505652377),(1472,69827377741871),(1473,1148541614467629206),(1474,125352446599209),(1475,92367097765991),(1476,936845490053595281),(1477,1135011021691650204),(1478,1031424932129742981),(1479,1153061709118161007),(1480,1076461478293684399),(1481,2787907606948963789663513484110420221144301593),(1482,828762948898250902),(1483,76473819184913246393303190),(1484,495453140528439334),(1485,1044962121102721159),(1486,1148541614467727510),(1487,9664077865),(1488,77681785940469776760602760),(1489,1130504123328020630),(1490,53332152868889),(1491,75866884406878309532311639),(1492,544992186539229222),(1493,97318457376933),(1494,1071978770998018193),(1495,77380661434328480975610037),(1496,8117526753722108256404),(1497,6494006103054195196039),(1498,76472970819349933620174981),(1499,1121500773102297223),(1500,1139534415078768788),(1501,70126147164342885991891080),(1502,69827377872958),(1503,16711606441),(1504,1153061707238981804),(1505,6752310062974859714585),(1506,98410451886102),(1507,8523422683936004055175),(1508,29140279623709),(1509,2109620692289712716710386317246500),(1510,824242854582960260),(1511,7859141737249454235781),(1512,4685909891720541560857),(1513,126451958227045),(1514,117112149426308),(1515,8117526758668903694468),(1516,9408979013657022865618),(1517,69825297080375),(1518,846777897163571333),(1519,69826370846779),(1520,3136320334185749331972),(1521,130307430383781),(1522,76170591758968490734878868),(1523,46733808074805),(1524,71335183677961894706446504),(1525,633902378470293661570809184476),(1526,752158315597078564),(1527,1787959290313760772),(1528,70123933284833108085178393),(1529,138003139313814),(1530,468430992873914404),(1531,1044962114592628775),(1532,32946549363266367393218604),(1533,968371786755506323),(1534,118209647976595),(1535,30238717452307),(1536,47832917008403),(1537,34088551653395),(1538,10805764121),(1539,53332421550148),(1540,572010485097168925),(1541,572010485097603104),(1542,123709823770784),(1543,1153061709319692478),(1544,76473782494107423305220253),(1545,1148540514956067020),(1546,391851654649405465),(1547,138544975355986),(1549,37478951172067865758367772),(1550,118207634522244),(1551,1026918033095172228),(1552,19042574141505591390339090),(1553,2029367050631890780169),(1554,990910129817165981),(1555,140202162667718),(1556,3837386691973973729321),(1557,936862535100989575),(1558,1139527817807437981),(1559,8560316187477793742984),(1560,140202162667727),(1561,139102516822221),(1562,990909030104211589),(1563,122609976590540),(1564,14967038156),(1565,69822679752751),(1566,247725470047715335),(1567,7674638256169058181253),(1568,2250741493062791380996),(1569,1013431976714281105),(1570,1807965588250882678806),(1571,563003285440167968),(1572,9334908288592877338781),(1573,118211393142934),(1574,8389361723),(1575,118207634620548),(1576,14429642884),(1577,69827176046639),(1578,69825296998447),(1579,108312969494662),(1580,405368501919383568),(1581,118211594469559),(1582,2213848004916915970054),(1583,74960337607122626161082516),(1584,69827377455136),(1585,6778429485),(1586,127008492937429),(1587,123709890871453),(1588,119861197504711),(1589,222105241526313),(1590,626472621138346745410595561624),(1591,4685941425713019543593),(1592,1153061709319749815),(1593,69822209974304),(1594,69822142816288),(1595,563003285440004149),(1596,22542136057861),(1597,468430992873758767),(1598,55529028624425),(1599,1824002384541089808),(1600,486445391383175204),(1601,3726656680789526233092),(1602,140754468741277),(1603,3837386691975785865248),(1604,1459212464192790532),(1605,105007051849766),(1606,486445941273698372),(1607,1148557008301703358),(1608,184724061036560),(1609,468429892825489444),(1610,1153060607123431581),(1611,4575283473772683313201),(1612,69825297104955),(1613,4575283464424686755886),(1614,8523595835),(1615,1071984270167023831),(1616,468430992873545735),(1617,563005484933161020),(1618,77078319285482020820205758),(1619,4648863265240792809516),(1620,118211594346631),(1621,34088820146205),(1622,38386863166017186210103340),(1623,68725584339012),(1625,118211191816324),(1626,4095636594411230838790),(1627,486445391383273513),(1628,122060219670551),(1629,1044962121573073032),(1630,53332488609824),(1632,68727664812061),(1633,1824027674583752780),(1634,1783495277937418316),(1635,70126220825214540153864254),(1636,3837386693623241170985),(1637,463926291654434857),(1638,1148536114828992690),(1639,1148557009912430780),(1640,1148536114828992693),(1641,563003286044188704),(1642,563003284902903825),(1643,68725987065885),(1644,999917328869679127),(1645,70126220933327874010955926),(1646,4624854909797813294788254985568404),(1647,77682892794679637919309990),(1648,118211795656837),(1649,127557107327109),(1650,14430126287),(1651,1040453574142902404),(1652,119860794851473),(1653,127008492937366),(1654,9445881521098660233422),(1655,1044949476047986823),(1656,8560298179126598172808),(1657,8560316187477793636484),(1658,69827377872990),(1659,959382182505652371),(1660,127557309087877),(1661,70126220951332925597876358),(1662,9187519004480523124904),(1663,9445881522747927675086),(1664,8560316187478465282246),(1665,7859141737249454276765),(1666,1004372540053184550),(1667,139654017458350),(1668,3837386693622704234528),(1669,549493036985049138),(1670,1468220762757849127),(1671,77078245408419437031456921),(1672,68726255427661),(1674,56628540227631),(1675,463901001544548359),(1676,2089231806845254059076751080964100),(1677,468430992672694351),(1678,7674638256168252850309),(1679,32988368994321),(1680,77075810226508335091646633),(1681,130300517253180),(1682,140202431144134),(1683,55531511914501),(1684,9408961004756541432034),(1686,4021840609816753848364),(1687,515044718053547161499015979150),(1688,53332622876701),(1689,1013431976714280976),(1690,1153045214564835488),(1692,139104932864184),(1693,140204444491960),(1694,1139534415078654100),(1695,6789226075723727536263),(1696,999917328870596761),(1697,7932991765588678590617),(1698,84122438541444),(1699,828750302635163783),(1700,101165338599559),(1701,84122774061188),(1702,14429511775),(1703,121502545199136),(1704,828750302635262087),(1706,136901546721376),(1707,68916630855267512113897604),(1708,1153061708313116847),(1709,3763541157889266212873),(1710,9187550532977523703905),(1711,1121526065091354820),(1712,6457112614906776092808),(1713,100615448576132),(1714,12282159236),(1715,118211795796118),(1716,9187519006128649724039),(1717,69520245219352135872135336),(1718,1121527164602982497),(1719,120960709206212),(1720,9445746397716005126301),(1721,53198824209243672341971077),(1722,125908847075538),(1723,66498779220541854063067284),(1724,1035925232349929606),(1725,9445872506202488479932),(1726,8449437547608159789189),(1728,8228238735114278961292),(1729,563003285842878496),(1730,1126026915805282482),(1731,120960574963845),(1732,53328260309000),(1733,53328260309014),(1735,12214304821),(1736,5132068668660404439587100711616657),(1737,120960574529669),(1738,1013431976714698897),(1739,1013431976714305681),(1740,109407715909714),(1741,1148545463832297679),(1742,8560325195776425787526),(1743,140202162692249),(1745,9445881514501254799550),(1746,125908377288852),(1747,70126147096801536703266948),(1748,3689691127350883926025),(1749,1153061708313141438),(1750,1044962121572974728),(1751,9335178530960543547549),(1753,1035923583082487951),(1755,66497856775238581711192197),(1756,720660063086346373),(1757,118211594543254),(1759,70124929494575440114409554),(1760,1148557009912316094),(1761,17181909223),(1762,117112082899092),(1763,14462468055461750177808),(1764,563003283896442905),(1765,34087612186641),(1766,1121523315238346888),(1767,17181909221),(1768,69827176546359),(1769,140754200355045),(1770,140204444549345),(1771,1153061707440586897),(1772,122060220809351),(1773,68725181423645),(1774,122060220833927),(1775,139654017573038),(1776,118211594215559),(1777,9372022477312031572104),(1778,2576140873485902440573578494033964),(1779,69822679785494),(1780,140752589652175),(1781,3691421725),(1782,139102651064525),(1783,1148555359436914863),(1784,1139527817807241369),(1785,1139528917520195737),(1786,1044953324808372359),(1787,1153060607593439420),(1788,14430101639),(1790,127008962322567),(1791,9335178518314481852525),(1792,76776087821558519753834656),(1793,34088887230489),(1794,15101255815),(1795,1013431976714674336),(1796,16913375373),(1797,125908847075476),(1798,1031445275242569881),(1799,125908376821907),(1801,1946361878),(1804,69823015346224),(1805,1153060608667254995),(1806,1153060607123661005),(1807,572004985123282969),(1808,138554371571901),(1809,136904701313193),(1810,68726725247029),(1811,127008022667411),(1812,936862535101046920),(1813,9187519006129790566568),(1814,1044961021927227590),(1815,1044962121103302792),(1816,53330475188253),(1817,7933032305682778628231),(1818,125908847091925),(1819,122060489285782),(1820,34088417493021),(1821,70126220762173494038659208),(1822,828750302635278471),(1823,828762947488784519),(1824,1148518522240155798),(1825,7305658333200229924999),(1826,85768417222709),(1827,9445872513898734010525),(1829,1139534415078768836),(1830,136904567095465),(1831,7859141737249454194841),(1832,1013411081497002132),(1833,887310291930628229),(1834,7932928714642126086279),(1835,1013430876397371487),(1836,136904567087257),(1837,1139548160517439581),(1838,828755250907390102),(1839,1013411081497002119),(1840,1153061707239112815),(1841,88520954478620),(1842,846777347407683732),(1843,1031424932129874068),(1844,959381083127947397),(1845,8744801651410431770822),(1846,423386197419933718),(1848,139654017433777),(1850,382838957232398341),(1851,71335183677961894102401192),(1852,727940178971584252433408524294),(1853,1040457421293019305),(1855,563003285440069692),(1856,959366236768223379),(1857,77078245408419437501218966),(1858,15101280465),(1859,9445881522748464226476),(1860,127008694263955),(1861,9445872513898734149806),(1863,6789122479188201341073),(1865,8560068465856640852101),(1866,968365187470794793),(1867,999917328065290393),(1868,16040902799),(1869,9408830384972439847069),(1870,1121496923267866760),(1871,572010484828921878),(1873,9408852905718818726041),(1874,68723637747741),(1875,68723637723161),(1877,828762948495523990),(1878,855785096552431751),(1879,22542136057873),(1880,950360688592978068),(1881,9335097462319832539309),(1882,1116994424628510761),(1883,125908511531156),(1884,4095636590559383044100),(1885,1130525566690705558),(1886,77077802650529023699435670),(1887,572025879535558743),(1888,88520953921552),(1890,1031445275242807444),(1891,1044962122310951047),(1892,116011832631383),(1893,1067480668794552456),(1894,8560320698774472654984),(1895,8560320698774741164228),(1898,824256600089084054),(1900,1139547610023387289),(1901,1130524467044843668),(1902,1153061707440685216),(1903,761196308224721044),(1905,105181121517887267174752284),(1906,572010485164728345),(1907,4685909891720273322016),(1908,860291444757594268),(1909,114905475432480),(1911,68725584339004),(1912,76775312972715938335236246),(1913,544996034964398118),(1914,544992186538844167),(1915,544994935452770340),(1916,34087612129297),(1917,436900846605934617),(1918,1837521980522930254),(1919,4464575992129231691817),(1920,633901773084911518938060529812),(1921,76472675441732034132869265),(1922,55528894382085),(1923,3837386660635610390535),(1924,1148557009174143198),(1925,1126026365982359730),(1926,2990417),(1927,1153060606586691772),(1928,140754199961781),(1929,47833453633555),(1930,33539064520742),(1931,47832447000584),(1932,53329065615377),(1933,423386199231766547),(1934,118207768879236),(1935,954862087519248519),(1936,837766849014079633),(1937,91812912316438),(1938,30225285519868054475153412),(1939,6789226075724599992467),(1940,4685756745689214271492),(1941,563017029335531597),(1943,722988418703555085364703068164),(1944,7932928713543084351635),(1945,9408884439712303276198),(1946,9482775003198496850098),(1947,34088014839825),(1948,7010555477762455486575),(1949,110016824845891428028088388),(1950,110016824845891427021455428),(1951,9445881507354093674656),(1952,32988368936977),(1953,69826371084375),(1954,3763487110841554223108),(1955,38386900045993434027507756),(1956,4027015221),(1957,123709689569425),(1958,140204712927415),(1959,1022438075987951764),(1960,136904567087273),(1961,1044952224826982533),(1962,83019436843090),(1963,30829305680793252013326340),(1964,9445872500153764806813),(1965,191870819483724),(1966,307037240588872628475169177628),(1967,130857387729111),(1968,16322195845417701916852228),(1969,9445872513899338244253),(1970,1071983720276615337),(1971,9187550532426694041783),(1972,9445881522747860566197),(1973,32988905676805),(1975,1475820599486753849348),(1976,30224768984008543076139012),(1977,17531416839961858464342022),(1980,1040432131183337622),(1981,1819487238497837088),(1982,4058752127205888016406),(1983,122060220588179),(1984,55528894382121),(1985,959382183109771397),(1986,92918531563654),(1987,12684009508),(1989,824258249356419222),(1990,29017651170518961356374044),(1991,103915929854108),(1992,846777347407683748),(1993,8560329705974398263431),(1994,1783478785128718412),(1995,9187334333253415149718),(1996,139104932913377),(1997,9408965508355497320620),(1998,120960574496901),(1999,990909029970133125),(2000,959367338091946117),(2001,391847256133115929),(2002,3763541157889266212870),(2003,7932928714643804045465),(2004,828750302635253896),(2005,463904850171043881),(2006,8818399452329718177942),(2007,4464575966839121977352),(2008,7859141725702904152197),(2009,959366237774938265),(2010,1071984270166507591),(2011,391843405828792327),(2012,423386199232012307),(2013,7933059319581075726472),(2014,7932928714642595979400),(2015,76774980796214072717869191),(2016,108312298430598),(2017,572010482681380889),(2018,572010484829044758),(2019,5792966772360890876038),(2020,14631403599),(2021,28715308994614063085436932),(2022,1013411083510292616),(2023,75564874335436931207626909),(2024,855785096552431769),(2025,472933491916029989),(2026,1044949475913965713),(2027,855785096552554662),(2028,4685941425714160394281),(2029,468429893160902701),(2030,224854221955118),(2031,29319882602901320837275694),(2032,8560104494653659881605),(2033,31131795439656287464644612),(2034,38386973868998523199995908),(2035,436900846203306001),(2036,626467786025566774630070681732),(2038,53330475089945),(2040,68726725238869),(2041,122060220711065),(2043,574473094822445782560559775880),(2044,69827377856572),(2045,572017632325853239),(2046,2576175538225075449395465706487852),(2047,11073454133),(2048,572010485164728400),(2049,1040455223410622617),(2050,454896551270432809),(2051,14160724053),(2052,34088820334630),(2053,572024229798355023),(2054,2109625644049131898388847865774084),(2055,1139511323186667673),(2056,1044961022799421573),(2057,8560329705973257265287),(2058,4464575992130506661895),(2059,8523726907),(2060,125355600846953),(2061,1842033274382549031),(2062,14942047364883322912774),(2063,1842020078028251140),(2064,855784546662424726),(2065,13221158997),(2066,77078319285482021759746238),(2067,423386199433338905),(2068,77077581330138582339649705),(2070,30829748429675369062522886),(2071,12818284576),(2072,127008962322565),(2073,122060220833975),(2074,77078319276469324007325886),(2075,222109872152620),(2076,34088887230481),(2077,563017029469773901),(2078,7268845915344198598789),(2079,77078245408419437031456918),(2080,1062975419496824969),(2081,91813382119446),(2083,238713322386726929),(2084,554003234286264358),(2085,240189082819664412155060797484),(2086,14647106637931078631428),(2087,2287666511357753499685),(2088,468430992672546863),(2089,7859141721854412128389),(2090,2213848007116476194855),(2091,7748456756011550802067),(2092,53330475032593),(2093,53332018634781),(2094,47831507476487),(2095,1071984270166843558),(2096,79171347095577),(2097,631418941572030871145016434838),(2098,1819524072674402333),(2099,30226281806182569916547076),(2100,30225949706245196432637956),(2101,53803323994527483543601180),(2104,55529364168745),(2106,572025878461669447),(2107,69823015346208),(2108,68727664844845),(2109,3557064723),(2110,1008892084880678937),(2111,71335183677961894102442152),(2114,38387896242240906133602348),(2116,68726725247027),(2117,140754198904856),(2118,71635791567149200395419796),(2120,16980598910),(2122,1153045214430625949),(2124,62870489056614781230874760),(2126,1148518522441482390),(2128,1035897736974999593),(2129,9408884439714383716527),(2130,38385719332762881353916422),(2131,450407797197316118),(2132,4685936904520669257750),(2133,2576014589999930154452790685089798),(2135,1139536613564719249),(2136,270245118056177705),(2137,14905541200598582689821),(2139,6641395388264651079732),(2140,55528894308381),(2141,3800484171886811750438),(2142,855784546662293654),(2143,9408979013657022922905),(2144,1139511872942481555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163443d81e31725 0x1c8c250855d0b46 0xf044d686f51302 0x2a8a4d6c251113a) (w 0x1c4c37a8835164a 0x78c43d85a30e46 0x1b1c0ff8bc317e2 0x26b41988335061a)) (q (w 0x359244ec251113a 0xc0c7bc828700e6 0x77c43d884b07ae 0x7fc5e18bf103c6) (w 0xec41988335061a 0x1ce4518251113a 0x2f0a44ecfff17e1 0x1c924d6c3c11612))) (q (q (w 0x7fc14382b7122e 0x24ac19990290d5e 0x94418686d30646 0x2a8e1288e410dea) (w 0x230c55183b11139 0x52c0a8810d00aa 0x2a8a592c25103c6 0x52c0a8810d00aa)) (q (w 0x9bc3698b7c9727 0x168c1288e411546 0x3ec420426f90f6 0x77c425826f1aca) (w 0x21ec2d18b9303a6 0x3ccc36389d884df 0xec41eb83311bde 0x2c9445e887b04de)))) (q (q (q (w 0x1bd41288027135a 0x185410f8afe84df 0x1d6413788a29083 0x34444580730db2) (w 0x198c4958ad480e7 0x244c39883e90d46 0x9be2db82bf0d7e 0xafe2ca859d10ed)) (q (w 0x1c940e086cb08e5 0x8bc15d82bd0352 0x2ed420c82f1050e 0x9441b88ef107d2) (w 0x132452a422f83da 0x24ac199883503fe 0x11ce128830d0da6 0xafc461822f1101))) (q (q (w 0x22741d8805508e6 0x9c0a58151021a 0x2c3a117c251135a 0xaec39280c30d96) (w 0xc141288287057a 0x3de4428817f0102 0x26b415f825106e2 0x3e1235fc02704a2)) (q (w 0x1b4c192847316fa 0x1afc1eb888088e7 0x11cc12889ad1ef2 0xa1c0b88f208d7f) (w 0xc64044802b0352 0x21dc423800f1d26 0x3d2c25280ba8353 0x1c940bc81b70d3e))))) (q (q (q (q (w 0xa1a0bcc6f9075e 0xa74181809d1ae6 0x2ed441f8e9302f2 0x4ec128800f1082) (w 0x85c71d4179826a 0x4d4007836102fe 0x5e40d441b78276 0x4d409d82bf04a2)) (q (w 0xe47a24179836e 0xc4c49c85310962 0x5e41d883310d8e 0x53402a800f0022) (w 0x1afc086813b026a 0x9444d6863f004e 0x3247b2417988e6 0x74c0ef81788193))) (q (q (w 0x3444518f4d045e 0x7b416f407380e6 0x1f2c3c341798112 0x6de20687868353) (w 0x444346422f87e6 0xcc4782840d0296 0xed41e287ac85bf 0x1cc33d80d08607)) (q (w 0x34600a862680e7 0x1bd43a785d517d5 0x1ce03988b28633 0xebe07d89a5001d) (w 0xda2039c07310d1 0x1a8c1f486650da6 0x14cc4bd8913087a 0x3ed460a44738a5e)))) (q (q (q (w 0x410c08b89310d46 0x103448d4627822e 0xc3c1ab814b0d1b 0xafc18c46bf822e) (w 0x45c5718e13113e 0x1afc4538835804e 0xfc433d86269117 0x40b2313c0731116)) (q (w 0xb3c7db82a70722 0x3e8c1ac8f171236 0xe4608b830f1332 0x2a147368bf712f5) (w 0x266461183909117 0x24ca495c117061e 0x229c498c4e91cae 0x384c41a889f057e))) (q (q (w 0x45c0a581d315c6 0x222402f8843004e 0x18fc3138f171256 0x3a4581407380e6) (w 0xcd4150841a857f 0x45c4454627877e 0x1cc43448358b6e 0x16dc4898ad080e7)) (q (w 0xd6401f85329087 0x168c72348898236 0x16547058b309117 0x10ce2198480913f) (w 0x105a495c25104dd 0x16475c493383c6 0x26b60a7853312f6 0x31623d5c1150f55)))))) (q (q (q (q (q (w 0x14bc4bd84b309ea 0x25ee2db8533152e 0x168c37b84fd1579 0x295608b8e9e93b3) (w 0x11c428f84511035 0x3a40dc67708de 0x8c36884ff16fa 0x19dc40d851f0a4a)) (q (w 0x2a1626184809037 0x106c20b83ed18d5 0x221c7a6887a9547 0x165418c4ad190ea) (w 0x148e213852295ab 0x2ea53acacb14e9 0x14ba581c0290046 0x2c962dd8b0f89ea))) (q (q (w 0x3c0a5c9c4f71f71 0x8cc5284bc383d6 0x15c44d14beb87ee 0x2cec852841497e3) (w 0x2d9e5b3852c97ef 0x105c0ed89db10a1 0x4bc12d837107d2 0xf04198830d001e)) (q (w 0x39407a80f11102 0x2e7c44a4c1980e6 0x308e0e981fb1792 0xd461bc812506a1) (w 0x199424084cf00a5 0x109c036812f04b6 0x1b4427e881f08a2 0x1cc60c8bb91a7a)))) (q (q (q (w 0x2d9c39b4c1991ba 0x30644514b679226 0x32c604c80ba9833 0x22ca051c67b0145) (w 0x344e4408cbf9bd6 0x3d40ad80a3001d 0x28e1c4807301ca 0x28c03981f11dbd)) (q (w 0x3a051cc190712 0x394407280f51cbe 0x2532051c0730146 0x207c4a6c0e501ea) (w 0x12545424c1980e6 0x1cc0948c18892b 0x46c61e40a38146 0x28e05188dc950b))) (q (q (w 0x28a597cb2f2009 0x9c46180a38c1e 0x3c42d18f009833 0x34ae1879004987b) (w 0x34de2c684fd0a39 0x354e187823906b1 0xcc26b9c1171b15 0x45c6a94d7f9272)) (q (w 0x71c50f81ce9b1b 0x21d238ac09d0e2a 0x1a542404a1f8782 0x1bd42038e8a9b43) (w 0x32dc5b190049b63 0x3c8c3304b63861e 0x2a7c24e8524996f 0x393a6dac6f5128a))))) (q (q (q (q (w 0xdd46ab8d3d005e 0x36d26dec0f7063a 0x19926fdc59501ee 0x115e359825908ae) (w 0x384608b8e131101 0x1d2270ac4dd0c05 0x385e7c78ee90d72 0x392a723c0cf0201)) (q (w 0x16544a04e498d9a 0x1c8c3168e489283 0x392a316c5951af6 0x16542198da11c36) (w 0x18b631687c89af7 0x6647748f8f15d9 0x386e2ca898d1076 0x3dca724c5d10c15))) (q (q (w 0x395e3638e51841a 0x106272fc3031ef5 0x39be72f83ef05e6 0x39ce60487e52165) (w 0x106a73ec065001d 0x13fc6a24e8b8606 0x2cba746c51f02be 0x1c8c4a283b10d0e)) (q (w 0x3a32597c6f5040e 0x3e744a78e8d9f3a 0x355e7ce8d569d23 0x3a4e42b80f71d21) (w 0x99e64082671de5 0x416420d90510605 0x7743f28c5905fe 0x121424486229d43)))) (q (q (q (w 0x3a8633786111d42 0x192c16984b31969 0x1cdc5678355148a 0x3a7c1f8811b1226) (w 0x3c4748411b8b6e 0x3aa642c8871196b 0x268c75cc3c51e81 0x215a761cee718b2)) (q (w 0x21ce43988751aae 0x325442d89931d21 0x168c748487390e6 0x219443e8e9181e2) (w 0x3b460e981e303ba 0x3b4e0f480f11d19 0x17bc2438c091d85 0x4072604c5b7193a))) (q (q (w 0x31ac7454ec38e56 0x405408a89ac9d17 0x3a2c76180050002 0x14ac0a54005993a) (w 0xfd485549ad92be 0x3a2e1878a851726 0xcbc5428c991249 0x24961878b931d16)) (q (w 0x11a2745c6b50e91 0x30cc03f84ed1b32 0x239c83888a29b33 0x366276bc8951d87) (w 0x3b8620d8b9f09a6 0x27405e805502a1 0x129424e8ee110d2 0x28dc37a8945153e))))))) (q (q (q (q (q (q (w 0x134c44a8b9f11f6 0x3b5c20d82f10bde 0x99c47740bd8762 0x1d241e886870d46) (w 0x239c47d8a37128a 0x3b5c05e85af112a 0xec420d841707d2 0x228c59788fa817b)) (q (w 0x3a4a133d01911ce 0x7747548267192a 0x2f605e81d303c6 0x23ec2408e8b146d) (w 0xfa42d788951d86 0x99e1d884170bda 0x167c13381dd1101 0x2f42ae85a30b1a))) (q (q (w 0x99e64a8880817b 0x3b9c44a8ec31ce6 0x16dc64e85ef090e 0x21647488870894b) (w 0x12940ee81e303a6 0x41c464a88a2965f 0x3b42745c8e71102 0x74c013887320e2)) (q (w 0x2cba439c1dd03c6 0x2f425281dd1d16 0x5b40c240bd8762 0xc0c4d1878b0916) (w 0x105c60082f3076a 0x22cc3a383e90832 0x12a42d785b1162e 0x17b42f88881053e)))) (q (q (q (w 0x168c2c6869f0902 0x260439184a10aba 0x61644a88fb0dea 0x7744348c3d1101) (w 0x6160c281d303c6 0x40c73982671145 0x1574773901911ce 0x22542f685ef090e)) (q (w 0x99e0c285b7193a 0x1cd44c5840d10e5 0x12962db87230dce 0x4340958e9f10e9) (w 0x134c03f802502be 0x245c2f58857013e 0x12942ae85a30116 0x74c0f181dd03ca))) (q (q (w 0x22540c285b704ce 0x73205ec703017a 0xacc1834185813e 0x12960f78d2e84cf) (w 0x3d5234fc07f08e1 0x115c240487389da 0x2224083832e88af 0x41e1478b93061e)) (q (w 0x41c444c7bd1165 0x1a5420d82f9082e 0x38344514107928a 0xec405e8107165f) (w 0x2e1c4774107912a 0x41e6a781069727 0x300637a8db10e8d 0x228c51b86b51ab1))))) (q (q (q (q (w 0x16342cf84811a26 0x16bc58b8c010b46 0x363a083c8fb020e 0x271c7b188a30f7a) (w 0x1ef637a81dd1102 0x45c7368c450835 0x22544a286951112 0x23ec3de810710d2)) (q (w 0x1ef46a780bd0762 0x222605e83b111f6 0x228c0398d8d11dd 0x8e47be494590d2) (w 0x23bc3518b87138f 0x28dc20383d10e92 0x2c5c4598117128a 0x41c43488890b5e))) (q (q (w 0xec405e88fb0f7a 0x3b9c63f4107912a 0x105c2f78487206e 0x16dc20d82f905fe) (w 0x2ea1e8c8950762 0x179426085491cfa 0x2c6c0e38173032a 0x22cc09586e502fe)) (q (w 0x27b4451809d124a 0x21442d18c9507be 0x7740f288691102 0x16dc1e881d303c6) (w 0x149c44a81070e52 0x1292083c3b1017a 0xf461788b9f013e 0xf445e48f691145)))) (q (q (q (w 0xf46269888103ba 0x22cc1e88d7310d1 0x17c42f685af162e 0x12042ae8697112a) (w 0x7744c086950b1a 0x1bd439185a31102 0x3b4c44043d191f6 0x121c64e812b1ce6)) (q (w 0x17bc77385ed0aba 0x16dc373898b1166 0x32541c78ba687bf 0x30244bd8881021a) (w 0x262c45983df10d2 0x17bc2ae87230dce 0x1b6463a85ed090e 0x41c1e885b7112a))) (q (q (w 0x3a4444040bd817a 0x74c0f181dd10d2 0x7a465a40bd817a 0x2f446e41078b46) (w 0x3dc1ba8182817b 0x106c8328fec8307 0x3f413943d183ba 0x3d6c2c142738b46)) (q (w 0x12966ff8ef687bf 0x160e28f88731d19 0x275a2f2d01f0295 0x78462c47bd81fa) (w 0x7861ef85ed0bd6 0x1ef2439cee70bdd 0x13b44b047bd8b46 0x397a444c4ab0a5a)))))) (q (q (q (q (q (w 0x355c82c88b307de 0x17bc24387e518b2 0x7742f685630aba 0x228c44490b91146) (w 0x15742f788952172 0x160a444c1dd0bda 0x168c0f4888101e2 0x228a2c1c8891102)) (q (w 0x1f9473788898ef2 0x24960ee85f10ae2 0x2824542810d0699 0x188c75086c50d86) (w 0x135c244848510a2 0x222473787e10fca 0x19bc85c81dd1342 0x9c85c8759124a))) (q (q (w 0x22542f380bd0db2 0xd362c185b10b6a 0xd342c1c1071101 0x17962f28478869b) (w 0x1f644128c891e79 0x12ac2968533203e 0x251608689da924b 0x21a463c89250bc9)) (q (w 0x17bc2b184870cde 0x77401387030bda 0x179663c85e4924b 0x16c42da81dd10d2) (w 0x2514459497b924a 0x3fc6b98e13001e 0x7fc51b8c5f01d6 0x23bc42886291bde)))) (q (q (q (w 0x228c26b8489090a 0x42e42f88ea110d2 0x16d42d8897b0ae2 0x1d6437a89250b5e) (w 0x179c05e86d903ba 0x24961a688950cde 0x25162f68b2d0bd5 0x17c424484850c51)) (q (w 0xec425288ee8c53 0xcac103907100e6 0x7fc5cf8bec894b 0xc7462f81eb06e2) (w 0x228c07e83dd04e6 0x45c4598405094a 0x78427a852f021a 0x9c381888110d2))) (q (q (w 0x2254492834d0cde 0x2f436c87590dea 0x1ef403941e18bce 0x257c42888ef03d6) (w 0x17bc25584af09aa 0x9ce440886903c6 0x78424381e310d1 0xd3444a866f04e6)) (q (w 0x78c2f241e1924a 0x16d444a834d10d2 0x228a0f0c1e10b62 0x9ce0ff820718da) (w 0x78c1398c930c51 0x24940f0888110d2 0x225436c866f069a 0x9ce2db887283c3))))) (q (q (q (q (w 0xd361e282f90835 0x3fa20f0c1e111cd 0x12962168e0d1f3a 0x52a314c67308e1) (w 0x3c429245298a52 0x18d438b84a490e7 0x199c477842d0c2a 0x25ee2728ce8924b)) (q (w 0x194a4c0c4e51b31 0x31ac356831120aa 0x20ac1e08bc905e6 0x28ec09581ce93af) (w 0x7bc73787791166 0x120442887e5013e 0x158c2f64779912a 0x35142344a3b8b62))) (q (q (w 0x35d4276852d087a 0x17bc2ae84d31f3a 0x2a16707842d0bda 0x2f2431382f31061) (w 0x228c01983c1162f 0x383c7ce8e0d001e 0x39bc5e48888965b 0x22543bc87e505fe)) (q (w 0x282476485208ef3 0x7bc04f802508d2 0x1de426b885100fe 0x167c2f8848109a6) (w 0x28ec44a8b2d0aba 0x16dc2d7842d1a6e 0x1d640f08a850b6a 0x1de62f380bd0db2)))) (q (q (q (w 0x3c68783891a91 0x369c0788673107e 0x3e746ba8e0d0a4a 0x2a167608e0f085a) (w 0x2a5a3bcc7790b05 0x2a5e23c8c59203e 0x3ac07f8aab11dd 0x3b1464388a31166)) (q (w 0x1b0c4ac810d022e 0x14b4299885109da 0x31e454b84ab09aa 0x17bc51d889510d2) (w 0x7842f6855d090e 0x14ac7094a978ef2 0x8c484e4aab90d2 0x1a8c4eb86531146))) (q (q (w 0x4540888ad70ed6 0x2b4c29888b3021a 0x16dc2d785291556 0x31e436c87590dea) (w 0x2f43bc889510d2 0x14a654b85b50bce 0xa7438b84fd0129 0x366c11186350902)) (q (w 0x159c33980731bde 0x120c29488ef0c2a 0x225443486f50bca 0x16bc2da842d0eb2) (w 0x179c05e86d9152e 0x25651d877903c2 0x214427690af1d35 0x12a425584d50a5a)))))))) (q (q (q (q (q (q (q (w 0xec45cf841a8a53 0x129c6d7808f0bcb 0x283c24084330d2a 0x14bc08b88b31822) (w 0x14a47ae853f09ea 0x1d6444088690dea 0x1b640138703112a 0x1de40f085e7017a)) (q (w 0x17b42ae8487012a 0x1362219c5ef09a6 0xf7c3f885f11e32 0x283c60845298f72) (w 0x12040a581171166 0x168c4ec85290906 0x1d6444088690dea 0x179c36c80270e06))) (q (q (w 0x22542d885b50b5e 0x2f43bc80950866 0x120204ac1e10bce 0x2a1469b85e31302) (w 0x1bd436c883f085a 0x14a60788e0a8867 0x1d640f281dd0866 0x2542f380bd0db2)) (q (w 0x283c183443383c2 0x1fc06080bb056a 0x245c045809f09be 0x1c0c3ac86f50866) (w 0x74c2f380bd0db2 0x22e04a81e503ba 0x13f415aca0f0901 0x1bd42d18ec51786)))) (q (q (q (w 0x4ec4b64433a15e 0x10347d5885d04aa 0x2cec01982c71062 0x246c2068faa8a7f) (w 0x219c29f8c1110ba 0x3c039885b071e 0x10cc07d80fd01d2 0x20f42d187590dea)) (q (w 0x1b64045885910ae 0x78c0f085e7017a 0x22e04a81e503ba 0x1bd444085a31509) (w 0x179c05e86d90eb2 0x16bc0f281dd03c2 0x78c43480950116 0xdd452e408b812a))) (q (q (w 0x2f45c38924812b 0x10ce04581e10bce 0x289436b83391d89 0x292431a8d9b0e2e) (w 0x1bd430a856700e6 0x2e1c3ac88ef085a 0x179c05e86d90866 0x22e045866703c2)) (q (w 0x26220c0c1811235 0x3a4443a41e186fe 0xde40958e5c8673 0xce60e981dd0672) (w 0x78645189a103c1 0x10ce48d83c10b05 0xdfc5eb812902c5 0xfe445189a11f3a))))) (q (q (q (q (w 0x22c013853f828a 0x10ce21985ed0aba 0x3e745eb812f02c5 0x22cc1fc88a31342) (w 0x4be13289bb028a 0x3e7407889f502c5 0x22cc1fc888106f2 0x194e2f6855d028a)) (q (w 0xb2c4778ca10f0d 0x4ac38284171afe 0xde47ce83c11792 0x194c47388b3025e) (w 0x9c2f6855d0866 0x7742c1412f8116 0x1c9a097c12f0867 0xbc420d46538eb2))) (q (q (w 0x10b434084708e0b 0x134c1fcc14507f2 0x1ee604585ef0ef3 0x17aa3f8c1dd025e) (w 0x33a23bcc55d0ef2 0x10b41fc84e51a6e 0x1de40f28529107e 0x4bc04587f10f72)) (q (w 0x2c844a68164825f 0x4132294c1d30106 0x14ac65b41198232 0x137c7174779887a) (w 0x1fc63688a488f73 0xfbc1f582a10f5d 0x15c420b832f08f2 0x160c1878bc90782)))) (q (q (q (w 0x17c409785b10b6a 0x1e9426b8dc690b3 0xfbc1f582a105fa 0x2f241e08417065e) (w 0x99442c8583061e 0x4bc2d885b50116 0x167c15a48598866 0x1bd429f81e10b1a)) (q (w 0x23ec42c808b004e 0x25920f0c12f0b6e 0xf0445983790256 0x14fe04581e10b06) (w 0x266c00784051361 0x2f3a42cc0f501ca 0x10bc44d8b7f0daa 0x21640b1894f0256))) (q (q (w 0xce429f89bb0106 0x7840458265004e 0x105c1f489b08673 0x3944cf83c1001e) (w 0x14a40b1888701ea 0x20c1bc812b020e 0x16dc0f083391172 0x4be0458027025e)) (q (w 0x2ec0e681931785 0x4bc43441e1966e 0x11aa294cba50673 0x28da29fc681085a) (w 0xc741b983db1a42 0x226e28689aa90b3 0x22ca319c3730c65 0x16c4c149258a52)))))) (q (q (q (q (q (w 0x10fc51d815118b2 0x25960378f84929b 0x13d44ac8c871eb9 0x83c06849598d86) (w 0x322479d40d182a2 0x3443b787d9104a 0x259429f47d98c22 0x253444088e71636)) (q (w 0x22cc08684d3087a 0x52c08a81110fb2 0x17bc243808b0a52 0x14b438180270672) (w 0x121c013870312b2 0xf4229fc5ed0bde 0x28ec60487e518aa 0x32421e8c273090e))) (q (q (w 0x30843fa8fdb1e82 0x228a3ecc6c90f4e 0x4bc03988ef0a7e 0x4c409861a8a7f) (w 0x52c0a8852b203e 0x3e5423c879d0a57 0x14aa30dc5b10b6a 0x3234473452b8f46)) (q (w 0x276424086b51822 0x1244459888115ae 0x186c2418571091a 0x14a404582650aba) (w 0x1bd419c853f0b5e 0x2ac00987b48ae3 0x189c1658313022a 0xcd4198814b02a2)))) (q (q (q (w 0x186e5e483c11266 0x782295c52b08f1 0x168c04081eb1d32 0x2204428840515ae) (w 0x186c29584d71166 0x9942b885f109a6 0x4bc03985290116 0x14fc2d885b50b5e)) (q (w 0x16dc47d86f50672 0x1cc47788a30a7e 0x1014810412f825e 0x4bc0a5810d1166) (w 0x78619c808b0a52 0xfcc32287d9115d 0x278c7a189d10a5a 0x3f41ee84f50a86))) (q (q (w 0x32741e888751eba 0x17bc29488b904e6 0x4442f6855d090e 0x4bc19581e10296) (w 0xce438180270116 0xec41cc893287a3 0x2e5c1a7439986e6 0xdcc1cc8aa1042a)) (q (w 0x4341e885e70db2 0x7842f6814b0aba 0xd3e09783390116 0x188c0ff841d139d) (w 0x184439286871dee 0x14ae3408a2287a3 0x2a8410a8a9b0df9 0x14fe1b9831d10b2))))) (q (q (q (q (w 0x854007817f0a19 0x150e7328aa101d6 0xdcc7d08d650732 0xd3c2db81e11172) (w 0x4bc19c85290116 0x23d45d3872283c3 0x52c08682a90732 0x17b42ae853f0eb2)) (q (w 0x78419c85e70db2 0x22c097892506e6 0x23d46b282a8869f 0x3e841a785b70a7e) (w 0x4bc19c808b124a 0x4be19c81e303c2 0x383c21682b908d9 0x344a0f0c8410106))) (q (q (w 0xce643488a3020e 0x13d47a186411489 0xce45d288b2869f 0x198c2288d4a8673) (w 0x9347f0828b05c2 0xdfc041898902c6 0x24b4434439981ee 0x199c04584c50732)) (q (w 0x2e944344529825e 0x22cc294808b1472 0x1fc461943398672 0x34dc23684bf0902) (w 0x14a6216808307f2 0x14fe33384c510d2 0x78c43484330671 0x3e1c39243398672)))) (q (q (q (w 0x4547b844338d96 0x52c31383350626 0x3d3a2b8c3c10662 0x15c444085a301f6) (w 0x994008821f0a56 0x10b417a88a317a6 0x78c3338339098a 0x186e045812f0a7e)) (q (w 0x15c4311cf6b02a1 0xc3419945718782 0x2c546b183708c83 0x1c8a322c6f507fa) (w 0x78c44e83b11746 0x19143ac8a9b0f6b 0x14ac0ff82790c82 0x168c30d85e70db2))) (q (q (w 0x228c0f185711102 0x199c19c842d05ea 0x22c1328bd30a7e 0x190609784c50d2e) (w 0x93c1b88581050d 0x544007810d00aa 0x18ac7a780e90296 0x9243da45818da6)) (q (w 0x1b640c4875913da 0x160432086970bce 0x2f4c2b888810b46 0x228c0f1861b04ca) (w 0xce429f842d05ea 0x22c09784c50cce 0x22c29f81e31536 0x7fc2194189825e))))))) (q (q (q (q (q (q (w 0x168c0c486350c7a 0x228c0f185711102 0x2f4c29f842d05ea 0x199c0458265098a) (w 0x23ea0c4c339025e 0x3c10b82b11256 0xe640418bc71c76 0x199c045837906a2)) (q (w 0xbd609781890672 0x3e4414282dd146d 0xc741b487c506e6 0x199c17a807306e6) (w 0xce40c48251025e 0x87403942f58116 0xbd40f0c56703c2 0x22c09786670312))) (q (q (w 0x31ac395876a8117 0x75c20b841b07da 0x7fc3668b72825f 0x184436c8c5f07a2) (w 0xbd63b583028313 0x37ec2098e1b0c19 0x165437a874f1b6a 0xd4627e8abe8673)) (q (w 0x26821ccc08b11b9 0x9c47388690206 0xe642ca8b871662 0x21cc4404433912a) (w 0x228c52b90b9083a 0x23ec7ec88b31b7a 0x16545c388e710d2 0x160674284708a7f)))) (q (q (q (w 0x9dc20e80551a6e 0x14fa30dc20714ae 0xe6444a84330e9e 0x11c402384668867) (w 0x138c213800f0a7f 0x228c3cf80eb01fe 0x165447381031bd2 0x123c05441039662)) (q (w 0x186c64082f31d86 0x1c0c19582071dfe 0xe6436c8685112a 0x2202054c8e7170e) (w 0x6243b283b1025e 0x40540a285950db2 0x26b20c4cb8711ce 0x31d400284190e5e))) (q (q (w 0x62407e888103ae 0x6265c388e70412 0x22042d781d70009 0x13a40f987bd0c0a) (w 0x228c0c48b9f05e6 0x165447388fb0152 0x1a1421981030e9e 0xe645c388950db2)) (q (w 0x2a66f48480800b 0x10b469b871f0d2a 0x142ca8d750d9a 0x103c56741038732) (w 0x16bc596833117ee 0x3a141e08c230c0a 0x21cc00788810066 0x21a44d088fb1f3a))))) (q (q (q (q (w 0x382c6ba84ff085a 0x16542168d37004e 0x82609d83708313 0x3c200840f84aa) (w 0x4ba219cb111822 0x31e463a811105ea 0x10cc44081d71c26 0x417447d8fd91166)) (q (w 0x3c12a89e485eb 0x22e45888c111aca 0x186e27f86cd15a2 0x40c3a782f50311) (w 0x35d436686d509fe 0x22541cc8595000a 0x221a002c8ef170e 0x344a081c1071bd6))) (q (q (w 0x379c0868edf01e2 0x40e1a581f10206 0x40c45181f11f65 0x40e1cc80050672) (w 0x2a7c0f6847b1c2d 0x263441d88a50baa 0x41e2ca86f50e9e 0x22ca081c10310d1)) (q (w 0x1408188690636 0x42a460a41038732 0xbd608b83f10313 0x1cc422086c11ca1) (w 0xfcc1f68b9912be 0x14b477a8e568637 0x3dca19cc64b0a66 0x2e644af844118c6)))) (q (q (q (w 0x18ae1f983ed0e5e 0x3c4e680eb1311 0xdcc7d0850d1aca 0x3bd40888a328c83) (w 0x2b3c4f986a7041a 0x38e2322c737193a 0x3c14322472f83ae 0x8347944645959e)) (q (w 0x836297893909ee 0x834088876b0351 0xc6c19c86510882 0xfcc1f6861105ea) (w 0x8be11780d0841b 0x3d8218dc68d1259 0xce65cc895f0882 0x14ce08a84410a65))) (q (q (w 0x342346c4f71e35 0xc4c16f41b7836e 0xb7c0db833885bf 0x257c22082410f42) (w 0x6de30890511732 0x168c1ee80fd07a1 0xb7e18d81028483 0x424445182411c21)) (q (w 0x131408182df0637 0x6dc3248b8e85bf 0x5320dbc3e911f6 0xf465d48339806e) (w 0x6da220c1150882 0x99404588fb0dea 0xb7c08184c5000a 0x22cc42c88a2836f)))))) (q (q (q (q (q (w 0x229a324c595131a 0x6dc32488b90c82 0x141cc83e905be 0xb7e1d88786836f) (w 0xe64195810711f5 0x105c0eb8ad08c83 0x263408382410762 0x41e2ca84c50dea)) (q (w 0x75c20b83b10a85 0x3e8431988870483 0x41c45c88a706e6 0xe640db86410636) (w 0x131408180050116 0x14cc117410791ce 0x184417a862b041a 0x8360ef8850836f))) (q (q (w 0x1dac27b81110199 0x83c066c32d02d6 0x1e1c312878b0766 0xb7c6d786870352) (w 0x110439788810c22 0x10640ef8d3282d7 0x1e2c06641a998f6 0x105c1d987cb1796)) (q (w 0x21440ef80d10832 0x4ec25c817f00ce 0x2ed415f800f049e 0x22cc2ca861105be) (w 0x1cbc44081ed02d6 0xbd444081a90882 0x16bc39783990b2a 0x6dc32285bb0b7a)))) (q (q (q (w 0x3ac40f40cd84ca 0xdcc7d0850d001e 0xfa445988dd1146 0x2202068c2f50116) (w 0xdcc7d086330482 0x3440b5c8b31146 0x15c2066c2f5019a 0x33447340d183ae)) (q (w 0x40c2628107000a 0x40e3408528819b 0x14066808b10c6 0x1408180cc820f) (w 0x12040f68c0c8207 0x13fc5248acd0202 0x35d47058d370da2 0x40c2ca842d0d02))) (q (q (w 0xcac0668005020e 0x35d4368852a8353 0x216c117c21d036f 0x6a408385950206) (w 0x3cfa081c0cd000a 0x382c69b8d7b1c36 0xcac2ca874f085a 0x11c2083c0cd0732)) (q (w 0x34dc30d8e850502 0x10b43408d75036e 0x165404586bf020e 0x33430c80d10732) (w 0x41e00282650206 0x269436686d50865 0x165444088b31aea 0x99406881071c3e))))) (q (q (q (q (w 0x1406683990c32 0x1d3c3e640d18206 0x6dc10e892d114e 0x42da083c3990b2a) (w 0x22c3818107045e 0x399a083c3990b2a 0xfa47d083731136 0xbd40b588b31146)) (q (w 0x1406680d1020e 0x306a002c8ef0206 0x42fc05140cd9fb6 0x1403985950116) (w 0xfcc20a40a38732 0x1b4433d8ec681a3 0x1c945f183468207 0x207c22b8a36820f))) (q (q (w 0x1b4427e8427020e 0x5ae69e86cd0daa 0x165400280f712c2 0x2dc20d4c3990146) (w 0x22620dbc31d067a 0xc64443422f95aa 0x16540b58bb88483 0x82612d820882d7)) (q (w 0x77c41f89310481 0x45c4968e1303a6 0x26340db8a368483 0x23ea0dbc59516f6) (w 0x17c45981b70e9e 0x8bc56881d702a2 0xe6407e80050116 0x6de181812e8117)))) (q (q (q (w 0x27e443a89db107d 0x434088876b036e 0x5440a5805f00ba 0x6de82e80fd18ea) (w 0x27e443a89ff107d 0x22540db81d703be 0x5ac07e82410116 0x28c2ca800510d2)) (q (w 0x3f5a045c3990352 0x207a0b5c25106e6 0xa1a0d4cbb90206 0x2f6473889ef067e) (w 0x40c237866309ba 0x3c228825300de 0x19ec0d480eb01fe 0xe6400280a30116))) (q (q (w 0x28e38c8be88117 0x40e11384390c75 0x240c25287170179 0x1854216863500e6) (w 0x22c002867303c2 0x3a142288466817b 0x2ec469b80eb001e 0x2f411383990b2a)) (q (w 0x19cc31a81e10d2e 0x22c30a8567085a 0xf041974005800a 0xc043b487b08117) (w 0x7740f2883e817b 0x6de0ee8bc88353 0x1b546d7849d020d 0xf7461685250d9a))))))))) (q (q (q (q (q (q (q (q (w 0x352a083c5a301fa 0x281c0b3816100e2 0x1ae20f0c1ef1a92 0xb9c32d822f8992) (w 0x1d2436684b90a7a 0x173429a42418e8e 0x113433d866085bf 0x336c3a0866285eb)) (q (w 0xc6e03c90528633 0x333c185862f17c5 0xcb632a8baf1592 0x19721ccc9fb0a1d) (w 0x4c13844338cee 0x115e3438a948883 0x12962e485870c09 0x346c25686c30a59))) (q (q (w 0x1974028825c8a1b 0x1d3c67f45298cbe 0x1bdc6ba84128a57 0x6bc71b45438b12) (w 0x15c62c4860713ce 0x150e46284fd0a85 0x150c013857111a5 0x104a2a1c5890c06)) (q (w 0x150c37b85891b9e 0x230a209c5890c06 0x15c60138543800a 0x104c2b88e3711a1) (w 0x6be2c48607035e 0x15c40d789e711a1 0x76c82341af8826 0x1b1c189877a8827)))) (q (q (q (w 0x7560ea81508c37 0xdc2315c2eb0811 0x111c29a462f80a2 0x190682487328c67) (w 0xaee31b82bb1ced 0x3a319c5cb0c65 0x172c69a464599f2 0x14d436886648c93)) (q (w 0x19962e281ae8cab 0x254235fcbf30e3d 0xd42324c649180a 0xf3c48d43518b1e) (w 0x1cbe2e68c8e8e33 0x52c0a880351905 0x1bd43ac47319a4e 0xa1a393c7270e4a))) (q (q (w 0x1d0610f86390046 0x1d9630a86710cb9 0x5846a880791a95 0xf34858477b82ce) (w 0x1e2e2b084788f0f 0x143c01a801517c1 0x1e7e0a581510a2a 0x53c01b80390ca1)) (q (w 0xbdc62c414f9dea 0x1ed636a85348f43 0x22a23dec5af1215 0x42f23e2c8ab004e) (w 0x19c431c47cd8256 0x1fc63a88b448fb3 0x7fc36084570c79 0x115e1e183350662))))) (q (q (q (q (w 0x1fd601380051179 0x304a409c007111d 0x1d34576481f8bba 0x21664b185be9083) (w 0x381a42dc5cd1e11 0x133c75e459b8b36 0xe2244cc1cf0996 0x143a44dc1611dbe)) (q (w 0x132c0e4489d89e6 0x2d7a053c53b014e 0xfd45ef48a58b26 0x193c686864c87eb) (w 0x240e2cb8524914f 0x2cf432f8dd51699 0x125c30349258ce2 0x24c62c386069257))) (q (q (w 0x24e62bc8ab31671 0x3aba4a6c13f1c81 0x165c612495983be 0x259627486de92c7) (w 0x27824c0c13f0dc9 0x1d346074983825a 0x197417386ba9313 0x19dc67d499b8cc2)) (q (w 0x268604681a2933f 0x3c424d5c67d1469 0x28d24d6c31d1422 0x1d3c0d749b18cfe) (w 0x27367678a349377 0x3d429049cf88ce 0x275e4f5895693a3 0x276630890511a11)))) (q (q (q (w 0x32c24edc7511db9 0x112468049e180d2 0x2c1480249e58cee 0x27b60f28b2693cf) (w 0x1fba4f7c9411661 0xbc55649f38786 0x36942168da6805f 0x845d0802e93f7)) (q (w 0x133429d40f581ea 0x404c67d49ff8992 0x288e2298b3e9423 0x120251cc5870901) (w 0xa9420d4a8592a2 0xf3c19a42ad855a 0x2a7e27f8cf6952f 0x106a555c5971c15))) (q (q (w 0x38da556c3c903b6 0x18543ec4ad18b8a 0x274621789d08fb3 0x240256ac58f0a3d) (w 0xf0c1e088871be2 0x240e07889029623 0x288438a82db1c85 0x165c30247158132)) (q (w 0x13fc075851e9443 0x1e4314845a9637 0x17fc81e46298012 0x2f52593cd870a42) (w 0x35440b3851f0046 0x240e0fb85971206 0x2dfc2ff846502cd 0x17fc29244658a3e)))))) (q (q (q (q (q (w 0x2b147278d510c62 0x119436a84ff001e 0x3d47588b2688cb 0x151c2f840f588ca) (w 0x11fc2d444658ad6 0x19f4716454788f6 0x2c9e26084ea8c63 0x266c23d84c313c9)) (q (w 0x1b544bc4b2d8866 0x25e609983e906d6 0x57a598c0ed1b71 0x3841ce4b3781da) (w 0x137c7148548873b 0x10144c4454980f2 0x27fc0d8860a9313 0x17646348538967f))) (q (q (w 0x4fc27d8ded15fa 0x2d7e6288ce6968b 0x10625b8c0090201 0x181a2f4c7370bd2) (w 0xc9c06f4b738b9e 0x2e1e2a986d696f7 0x2e3e06780d30a6e 0x14925ccc13f0a79)) (q (w 0x7942f8446388c6 0x1f6e3ed874a9743 0x24725d1c0990391 0x247626184bf125e) (w 0x26aa5d3c4fb0a69 0x2ebe6d2842d0da2 0x119a5d8cab11a2d 0x2ed66f6842d18d2)))) (q (q (q (w 0x14f25dcc12d1411 0x19821b2c6d506ca 0x113430a867305ce 0x375a35bc6b70d76) (w 0x17342954bc789d2 0x2eb64ff8bac8a57 0x3e4a4c0c1eb1301 0x14e25e5c6150cea)) (q (w 0x4e41b64bcf88b2 0x3ec49d4bd5864a 0x2bf4067800e97af 0x4f45e74bd99bba) (w 0x5de0bb8bfa979f 0x2dc255ec58f1579 0x3f042ad4b71801a 0xfc44994be18a3a))) (q (q (w 0x2fa604c80be97c7 0x26ba5fbc6fb19d9 0x2f6627d8d8717b2 0x1aea5fdc3f120b1) (w 0x2d0c3fb4c0585d6 0x19d43fe4c09885e 0x117c3ec47fd8c2a 0x19f413e82810cc2)) (q (w 0x12ac286445f8c2a 0xe7c1598a628957 0x54400989988567 0x298e27289e08a1b) (w 0x108a253c805094d 0x20743474423802a 0x11d42bf468f8ed2 0x114412344758b0a))))) (q (q (q (q (w 0x161628289fc8aff 0x197a402c505144d 0xd0c1af83fd180a 0x1dc240ec31d0aae) (w 0x1dc618e834306c6 0x95c5a982eb06e1 0x13241cf881c944f 0xc7430a866106e2)) (q (w 0x140c27f86cd0532 0xd0a40ec0d901aa 0x2d4e18e839f06be 0x241c1ea833b1439) (w 0x1b3414c86150aae 0xf5606c850309fe 0xf545a9881d0cbd 0x19821eac61501aa))) (q (q (w 0xf5436b8a830726 0xa6414d8615063a 0x241c19f8a1c8727 0xea41c98771019e) (w 0x1b5c1d686f90746 0xc7430a829907aa 0x11fc6cd87008727 0x23742b98a6e875b)) (q (w 0x117430188fb1102 0x154c37d87551336 0x1b5c1d684810a9a 0x2b2407380d511f2) (w 0x127434382c1068e 0x88c75986390c6e 0xc7430a8257053a 0x1cfc60242578726)))) (q (q (q (w 0x33c06a83710dae 0x197c33084c9063a 0xd1a12bc61504ae 0xeb611186370582) (w 0xeb414e8135144d 0xc7430a839304ae 0x3c30a857e84af 0x95e30a901104ae)) (q (w 0x3c1138aff001d 0x91e22c82468727 0xeb611384370c75 0x2d2212bc67304ad) (w 0xc745c683751e4e 0x1c0423f86ba87ab 0x2234013888e886f 0x231401388d288b3))) (q (q (w 0x1c063a88f108aaf 0xb3425b85411451 0x124420a87350e66 0xf0c50686e9152a) (w 0x1cfe19189c08e6b 0x8a23b8c2ff1559 0x128451a481d8c52 0x1c441658bf8943b)) (q (w 0x2b94626841b082e 0x31e43d58a8e8e23 0x28a63608a12944f 0x1c3412284911405) (w 0x1c3c2a086e9141a 0x2ef448584b70dd2 0x280e5688f4a848b 0x2a663558c3b1531))))))) (q (q (q (q (q (q (w 0xf1c20a82a50e19 0x2bfe0f88e9c955b 0x10561f883c90829 0x7325a9c11706b5) (w 0x173c8194bf982e2 0x26ee2e389ba981f 0x25020bbc32702ed 0x1d4c31649418ea6)) (q (w 0x25960f989648c5b 0x24724f7c75313dd 0x13f455e491d8bba 0xcb63a6832c957b) (w 0x1b9244cc5e31131 0x185449246e583d6 0x279623d89e4924b 0x53a17ec7a105f9))) (q (q (w 0x40c4007414f8cd2 0x2ba2609cdfd0f43 0x143c246814d1b52 0x290260ac9dd09de) (w 0x305448680030962 0x408c22b4c2195d2 0x305222bc0190cce 0x409c5698779062e)) (q (w 0x228c12b88b3022e 0x23e433384ef08ae 0x2e4c30a8619004e 0x29b23bcc0192032) (w 0x7dc2cd843d0b5e 0x10744408a35139e 0x199c27789dd1672 0x2e4c30a802711f2)))) (q (q (q (w 0x643bc88692032 0x3b7c8118dbe8ef3 0x6433384ef1642 0x115c47c4a6d8ef2) (w 0x11b422888a3098a 0x3b44ee800f083a 0x199c0308a6d01c2 0x1de404180270032)) (q (w 0x220459988f880c3 0x1860f88061004e 0x308222bc02711f1 0x123430f861b022a) (w 0x3bbc19a833113ba 0x6443483c314fe 0x22ca30dc06108ae 0x131408681170552))) (q (q (w 0x15946ad814c8553 0x13bc4ee850f091a 0x12c4262863f08ae 0x228c1548ae9121a) (w 0x1de403088690c36 0x186485342a98032 0x2db452f461f8552 0x21c1b98e6707a6)) (q (w 0x220445188b3043a 0x1e82536c1170cce 0x29b430f47a1864a 0x1de422b80191666) (w 0x21a2154c2a90c36 0x35c2030c2a900c2 0x33d2154c58b0b92 0xa5c5c5438d871a))))) (q (q (q (q (w 0x187e1c0899c8c37 0x150637585410e1d 0x1bae2e6874f1801 0x23343bcc027117d) (w 0x18961508624933b 0x29b633984310c71 0x25d2574c131001d 0x14924bac6150ce6)) (q (w 0x298a50ec615143a 0x166c2404a63811e 0x2ce60ed8dca9643 0x3e921c0c3811c45) (w 0x8e411b8ad32076 0xf9c1ad85bd0b76 0x8de08b84ef07e2 0x2b4e01380051181))) (q (q (w 0x3d622a2c54510b1 0x233c56988f10ea6 0x17e40d781e696db 0x23c43a98e1d16da) (w 0x233c01388c115a6 0x23c42ce8753212a 0x2dca0d7c8cf15a6 0x79e3a9859d03da)) (q (w 0x1bca2fcc5cf035d 0x6bc2ce81ed148e 0x172c2e284808de7 0x166a0d7c1af0de6) (w 0x6be0d785f903da 0x33d22e2c4b120e9 0x1b82257c4af095a 0x172449845f98706)))) (q (q (q (w 0x1bce60788b68dc3 0x1202498c12d02c9 0x17c13a4b6d897e 0x2e2e367897096e7) (w 0x141a5c9c751178d 0x369c4d5800b08fa 0x364a283c67d0da2 0xddc5aa49ab8b2e)) (q (w 0x19b411c891e978f 0x30562cd8c68923f 0x30860b9858b0ab5 0x308e27e85871ae9) (w 0x30962f0812d19d5 0x1f6e37d81730fb5 0x30b637d85db0e8d 0x33e261ecb65129d))) (q (q (w 0x161c4b04c459d0a 0x178c38a496189fa 0x3cc0718b4898db 0x4c471e4c7b863a) (w 0x320618e836c98ff 0x2e7609385031739 0x31e47378bff0ed5 0x16c1804bff83ae)) (q (w 0x1ec4647c1511913 0xc0c3b4876b1923 0x44c0878a4b1876 0x2f8c57183b5078a) (w 0x14346204c9383c6 0x44c5ff8c929883 0x20b43554bff95c6 0x209c121c2430f46)))))) (q (q (q (q (q (w 0x306c1cb8f15202e 0xedc4138a988f47 0xa8c1f886e9177a 0x44c62082a30f46) (w 0x300c5258c3b15c6 0x2ffc0f18be307e2 0x2a663348c8c8f47 0x2f8e17c83c70835)) (q (w 0x3fe25ffc0f102cd 0x2e02620c68b1fb6 0x406c4164c938b6e 0x32c62288cee992b) (w 0x311a25ec6770979 0x2c041ab4c4783c6 0x10d621a85249603 0x18f265ac7511b9d))) (q (q (w 0x26fc23382810932 0x207c3ab42818852 0xaf424c881c996f 0x1f646af8a35139e) (w 0x333e1f88e30903b 0x33a606e80db0dad 0x209423c86911fe1 0x33be1568ff8904b)) (q (w 0xa1459182b72081 0x39ec33a82b10432 0x113418c42b184a2 0xa745418a608633) (w 0x14f432d874a94c3 0x2c8e37a875a9507 0x33de09f85e115f9 0xf24388c7110be1)))) (q (q (q (w 0x12243854cf98ae6 0x20922f5c56f0bd6 0x3364328470b8f5e 0x1b1c27686c306b2) (w 0x31bc65c835a86b3 0x1b0e1f882390cda 0x32e62ea81ed1441 0x2d7c1c48077166d)) (q (w 0x2fda59bd003025a 0x12c43264b5f88fe 0x2a762468a9c97ef 0xfc411c8a290e65) (w 0x33660878d189453 0x231a67fc6fb0e8d 0x1f41c44d098ada 0x1de2686c15f02c2))) (q (q (w 0x31b40074779800a 0x5cc0b7829d0902 0x7ac4c881cf02e2 0x31b6047808d129e) (w 0x344e4578a0b11d9 0x37a68bc17f07fe 0xa7400784fd0742 0x27c04e80990902)) (q (w 0xe8c14e43a1838e 0x71404e8481157a 0x716047808d013e 0x106a1d1cb191ac5) (w 0xd4430e4abd83c6 0x22bc0868e9e8c3b 0x73430e88ed0746 0x2240ce83a1038a))))) (q (q (q (q (w 0x23c0ca81eb011a 0x346c62888cc9a37 0x7140e6893711b2 0x23c04681eb0742) (w 0x7160ca819d0112 0x21921d0ca0b11d5 0x1304060806514aa 0x13f427f800f0902)) (q (w 0x236461c88cd0a3e 0x288268dc09d126e 0xec449988d909d2 0x346c0e4894f10ca) (w 0x22bc20488ed013a 0x5fc1ff82b3073e 0x6540d081c507d2 0x23c04681eb033a))) (q (q (w 0x2c426841958112 0xb8c17580530163 0x4f424081cf08aa 0xafc0d3800f02e6) (w 0x2740ca808903d6 0x7220cec08f1872 0x30e40ce819718a2 0x274044808f03d6)) (q (w 0x71650588ae833b 0x72459a83a31a25 0x65c475848111b2 0xe7e2d1858f0b2e) (w 0x3f0c7fd82f11e71 0x115627089148813 0x1ad417780b509a1 0x236420480b591da)))) (q (q (q (w 0x13443288af08aa 0x253c1d18043009e 0xafc00784810372 0x6540f5809d073e) (w 0x6e60b9808f0112 0x302058c0470161 0xb740588053097e 0x6e40e782e305d6)) (q (w 0x69c00781730902 0x23c0f5839f057e 0x233404e81950112 0x102445741b9833a) (w 0x1c5463683a310ca 0x2240f582dd05b6 0x236447688cd013a 0xe7e2c7893c85d7))) (q (q (w 0x1c54057804505dd 0x6ee04e81c10376 0x2bc0228b6f0389 0x2bc17580c0815f) (w 0x6ec0d385a311d6 0x23b40ce88cd013a 0x133449b88d90c3a 0x6541cf84810982)) (q (w 0x2be0dc808f03d6 0xafc45785a30741 0x2364057800f1632 0x6e430e893711da) (w 0x23c0f5819d119a 0x732057c1950112 0x313a0cec3ff0bc6 0x22bc50588cd02ee)))))))) (q (q (q (q (q (q (q (w 0x5c45fc81c902fe 0x6e60bf81c482ef 0x6e40e383a30389 0x23b40bb8c39119a) (w 0x165c47588d9033a 0xa740b881a70b46 0x27c044808d015e 0x7ac0ca839f0902)) (q (w 0x379c45740af811e 0x187408683a311da 0x23c0f581cd038e 0x26407e88a30326) (w 0x22405780e9001e 0x5de086894282e3 0x228c0c981eb0392 0x3a4007809901fa))) (q (q (w 0x22bc1f48089015e 0x3a6046817102fe 0x3a461c8e1f1199 0x5fc1ff88af11da) (w 0x3f443288a302e2 0x23c04680af01e2 0x9c53c88ea815f 0x24dc46c8c39119a)) (q (w 0x3a605788bf011e 0x71c636816f1cf9 0x23c61c893703d6 0x2240748865129e) (w 0x15440708b7a82e3 0x6fc240829d001e 0x23404f809d0132 0x3a4432894f011e)))) (q (q (q (w 0x345c0b840e98112 0x9c475808d01d2 0x2bc45f893711b2 0x3a60478c39119a) (w 0x5d419381a11595 0x120414e800f0dfe 0x23404f809d0132 0x5c60748089011e)) (q (w 0x115446c89670169 0x10c027804d119a 0x434240800f027a 0x73c0b9816f053a) (w 0x7ac0b881cd17f2 0x22fc044808f011a 0x233205ac0e9015e 0x253c09e886517a2))) (q (q (w 0x12fc270805311b2 0xb8c16e80b10182 0x5fc457829d0c56 0x1cca029c3ff11da) (w 0x1ba427084d10d46 0x9c5e888eb11b2 0x253c09e8865119a 0x14c14d8fbf14b2)) (q (w 0x23b40bf88af07d2 0x162c302405387fe 0x13a44768bd111b2 0x2f4446c80e903d6) (w 0x5fc45780af117e 0x23405a83ff11da 0x2194466808f0902 0x5cc0e4894f027a))))) (q (q (q (q (w 0x23c0f580530902 0x3a405788bf0112 0x3f52029c08d016a 0x8dc27488930d06) (w 0x23a401388eb0dd2 0x23345e888d900c2 0x7244a7813710ca 0x7ac029800f02de)) (q (w 0x23c057843b117e 0x5fc45780e90112 0x23405a83ff11da 0x37c0cf855a80a7) (w 0x3c28283a9074a 0x2640de8481053a 0x14c0e1809f013a 0x23c04480e9016a))) (q (q (w 0x413c51f4053811a 0x2c60f58a62815f 0x9441b482b10191 0x3261f288a2816b) (w 0x110a074c06d1a8d 0x175c5af41718fc2 0x3ee07d89528327 0x30820cace05001d)) (q (w 0x4dc57e419d8b92 0x67c07d800e833f 0xb620cfc4fb130a 0xb44353823d149e) (w 0x14345f741a187ee 0x8f461d82d8834f 0x6e61fb82d10d4e 0x1bec2eb81750975)))) (q (q (q (w 0x6ee2eb8e3682eb 0x6f624b84990d7d 0x3dc0e0c59305a9 0x3cc463f800e8387) (w 0x44c7e541c58946 0x13cc2788015090a 0x1d7c0a585f102a2 0x7642b68a731582)) (q (w 0x8de65e8730838f 0x2c1211ec0750d25 0xac653e83cf0ae6 0xc94713850316ad) (w 0x31fc72e8b69001e 0x15c447c42bf8266 0x144022846885a3 0x235c03088c885ab))) (q (q (w 0x21e4030887685b3 0x114021836e85bb 0xe7e155833485d7 0x1a421d0c3cd1ff2) (w 0xe8e24484d91e1a 0xea62b5857310ed 0xf7a1f2c01f001d 0x2b4c46743df890e)) (q (w 0x11563fa88ca8813 0x108a26cc7791199 0x108e77b8bf5091e 0x4232247c56f1ff9) (w 0x138648786370582 0x10b419f8a1d1abd 0x15465b586710ace 0x162e35d82971ced)))))) (q (q (q (q (q (w 0x2a8a2ebc3b31e91 0x120230ecc750f96 0x12846af462b900a 0x1854566898f0872) (w 0x2abc46144398ce2 0x2c5421c800e8943 0x10c44e744398c2a 0x2982348c615089a)) (q (w 0x29b43488507044a 0x3d4412b86150862 0x1202348c6712146 0x3cd428285070852) (w 0x1a4400783251efe 0x1ce439d82570872 0x1d5c53286151aba 0x3d4433885e71ba6))) (q (q (w 0x141e33886150afe 0x1bec348c5051b09 0x8a406c8f968d27 0x1f6434c83fd14c2) (w 0x1a4c24084291abe 0x19c430a8a652146 0x39da06cc32504ae 0x128447c46bf8d42)) (q (w 0x1c5633889688dff 0x25d435b836313fd 0x1cc4688715168e 0x19c430a8d5d04ae) (w 0x22cc72c88b30a0e 0xc942818d848a0f 0x19c430a824718ae 0x10e439c8756848f)))) (q (q (q (w 0x19c430a857f1b86 0x1cc62ed87c28e2b 0x36b2332c7530cc9 0x1f6415e82290042) (w 0x1de633882571abe 0x327a3e1c2970d7d 0x1ce45a647f58ce2 0x39dc123829717e6)) (q (w 0x95c33886150c6e 0x2a2424042479ba6 0x1fd44ff8247093a 0x91e4598779027e) (w 0x10e436b80dd03a1 0xd741af84cd099e 0x249435d84371ad2 0x37614b8299169a))) (q (q (w 0x2dac30a87530d7e 0xd7e6e982570ce2 0x10de46580730ead 0x39da1afc49d06bd) (w 0x10dc3a9835f01ba 0x19645b58dd30c2a 0x2a5206ec2570ce2 0x1c5445e435f8d82)) (q (w 0x25a43a888cb13ba 0x3766e9867101ba 0x10dc5a687530f85 0x10a4218800f01b2) (w 0x3741b18b3d009e 0x19c432c82570c2a 0x28d206ccb6b1ba6 0x8433886151d96))))) (q (q (q (q (w 0x95c6af82bd0452 0x1d4c46540dd8fb2 0x7b4082443980e6 0x15642a980df0c0a) (w 0x120428285851b0a 0x10c4224845d001e 0x10dc30a842d0852 0x34a412d836306ba)) (q (w 0x107406c865f0cba 0x374c5b5843901ba 0x95c33886150cb2 0x3762e38cfe81b3) (w 0x22cc283824701b1 0x230c01388ca81b3 0x2d42bf87a081bf 0x19c445980d906f6))) (q (q (w 0x1e3445940b58c2a 0x91e273860c81b3 0x14d429c815719e1 0x96e67e844d0da2) (w 0x288c29d86d11421 0xe1a1aec4530b96 0x3dc07a44378656 0x10e61e387ae81eb)) (q (w 0x18121afc35f0661 0x133e2e7813f1406 0x139e43b802710f1 0xf0c283d07111cd) (w 0x22547cc88f91146 0x15661e183348aa7 0x154a2bfc1e110a1 0x22cc06c80b5178e)))) (q (q (q (w 0x172e00388dc8aa7 0x25a459686d118b5 0x1cc4688677089a 0x19661be88a30dfe) (w 0x3e0c2a584cd0901 0x361c2268c651ece 0x2d0c4bb465f89f6 0x225232fc4fb0cbe)) (q (w 0x41c235fc3c320e2 0x1afc47c46d78786 0x196432f88d100e6 0x2f1c4518b5506fa) (w 0x36405a88e711ba 0x26ba05ac5531166 0x113459640d98b46 0x1c45145538cee))) (q (q (w 0x197e36889768cb3 0x1afe03f81ef1d39 0x21d238ac3d30359 0x29ec47c477999ae) (w 0x378a3d0c0270f1b 0x2cf44cf82e7008a 0x1f0e30a80b50696 0x33e23c2c0270f09)) (q (w 0x39ac39247d98a82 0x3a3fac55d09a6 0x224e03a880580d2 0x3e7429280ff070d) (w 0x16c62d88b0e91d3 0x10d624089b90869 0x1f1a487cba50169 0x2bdc43447c787d6))))))) (w 0x6798cf2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,8412530502476195242009),(12,66527433515093),(14,10773348928149529100292),(18,66800826099900788803485832),(19,16979255381),(23,120960574595205),(41,1026907036435193956),(48,123703179010133),(51,779215654804922503),(57,1139537711398584407),(67,1031427681043259561),(69,29140413874205),(74,824258247879999636),(75,1035950524204638342),(81,636377653311096785366848798888),(83,67103315809224227145515142),(84,1153045214430707916),(87,279256165937225769),(88,112710479126663),(90,16711999542),(94,2140043014223769698320),(100,9408969982263881269300),(102,2515276312909971273525938507595804),(104,69823015288879),(108,1139528917520195732),(109,100067639189659),(110,1153061707440677054),(111,1139533865390080096),(116,101165808427143),(122,636371608423672214504722464921),(125,117112082505861),(129,8707894651364685815941),(130,954862087519273109),(131,1139536064345972893),(133,495452590638030889),(140,1787976884513071108),(141,69825498636343),(142,101167351963801),(151,314463066328857160383392169988),(163,16980279383),(167,36573806527539157284364295),(180,9371981942711529709673),(181,1040435979809628329),(184,1824005133320118278),(186,77077138554231571340304516),(187,83017289097269),(188,68007870329103000978653317),(191,12819292332),(192,418865005472260125),(193,117110270763161),(194,8191286718314249928849),(195,1121523314164293729),(196,38387195193890916597440534),(201,1153061707776221399),(202,123709487726724),(206,1126023616599310493),(207,122060220833949),(208,4685941425712012869679),(211,14646962521644095184919),(212,85771571437601),(215,1139537164662710374),(219,53329871110173),(220,572013781216280623),(221,140202431144086),(222,77380587476226396823011478),(224,123709353992340),(225,1013427027905519769),(226,968375087102427289),(227,436895896790343705),(234,15944596463624),(240,117110337642641),(243,1139547610023649437),(258,8191286718314249896081),(260,1040435979809603719),(262,9663946777),(279,131407076188334),(283,3726679202636423757849),(286,7231862353554629075077),(288,77380661294731186580938902),(289,274853519207667371243443904518),(290,572025878998401084),(291,9445746396615486472337),(299,127008962437301),(301,41376927459829559660346674443707424912),(305,1035927981732978822),(307,103915728519336),(309,572024229395554336),(311,70126220757660545743331415),(313,572010484829118496),(319,9371648620262064889941),(320,8560320687229130711209),(327,222105577119788),(328,1013431976714780832),(329,9261094287949012394078),(330,139103322218702),(340,1153045214363517085),(342,7315234848),(343,67102135280663800793243798),(344,68725986730013),(345,12819341489),(346,1148555358564352175),(348,127006948868228),(349,71335183677961894102368397),(351,968375087236645017),(360,8322490455),(362,114362363994247),(364,9371959417022582866041),(366,8301998720048258031644),(367,1148541614467727558),(372,84023517582450822507331602),(373,855785096552194183),(378,1040455773166313638),(381,12839492374438441771036),(382,3320778767723590533169),(385,222105442828317),(388,11879645328),(389,1148557009912176828),(396,77077581330132535361192086),(397,959367885968556165),(399,824256599887757462),(406,9408979025199143248053),(411,837771247731761301),(412,21442154643463),(422,24741763350557),(423,4685945929314459148375),(424,140202431127709),(428,67103315556994605969236006),(430,70126220946838673497178280),(431,68726724984885),(434,8191322751510859112615),(448,136904701288617),(454,38388006931717495716503634),(456,3763527634444456624153),(457,70126147164364877029589126),(460,50583239622709),(461,69827176136751),(462,8301863581822666064019),(463,59927410679853),(464,69827377405997),(465,4021840612566875078672),(467,981889732597473426),(468,954848891298914397),(469,140200014946457),(470,8707894651364148945029),(471,1139527814250406022),(478,68725651234845),(485,572010484829167641),(488,36573806527523763651788807),(489,103915996954781),(490,8449505102702283374745),(491,139100905914525),(495,2515258979633616757054436358225948),(497,138551150149788),(498,81923415285894),(499,69827377741879),(506,69826370822199),(508,1031441426616230041),(510,140200551833772),(511,17114325164),(516,1139537163924217958),(519,855784546461147271),(521,29139809837073),(522,572025875844169757),(529,802221719300356454291347898377),(537,1121527164602958022),(538,8043739796118229385349),(539,833265997897203765),(540,1842040971165384750),(544,3837138962656239099909),(554,1139533865389334624),(555,8322211925),(556,1139528367697362984),(559,9187519006127777194121),(561,990909030036832393),(562,563003285440143392),(569,571983915489803958286568579094),(570,12839492374438441811996),(572,224306412503116),(579,53332622811168),(583,314474553005990655443782287404),(586,131406270963909),(592,116556621946933),(593,828761847977156741),(594,1013430326977495200),(595,4787215711312213236697871265726632),(597,468430991934496847),(599,69827377635407),(602,38387453479846891496267846),(604,1130507972356915350),(605,118210855846020),(606,1121523315238371524),(610,126459139006569),(615,8302025743297101955217),(620,1139536064412590180),(624,574473397570296917097165570196),(627,1139528367697264668),(636,14351972260597132320786),(643,125348352532521),(646,247727118711201797),(657,990909030104408212),(660,71939646596776408078729384),(661,9408979014756534509774),(665,463922444504342535),(671,127557309071495),(672,68725852823612),(673,139096341798996),(674,3542202751401538994252),(675,1135030266232430748),(676,7637834838364650610821),(680,9298280536465791951029),(681,76775977064534533367062740),(682,67405731997284298554245260),(683,1139547059529613432),(684,8389042212),(691,127008962683044),(696,16979533911),(699,1044949476047913029),(703,117110337642512),(704,1044958823239417992),(705,139102516355100),(706,1017935026518900883),(709,5152323846001486377415899455324328),(717,1013431975707672733),(723,1135030266232471708),(726,860288144678985869),(728,53332421566486),(736,9445872501804106473676),(737,959366236432646278),(738,69827377619015),(741,8412724203439660539929),(747,483381),(754,103913512837152),(756,4685968444013792444464),(757,563017030140936269),(762,9335178524913900683425),(764,140754199945369),(775,139104932913248),(777,1013411083510292628),(781,138551150108828),(782,1819524072003149856),(783,16711590057),(785,270245116848054277),(786,3984965149814423953453),(787,3557138464),(788,567041223198826934165619024005),(789,8338856175002692501651),(790,9335174023513430991036),(791,7342659925882862485639),(792,1121522215592526022),(793,123709488251087),(800,4685968447862754230310),(802,1044949476047995014),(804,1153045214095073305),(809,76776124715052714621108412),(810,8781690632659889864870),(812,8412152194057900466201),(815,127008828481686),(818,1139547610023682263),(828,136904701190168),(838,51682885181459),(839,4575283477618826264620),(840,9224412494277478072467),(841,9408879935014573588627),(847,1044949475913834641),(853,1648378493358686257),(859,1144045712361316558),(863,136901479833745),(865,67103315660587294345584681),(875,68726255165481),(877,122060220588167),(879,1013430876867526816),(880,1153045214363558048),(882,8191178622027387027601),(885,1148557008301686999),(889,9298172441277567565878),(894,9408668240540568223894),(895,138552692973621),(896,1148554809278128309),(898,11878760480),(899,67623992074276),(900,1013422629388877957),(901,309515236103133249541041930284),(904,37782510945688110338900000),(905,1153060608063275196),(906,66497598583873594096517260),(908,68723168157725),(915,9335169523762027266236),(917,47830903496723),(919,1148557008301646014),(920,9408825870374608806038),(922,572025878998401077),(927,860288146155643045),(928,70126147164344535259332741),(930,1153061709319626942),(942,213856219611140),(943,436900846605959197),(944,216055242866692),(945,69827377668125),(946,1121527164602982598),(947,1121500773102297238),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,68722228437009),(953,1143993478645817377),(954,7859114702455671259283),(955,3318025),(956,6715317473098133651510),(957,101165808427156),(959,3252503),(960,3173083187703512612868),(961,1153060608666992819),(962,6510272597),(963,562979093835259945),(965,15053106167432971141196),(966,16911884341),(967,6678405983748827086872),(969,3252517),(971,4686035998007800537120),(972,85770430816341),(974,3252519),(975,3394583758416938008601),(976,47834460512309),(977,4685932415214223163417),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,391835709717291015),(982,222105241501740),(983,224854020571180),(986,122060220711091),(988,1044962121035686024),(989,1319609671501783044),(990,122604070346814),(991,968378385771675814),(992,140203236384913),(993,628948804407832819670558752936),(994,1139528367697477686),(995,68723436609568),(996,139104932921569),(997,222105442885678),(998,104465887043737),(999,99516071190662),(1000,756690507694317608),(1001,3252549),(1002,98967322140813),(1003,3318085),(1004,37782510959192310943055901),(1005,77077507502626042832748701),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,15052948535398095282194),(1012,141304358772860),(1013,100615448477828),(1014,224307217989731),(1015,563000534983155748),(1016,1148555360644898999),(1017,247720521641435143),(1018,5132068669869625515214193096892497),(1019,127008023158934),(1020,3318097),(1021,1148557009912299708),(1022,1139537714687090857),(1023,76167972019532010070442038),(1024,37782953708079374922121269),(1025,626472924070994128540091711656),(1026,80274080735364),(1027,3318109),(1029,468429892288651341),(1030,990909030104211590),(1032,3318111),(1033,68916667739741308687400985),(1034,247617327702713385267551584260),(1035,30225949706237499448532996),(1036,486445941139087401),(1037,9187519001181854236820),(1038,2810232854804609451968964071187737441385906329),(1039,140202699579596),(1040,4058752127206894788649),(1041,1148517422460141725),(1042,123315045737117300424278060),(1043,572024229395554366),(1044,138548934582325),(1047,2213848004917117108228),(1048,2213848004917117394950),(1049,68915560935102388437680265),(1050,70126220505421030774726681),(1051,1148541615004664012),(1052,140202833862860),(1053,1153061709319733421),(1056,9408979025202230313134),(1057,70126220505421030774784055),(1068,3542202753600629358668),(1069,1148557009174143191),(1081,990909029164490905),(1092,140198000640052),(1093,9445872513898264248477),(1097,9799082121),(1100,9408807865323961450646),(1101,74960116241685743234367636),(1102,6174711827),(1103,1153060607929000084),(1104,123710025187532),(1106,1153045213960839328),(1107,98531513050719486512644174),(1140,66498779274587248883204229),(1153,8301994201055535243412),(1154,828761848849604741),(1155,855785096552554646),(1156,6936804533563372576901),(1157,69827377741886),(1158,51682885672982),(1159,1121523307318534169),(1160,563009333223923780),(1161,69825297276990),(1163,139103053717710),(1164,10268852361),(1165,4026982453),(1166,1153061706769506511),(1167,4464575975085928947734),(1168,563003286044123168),(1169,136904768397465),(1171,131401304367238),(1172,122610379243724),(1173,9445746397715266904224),(1174,47832447057945),(1175,1153061708313116883),(1176,968375085693083784),(1177,53330475188249),(1178,9445881507354093650080),(1180,68725181480989),(1181,959353042293014660),(1183,138003474981012),(1184,9335174023513430990996),(1185,34088551882774),(1186,12396648918379894784076),(1187,6174728277),(1188,140202162667673),(1189,6936791011218812985484),(1190,1148536114761842854),(1191,10268893316),(1192,123709488226454),(1194,117112082702469),(1195,3557179421),(1196,2751668241),(1197,990909030103924870),(1198,1013411081497002120),(1199,495453140528439366),(1200,1013430326977274009),(1201,1013428127954018461),(1202,123709823836305),(1204,140204713124072),(1205,7932847631706153353351),(1206,1148519072331514006),(1207,1153061707440578720),(1208,1148519072331612310),(1209,1062975421309026473),(1210,127008962699430),(1211,127008023134358),(1212,8302003208256534814783),(1213,14631444625),(1214,3579051173862111920140),(1215,123709354033357),(1216,8191322743263783526545),(1217,123709488152729),(1218,14899929223),(1219,17114521735),(1220,1148557009912258743),(1221,69827176415287),(1222,1148557008301686972),(1224,7010469897823791005838),(1225,689132662241525788),(1226,25993934493259411985842180),(1227,122060220457095),(1228,3691421732),(1229,9371990951566763475142),(1230,1139536064413335652),(1231,75264155684695099590377606),(1232,56825896815999337094086801),(1233,3320765255823988736044),(1234,139102516387987),(1235,846777897163399315),(1236,959370087072440467),(1237,123709353599109),(1238,76473745587109028571832501),(1239,120960709206164),(1240,76171514145718918536790185),(1241,30829748465705265861550086),(1242,707149264069918855),(1243,1139527817807241364),(1244,121510330744989),(1245,140204712927451),(1246,85772108308513),(1247,127557107761288),(1248,105015844151461),(1249,14430150791),(1250,117111746961555),(1251,4058752127205888040982),(1252,1121523316177625223),(1253,136904701288472),(1254,9298203974172413665476),(1256,117112082473093),(1257,22541666271249),(1258,9297843613625530097688),(1259,46733808017437),(1260,468430992873742368),(1261,1148554809278431392),(1263,1031448024155627655),(1264,936836693155217543),(1265,69825498669118),(1266,9187519005579833639119),(1267,4612140932571314167849),(1268,1139532215585702045),(1269,5704810547),(1270,53330340814865),(1271,1139547610023633044),(1272,3689731665791421562884),(1273,68725651185700),(1274,100615582834820),(1275,572025878662783005),(1276,117110136283270),(1277,70126147105799939059515524),(1278,1017935026519163058),(1279,131406069620886),(1280,117111746961556),(1282,136901614051380),(1283,117108257235078),(1284,84122707067025),(1285,572025878663061559),(1286,69827377725500),(1287,140204511453359),(1288,70126220951332925597876375),(1289,69822679760934),(1290,707149264137011332),(1291,86321931657350),(1292,563009883583717429),(1293,5903647236803349586053),(1295,819740898182479925),(1296,8302034749398522790045),(1298,117112150016204),(1299,14647106630235101274130),(1300,572017632728244265),(1301,743151116342337574),(1302,999887088206897294),(1303,1148557009912447198),(1304,68723033899040),(1305,2140029502323630850052),(1306,9298203974172413624516),(1307,139100905971886),(1308,1013431426489106636),(1309,436899197472735261),(1310,441397847553171511),(1311,32989040255012),(1312,3689754181594427990020),(1313,828762948898160788),(1314,572010484829143110),(1315,139102919516317),(1316,1139538264443338957),(1317,69822679744544),(1318,1139534964633067667),(1320,34088551882790),(1321,139103053660317),(1322,572010484828921881),(1323,463926291520200745),(1324,76774980719648480066453646),(1325,4021840617514677665836),(1326,828762948898046100),(1327,99516339626118),(1329,923325895078453383),(1331,3837377660034230853670),(1332,906210194384796718875747663942),(1333,9334881264245931221125),(1334,1040457423171911813),(1335,69827377856604),(1336,69822679785510),(1337,53332018872349),(1338,5132068671379934140420398895186077),(1339,77379554490089513927573649),(1341,8389058613),(1343,8389361717),(1344,833265998501306502),(1345,5172633488774476053746941877870742),(1346,1013429777355866262),(1347,4095636594410358423596),(1348,14698602646),(1349,136901614182452),(1350,572025878663045173),(1351,218254266122244),(1352,6789217066326187810969),(1353,572013781216305193),(1354,68727664902197),(1355,68723033800733),(1356,544994935452770372),(1357,10133700633),(1358,68727664648261),(1359,117111143178387),(1360,846777897297813668),(1362,1040433780048076967),(1363,8449437548707872874653),(1364,1121496924677243028),(1365,1031448024021442708),(1366,68727664525357),(1367,68725986992181),(1368,468430992672219143),(1369,68725651431484),(1370,563000536661000252),(1371,9482747975546707083364),(1372,141304358969468),(1373,141303955308668),(1374,53330340872217),(1375,1148538865957093533),(1376,53332018757661),(1377,1121499673590669445),(1378,828761849185280148),(1379,71333560125763489279221905),(1380,1121499673590669476),(1383,69825297104947),(1384,123709756727446),(1386,986405430476644500),(1387,1148555359906676919),(1388,391859900516728857),(1389,68725987008597),(1390,68725986992210),(1391,140203706245310),(1392,8560298169780749336712),(1393,6509764630),(1394,68725651120160),(1395,27203708975707367282163756),(1396,968358042658816132),(1397,113263389155483),(1398,9445881522747927412910),(1399,8486511172590022500448),(1400,4686022489958167199788),(1401,1121523314164293758),(1402,30240126844950),(1404,75318694191126),(1405,990911779084845262),(1406,122060220833942),(1407,1121520014555553928),(1408,391851654649405462),(1409,7674732831760427630725),(1411,68725651243061),(1412,12012978229),(1413,141304358969440),(1414,12214837301),(1416,76774648804344395706376245),(1417,4649007398023202455628),(1418,1126024165952250003),(1419,2213848002167532920838),(1420,117110270566547),(1421,120960574726291),(1422,140203706269883),(1423,113260906021007),(1424,8302034752147167641757),(1425,1157565308813115616),(1426,69825095983126),(1427,1008928926104912016),(1428,68722698199065),(1429,68727664713757),(1430,628948804149573897389529006278),(1431,1031445275242340404),(1432,720662262310944901),(1433,68725315903517),(1434,1148531716178313370),(1435,41210753663090956590215392101613674649),(1436,34087612162065),(1437,3557138473),(1438,1121523316177813670),(1439,633897541733871425339575099583),(1440,127008694296791),(1441,118209782145156),(1442,139102651064503),(1443,16711983288),(1444,7342632904285098229892),(1445,5192920848324896149781944565596316),(1446,139654017376430),(1447,38387490413869084560539692),(1448,702640708921819161),(1449,391847256132993049),(1450,16711999672),(1452,995397782700515474),(1453,828754151395762311),(1454,6789217068524942598277),(1455,1153061707776245979),(1456,1153060607928934560),(1457,633901773896041289189075361833),(1458,828750302903738501),(1459,69823804758733514997424190),(1460,828750302635278469),(1461,136904701681848),(1462,119860794851527),(1464,810733705035423879),(1465,3837138962656239230993),(1466,846777897163235461),(1467,819750800968704151),(1468,105014636109975),(1470,1044962122310688903),(1471,959382182505652377),(1472,69827377741871),(1473,1148541614467629206),(1474,125352446599209),(1475,1017936126030790834),(1476,936845490053595281),(1477,1148555906038292630),(1478,1031424932129742981),(1479,8338914727846705537171),(1480,1076461478293684399),(1481,140204444491921),(1482,828762948898250902),(1483,76473819184913246393303190),(1484,999917328870719671),(1485,1044962121102721159),(1486,1148541614467260563),(1487,9664077865),(1488,53332488618001),(1489,8191075029339883053191),(1490,53332152868889),(1491,122060220833990),(1492,544992186539229222),(1493,97318457376933),(1494,8191322756459667832977),(1495,9298280535365206507668),(1496,3837386691972967055367),(1497,6494006103054195196039),(1498,76473118411319672397537488),(1499,1121500773102297223),(1500,118207768854673),(1501,70126147164342885991891080),(1502,69827377872958),(1503,16711606441),(1504,1153061707238981804),(1505,9335043388883103547537),(1506,98410451886102),(1508,29140279623709),(1509,1040457422433755271),(1510,824242854582960260),(1511,127008023134343),(1513,126451958227045),(1514,968375087236694163),(1515,117108525670534),(1516,122060556394709),(1517,69825297080375),(1518,846777897163571333),(1519,69826370846779),(1520,619037123143232547231437594758),(1521,68722496970784),(1522,76170591758968490734878868),(1523,46733808074805),(1524,7674638256168252833927),(1525,571987392802971689),(1526,752158315597078564),(1527,1787959290313760772),(1528,240188478467435059386320781341),(1529,138003139313814),(1531,4058752127208774164559),(1533,572010482681323537),(1534,118209647976595),(1535,7859141725703172726920),(1536,1153061709319749852),(1537,34088551653395),(1538,139654017433791),(1539,53332421550148),(1540,1040449725718372535),(1541,572010485097603104),(1542,123709823770784),(1543,123709488275639),(1544,76473782494107423305220253),(1545,127008962322578),(1546,68010268689594547740868765),(1547,138544975355986),(1548,9372085527155850346583),(1549,37478951172067865758367772),(1550,118207634522244),(1551,1026918033095172228),(1553,125909182669013),(1554,140203236450457),(1555,140202162667718),(1556,3837386691973973729321),(1557,936862535100989575),(1558,140754602909886),(1559,8560316187477793742984),(1560,140202162667727),(1561,139102516822221),(1562,990909030104211589),(1563,122609976590540),(1564,14967038156),(1565,69822679752751),(1566,828750302903738519),(1567,7674638256169058181253),(1568,4686036001857030864941),(1569,1013431976714281105),(1570,1044958823239434373),(1571,563003285440167961),(1572,9334908288592877338781),(1573,118211393142934),(1574,8389361723),(1577,69827176046639),(1578,69825296998447),(1580,405368501919383568),(1582,2213848004916915970054),(1583,74960337607122626161082516),(1584,69827377455136),(1585,6778429485),(1586,127008492937429),(1587,123709890871453),(1588,119861197504711),(1589,222105241526313),(1591,4685941425713019543593),(1592,1153061709319749815),(1593,69822209974304),(1594,69822142816288),(1595,563003285440004149),(1596,22542136057861),(1597,7342632904285299613845),(1598,55529028624425),(1599,968375085693083783),(1600,828762948898177174),(1601,3726656680789526233092),(1602,140754468741277),(1603,3837386691975785865248),(1604,752682354924100121502851080197),(1605,105007051849766),(1606,486445941273698372),(1607,752682354924100121503320973317),(1608,960656281524044007686373842949),(1609,572025878663061551),(1610,1652882090032988199),(1611,4575283473772683313201),(1612,69825297104955),(1613,4575283464424686755886),(1614,8523595835),(1616,468430992873545735),(1617,563005484933161020),(1618,77078319285482020820205758),(1619,4648863265240792809516),(1620,118211594346631),(1621,34088820146205),(1622,38386863166017186210103340),(1623,68725584339012),(1624,1044962121102794887),(1625,118211191816324),(1626,140204444524769),(1627,9482761484153076244684),(1628,1148541614333493405),(1629,1044962121573073032),(1631,12214247453),(1632,68727664812061),(1633,1824027674583752780),(1634,1783495277937418316),(1635,70126220825214540153864254),(1636,3837386693623241170985),(1637,463926291654434857),(1638,1148536114828992690),(1639,572010483016982557),(1640,1148536114828992693),(1641,563003286044188704),(1642,563003284902903825),(1643,68725987065885),(1644,2089231806845254059076751081005060),(1645,70126220933327874010955926),(1646,4624854909797813294788254985568404),(1647,77682892794679637919309990),(1648,118211795656837),(1649,127557107327109),(1650,14430126287),(1651,1040453574142902404),(1652,75566202618122520841584795),(1653,127008492937366),(1654,9445881521098660233422),(1655,572025876179689504),(1657,8560316187477793636484),(1658,69827377872990),(1659,140202162692279),(1661,70126220951332925597876358),(1662,9187519004480523124904),(1664,8560316187478465282246),(1665,7859141737249454276765),(1666,1004372540053184550),(1667,139654017458350),(1668,9298113844446847803421),(1669,549493036985049138),(1670,614073272251889608575939674257),(1671,77078245408419437031456921),(1672,68726255427661),(1674,56628540227631),(1676,2089231806845254059076751080964100),(1678,7674638256168252850309),(1679,32988368994321),(1681,130300517253180),(1682,140202431144134),(1684,9408961004756541432034),(1685,454896551404675113),(1686,4021840609816753848364),(1688,53332622876701),(1691,139102919499972),(1692,139104932864184),(1693,140204444491960),(1695,6789226075723727536263),(1696,999917328870596761),(1697,7932991765588678590617),(1700,101165338599559),(1702,14429511775),(1703,121502545199136),(1705,463901001746030614),(1706,136901546721376),(1710,9187550532977523703905),(1711,1121526065091354820),(1712,6457112614906776092808),(1713,100615448576132),(1714,12282159236),(1715,118211795796118),(1717,69520245219352135872135336),(1718,1121527164602982497),(1719,120960709206212),(1721,436896996301971481),(1722,125908847075538),(1723,66498779220541854063067284),(1724,1035925232349929606),(1726,8449437547608159789189),(1728,8228238735114278961292),(1729,563003285842878496),(1730,1126026915805282482),(1731,120960574963845),(1732,53328260309000),(1733,53328260309014),(1735,12214304821),(1736,5132068668660404439587100711616657),(1737,120960574529669),(1738,1013431976714698897),(1739,1013431976714305681),(1741,1148545463832297679),(1742,8560325195776425787526),(1743,140202162692249),(1744,1139541013222342862),(1745,9445881514501254799550),(1746,125908377288852),(1749,1153061708313141438),(1750,1044962121572974728),(1753,1035923583082487951),(1755,66497856775238581711192197),(1757,118211594543254),(1760,1148557009912316094),(1761,17181909223),(1762,117112082899092),(1764,563003283896442905),(1766,1121523315238346888),(1767,17181909221),(1768,69827176546359),(1769,140754200355045),(1770,140204444549345),(1772,122060220809351),(1773,68725181423645),(1775,139654017573038),(1776,118211594215559),(1778,2576140873485902440573578494033964),(1779,69822679785494),(1781,3691421725),(1782,139102651064525),(1783,1148555359436914863),(1785,1139528917520195737),(1786,1044953324808372359),(1787,1153060607593439420),(1788,14430101639),(1792,76776087821558519753834656),(1793,34088887230489),(1794,15101255815),(1796,16913375373),(1797,125908847075476),(1799,125908376821907),(1800,85767745888281),(1801,1946361878),(1802,1153045214564942031),(1804,69823015346224),(1807,572004985123282969),(1808,138554371571901),(1809,136904701313193),(1810,68726725247029),(1811,127008022667411),(1813,9187519006129790566568),(1816,53330475188253),(1817,7933032305682778628231),(1818,125908847091925),(1823,828762947488784519),(1824,1148518522240155798),(1826,85768417222709),(1827,6641530511650326749316),(1828,9445881507353288368288),(1829,1139534415078768836),(1830,136904567095465),(1833,887310291930628229),(1834,7932928714642126086279),(1836,136904567087257),(1837,1139548160517439581),(1840,1153061707239112815),(1841,88520954478620),(1844,959381083127947397),(1847,1819484488779169821),(1848,139654017433777),(1850,382838957232398341),(1852,727940178971584252433408524294),(1855,563003285440069692),(1856,959366236768223379),(1857,77078245408419437501218966),(1858,15101280465),(1859,9445881522748464226476),(1860,127008694263955),(1863,6789122479188201341073),(1866,968365187470794793),(1867,999917328065290393),(1868,16040902799),(1873,9408852905718818726041),(1874,68723637747741),(1875,68723637723161),(1877,828762948495523990),(1878,855785096552431751),(1880,950360688592978068),(1882,1116994424628510761),(1883,125908511531156),(1884,24740957986833),(1885,1130525566690705558),(1887,572025879535558743),(1888,88520953921552),(1893,1067480668794552456),(1894,8560320698774472654984),(1898,824256600089084054),(1900,1139547610023387289),(1901,1130524467044843668),(1905,105181121517887267174752284),(1906,572010485164728345),(1908,860291444757594268),(1909,114905475432480),(1911,68725584339004),(1914,544992186538844167),(1916,34087612129297),(1917,436900846605934617),(1918,1837521980522930254),(1922,55528894382085),(1923,3837386660635610390535),(1925,1126026365982359730),(1927,1153060606586691772),(1928,140754199961781),(1929,47833453633555),(1930,33539064520742),(1932,53329065615377),(1934,118207768879236),(1935,954862087519248519),(1937,91812912316438),(1938,30225285519868054475153412),(1941,563017029335531597),(1943,722988418703555085364703068164),(1944,7932928713543084351635),(1946,9482775003198496850098),(1947,34088014839825),(1952,32988368936977),(1955,38386900045993434027507756),(1956,4027015221),(1957,123709689569425),(1961,1044952224826982533),(1963,30829305680793252013326340),(1967,130857387729111),(1969,9445872513899338244253),(1975,1475820599486753849348),(1977,17531416839961858464342022),(1980,1040432131183337622),(1983,122060220588179),(1984,55528894382121),(1989,824258249356419222),(1990,29017651170518961356374044),(1991,103915929854108),(1996,139104932913377),(1997,9408965508355497320620),(1998,120960574496901),(1999,990909029970133125),(2000,959367338091946117),(2001,391847256133115929),(2003,7932928714643804045465),(2004,828750302635253896),(2005,463904850171043881),(2006,8818399452329718177942),(2007,4464575966839121977352),(2008,7859141725702904152197),(2013,7933059319581075726472),(2014,7932928714642595979400),(2018,572010484829044758),(2019,5792966772360890876038),(2020,14631403599),(2022,1013411083510292616),(2023,75564874335436931207626909),(2024,855785096552431769),(2025,472933491916029989),(2028,4685941425714160394281),(2030,224854221955118),(2031,29319882602901320837275694),(2033,31131795439656287464644612),(2034,38386973868998523199995908),(2035,436900846203306001),(2038,53330475089945),(2041,122060220711065),(2043,574473094822445782560559775880),(2044,69827377856572),(2045,572017632325853239),(2048,572010485164728400),(2049,1040455223410622617),(2050,454896551270432809),(2051,14160724053),(2052,34088820334630),(2053,572024229798355023),(2054,2109625644049131898388847865774084),(2055,1139511323186667673),(2056,1044961022799421573),(2064,855784546662424726),(2066,77078319285482021759746238),(2068,77077581330138582339649705),(2070,30829748429675369062522886),(2071,12818284576),(2074,77078319276469324007325886),(2075,222109872152620),(2076,34088887230481),(2079,77078245408419437031456918),(2083,238713322386726929),(2084,554003234286264358),(2085,240189082819664412155060797484),(2091,7748456756011550802067),(2092,53330475032593),(2093,53332018634781),(2094,47831507476487),(2095,1071984270166843558),(2096,79171347095577),(2097,631418941572030871145016434838),(2099,30226281806182569916547076),(2100,30225949706245196432637956),(2101,53803323994527483543601180),(2104,55529364168745),(2107,69823015346208),(2108,68727664844845),(2109,3557064723),(2110,1008892084880678937),(2111,71335183677961894102442152),(2114,38387896242240906133602348),(2116,68726725247027),(2117,140754198904856),(2124,62870489056614781230874760),(2128,1035897736974999593),(2135,1139536613564719249),(2140,55528894308381),(2141,3800484171886811750438),(2144,1139511872942481555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c48ac49508dd 0x33a40e8492588da 0x24f650688fa926f 0xfc429a85af0e6d) (w 0xc9c6c249538d46 0x2a944ba46f98df2 0x1be63fe85030df2 0x2d422689530cc5)) (q (w 0x4341188cda8ffb 0x1ff24a9cde714e2 0x2d343e149678da2 0x185405a834b0a52) (w 0xfc447d45298ce2 0x24ac305498f816a 0x273e3578da29257 0x17540f8892b0901))) (q (q (w 0xfa43a880dd139e 0x376434898f11ba 0x2d4057c3c3015d 0x37446e8f9911f2) (w 0x339a495c679112a 0x2f145ae498f95d2 0x4340918129001e 0x5840778798939f)) (q (w 0x105444049cf939e 0x273c0fd81f7173e 0x355407a88951186 0x228c1c189230bf2) (w 0x3e6447c80b51256 0x19e443480dd11ba 0x19dc491881c81bb 0x1fc6d640f58c2a)))) (q (q (q (w 0xd2c33b8b5504b6 0x3742f38679016a 0x263c0938ce6882b 0x1b440ab8538903b) (w 0xd2c67e844d1b9a 0x4b46254157816a 0x263e27e8ad49257 0x30c84c82b720fd)) (q (w 0x1854338807f1246 0x21a40f788e70cf2 0x3c072815e856f 0x1a7c03f842f129e) (w 0x2ba34fc1ef0cee 0x382415d40af87e2 0x19e433886151246 0x19438280c08577))) (q (q (w 0x22fa032c1ef0132 0xf24032869f1666 0xaec029887d03ba 0x21a406e8703056e) (w 0x1965be8b9a80a7 0x33a4007812303a1 0x1d5c39d87390e7a 0x179c05a834b0ace)) (q (w 0x370c06e8d6d0c2a 0xcba15bc6711246 0x19449382b703fe 0x248c451830f0786) (w 0x18544348703016a 0xade06e8d6d0ce2 0x33ec22484310c51 0x185433882b70012))))) (q (q (q (q (w 0x21a433c80b50696 0x24da029c05311ce 0x1cec39c873d0092 0x1d5c59e899f1422) (w 0x370c491842d08ba 0x19c46b684c301ea 0xd2c02988e70c2a 0x3742f38679016a)) (q (w 0x14e46888690e06 0x228c1e18d2b1129 0x21a433c8b550706 0x1d5a029c0b500a6) (w 0x370c07ac6d1184e 0x2d41a58cfd089a 0x1c0c06e85e70cf2 0x197c67e405380a6))) (q (q (w 0x370a15bc0b50696 0x25a447c42bb956e 0xaec33880530707 0x211a15dc72900a6) (w 0x248c2c5445d97f6 0x1d5a2c5c6710c2a 0x1f0c26484811492 0x19e430a8d6d1ba6)) (q (w 0x239c33b80dd0bce 0x200c51a46298576 0x106234fc47d085a 0x26445048b9f0352) (w 0x361419480d7066e 0x11645aa88fb07e2 0xd2c37b8ce9180a 0xbb414d847f016a)))) (q (q (q (w 0x248c34f88f90a52 0x14c31486150ce2 0x35b433c88690576 0x139a401c0dd11ce) (w 0x7fc3ea81ab0116 0x14140078a6d0056 0x28c67487171006 0x1a7c47c86f70b16)) (q (w 0x248c22888a3061e 0x19e41a58dc30f86 0x21a415d80b500a6 0x19c430a862908fe) (w 0x38ac06e88e71ada 0x19e405a834b11ce 0x6ae3a68c008147 0x268a15dc5a310f1))) (q (q (w 0x22c2c1447f876a 0xc3c33c8895040e 0x21a449188a3016a 0x14c47c80a30cee) (w 0x18a609682b68b17 0xcba029c05311f1 0xc3c0fa8d910762 0x2342197c5910dee)) (q (w 0x179c12d869f828e 0x1b8c1c3858b01ba 0xcac33c80b50696 0x120206ec0530cee) (w 0x1864197869f02ae 0x1fc3dc80a30b16 0x14c371838701ba 0x19e405a834b0cee)))))) (q (q (q (q (q (w 0x11447e3425b8656 0x55603f8155185e 0xa429a85910aa9 0x10543688cf30902) (w 0x116467e844d02ae 0x7d40aa825b040e 0x1ee42c580a30c32 0x1b8c1c380dd00fe)) (q (w 0x19e405a834b00a6 0x1162014c6770656 0x1b8c1c3858b0c52 0xcac33c80b50696) (w 0x139a06ec0530cee 0x374103808b0c52 0xd2c37183870052 0x14c2c586770cf2))) (q (q (w 0x28c05a830f0656 0xa44e588a28053 0x370c3a985cb0053 0x2d41a58e2b0a4e) (w 0x1fd42f740538702 0x14c44881e30bda 0x370c3a9802907ba 0x16bc3658e2b0cee)) (q (w 0xd2c67e86d10a6a 0x14e2268381016a 0x22444468efb10e1 0x14d42d780530b96) (w 0x38ac67e844d0da2 0xa405a834b0a4e 0x14e6e187530702 0x3c37b83210d21)))) (q (q (q (w 0x29244e486b30902 0x18546b690110a52 0x37c33b89690702 0x22e6e1875300a6) (w 0x37c0458147000d 0xa43a9805308b2 0x732029cdc30702 0x2682045c09d080e)) (q (w 0x5cc6f7882307a6 0x23441140a38df6 0x230a06ec08b0346 0x14c47c88d115b6) (w 0x1f0c3b240df9146 0x11244f281478cee 0x5546338e1082ab 0x21440f984e90c0a))) (q (q (w 0x230c48689d30b5e 0xa446881170702 0x14c6e18757016a 0x228c1c088951146) (w 0x19dc0a38d0082ab 0x5545858dc282af 0x3d467e40df81be 0x3d622680b50696)) (q (w 0x39c435d82ed017d 0x2a0417280be82ab 0x2140aa866316ee 0x11bc0ab849f0086) (w 0x17dc2fd8c45097a 0x3d46ea8b4106ba 0x113415b86d10a6a 0xd2c02980df19fa))))) (q (q (q (q (w 0xe040148145016a 0x228c33b86e31b86 0x17ec252848080a7 0x296205fc97f0bee) (w 0x964024846f0c02 0x37e228804d008a 0x3d635186e91ba1 0x114406f81558cc6)) (q (w 0x375447d80bf0696 0x370c0298f9911f2 0x2c6a05fc0b50cee 0x25fc05f800f1472) (w 0x2fe451805312aa 0x198c26880a104b9 0x21458d85f301ea 0x51405a834b001e))) (q (q (w 0x23e46e183810052 0x11bc6ea88fb1f32 0x216224867709ba 0x11bc042804502a9) (w 0x255405f84dd0892 0x375447d8f9911f2 0x228c02980b50cee 0x1942e1881a810b)) (q (w 0x28627f86d10cee 0x267c2c984490901 0x13f474280650142 0x2d41a580850da2) (w 0x14c33b88a30702 0x1cec49381ce810b 0x1d5c0fe8d290e7a 0x10d4240859f19c6)))) (q (q (q (w 0x3c4cf81430892 0xa40a280b50696 0x1b4433b8dc30702 0x146427f84fb09fa) (w 0x11445be846c8143 0x21ec1e48a0c817f 0x2fc05040df91f2 0x28633b86d10a2e)) (q (w 0x2c0205fc9f90a41 0x3f1447d874b07d2 0xe04409810d016a 0x195c74088dd0052) (w 0x16142a5854d0a9e 0x10b400783210902 0x113422880bf084e 0x2844aa843d0892))) (q (q (w 0x223c09b82b6817f 0x10b41c08029000e 0x1f4444b40f5953e 0x2d45d2802882ab) (w 0x3d646e80f502af 0x5ce23784d30be1 0x9663578663008a 0x11bc0fe80410391)) (q (w 0x153c2f884d31962 0x3714240858f0a96 0x20d447d8259028a 0x2d433b855d0052) (w 0x125c03484ea84b7 0x5ca12ec46708da 0x97428d825b0086 0x20d447d800f04b2))))))) (q (q (q (q (q (q (w 0x25542ae8029016a 0x3d433b80bf0142 0x5ce4518053010a 0x1c4478de119bd) (w 0xa43a6800f0aa2 0x255433b8dc30702 0x198c48a8dac84b3 0x31946f080430a96)) (q (w 0x1c447800f056e 0xe040148259028e 0x5ca0a3c67712aa 0x284014814703c6) (w 0x14c04280f5017e 0x28604288dd1146 0x136021804d1249 0x197205fc42f11d1))) (q (q (w 0x149436884fd092a 0x55c00340f58a3e 0x35cc05a41478052 0x270c44741578052) (w 0x159c0a3887102ae 0xe0407a833f01fa 0x73a07ac6770dc6 0x3fec47d873b0e7a)) (q (w 0xa405a8895000e 0x198c0fe86a30702 0x10c020804501fa 0x18c4658846f1036) (w 0x370c014814501ea 0x2c6c00788dd0cee 0xe0433b86e3017e 0x2fc15c80b50696)))) (q (q (q (w 0x14c04280a11636 0x2d41a586770dc6 0x2f02003c8a30702 0xbc7584041858a) (w 0x21e2017cc3501fe 0x7e412340538792 0x28625b8858810b 0x300c3f98c791465)) (q (w 0x2fe1f88c6118ea 0x139a07ac10f15c5 0xec41e0830b13d2 0x1c1878c010662) (w 0x1c8a0a3c74d016a 0x1bd43a6830b1252 0xf5c3af84e682af 0x1abc0a385af02ae))) (q (q (w 0x51e01481e30d62 0xcc41d885e302ad 0x2d41878147145e 0xb245254147800e) (w 0x284c60181131eae 0x3c140f183f11bce 0x2d4187863f1f02 0x1c1958073119a)) (q (w 0x3a0b9c029028a 0x234427d8d87179e 0x514003832b00e6 0x230c2d189a50052) (w 0x91e6f5888083fb 0x7f605a800703fa 0x27fc59e810d1e45 0x1c05a830f08a6))))) (q (q (q (q (w 0x1d0437c800e84b3 0x9644cd81871ce2 0x185433889691ada 0x2d41a583871796) (w 0x5145b580070656 0xcac03988d10052 0x61e0148007028a 0x14240a388fb02e6)) (q (w 0x197c2a9414783fa 0x4340a381870a12 0x78c6e1874d0296 0x51e30781fd0052) (w 0x130c6838d250901 0xa0422f824d08de 0x11347158f5f12ea 0x2dac33b80b50696))) (q (q (w 0x2bcc0f58ae082e7 0x40a42d38bbb09c2 0x33a406983270ab6 0x120421686930a0a) (w 0x1ca40b981471362 0x34a439d87391b36 0x117c60986770c2a 0x2d41a58dd3070e)) (q (w 0x5145b580070656 0x3b2c6af41878052 0xe1c22f81870852 0xa40a280b50696) (w 0x2dac33b80070656 0x61e6e981470eae 0x7220fec3270c55 0xf8c16280b3015a)))) (q (q (q (w 0x36c06980d7131e 0x2a9479a846f15c2 0x1cec13c827d04f6 0x10cc330899b19f6) (w 0x2d4003832b0696 0x370c33b86e3028e 0x2372006c505001a 0x2b601488d1121e)) (q (w 0x10ec34e800d089a 0x7f40058187028e 0xcdc2c2400d8902 0x2d41a5851d0a42) (w 0x2ce28286770dc6 0x34e45e87a11195 0x243c06bcaaf1175 0x51c003802911f2))) (q (q (w 0xbd413e8dac84b3 0x964069425b8cee 0xd2c1c3825b01a7 0xcac0148145016a) (w 0x7f400680b3000e 0x3633b86e30902 0x2ce27e89fd1b0d 0x34e00380d30169)) (q (w 0x1d5c069844d1a49 0x7f66e181470902 0x13ac14380b70395 0x37c47d42598cb6) (w 0xac12c8d291aba 0xe9407d855d0a96 0x147429080db0652 0x10bc059847109fa)))))) (q (q (q (q (q (w 0x50c007807b0902 0x340a3844d08a2 0xcac05a834b070e 0x51433b86e3000e) (w 0x3a015c1fd0052 0x1984129827d1ea6 0x341c381fd0056 0xa40a280b50696)) (q (w 0x19dc37180070656 0x346cd8756801b 0x3633b81471b86 0x14d468084c1186d) (w 0x61c33b80d3089a 0xe1a015c00d0da2 0x1304331846f04fa 0xcac0a2834b099a))) (q (q (w 0x1b8c01480b5000e 0x2ce22685350cee 0x33c0078de10ff9 0x152c47d89af1b0e) (w 0x14d405984811a4a 0x1b4433b844d12ee 0x36006802b015a 0x12f2015cbe10a3d)) (q (w 0x36e2138d6f092e 0x37e17a827d1b99 0xa406f890f11a1 0x2b206fce23001a) (w 0x3072056c00d01b6 0x37344bb807b00de 0x3436880ad01a6 0x1b8a006c8dd01be)))) (q (q (q (w 0x51405a834b070e 0x19dc003832b0052 0x3e8c468400d801a 0x375447d80ad87e2) (w 0x3433b8029016a 0x2cc24040d3800e 0x345a080db09f6 0x23ec13e89668167)) (q (w 0x1b8c6ea8387165a 0xa40a280b50696 0x2cc67980070656 0x345a08c4502e6) (w 0x1e33b80d3089a 0x319a006c0851269 0xa63a889db12de 0x14ac42d891d167d))) (q (q (w 0x130c5a540858b9a 0x2d7c676874308f6 0x140c09b85368167 0x23e45df8b0c816b) (w 0x228a069c6830f92 0x2d42069c0d30c3e 0x308c2c040db83ae 0x365c06d40df885a)) (q (w 0x177c5d6413783a6 0x27ea0a1c48118d2 0x24644918d9d0012 0x383c216867d000e) (w 0x5ce2178d9c828f 0x6b20c3c5a31b25 0x27404f826718ce 0xb40118b030186))))) (q (q (q (q (w 0xaa011c08903d6 0x1702015c6f70b1a 0x171c5af402d88fa 0x163401641fd800e) (w 0x9660788a00805b 0x81212dcbdd1145 0x1b3429042058bc6 0x1374611848084bb)) (q (w 0x111c495426789c6 0x9ee60e853a84f3 0xa4213ec985001d 0x111c71942819846) (w 0xae66779036856f 0x228a176c9631145 0x1d442fc42f581fa 0xc9e4bd8b888617))) (q (q (w 0x228a077c0ef1145 0x62c0e743298ece 0x31a4625418b83a2 0x286a197ca890902) (w 0x1b34507433783de 0xc84451433f9862 0xd761be8d3e8643 0xb2c3138ae70661)) (q (w 0x17b21c0c4170836 0x2b0c45143878ac2 0x3f607e8714874b 0x189a20ac4051859) (w 0xa84383443383ae 0xefc156841b152a 0x10d609887f6855b 0x228a1ecc3d91145)))) (q (q (q (w 0x85445142218442 0xd061a088a2842b 0x228a1a2c3451145 0x241c451443b920a) (w 0xd0e1a188a2888f 0x228a1bbc3771145 0xd1c45140f781ee 0xd261a488a2868f)) (q (w 0x228a224c94b1145 0xcac08044519212 0x3e607c88a28203 0x228a084c32b0211) (w 0x38c45140e781ce 0x3ae07588a281c7 0x228a079c0f31145 0x3fc451433d867a))) (q (q (w 0xdfe1bf88a281ff 0x228a10dc21b1145 0xdd4451437386e6 0xc7618e88a286eb) (w 0x228a1f0c32b07c1 0x88c451421d843a 0x89e11388a28447 0xe2a1c7c32b071d)) (q (w 0xcac1c4438b8656 0x8a619582288713 0xf8a116c32b0459 0xcec45143e38656) (w 0xf761ee88a28677 0x228a1edc3db1145 0x2b2445144539542 0x11f652e88a288bf)))))))) (q (q (q (q (q (q (q (w 0x228a24aca6b1145 0x2aa445143d387a6 0x129649188a2893f 0x228a25ecb751145) (w 0x2dfc45143ab8756 0x134656288a2899b 0x228a270ca371145 0x2ff44514505972a)) (q (w 0x146e41988a28a2f 0x228a294cc5f1145 0x27e4451454d9a06 0x154e5db88a28aa3) (w 0x228a2aaccdd1145 0x334445144a38946 0x159e52f88a28ab7 0x228a2c0caa71145))) (q (q (w 0x35f4451458b9aee 0x169e67088a28b23 0x228a2e0c9551145 0x203445145c39486) (w 0x172e79888a28b8f 0x4122fbc32b1e3d 0x3e8445141058656 0x18067c588a28bf7)) (q (w 0x3e3a307cb8d1145 0x4084451461f8656 0x18ae5cb88a28c53 0x228a32bd00f1145) (w 0x208c451465b8f1e 0x21e04388a28cbf 0x228a338ca911145 0x43044514677934e)))) (q (q (q (w 0x1a4680888a28cf3 0x3062349c32b1dd1 0x5ac451469f8656 0x40e08188a282d7) (w 0x228a196c32d1145 0x1f3445146b39e22 0x1ce19580728d77 0x228a365c32b1c8d)) (q (w 0xcac44d4107820e 0x1be654f88a28def 0x228a383c9a91145 0x1c044514715935a) (w 0x60e0c188a28e03 0x228a1d6c3ad1145 0xcac25343938726 0x1c5e1958b70894f))) (q (q (w 0x228a1eac3d51145 0x2584451425784ae 0x1d0664088a28e77 0x228a3b2ceb11145) (w 0x714451476798f6 0x1e3e3e788a2838b 0x228a3d0c32b166d 0xcac6864095812a)) (q (w 0x70e0e188a28657 0x228a2fcc5f91145 0x37445140a38146 0xbe01788a281bb) (w 0x228a185c30b1145 0x27ac78240fd81fa 0x1b1c19944218842 0x5600a80130a22))))) (q (q (q (q (w 0x1ee646280071181 0x242a3e1c61514d9 0x28637487330142 0x1d223e6ce750669) (w 0x1cba3e7c74b1646 0x1f563e287d1810a 0x233a3fac6f50fe1 0x42c3fec7b9004e)) (q (w 0x26742ea8a2f0d46 0x27bc069800708b2 0x1fd43ea87d111f2 0x1d446e788f913de) (w 0xa54375410b800e 0x21222cc85b0d5e 0x2123e8c72f0e9e 0x155c042c72f08b2))) (q (q (w 0x23f43a7889f0e9e 0x2ebc47b410b8216 0x1cbe0e0810b0e06 0x1324734880508d1) (w 0x8e45b947d5925e 0x23bc459885105fe 0x34c0038b93112a 0x1fd63a886dd0cce)) (q (w 0x1ad4049822d0081 0x101412e8749085e 0x165c06983090fe2 0x7f424085d11c2a) (w 0x1063a886b30382 0x22544738a5711dd 0x13fc3ea4093883a 0xf8c02080930a42)))) (q (q (q (w 0x38542cb87f50d66 0x7f424085d109ba 0x23dc003875101a6 0x21a40e0872f0d3a) (w 0x11a2020c10b0e06 0x43409d845b15f2 0x1ae417387bf1c82 0x11ec24d84050e92)) (q (w 0x180c30585ab03a6 0x1c38180b30d9e 0x17543a881fd1d0a 0x15744a388c28127) (w 0x3a1446885d50c06 0x8b6020875103fa 0x239c4778cc91165 0x22546ea8667000e))) (q (q (w 0x2cc36682df087a 0x1c381822d0b9a 0x104049875101a6 0xa2020c8690216) (w 0x106020809383da 0x652069c0750175 0x2d045af410b8a2e 0x8b62e6860b1d0a)) (q (w 0x15441c986d11b49 0x1be42338471008e 0xf8e1db84388727 0x1d2a21cc5e11fe5) (w 0x1abc33d865516f2 0x1b44366853b1b36 0xf4a26ec44d0a6a 0x24ea06ec0dd0116)))))) (q (q (q (q (q (w 0x13ec61845ab9b26 0x19561ba84468ba3 0x1f94718834d206d 0x1cac547469d83ba) (w 0x31e41f687a90f56 0x38c41a686b998ea 0x121c656472f83ba 0x13fc38b83e48e93)) (q (w 0xf966ba80df1c16 0x12023eac4fb12fd 0x33c3f8c95115a2 0x13ec4ad40cf8faa) (w 0x13ec28f80cf1c0a 0x1f56414891a819f 0x161c27d86330901 0x31a2067c0cf0b26))) (q (q (w 0x30a23fac5890b32 0x1892401c3550d8a 0x1bcc46a4625854a 0x1962379c8c711c2) (w 0x173c3d0480584ae 0x4cc04a47a1800e 0x200e11c8802901b 0x200c1f48e611041)) (q (w 0xb7616e88829027 0x206e036813102bd 0xf0c1e082bb11a9 0x208e13589a28577) (w 0x1902419c05904ed 0xb5c528483587e2 0xc843ba42d785a6 0x1c7638e86a08eeb)))) (q (q (q (w 0x47a42cc3210685 0x284c1ad803d062e 0x1dfc11c866d1006 0x1dfe1f887a9150e) (w 0x58a401c0f11b49 0xe240b3485b8712 0xc242dc85b0362 0x896112863b0586)) (q (w 0xb0e3a58f9b10b5 0x18ec0ff87ef11f1 0x1fbe46880050d42 0xf0c414859711c1) (w 0x1fbc15d8005148a 0x13b447b88fb0aba 0xb0c705847b087a 0x281c00786d1044a))) (q (q (w 0x19f4264844b098e 0xfe4216846908e2 0x1b3427d8e0f1232 0x40c38e83468577) (w 0x382c11282bb044e 0x11ec2258a07001e 0x246423486d10daa 0x1f62081c42d1c1e)) (q (w 0x55443885ed0b6a 0x1f920aac88f1122 0x39bc1e485b50a82 0x22cc46e88810bda) (w 0x23e40e9815511a2 0x15742d0859f02be 0xf5459780f70386 0x13f4240848307f2))))) (q (q (q (q (w 0x40c22d804f05aa 0x11a4238867309f6 0x5567078919085a 0x20a41c4902f06e1) (w 0x167c0af816303a6 0x19f436a85190b42 0x13ec22d804f05aa 0x10b423484710ce6)) (q (w 0x40c24081551232 0xaee1fc8e0f09fa 0x363c22d804f063d 0x21cc34c86951052) (w 0xb540aa82bb094e 0x19cc081848108b6 0x10b41fc847108d2 0x13ec27e86d10daa))) (q (q (w 0x16a2081ce0f1232 0x19f447b4155892e 0xb0e0ff89f28577 0xb0c4298ba111c1) (w 0x246411286a10c76 0x3a1428c855d09a6 0x120421686d109be 0x40c70784fd092e)) (q (w 0x8944da800e844b 0x3a1448c851902aa 0x89670784fd0206 0x2374161c2b11101) (w 0xc7e2b18bf085ab 0x21cc16ac2d511f1 0x40c742842d044a 0x12645b6422589fa)))) (q (q (q (w 0x10b4340897308da 0x383c48c84fd0da2 0x29245b643d58206 0x23421fcc6d108da) (w 0x13ec47b845b800a 0x10b411283f90cfa 0x383c27e81031232 0x17c48008772844b)) (q (w 0x23442ae84d311ba 0x223c82c884887f3 0xfa43ad800508aa 0x23dc1fc87430e96) (w 0x120426184df0982 0x2cbc07b8497028e 0x40c74283d5044a 0x40e36684fd09f6))) (q (q (w 0x125c275845b0a8d 0x112c48b82d4828f 0x12020a3c14708d2 0x308c2c98e851856) (w 0x3c0368d75085a 0x89608189d11c1e 0x9216ac4df1855 0x2e8a1eac4690096)) (q (w 0x5542a5854f0252 0xb5448b81ef07aa 0x552094c06d028e 0x14ec23489170a96) (w 0x1b4098844f056e 0x5640e441298252 0x369409484cc8263 0x2744707800f044a))))))) (q (q (q (q (q (q (w 0x10b408188031aea 0x153c0988d488253 0x12c27584810a96 0x8946d284bf009e) (w 0x125c4e88e0f001e 0x11b2025c1031aea 0x4a4036804b0576 0x40c4e88e0f001e)) (q (w 0xaec238404b885a 0x3c03681290096 0x40c4e8842d1c1e 0x40e2ca84548097) (w 0x18f2027c04f0c5d 0x3a640e841299a46 0x169c075800e8263 0x3f8c19941479d6e))) (q (q (w 0xddc196422584d2 0x25c41c782f484d3 0x168436686cf0a46 0xaee2478ee4856f) (w 0xd1a15cc2b9082d 0x88c1a342d58442 0xa946308822865b 0xe6c20d856f0ac2)) (q (w 0xf0c5068a9503c6 0x16cc1c342a58dd2 0x180c5af8e84870f 0x3a1430143d5800e) (w 0xfe01f8f7287f3 0xcba225c7531b9d 0x14040ce432f825a 0xc34666447b8df6)))) (q (q (q (w 0x3e40d644a78662 0xa8451f44bf8112 0x1af43ee88a68543 0x131e5ef87330f4a) (w 0x132662982c92091 0xee528803b1285 0x121628a84850f3d 0x3a266ca0b08ad)) (q (w 0x2cc407785171036 0x2a12275c12d03d2 0x39fa27ec5990b12 0x15ac1e18e251002) (w 0x148e74286de8a33 0xa43a8819b07a9 0x2ccc22b43d58082 0x152e2e98a768a8f))) (q (q (w 0x1c8a2a7c03b2059 0x158e37a8aed0c3e 0x162663c876b0c39 0x237447c81e31461) (w 0x16f425a459990d2 0x3b52257c4af0d4a 0x225212ac14104aa 0xfc439a4087810e)) (q (w 0x43c089875c896b 0xea468488848b3f 0x232401388d68753 0x18be55788c88b53) (w 0x22b445480611155 0x1a6622682de8c77 0xf82350cf070b11 0xa6c0ab84811ec6))))) (q (q (q (q (w 0x1d146e08c2d052e 0x1d3437a80071082 0x154c3f5832887c3 0x48400180628dbf) (w 0x1bd43a7871e80c7 0xf8c6298c728df7 0xe1c3f284790572 0xae637481e519aa)) (q (w 0x1c2a146c28d1129 0x1264234470b9e56 0x87444a4499893a 0x38c1908344843b) (w 0x1c760718858893b 0x14e238fc1330c01 0x1e40b147238976 0x393444a474381e6))) (q (q (w 0x1e7e33680188ee7 0x22ba035c06b1129 0x3c448147d98096 0xa2614488948fbb) (w 0x31a23f5ce27001d 0x113c27d8ded0056 0xfb417c87ae8057 0x31d47ee84170836)) (q (w 0x200625b8a868fdf 0x1b0456788039ba2 0x10cc165882e9047 0x52c20d8035082e) (w 0xf4a42cc3c102a2 0xdcc18e83690492 0xa5c04c825e90b7 0x10142f08981039e)))) (q (q (q (w 0x3f4173902490e3 0x2e215bc5a1056e 0x274044887380ea 0x178c4dc8d80911b) (w 0x223e03a81788bc7 0xeac43440dd81ba 0x18a404e8db29123 0x41ac2ea8405039e)) (q (w 0x74c18e834b01b6 0x225e44881d70e52 0x225e44b831d20c5 0xc7444b837312e1) (w 0x6415b88bc912f 0x232c22a8aef011e 0x18a443888df0902 0x39043988329040a))) (q (q (w 0x225c43d884b080a 0x77c0a281d3063a 0xade44881d703c6 0x35e412f809d10e5) (w 0x18a66b280890276 0xddc44682e12069 0xb86202831d06d2 0x21c632f83d305a9)) (q (w 0x6445e85e305c2 0xddc46f845515de 0x101418e862906d2 0x232c6b2808901f2) (w 0x216c22842e1827e 0x359420282e106e6 0x3a170c87b1096 0x10141b9885b08a2)))))) (q (q (q (q (q (w 0x319c271860888a3 0x1ad443844e38902 0x3e42ea8dab09c6 0xbbc0bc830889c7) (w 0x89c32f8555014a 0x3e41a382210042 0x2cd444783088aab 0x15541e980a505de)) (q (w 0x88429440a58e72 0x294507865f07a6 0x17543ed84e301f2 0x2142052c1d3028a) (w 0xcec215803100ea 0x12046338091035a 0xc741bb8363014a 0x3c3ed80f908a2))) (q (q (w 0xb842ea813b026a 0x77c0f181d7056e 0x24620281d31122 0x73428d817910a1) (w 0xda46b5859105ca 0x114400780f90122 0x1754202813b026a 0x75c15b82e1063a)) (q (w 0x74c44881df03c6 0x34742fd83068123 0x1d442fe8e9905ba 0x175414e8bc1163a) (w 0x12040bd8184814b 0x127c16e85930b0e 0x22a0bdc2990442 0xb72045c29b16b2)))) (q (q (q (w 0x2940bd85511726 0x3c20285d50116 0x4fc09d8135026e 0xb8404880db0baa) (w 0x77c0f181d7056e 0x2202045c1d31122 0x296434809183ae 0x218403089ab10bd)) (q (w 0x3b6c6f740db90d6 0x8c461859701fa 0x18405180891e96 0x175400388f710a2) (w 0x5ac18e82090ace 0x3744244023880a 0x159c06d81df0046 0x4fc09a800f014a))) (q (q (w 0x4ac2ea84050412 0x22c00381d3063a 0x28e0f188dc8047 0x8e1d588690046) (w 0x36e4de907d10c5 0x5bc06ec2d5001d 0x72c15783d30ace 0x10141048f790baa)) (q (w 0x22c01181d3063a 0x112406e40fd814a 0x196c0f2883d011a 0x197c0e9817d10c6) (w 0x126c11e40dd87a6 0x3c07c84bf0442 0x81404684810892 0x3740ef81e31096))))) (q (q (q (q (w 0x3de4398865f07a6 0x29407e84050412 0x22c01181d3063a 0x74c71f40238756) (w 0x1e3c309408b86ea 0x21ea045c3750116 0x19c40d4884b03b6 0x57403880210c02)) (q (w 0x22c1ba81d301e6 0x3bc04a40718256 0x212c1ba8e8e81bb 0x4ac06e887b03b6) (w 0x3a07ec08b03a6 0x212c07e80e31a92 0xdd406e887b03b6 0x22e038812b0116))) (q (q (w 0x21e206ec37518fd 0x3bc4c980dd0f0a 0x1c40e980e3001e 0x4ac045809503ba) (w 0x12f40bc81a280e3 0x184468408b8112 0x162a07ec8c301bb 0x15341a1840110b6)) (q (w 0xc7407e859705ea 0x10ec5a4853a81fb 0x173c28b844702fe 0x3f618e80fd027e) (w 0x4de41e81e31095 0x5760ef81e510c5 0x1c407e80a310d1 0x117c4e08bb28147)))) (q (q (q (w 0x39c1e9808d001e 0x14140bf83fb01f2 0x237c194847d06da 0x307c22f40fd863a) (w 0x160404680671766 0x5fc07c865b07a6 0xca423e836d0a0a 0xc7407e81e310d6)) (q (w 0x4dc051817d03a6 0xda2033c07102ba 0x5fc1e980211ac2 0x13441a183450112) (w 0x4dc0338d6501f2 0x1c40e9831d02ba 0x2742748d1c8043 0x4d409d82db001e))) (q (q (w 0x19e18e840106d2 0xf4c00780f90115 0x74c03381350276 0x1c443440218042) (w 0x84044c20d00cf 0x2eac2d680b88043 0x3c0228049049e 0x117c07380f903a6)) (q (w 0x11f41b6850507a6 0x224010831d0652 0x1c405280a311ee 0x12604880668043) (w 0x2142038c4fd12c9 0x23dc2b888d112ca 0x19c0ef802106ee 0x2782044c0490b3a))))))))) (q (q (q (q (q (q (q (q (w 0xd840e4408b811a 0x1d40074091839a 0x5bc0cb80bb13c2 0x174c04f854b0122) (w 0x34c007409189d2 0x159c0d2816f037e 0x1204304808f14c6 0x13a4154809118ce)) (q (w 0xddc3aa804903a6 0x214401180890042 0x78c46e806703be 0x143e2402180ce) (w 0xe1c65640239156 0x1d440fe404984d6 0x22620487fc80cf 0x2102048c15d026d))) (q (q (w 0x4d482b40a3800e 0x2e63cb8456814b 0x1d9a05dc5dd09b9 0x1c65240d386ea) (w 0x35606a8b8e81cf 0x1322006c1f90019 0x1c3e740f9859a 0x4de1e1835e81fb)) (q (w 0xe6a09dc66914d1 0x1b64020415d8dd2 0x5ae21f84ae8083 0x22520a7c611029d) (w 0xc1444a4179870a 0x61610b889482f7 0x22520cbc2151129 0x1a0c44a41a38cfe)))) (q (q (q (w 0x6b633a8894834b 0x22520dfc6811129 0xdec44a41c98cf6 0x1f603e88948397) (w 0x2252040c0811129 0x1dc44a40838106 0x1be037889480ef 0x22520edc21b1129)) (q (w 0xdcc44a41fd86f2 0x8261248894840b 0x2252106c24b1129 0x94c44a4215849a) (w 0x86e1288894842f 0x225210cc2191129 0x1ec44a421f843e 0x886127889480f7))) (q (q (w 0x225211ec37f1129 0xa1444a42499516 0x93614188948497 0x2252127c28b1129) (w 0x9941304251850e 0x97e132825e84a7 0x8a2115c2650455 0x994342422984ca)) (q (w 0xa0e132838e84c3 0xe22142c265086d 0xc543bf426584ca 0x18d415e8228850f) (w 0x86c33042298c72 0xa66041846c8517 0x20c214dc7ab0b11 0x2f2154c3c30f56))))) (q (q (q (q (w 0xb4c41140bd98a6 0xabe1ab835b062a 0x17c425685410e21 0x374483c82ae856f) (w 0xcca157c6e907e2 0x419a15ec14d0026 0x123421242d58d8e 0x4ac18d42dd8a22)) (q (w 0x2440a842e183fa 0xd840c282888123 0x61603d831907fa 0x3e9a172cef50671) (w 0x188c42c42ef83fa 0x3f2182c1d70782 0x1daa07ec4070d62 0x1b1c7c04307913a))) (q (q (w 0xc10843098a1e 0x1db43b4811f0f22 0xccc3e583b3077e 0xd541ab823f0662) (w 0x8846a1411f861e 0x58c108ca17089e 0x8fe0fe80830266 0x5220b9c00902e5)) (q (w 0x32a42d543199562 0xca627d85a3136e 0xcce59d90b920d1 0x59204cc09904bd) (w 0x22219dcfa9179a 0xd862938073000a 0xdb41f486d316cd 0x86c239810d06de)))) (q (q (q (w 0xdce035800e86c7 0x285203ec07d02c9 0x4cc0b281611caa 0x19121bdcb6906f3) (w 0x185435b84c300ca 0x1962268f5f0ce6 0xe601c803d0299 0xf62d386f9001d)) (q (w 0x185c1928b8718d1 0x302429b800f1ace 0x32a421784271686 0x16842d5437f89f6) (w 0xd444c384811402 0x26e46c943858ba2 0x34942c78174870f 0x97a0bac5d1070e))) (q (q (w 0xc945ea836b0806 0x20c036800f1c4e 0xe26099816300f2 0x1bda052c5030149) (w 0x97a1c7c6d9025a 0x1b6c12f439b932e 0x13fc1ae800e87f7 0x1784687435d8daa)) (q (w 0x1b14645874a880f 0x8e44108c290d46 0x6cc0d880e68857 0x54c36a872281cf) (w 0x1c741a4834101e6 0x69412486e282a7 0xf61bf803c8363 0x1920d9c30d12ad)))))) (q (q (q (q (q (w 0x3ec419d437f9c4e 0x10de0d286e28677 0x13ec65481470079 0x10fe28184ba807b) (w 0x8a20e5c1cb086d 0xebc06c42298da2 0xdac171825e81b3 0xb8e192813917aa)) (q (w 0x5840b2806b142d 0xa341318288864b 0xdb439f824e84c7 0x82414e43af86de) (w 0x1bf41fe832306de 0x111e10e85c28647 0x2662224c3f10489 0xeec7a444518036))) (q (q (w 0x14c4258852e8777 0x31ac147900888bf 0xebc144447385f2 0xda4159824a875f) (w 0xfcc3538bbc891b 0x10b4114851c8937 0x113c50342298cfa 0x13ec78e89af0a72)) (q (w 0x17e02f81d4895f 0x20320eac2ff1f5d 0x20a41cc44bd81a6 0x257c64a813a8987) (w 0x1c6443f413b9752 0x27404c44c991e6 0x27637088a08133 0x182c30385871d09)))) (q (q (q (w 0x2340bd82c489bb 0x86431b42c58432 0x1dc00742198d2e 0x65c229406b80d6) (w 0x494071847c89c7 0x14162f0903e89fb 0x81411081410e81 0x8141ed84e28283)) (q (w 0x22a400c88aa87b7 0x101409f824089c7 0x8142ad42418bc2 0xc340ed83468a37) (w 0x4f41ab8567001e 0x17b21abc517021a 0x14a61e1856b056e 0x14be44c87310901))) (q (q (w 0x2172298c62719b1 0x42222a0c1e30042 0xbdc16483550746 0x20943d783ef0832) (w 0x119457285f1095a 0xbde2b58c4d0bda 0x7dc1f48829082d 0x1b540b2836b03a6)) (q (w 0x22dc6a081fd0266 0xd565ce806b0b9a 0x2e2a1d1c1fd1f79 0x11962ea8d0f0256) (w 0x152e43683051109 0x304047809b0901 0x146c459408f97d2 0x8142b384468137))))) (q (q (q (q (w 0x40bc1b5451b8282 0xe8c36a81d30aab 0x156e0fe81331a82 0x156a232c1f108c9) (w 0x156e2e68b9d00d6 0x14d22c0c6a30e95 0x8441c445878d9a 0x237482d888103fa)) (q (w 0x285c37b42119166 0xd2c1c4c987025a 0x91c0f486d90422 0x6ec24042118422) (w 0x25aa0ddc279025a 0x1074018800f0442 0x41ec27981ff0a22 0x7443c0816f031a))) (q (q (w 0x15400a80350316 0x2b5c0a885051d32 0x78c0a58405027e 0x149c37a88691166) (w 0x2abc45b40318bc2 0x22020b7c75b0482 0x1b6482d816f0062 0x72018c8dd0422)) (q (w 0x14442b4801b0f76 0x1ad46d0416f8a1e 0x6440c78c110e4e 0x1bd42f08ad7148e) (w 0x321c77e8c828317 0xc3c00e86111762 0x43c3c8876f11de 0x5440a5859f006a)))) (q (q (q (w 0x63643481e30a1a 0xa34178828f0831 0x44c08780550ed6 0x52c313815103fe) (w 0x21a40f1850d1332 0xd2c1c5818d0cce 0x69c0a5418d8db2 0xc40c688dc831f)) (q (w 0x1d3c04240318422 0xf0c2ad88b2810b 0xe220c6c08506aa 0x1b6448d882903ee) (w 0xc40c680850696 0x18cc2ae9006810b 0x14ba0c6c52b0dd6 0x7b4202813f0b36))) (q (q (w 0x205a0c8c5cd116e 0x2f9c2ba82ab0c42 0x29fc09b87cd066a 0x6442a541a78786) (w 0x5da0c8c18d034e 0x30540c78b83081a 0x34540f6847b0f52 0x175c44288f3077e)) (q (w 0x37ac4348a7b1236 0x17340c68191061e 0x1bda018c031010a 0x1d6c120408583d2) (w 0xc601888c282ef 0x6361dd8d2d026d 0x23744688aaf08ad 0xc601880dd0062))))))) (q (q (q (q (q (q (w 0x230a0c8c6970589 0xb6c27040318062 0x87414681530512 0x69e11e8083037e) (w 0x18440a784431cf1 0x291c15a865e83a3 0x1bd41ee90af0322 0x137c2728aea8323)) (q (w 0x1d2c74c80c1039a 0x105c20d83e905e2 0xf2449c40c183d6 0x325c2858a98839b) (w 0x26e018809a8423 0x10e44a48743087d 0x159a123c23d025a 0xd041a486d51bb2))) (q (q (w 0xad66ec800e8557 0x1b4c36a83210d22 0x1a6c24042c5837e 0xd5c27685368693) (w 0x30406683eb147a 0x178437a817d07ba 0x69c0e240c18102 0x13b44f841a7847a)) (q (w 0x4f4087805b0a7a 0x2b8c0a88033089e 0xb141a388510ace 0x4f62f083dd0322) (w 0x21a40f181c71102 0x23e4473821d034e 0xa3c0b8813a8323 0x4ee4998f4107d6)))) (q (q (q (w 0x3fb42788211046d 0x4ec06683eb147a 0x321c44080c110a2 0x78c0e389d9029e) (w 0x23bc308824710d2 0x23e40c880190e52 0x74c1d887048183 0x8f40e28153051a)) (q (w 0x6fc10e80cd8106 0x121209dc8e710d2 0x311c669814f895a 0x4ee2b5813b03c6) (w 0x8da0a9c24710d1 0x15ac09d815303c6 0x26c01888dd0182 0x3a8a04dc01911a2))) (q (q (w 0x107428a40c1897a 0xd1a09dc6870c7a 0x76c3da833f07a6 0x42c2b38c150902) (w 0x7b42cd8e0508f6 0x173447c81cd1102 0x26c0a9c0310fa2 0x123410483d28137)) (q (w 0xc740df821d010e 0x26c4684171840a 0x199c066409b8032 0xc404d84c5043a) (w 0x4f447c40cd90d2 0x2f4c28d88b305ee 0x4f6262821d03c6 0x15b4698814f0be1))))) (q (q (q (q (w 0x23740f1813d1102 0x336018809b019a 0x4f62b58ab315b9 0x3320a7c1cd1101) (w 0x83413140cd82a6 0x20c11e86710512 0x64601388d082a7 0x54c4348ad911a1)) (q (w 0x131410e86671166 0x4a20a9c4c502e2 0x15e41e48ab5083a 0x64447c81531102) (w 0x199c01884c5043a 0xc646180cd0136 0x93204dc1dd1475 0x98a066c3670566))) (q (q (w 0x1faa094c28900a2 0x11340e482990862 0x1f0a0a9c975042e 0x1404526800f043e) (w 0x292410c8481053a 0x85410b86150392 0x26fc240417192ea 0x7240418d250176)) (q (w 0x1cf453a4191889a 0x198c36987130e4a 0x69e1eb86f50cc2 0x2a0c36a8a750e49) (w 0x294457a83e9021a 0x294c24081a70462 0x291c1eb85e10dea 0x8360c88868834f)))) (q (q (q (w 0x20602a80810121 0x2942048c18f0f51 0x54118876b051e 0x544144810f0226) (w 0x20415381ff0296 0x237448d899903c6 0x1b641c5820d1166 0x5ba040c1910392)) (q (w 0x1b4c4a6418f9fa6 0x724040821b0516 0x3f3a040c031089a 0x3f41ff86d507ae) (w 0x294c2408abf0bb6 0x21e437a82191492 0x2abc6cd845711f2 0x416c01881c90c2a))) (q (q (w 0x2332106c08111ba 0xb4446842118f0a 0x237410682110a32 0x115c46840818102) (w 0x140c026800e841b 0x113434c8b83188a 0x3a1430642119682 0x72410888d0842b)) (q (w 0x204108c0610062 0x59c091806a8103 0x18546cd81708247 0x107448841718392) (w 0x87431b86390d0e 0x61400742178c2a 0x86c5ea814106d2 0x724459831d040a)))))) (q (q (q (q (q (w 0xc20c2c0810062 0x1ec00742198322 0x2ac20c421f80de 0x13543f28151051e) (w 0x12a41a440ab83c6 0x157c11bcb130e4e 0x134c2f885ef0aba 0x1b6420e841f08d6)) (q (w 0x15742b48236848f 0x8de36c85f10bde 0x7ac046817b0185 0x214426b80aa811b) (w 0x301c11b84d3011a 0x87c32f829f048e 0x178428b8a4701fa 0x71c0f1888107ba))) (q (q (w 0x149c39488e710d2 0x11340e48219030a 0x237401881710102 0x6b410b408d91f2) (w 0x87c2bb8cae8157 0x134c25685171626 0x78c6238cd31102 0x239c4348d11038e)) (q (w 0x2ac0e4844d0322 0x149c04080310e52 0x237404681850ad6 0x86c2028368811b) (w 0x2343c288d08157 0x236461821111ba 0xa5c2018fad1f35 0x1d2c11783648187)))) (q (q (q (w 0x101a0b8c36f06d6 0x5ee459888103d2 0x5ec14180c302e1 0x101409f85e120b6) (w 0x1bd404686d91166 0x30e01388d111ba 0x1b643ad82411165 0x23bc3cf88d082e3)) (q (w 0x30e061808d02e2 0x7a40f5906110d1 0x17841f4810d1d06 0x23444408fab1aa6) (w 0x30c6f5808d11de 0x30e46e80270dea 0x43421e8ebb0e8d 0x3eac6a9881307d2))) (q (q (w 0x30c55788f882e3 0x26458f40c391ba 0x141444c81cf0972 0x10f42154099827e) (w 0x5ee29b853b0d9a 0x97a04cc4050131 0x13c3a5837105ce 0x6160f68098809f)) (q (w 0x354c0c8c10d02f5 0x23e43f48c70835b 0x1aa432742118b9a 0x296c3628fe3031a) (w 0x3bbc19885751432 0xf0c53f81370f9a 0x8463368b3b0422 0x5c448d83c30fd1))))) (q (q (q (q (w 0x23433682111166 0x234447780c30b9a 0x13a061c0c300c2 0x33ac061404f8daa) (w 0x2a0a0b8c5e1025a 0x1014666896d0daa 0x1bd414185e1027e 0x1f040d342118db2)) (q (w 0x17846f7844d0ce6 0x22044738f1910a2 0x84445981c718fa 0x23e437a817110d2) (w 0x128446e80c3011a 0xa0c25341a791ba 0x5c458686d90786 0x2340d3845911f2))) (q (q (w 0x19cc52440c38186 0x2abc46e41718c2a 0x30c468806108ae 0x271c1f485808187) (w 0x5da0d3c23906b6 0x84638181778db2 0x69c21e86cd05bd 0x5ec08685cd123e)) (q (w 0xf64196417b8b9a 0x26604c808c842f 0x2b1a10cc0c31111 0x8be1ee82230d2e) (w 0x4fc56b818b0261 0x26436c86f5080a 0x149c43486590bc2 0x26604680c311ba)))) (q (q (q (w 0x2b0427980351029 0x29cc57181510ada 0x18640bb80991102 0x864434865918f2) (w 0x8404688dd0a4e 0x21a204cc0c31166 0x22cc04c88051112 0x23446e85270186)) (q (w 0x19b40c881a68133 0x5de37a85e10263 0x204c098843d0b0d 0x5dc3ad85e10cda) (w 0x26461288ef0db2 0x11cc1384131811a 0xaac08781ff0ed6 0x178437a83dd034e))) (q (q (w 0xd6460b82390cda 0xd2c75a866d0472 0x78c3f98c790db2 0x23740e388810186) (w 0x26409888690bc2 0x1b5415a4177811a 0xf4c111843b0682 0x5dc47780fd0cbe)) (q (w 0x71c44085e10a2e 0x4c44348eb50cb2 0x23436c80990696 0x26646e85270186) (w 0x14aa07ec5cd0309 0x73447c87e90c92 0x30443480fd1102 0x43457c870881fb)))))))) (q (q (q (q (q (q (q (w 0x3dfc5c1800f0902 0x11345a080bb0db6 0x1734046802101fa 0x30c04c80c110d2) (w 0x23bc336817a8183 0x3f609683368187 0x11ec0f680bb1641 0x116447c81cd1102)) (q (w 0x2642e6808d0186 0x1b22046c0c11166 0x182a04cc31709e6 0x26ec5b08e851072) (w 0x1e1446e40bb8e9e 0x23446880c180c2 0x3504027853a811b 0x110413a404f8266))) (q (q (w 0x230a061c3530232 0x1094288408d811a 0x236c12b88d88233 0x1952098c66d0cde) (w 0x15d469641778266 0x1daa0bdc70f0e1a 0xbcc15440f581ea 0x1f942da8fe6830b)) (q (w 0xa3c3d480c30b62 0x416466a83b707de 0x7945f182ff13da 0x62e6cf808c8187) (w 0xc3c68a853115c5 0xac29a419183c6 0x69e27d8ded103e 0x8660468a9b15f9)))) (q (q (q (w 0x12ec007806f08d1 0x147437c89b902aa 0x120421384fb0b4e 0x78c2f0821880df) (w 0x37ac1c2887a82ab 0x2344348155115a 0x69c3ad819300de 0x23436c818b0ba2)) (q (w 0x14e47dd84ba80df 0x7f409980830636 0x33dc037415589f6 0x15cc15b406f811a) (w 0x6420c9c3c919ae 0x78c286891b0766 0x22b415888748323 0x22146c5886c8433))) (q (q (w 0x234067806e8447 0x64e0ee819280df 0x1be0468c6500dd 0x5d425d89c518d1) (w 0x2f920bac5d1070e 0x88c47042378b0a 0x8640d684c88447 0x94c0ba8e950446)) (q (w 0x2bf46ec8535021a 0x23427d818b034e 0x1be0468c6500de 0x84404681a711f1) (w 0x185c11b406f80de 0x5d42a885c70642 0x376429a84bb028e 0x62e27d8c650b4e))))) (q (q (q (q (w 0x62a0d3c1a70119 0x33c0d3808d00de 0x3712037c5e1011a 0x21ea0c5c4fb01ee) (w 0xf0c1e088e11be6 0x118c2d586ca834f 0x119c026807b092e 0x109c22687f708da)) (q (w 0x1ee13f88c8809b 0x6b663082b90179 0x8461fb82d70e6d 0x1df428a84510ec1) (w 0x2274187803b05d2 0x12042ef89808433 0x88e34a8697148e 0x2e6211bc2e3001d))) (q (q (w 0x16bc200825f00a2 0x1b3c149836b06da 0x401469640518d9a 0x86c4b642418f0e) (w 0x9360e588f6848f 0x1cda129c1e91261 0x268a13fc3f10b72 0xefc5a7827f1a2a)) (q (w 0x23bc47d83310bae 0xc3c0d2800712d2 0x157c12688b311ee 0x2ac4090427f8ad2) (w 0xa3e1668a868517 0x36213fc27f1185 0x32ca06cc27f1386 0x37b46c38c390056)))) (q (q (q (w 0x220c2b688c509f6 0x352015c0d90aba 0x37b471a84810c2e 0x13ec36581011b76) (w 0xa4e0bc843681ab 0x13ec4d78d8701aa 0x364015800704fe 0x109c65b402b8aba)) (q (w 0x35bc06cc1a50dba 0x9fe2f3855d17b2 0x23dc13f856b1185 0xae01588f90056) (w 0x35bc2138ce5186d 0x15ac46184fb17b2 0x3c443e427f8aba 0x3d8c40f429790ca))) (q (q (w 0x6ae37a81ab0e9a 0x3f2214fc37d06f5 0x1c47742a9a15e 0x50a15ac8f70557) (w 0x22ca0a1ca47215e 0x32a415bc8e718fa 0x13ec4d78bd71c6a 0x12ba162c8c30aba)) (q (w 0x3542ae84fb1b0e 0x1c27d89af1b0e 0xb1447c88c30aba 0x35647b827f0056) (w 0xa7e0f48133053d 0x141a162ca931165 0x23ec3fd81ab0762 0x42ea0d5c55d11f2)))))) (q (q (q (q (q (w 0x89663c8151044a 0x8941798c9b1031 0x78c19a83bf0766 0x21a2112c66b040e) (w 0x31f44598225053e 0x50c42842258ad2 0x78c54d82cd9e32 0x21a414f82c485af)) (q (w 0x23e411288e705ae 0x3542b688810356 0xad447b827f0056 0x3560d788da8057) (w 0x1d4403385cd07f1 0x6be01588dc8357 0x2b4474241e783ce 0x173c302813f044b))) (q (q (w 0x23e40d781ed161a 0xfe20d7c55d03ce 0x79e33287530b9e 0x9fe46e855d11f2) (w 0x9fe13f85791101 0x237414fc0cf1185 0xac0d7827f056b 0x7b452382908057)) (q (w 0x89430241af8b9e 0x23da112c5cf025a 0x7ec03e402b8056 0x7ee4ea885e80fb) (w 0x3a13fcad10a45 0x2c646548ce5070e 0x674240429189f6 0x6be2ce81ae833b)))) (q (q (q (w 0x13a16bc0e500d5 0x178420289490d9a 0xb8e0fe9002809f 0x1fc2174c3c11419) (w 0xe6217bc5cf0b36 0x175c68c43178782 0x221a18dc30f1806 0xf0466743219582)) (q (w 0x31a42608ba6865b 0x38d469b8917176a 0xcde27d8c33085a 0x3f920a1c10d0285) (w 0x3c63480110906 0x2a244c280b50a76 0x434089810f0b5e 0x23ec015814b0bda))) (q (q (w 0x4643488dd03c6 0x44087c1cb1165 0x246c087401191ee 0x443e488f90786) (w 0x1472008c8f7034a 0x5d44dc8ba701b2 0x17440d289691baa 0x23e437f82c309f6)) (q (w 0x446ea896911ba 0x23ea008c8f7034a 0x220206cc0072142 0x230c09f8317059a) (w 0x373c3ab867d066e 0x21a406c88b30bce 0x2a5c148888082eb 0x230a161cb4511f2))))) (q (q (q (q (w 0x239c10382c30612 0x36401588b302ea 0x23e20bac8f70022 0xb0e46e844b14fe) (w 0x79c09f87f50a75 0x156447c41e78b9e 0xb0c473820703ce 0x36401588dd1166)) (q (w 0x3660ba88f70022 0x1d44116819b0209 0x1bfa020c0410356 0x373c142874d19ee) (w 0x31f44734105968e 0x41608282b682eb 0x41467b86ff1312 0x41465a88dc820b))) (q (q (w 0x237406780408337 0x4406c81050336 0x10a4766401191ee 0x6ec36885031232) (w 0xb1447d40419292 0x10414982ab1cb2 0x10647b80110cfa 0x7a45cf81b71101)) (q (w 0x22cc1be82bf0d7e 0x220206cc2931526 0x3b640fb88f905d2 0x2a4c459837d057e) (w 0xaac47d80d911ba 0xac47b80110526 0x1bd43a68b6281b3 0x23e41e189e6820b)))) (q (q (q (w 0x22ca082c293020a 0xa4c0038105009e 0x10406c82ab11ce 0x4647b802b0022) (w 0x32e2015cc0f11b1 0x1daa020c3511d0a 0x40dc79b404f80b6 0x16c547876b0f52)) (q (w 0x19ac350405780ae 0x7f41b140d9840e 0x66e2d18bc2820b 0x33020d5c91902bd) (w 0x15220dbc9a30dda 0x6ee240894f085e 0xcea0f3c6af20bd 0x7f40f8861305ae))) (q (q (w 0x1ae092806a845b 0x7f4095824708c9 0xaae0418fcc848f 0x234215bc94f0ded) (w 0xcb445942bf8022 0x6941c142c391f6 0x21b402588ea858b 0x2ae46e78174859b)) (q (w 0xb0c45988f7058a 0x93439788fa82eb 0x27b4428424d8782 0xf04434837d03c2) (w 0x115c12688c30396 0x187c0ab41e191ee 0x101463880a30e8a 0x23dc0f088f91572))))))) (q (q (q (w 0x220415882bf02ea 0x2c241b640a391ba 0x4ac3098a07008a 0x1161be83c115fe) (w 0x19f40ac802d0429 0x34e44f786dd050a 0x4020abc7530b2a 0x392c04b84ff1f3e)) (q (w 0x3b6420e86030e2e 0xb40ab8a571d0a 0x1b7433e81a511ce 0x23bc461859513de) (w 0x23e446880270ea6 0x28c47b80070022 0x55e6ed88c2804f 0x56647b81cb197d))) (q (q (w 0x132c00f8a2d0201 0x18c42388baf0902 0x3a142f985ff0b26 0x308c2168dcf07ca) (w 0x42e447341018cfa 0x55c02287030202 0x23dc0138159197e 0x14fa013c8810146)) (q (w 0x2ebc5eb85f109a6 0x364c1144045885a 0x4061ef85ec8147 0x234446e8ba5021d) (w 0xabc8f70022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,139102516093015),(3,2040039),(6,9445881507354093265041),(8,14429388853),(10,46732801024005),(12,66527433515093),(14,10773348928149529100292),(16,12281348129),(17,1139528365683712054),(18,66800826099900788803485832),(19,10469965877),(20,1148554809277939869),(21,8412683688641710293088),(22,1153060608130375893),(23,990909028358987828),(24,1148544363044741160),(28,4764934151),(29,34088551882759),(30,118211795673140),(31,21460573363691889757585447),(32,140202833780893),(34,41875732761689556353226666380272304160),(36,2576175541549400078886664677982240),(37,15369674905),(38,4706091022239727612371181595172904),(39,14941975299592166645766),(40,621515420888817453818830643241),(41,963856090553565245),(43,314454301026328609367030636553),(47,22541934731281),(48,123703179010133),(49,5639163528149804608873601035214854),(50,1144041314314805394),(51,140204444491995),(53,824242854582886440),(55,17114521721),(56,1139534415212494993),(57,1139537709519003701),(59,84121834528808),(61,9371900838335818244189),(62,8301863579623441440808),(64,9408794307239032037416),(65,10268778536),(66,74960116138099103312805941),(67,1031427681042202664),(68,1139537163924963430),(69,7674624745370176069767),(70,17114497145),(71,539804727765020336780639010951),(72,17531453764976303055044633),(73,140204444491933),(74,824242854515867700),(75,1035950524204638342),(76,549493036313665555),(77,53332421566493),(78,9445746398265291145376),(80,38388006891177951707627582),(81,75264081870705451646492713),(82,968374535735902355),(83,67103315809224227145515142),(84,1153045214430707916),(85,9408879910273146044456),(86,963840142937071641),(87,572025875844210729),(88,112710479126663),(89,5192928284126414216180811918114972),(90,14899929235),(92,572010484829167648),(93,140204712927392),(94,38387896039554180803002384),(95,38388006706505075197739033),(96,8120885333),(97,37782769222621489598373905),(100,9408969982263881269300),(102,472950223541218124266982146088),(103,15101255893),(104,69823015288879),(105,896316941429547060),(106,1139537160098857056),(107,7896161295394677637173),(108,314467903544822682737342357522),(109,123155772538913),(110,123709420413013),(111,1044961022732574856),(113,84122639949876),(115,77078319285472674970869911),(116,101165808427143),(117,117107988783156),(119,86321931657268),(121,84122639835188),(122,14942299579106839281668),(123,117108257234996),(124,572014334193311791),(125,117112082505861),(126,968358042457481349),(127,117107988668468),(128,307038449662293218941051600924),(129,9335047914476721348704),(130,69822218280196380820168744),(131,1139536064345776180),(132,7822122130718134927413),(133,1013428124195520564),(135,16710549544),(140,11953940566461274226692),(141,69825498636343),(142,101167351963801),(143,2089335803178171895428333598736408),(145,6789122479188268449832),(148,574473698805677192465142054952),(151,314463066328857160383392169988),(152,67706597951743497194602537),(155,8389492789),(157,8560320664683168890965),(158,68725986992188),(160,968374534258720808),(161,9335083943819738226711),(163,1031442526463115316),(167,10470006869),(169,1040457422433624104),(170,968391030155190312),(171,1008872290785755161),(174,69827377463343),(180,9371981942711529709673),(181,572025879065714767),(183,247617327444517526577793531941),(184,139103724937421),(185,8560325195777566638213),(187,968378385771470900),(188,136901614051368),(189,309521885748574968614087933996),(191,12819292332),(192,418865005472260125),(193,117110270533684),(194,309511305913497259296292077593),(195,139102516387973),(196,38387195193890916597440534),(197,968391031631585332),(198,4612136420175123955756),(199,259996727837371329326784774181),(200,463924091624529945),(201,8389402653),(202,123709487726724),(203,95118829191208),(205,9335011863685711954065),(206,9224385462233481183389),(207,122060220833949),(208,4685941425712012869679),(209,136904835899432),(210,16712015912),(211,67707778957721768603131957),(212,85771571437601),(213,720660063086346386),(214,2576175541549400006814227098828832),(215,139103322169501),(216,16710533160),(217,12012920861),(219,309514329593235979305451094045),(220,572013781216280623),(221,65894316400793336205729937),(222,77380587476226396823011478),(223,15638241320),(224,123709353992340),(225,1013427027905290292),(226,968375085693083700),(227,436895896790343705),(228,15638257704),(229,16711606312),(230,8389304349),(232,3635421659530673657595164001299092140122701849),(234,4464575966838652018696),(237,90718635196456),(243,1148545463832141990),(253,9298113859840010592280),(254,101717107744808),(258,101717106917416),(260,100617059360808),(262,14362312789),(264,572008833413980207),(267,8449410521610939695156),(268,27808467073957205939494936),(269,127005875298344),(270,125905154768936),(271,9799016488),(272,100616522227752),(273,76473302878758758077669521),(274,1013430876867133593),(275,125905155432500),(277,1026915284114505769),(278,1013427026428895272),(279,76473007492139706985095220),(283,69521167556555818396581929),(286,101715093651496),(287,968374535735943208),(288,2535571094356827459098052686889001),(289,274853519207667371243443904518),(290,572025878998401084),(291,1148541612319776808),(292,136901613223976),(293,8560118009300832780328),(295,8560118009300832550952),(296,8560081975006121230376),(297,968375085491757192),(298,968374537145409671),(299,127008962437172),(300,117111746961561),(301,846777896961876020),(302,138003005079700),(303,1035923583015108649),(304,1117020816129425449),(305,574473698252265853157117050920),(306,1116994424627699753),(307,125909182619857),(308,1148557009911996468),(309,572024229395554336),(311,70126220757660545743331415),(313,572010484829118496),(316,14430101657),(317,999917328064888964),(318,122060220285060),(319,1013430876867133590),(320,8449622217735689380000),(321,1116994422614433833),(323,172883549220833401560147327164802207653912),(324,8560118003803140194344),(325,688326097714452092432729432082),(326,8560118009300698333224),(327,4095636594410358448172),(328,118211795673245),(329,16711360552),(330,139103322218702),(331,8412674646252512837656),(332,1044943978355695656),(333,38386604744946624145596434),(335,15101255764),(336,270246217769164845),(338,572025878662783001),(340,9335083945469005668431),(341,1013411083510292520),(342,68723033874464),(343,4686036000757518884886),(345,12819341489),(346,14429192276),(347,74960116151609902060568629),(348,572025878662987793),(349,2576175538225075449392165963530265),(350,238718269719232517),(358,1135024212408041496),(360,8322490455),(362,3689731649850717552644),(363,959350843269783592),(364,9371959417022582866041),(366,11953940570859522113540),(367,1148541614467727558),(368,959367336212602920),(369,8523409190179753369640),(370,4464575992127285305351),(373,855785096552194183),(374,1013428127953821748),(375,7932924208294592192552),(378,117108525670452),(379,1013428124397052054),(381,12839492374438441771036),(382,3320778767723590533169),(385,222105442828317),(386,3557007385),(387,1824008432324231172),(389,1148554809277882420),(396,31435871780629900056133639),(397,255034388472372927561449283588),(398,12282388532),(399,29319882571365127322697757),(400,9371648620262064824388),(401,9408668240540165390376),(402,6789122481387425939496),(403,981881486327300241),(404,1139528917520408733),(405,614073271513988318780764332085),(406,572010482681421853),(407,14430077081),(409,188187742081827182760008327172),(412,21442154643463),(413,7859141738347757772936),(414,103916265185332),(416,846777896962129972),(417,846777896961998900),(418,828760198978109492),(419,846774597487591476),(422,24741763350557),(423,4685945929314459148375),(424,140202431127709),(430,75263491534346203352432772),(431,68726724984885),(432,9334737114967692730421),(433,69822255308792517060386856),(441,689131016531509288),(442,101717107744820),(443,136901614297140),(444,64986552030352146531819652),(447,1144041314314805401),(448,3320765255824123011104),(450,140202162692253),(451,117111814070405),(454,38388006931717495716503634),(455,64986478139789211369152565),(456,3763527634444456624153),(457,8560320691627848400948),(460,50583239622709),(461,8486502191232848289833),(462,8301863581822666064019),(463,59927410679853),(464,69827377405997),(465,7932924198398114988072),(466,1121499673590276148),(467,981889732597473426),(468,1135023664799686749),(469,140200014716980),(470,8707894651364148551732),(471,70124486763717618589302824),(477,8389091381),(478,68725651234845),(485,572010484829167641),(488,36573806527523763651788807),(489,103915527053364),(490,631424684080543680448720732280),(491,139100905914525),(493,1139511322648936488),(494,139100905775156),(496,9408979025202163204149),(497,224858516987950),(499,69827377741879),(506,69826370822199),(509,69521425950584441463431209),(510,140200551833772),(516,1139537163924217958),(519,855784546461147271),(521,29139809837073),(522,140754602909879),(528,55531041890309),(529,802221719300356454291347898377),(537,29140078272537),(538,1040449725718012039),(541,828757449729155124),(547,8449437548705657290792),(548,572025878998384695),(549,139104932896993),(552,37936842579973),(553,846777897297674292),(554,1139533865389334624),(555,8322211925),(557,139102583955577),(558,64078381673879059237888041),(559,47834259382294),(569,1819484489316114470),(570,12839492374438441811996),(572,224306412503116),(574,828762946817654836),(575,27203708975711764993114141),(578,3394583760066339667993),(579,53332622811168),(582,574461306762619314506298589224),(583,314474553005990655443782287404),(586,9334881264244320411700),(588,130305886830728),(589,69827377815599),(590,828752501658509364),(591,1121496923536261172),(593,828750302635139124),(594,136904768167988),(597,468430991934496847),(602,572025878998343733),(605,118210855846020),(607,66497856775238581174181940),(609,1134992874179043381),(610,126459139006569),(611,2576138397908276654113774499119148),(614,572010484829167671),(615,8302025743297101955217),(616,828760199582089268),(620,1139536064412590180),(622,1153045214564884640),(624,139100905914420),(625,7896161326732369788982),(627,1139528367697264668),(629,118208037330996),(636,14351972260597132320786),(638,828762947018973236),(643,125348352532521),(646,247727118711201797),(651,118208037281844),(657,1013430877068910752),(660,563003285439946784),(665,463922444504342535),(672,684600473298567201),(673,139096341798996),(674,3542202751401538994252),(675,5839167517),(676,7637834838364650610821),(678,7859141735599918260276),(679,2068959301668795535373010177687591),(680,117107988676660),(681,1121500773101920308),(682,6789226075723525488672),(683,1139547059529613432),(689,633902378470203583528598470709),(691,86321663098932),(696,16979533911),(703,117110337642512),(705,139102516355100),(708,38385350312301468095496198),(716,1135030261600657456),(717,1013431975707672733),(723,118211795263540),(724,1144053407936053374),(736,117112082309172),(738,69827377619015),(741,7932928701997742448692),(747,483381),(754,103913512837152),(756,4685968444013792444464),(757,563017030140936269),(762,9335178524913900683425),(763,954848892909838389),(764,140754199715892),(775,1031424930250530868),(781,138551150108828),(782,1819524072003149856),(786,468429893160804397),(787,3557138464),(789,76473819184913245789143092),(790,9335174023513430991036),(791,9371900821843076718645),(797,7896161326732369723446),(800,4685968447862754230310),(809,76776124715052714621108412),(811,1139511321576022068),(812,8412152194057900466201),(815,1148513574035103796),(827,846777895552704564),(828,1139511871331786804),(838,51682885181459),(839,4575283477618826264620),(840,1044961022799028276),(841,860291444220592181),(846,314466089750377500405987090461),(847,9372085527150213128245),(848,2576123542323728897554372471496722),(853,1648378493358686257),(857,140754199961652),(860,38386604789984270290780185),(861,104465886814260),(865,67103315660587294345584681),(875,68726255165481),(877,122060220588167),(879,1121500773101895732),(882,8191178622027387027601),(889,9297717512285738139702),(891,74960116151609902194917429),(893,1148557009039925468),(895,138552692973621),(896,1148554809278128180),(899,959370087072161844),(901,2535603288052326241976796079046700),(904,37782510945688110338900000),(906,76473745587109028571832372),(911,968374536943902772),(917,47830903496723),(922,572025878998401077),(925,1013430326977044532),(928,828762947891413044),(932,314466089898005497289764077600),(942,213856219611140),(943,436900846605959197),(945,69827377668125),(946,950360687451996212),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,68722228437009),(953,136904567095336),(954,7859020123015071555636),(955,3318025),(956,6715317473098133651510),(957,101165808427156),(960,3173083187703512612868),(961,1153060608666992819),(962,6510272597),(965,15053106167432971141196),(966,16911884341),(967,84122639843380),(969,3252517),(972,85770430816341),(974,3252519),(975,544992185599828009),(976,571996308160118704693228806197),(977,4685932415214223163417),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,391835709717291015),(982,222105241501740),(983,224854020571180),(988,116556286443604),(990,122604070346814),(991,968378385771675814),(992,140203236384913),(994,1139528367697477686),(995,68723436609568),(997,222105442885678),(998,46733271146501),(1000,1148557008637272279),(1001,3252549),(1002,138548934533173),(1003,3318085),(1004,959366786456518710),(1006,1013427026496037017),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,15052948535398095282194),(1013,1040449721691324548),(1014,224307217989731),(1015,1842042070140002336),(1016,123709488201878),(1017,247720521641435143),(1019,127008023158934),(1020,3318097),(1021,1148557009912299708),(1023,76167972019532010070442038),(1024,4095636603756207259692),(1025,314473645979548500905083387948),(1027,3318109),(1029,468429892288651341),(1030,968374535467466804),(1032,3318111),(1037,968361891083747463),(1038,1040453574142926980),(1043,572024229395554366),(1044,138548934582325),(1047,2213848004917117108228),(1048,2213848004917117394950),(1049,3837138962656105013255),(1050,4685968447862754172966),(1051,1148541615004664012),(1052,140202833862860),(1053,1153061709319733421),(1057,70126220505421030774784055),(1093,9445872513898264248477),(1097,9799082121),(1102,6174711827),(1106,1153045213960839328),(1107,98531513050719486512644174),(1157,69827377741886),(1161,69825297276990),(1163,139103053717710),(1165,4026982453),(1168,563003286044123168),(1174,47832447057945),(1182,139646366089276),(1183,138003474981012),(1184,9335174023513430990996),(1185,34088551882774),(1186,12396648918379894784076),(1191,10268893316),(1193,574474001885821943895132921909),(1195,3557179421),(1196,2751668241),(1198,1013411081497002120),(1202,123709823836305),(1204,140204713124072),(1208,1148519072331612310),(1210,127008962699430),(1212,8302003208256534814783),(1213,14631444625),(1214,3579051173862111920140),(1217,123709488152729),(1219,17114521735),(1221,69827176415287),(1222,1148557008301686972),(1223,120410818715796),(1225,689132662241525788),(1226,25993934493259411985842180),(1227,122060220457095),(1228,3691421732),(1230,1139536064413335652),(1233,3320765255823988736044),(1234,139102516387987),(1237,123709353599109),(1239,120960709206164),(1241,30829748465705265861550086),(1244,121510330744989),(1245,140204712927451),(1247,127557107761288),(1254,9298203974172413665476),(1259,46733808017437),(1260,468430992873742368),(1263,1031448024155627655),(1265,69825498669118),(1270,53330340814865),(1271,1139547610023633044),(1274,100615582834820),(1275,572025878662783005),(1280,117111746961556),(1282,136901614051380),(1283,117108257235078),(1284,84122707067025),(1285,572025878663061559),(1286,69827377725500),(1287,140204511453359),(1289,69822679760934),(1291,86321931657350),(1295,819740898182479925),(1296,8302034749398522790045),(1298,117112150016204),(1299,14647106630235101274130),(1300,572017632728244265),(1301,743151116342337574),(1310,441397847553171511),(1312,3689754181594427990020),(1314,572010484829143110),(1315,139102919516317),(1317,69822679744544),(1321,139103053660317),(1322,572010484828921881),(1325,4021840617514677665836),(1331,3837377660034230853670),(1335,69827377856604),(1336,69822679785510),(1337,53332018872349),(1341,8389058613),(1343,8389361717),(1347,4095636594410358423596),(1348,14698602646),(1350,572025878663045173),(1351,218254266122244),(1353,572013781216305193),(1354,68727664902197),(1356,544994935452770372),(1357,10133700633),(1358,68727664648261),(1365,1031448024021442708),(1366,68727664525357),(1367,68725986992181),(1368,468430992672219143),(1372,141304358969468),(1373,141303955308668),(1374,53330340872217),(1384,123709756727446),(1391,140203706245310),(1393,6509764630),(1394,68725651120160),(1400,4686022489958167199788),(1405,990911779084845262),(1406,122060220833942),(1408,391851654649405462),(1411,68725651243061),(1416,76774648804344395706376245),(1418,1126024165952250003),(1419,2213848002167532920838),(1420,117110270566547),(1423,113260906021007),(1426,69825095983126),(1427,1008928926104912016),(1428,68722698199065),(1429,68727664713757),(1432,720662262310944901),(1436,34087612162065),(1437,3557138473),(1440,127008694296791),(1441,118209782145156),(1442,139102651064503),(1443,16711983288),(1444,7342632904285098229892),(1447,38387490413869084560539692),(1449,391847256132993049),(1453,828754151395762311),(1458,828750302903738501),(1460,828750302635278469),(1465,3837138962656239230993),(1472,69827377741871),(1474,125352446599209),(1480,1076461478293684399),(1487,9664077865),(1490,53332152868889),(1492,544992186539229222),(1500,118207768854673),(1502,69827377872958),(1508,29140279623709),(1514,968375087236694163),(1517,69825297080375),(1521,68722496970784),(1523,46733808074805),(1525,571987392802971689),(1526,752158315597078564),(1527,1787959290313760772),(1529,138003139313814),(1531,4058752127208774164559),(1535,7859141725703172726920),(1537,34088551653395),(1541,572010485097603104),(1542,123709823770784),(1543,123709488275639),(1549,37478951172067865758367772),(1559,8560316187477793742984),(1561,139102516822221),(1563,122609976590540),(1565,69822679752751),(1566,828750302903738519),(1567,7674638256169058181253),(1568,4686036001857030864941),(1569,1013431976714281105),(1571,563003285440167961),(1572,9334908288592877338781),(1574,8389361723),(1578,69825296998447),(1580,405368501919383568),(1582,2213848004916915970054),(1584,69827377455136),(1585,6778429485),(1586,127008492937429),(1587,123709890871453),(1588,119861197504711),(1589,222105241526313),(1591,4685941425713019543593),(1594,69822142816288),(1595,563003285440004149),(1596,22542136057861),(1598,55529028624425),(1602,140754468741277),(1603,3837386691975785865248),(1604,752682354924100121502851080197),(1606,486445941273698372),(1607,752682354924100121503320973317),(1608,960656281524044007686373842949),(1609,572025878663061551),(1612,69825297104955),(1614,8523595835),(1616,468430992873545735),(1617,563005484933161020),(1619,4648863265240792809516),(1620,118211594346631),(1621,34088820146205),(1626,140204444524769),(1629,1044962121573073032),(1632,68727664812061),(1633,1824027674583752780),(1634,1783495277937418316),(1635,70126220825214540153864254),(1637,463926291654434857),(1639,572010483016982557),(1641,563003286044188704),(1642,563003284902903825),(1643,68725987065885),(1644,2089231806845254059076751081005060),(1645,70126220933327874010955926),(1653,127008492937366),(1658,69827377872990),(1666,1004372540053184550),(1669,549493036985049138),(1672,68726255427661),(1674,56628540227631),(1679,32988368994321),(1686,4021840609816753848364),(1688,53332622876701),(1692,139104932864184),(1693,140204444491960),(1696,999917328870596761),(1702,14429511775),(1703,121502545199136),(1713,100615448576132),(1714,12282159236),(1729,563003285842878496),(1732,53328260309000),(1733,53328260309014),(1738,1013431976714698897),(1755,66497856775238581711192197),(1757,118211594543254),(1762,117112082899092),(1764,563003283896442905),(1767,17181909221),(1768,69827176546359),(1770,140204444549345),(1773,68725181423645),(1775,139654017573038),(1778,2576140873485902440573578494033964),(1779,69822679785494),(1781,3691421725),(1782,139102651064525),(1785,1139528917520195737),(1786,1044953324808372359),(1787,1153060607593439420),(1788,14430101639),(1792,76776087821558519753834656),(1793,34088887230489),(1794,15101255815),(1800,85767745888281),(1801,1946361878),(1804,69823015346224),(1807,572004985123282969),(1808,138554371571901),(1811,127008022667411),(1816,53330475188253),(1818,125908847091925),(1823,828762947488784519),(1826,85768417222709),(1828,9445881507353288368288),(1833,887310291930628229),(1837,1139548160517439581),(1841,88520954478620),(1852,727940178971584252433408524294),(1858,15101280465),(1859,9445881522748464226476),(1860,127008694263955),(1867,999917328065290393),(1874,68723637747741),(1875,68723637723161),(1877,828762948495523990),(1878,855785096552431751),(1883,125908511531156),(1884,24740957986833),(1887,572025879535558743),(1888,88520953921552),(1905,105181121517887267174752284),(1906,572010485164728345),(1909,114905475432480),(1916,34087612129297),(1922,55528894382085),(1923,3837386660635610390535),(1925,1126026365982359730),(1927,1153060606586691772),(1929,47833453633555),(1930,33539064520742),(1932,53329065615377),(1938,30225285519868054475153412),(1943,722988418703555085364703068164),(1955,38386900045993434027507756),(1956,4027015221),(1957,123709689569425),(1975,1475820599486753849348),(1980,1040432131183337622),(1983,122060220588179),(1984,55528894382121),(1990,29017651170518961356374044),(1998,120960574496901),(2020,14631403599),(2024,855785096552431769),(2028,4685941425714160394281),(2030,224854221955118),(2031,29319882602901320837275694),(2038,53330475089945),(2043,574473094822445782560559775880),(2044,69827377856572),(2049,1040455223410622617),(2050,454896551270432809),(2053,572024229798355023),(2054,2109625644049131898388847865774084),(2075,222109872152620),(2076,34088887230481),(2083,238713322386726929),(2085,240189082819664412155060797484),(2092,53330475032593),(2093,53332018634781),(2094,47831507476487),(2104,55529364168745),(2107,69823015346208),(2108,68727664844845),(2109,3557064723),(2114,38387896242240906133602348),(2117,140754198904856),(2140,55528894308381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23720acd07b0d41 0x364473417595c6 0x78c00388ef0146 0x115c46188f90b46) (w 0xdc4186900481b3 0xec41f082e711ce 0x101441d8e871116 0x23ec55d86f50ff6)) (q (w 0x5d4086811101b2 0x23745d288b302ae 0x115c46188f90b46 0x9c00888f711a2) (w 0x3642c1886881b3 0x9c0be88f91186 0x36600888d108ae 0x36447c87531909))) (q (q (w 0x11206cc02711ee 0x28c33e855d0b42 0x23dc38180270a0e 0x23740f180d90786) (w 0x41c4149404582ae 0x21a41e1804b11ce 0x11606c88f7008a 0x23ea0abc1790fb9)) (q (w 0x375445988691c3e 0x55e0d281cb02ae 0xf0c0ab80a30a0d 0x44022859711a2) (w 0x11606c802711ee 0x36438186ff11b9 0x30f41924045808a 0x392463340a382f2)))) (q (q (q (w 0x360fc800d1e96 0x10a4058809708cd 0x13a462185c90902 0x234470f810e812f) (w 0x25a0abc8f70022 0x239c4288c0d0cfa 0x7b40ab907112b2 0xf0c0038b070aba)) (q (w 0x9c06c80450022 0x24c013401191ee 0x11447b801111f6 0x24e05188688023) (w 0x24a014c02911f5 0xe72049c86903ee 0x38fc5b2800f13ea 0x22ca04bc1f706fa))) (q (q (w 0x24c4348097015e 0x23dc01380d90022 0x21a40fb8029008a 0x23dc01380450022) (w 0x9e0ae88308023 0x23ca014cbef0f11 0x1443c40458812 0x3c9419a4093910a)) (q (w 0xfc32740979e92 0x8241b4403f8c9a 0x23d403788ce8147 0x22ac03788b8815f) (w 0x240403788d481b3 0x5d610d826e82af 0x5e61e6868b1ff1 0x238a0d2c2a51159))))) (q (q (q (q (w 0x3fb20e5c8cb00de 0x336207cc0f907e6 0x22da0f0c30f1a2a 0xe7c1af40238046) (w 0x1b1455841f9879a 0x386210ac8310662 0x21fa114c3bf0542 0xcc206ac8f301aa)) (q (w 0x542126c3110772 0x18c137c14b006a 0x29c2031c14b02a2 0x242142c3f10a9e) (w 0x1bc46640918bae 0x3de46ef429391da 0x4fc3318cdb0da6 0x724226821b0cc2))) (q (q (w 0x1e8c47788d11166 0x3a2410f42a18e52 0x7245a08e851976 0xa8406a88d111ba) (w 0x1bc47d42a1860a 0xa8415fc8d10563 0x32c0c742a18022 0x543c0831320f6)) (q (w 0x134240418f806a 0x13663285df0bb2 0x78c0a5818f02a1 0x8c42d78cc6831f) (w 0xb0e1f88a7112a6 0x44150836111f1 0xb160bf87be8543 0x121c2f681191dc5)))) (q (q (q (w 0x1b24377872d0bde 0x3e0413687ed1fda 0x1624189907b0196 0xc140a58151006a) (w 0x201c3eb87ef18f2 0xb9e15081e30c3a 0x2374428859d12c9 0xc264ac82e99102)) (q (w 0xa8615082e7060a 0x23ea173c2bf0021 0x23e4008806f0542 0x11403988d08543) (w 0xa6a039c0110542 0xa6e2db81e30d1a 0x21d2039c07311f1 0xecc0f042a1968a))) (q (q (w 0xfc46f38229082e 0x184464381d083c3 0x48402d8313003a 0x1f843c9879d00c6) (w 0x1eb43d487770eda 0x189c0a5815104de 0x16e0f180110bae 0x18e0c8852701f2)) (q (w 0x38d40078ca9115d 0xa842d18187134a 0xc14031866909f6 0x61e03981910022) (w 0x230a031c06300e5 0x149c0c38063031e 0x5ba031c0730322 0xc4c065907b13b2)))))) (q (q (q (q (q (w 0xd40c7878100b6 0x23240a58151002a 0x36418288870652 0x149c037819100c6) (w 0x18e0f1801100e6 0x5be0f1850d03c1 0x16a0c3c45b0021 0x440b780f90ae2)) (q (w 0x3e60c788ba80b7 0x16dc139834f0201 0xc1402d80f908ae 0x1cc0b781e3030e) (w 0x2342d4405b80c6 0x18c02d818701f3 0x19b40ac405b8022 0x88c3c140638022))) (q (q (w 0xdac47388510eb2 0x9b41d8841907d2 0x52c0a8810d042a 0x78c2f386d912b2) (w 0x81c10080110cda 0xc1403188b31102 0x31d439486d90506 0x16c0398a9303c6)) (q (w 0xa6c46840638022 0x8da031c05b00c6 0x3ee27d80fb1952 0x157c14982a91481) (w 0x291c7c085110ad2 0x215418980cb113a 0x52c4ac826f0f02 0xc1444380fb1192)))) (q (q (q (w 0x149c037819101b2 0x440f18c790c7e 0x3ec22d80f881f7 0x16c14180630022) (w 0x16e03980110db2 0xb72031c2d50039 0x1d743eb83070196 0x18e03187910f2a)) (q (w 0x4401c82e51751 0x8d41f986408197 0x52207dc66d0d4e 0x2f43b680570516) (w 0x1b043628313206e 0x255c1268bc9082e 0xf040eb8deb0866 0x1bbc685898a80af))) (q (q (w 0x191c26d849308f2 0x2f6538830f0d4a 0x131c39b86bd17ed 0x1432080c3f11ba2) (w 0x40434780bd03be 0x1144782801708ea 0x3f743b587f9100e 0x300c01d85d70f96)) (q (w 0x8a44cc891b0342 0x5e293830f07e2 0xfc73c86a50885 0x48415e86c5017b) (w 0x1f843b680030002 0x175c3d2879b0f5a 0x2ac419c86508007 0xc4c3b581218072))))) (q (q (q (q (w 0x1e44001801d0d8a 0xe2eb87ad0ed2 0x4843c08f6f0299 0xcd436283130416) (w 0x189c1df81df0662 0x1f8405e40038006 0x763d2879b0f5a 0x149c02b80170005)) (q (w 0x4fc0f6827e817b 0x328401c83d08243 0x149c2eb8c63003a 0x5c05e86110022) (w 0x1cc02d852700ae 0x16fc3ef880e802f 0x1bbc32684b1114e 0xfcc39987370d7a))) (q (q (w 0x16fc48940398d4e 0x1a94408851109e2 0xc6c08087ad0036 0xe41f882291332) (w 0x318c00e401b8bae 0xc30880cb017b 0xe400b85d70036 0x5e039805b0a4e)) (q (w 0x2f206fc1bf01bd 0x233405ec6110bae 0x87c007803301be 0x22ec43c89a51356) (w 0x4422a80ad00ae 0x9bc088804e80af 0x15a027c14b02a2 0xe202bc0110a86)))) (q (q (q (w 0x15e00880570a86 0xe400180cb0179 0x115402b80610036 0x1cc02d8011002e) (w 0x5e02d82b48007 0x54400a803500c5 0x77c17440158296 0x16c00b8305002a)) (q (w 0x1cc00880030cd2 0xc2b888d08007 0x16418c40038022 0x75c4ab8c5d0d8a) (w 0x5e008866d0782 0xc2200dca470a45 0x5e00880fb002e 0x4400b854311a1))) (q (q (w 0xc00b845501ba 0xe008807300b6 0x1bc47180cf1191 0x6643498562802f) (w 0x3a1430188390382 0x26ec3a780bb0582 0x40c46b86fb131a 0x5c07c8455000a)) (q (w 0x74c00d40178022 0xbec356401b8b3a 0xfc1838807105a 0x276404887ad0f5e) (w 0x19a430884210196 0x221c00d80150c4e 0x142404085a911c6 0x5c00885d7060a))))))) (q (q (q (q (q (q (w 0x259442a40158c7e 0x221c4ac88e30b3a 0xc1400a808d0b52 0x16c00180170a12) (w 0x23e400880730c7e 0x1374452809c8007 0x23a00ac1ed0eaa 0x5e61f800f00d2)) (q (w 0x21e200dc2a50005 0x232201cc88700de 0x724008806f009a 0x2bc0018aaf11a2) (w 0x232201fc0110036 0xeec653404d811a 0xab4165839100af 0xf0c0f18dc9157a))) (q (q (w 0x6e001801b007e 0x64416582a500ad 0x78c6e48abd055a 0x6e00d80030786) (w 0x17ba01fc56f0f15 0x19202bc5b50956 0x28940ce405b9d12 0x165c0e08c0d127e)) (q (w 0x2a743448c8c80c7 0x22ac06788a880cb 0x14b408a844480d3 0x11dc2dd84f5164a) (w 0x18e0f6806280e7 0x1f8c40480730af9 0x1842eb81f90f5e 0x28347fc849102ba)))) (q (q (q (w 0x237418280110786 0x20602088fa80e7 0x18402683051102 0x24646e808f8022) (w 0x1ce001801b00e6 0x268c2dd8533105d 0x7e419a8d2d041e 0x12440b5849b0bae)) (q (w 0x2441e18a0d1ff2 0x1ce001801b00e6 0x56067801510f1 0xcd4310815d012d) (w 0x1f340fc813717ce 0x5446140918786 0x4439487030db2 0xc03983050122))) (q (q (w 0x29ec14888ac802b 0x232c45e830510f6 0xc00d8091002a 0x33c468401580e6) (w 0x4400d81cb0123 0x232204bc073002a 0x4404b808d1bb6 0x235a04bc0150006)) (q (w 0x362020c0cf0082 0x29fc48d855d0242 0xe4020808d11ae 0x1cc00a81cb012e) (w 0xc008801b0786 0x574103818c802b 0x29fc2ba81f9066a 0x54461801b8786))))) (q (q (q (q (w 0x21ea020c0910006 0xa9446583050522 0x22f2039ca7b034a 0x5415280730036) (w 0x9a00dc0410006 0x18c43e40278786 0x41740fc80268083 0x6e00a80030036)) (q (w 0x23c039c011057e 0xbe40c2401b8036 0x1c0c46e859903c6 0x6c03980150006) (w 0x564bd80168007 0x9ea001c00310d1 0x10bc63485df1bf2 0x26bc290858d122e))) (q (q (w 0x4fc3f8401789f6 0x17644dc8afa8037 0x1ce27d819f0bbe 0x23e0e4844d0585) (w 0xe32048c2290201 0x25e22b801909de 0x27d204ecded002d 0x7f404183af05c2)) (q (w 0x7dc3d040ad8436 0x2f617180028177 0x22cc6f580bb1101 0x2ee4688003017a) (w 0x1cd406a83c12071 0x4cc03e884f12f2 0x35203ec00303fa 0x1f44588a7b1bd6)))) (q (q (q (w 0x234405d8011015e 0x86c7e8407d91ba 0x1cd445583e903fa 0x2be4678003096a) (w 0xc46e822d1165 0x1f446e80611186 0x1a7c47c40bb8022 0x2ec394807d096a)) (q (w 0x23ec12388b28177 0x143c640bd8006 0x18402680cb8022 0x2f403e88dd0022) (w 0x1f5205dc8dd0176 0x59205ec00301e2 0x356001816105ae 0xeba05dc0bb11dd))) (q (q (w 0x2b445540dd8256 0x1faa056c0030392 0x113421a8299085e 0x2b600180ad0392) (w 0x79c20d89b91051 0x27d447d82f11f3a 0xcec1d7824f03a6 0x1445981fd0436)) (q (w 0xc0418011015a 0x7a415b40df8392 0x157443a8f9d01e2 0x8c1e18a0d13ee) (w 0x149c0e480df02ea 0x2ec00186d9015a 0x66a056c0110c7e 0x44049884901e2)))))) (q (q (q (q (q (w 0x16bc57e88d50006 0xb4c20c873703ca 0xecc14282c70592 0xcb41148a130662) (w 0x18fc05d8943021a 0x12d405683f1061e 0x2b206fc0ad0c7e 0x4417380050f1a)) (q (w 0xfc442180df01f3 0x2ec05681c901f2 0x23431740ad8c7e 0x23447d40df8022) (w 0x40e25a801101f3 0xa1417882d30bd1 0x8640ff85d704a2 0x210c11888bb1332))) (q (q (w 0x16a41f882291426 0x20c0e4810311f2 0x18fc05d8003028a 0x4418780ad011a) (w 0xc8409680848207 0xd2c04686d91192 0x10740a98083185e 0x724001844d0532)) (q (w 0x18fc05d80ad0206 0x23c08141158022 0x2a34454408f822a 0x2b40478003020a) (w 0x2ee31f80bb0b6e 0x3760fe821b01b9 0x2b4047808d1172 0x72400180830022)))) (q (q (q (w 0x40c05d88f88207 0x40c31f88f9015e 0x2bc06e87c4815f 0x23c00180830392) (w 0x26fc197408f815a 0x23c04181c9089a 0x32c15f408f8006 0x1ac06a40ad8022)) (q (w 0x2372035c0030676 0x2b445940af845a 0x1c442b78380815b 0x135476040bb8786) (w 0x360c05d85b50bde 0x7f403581d30326 0x2b4035c0af0006 0x1447c40ad8006))) (q (q (w 0x2b405dc011015f 0x6047c640ad85ce 0x105c24885bd0b76 0xf0c7fc8a0d1216) (w 0x123c50640cb87e2 0x1f641e18c9d02f2 0x16dc75f878d1162 0x44002808f0006)) (q (w 0x35428480ca81ab 0x1447c88b3015a 0x2ec001806b0022 0x37c46e406b91a2) (w 0xc446482d908ae 0xc6008808f00d6 0x22a2056c4b51161 0x16dc05680970f1a))))) (q (q (q (q (w 0x1c0c008806b011e 0x18446140978062 0x1ac04b88dd0177 0x115c46140978022) (w 0x25e03580970197 0x421206ac7851181 0x28342b785610742 0x23c2db80d50786)) (q (w 0xc601886e900d6 0x7f401882ab11b9 0x441688003012e 0x2c4448d403191a2) (w 0x36403784fb0006 0x1ae00880310a4e 0x7a4078832b1089 0x402c43a82b9025a))) (q (q (w 0x1ba453d80ad0326 0x1ac04780030db2 0x221204bc0110062 0xc36c80bd010a) (w 0x446f3810d1bd6 0x37cc440408580d6 0xc40018deb010a 0xcc00e4085812e)) (q (w 0x30cc00b8611140e 0xfcc1f686270fb2 0x21d450f81dd1c62 0x21445888b71be6) (w 0xc0478527012e 0x5e035803109f6 0x69a00ec0691159 0xc1878331019e)))) (q (q (q (w 0x149c00b801d0062 0x379200bc5090062 0x8640dc80910bae 0xc0a288c711e6) (w 0x278c114830f0a4e 0x76047803107e2 0x9e42408483169d 0x21dc1988a470766)) (q (w 0x3f7c48d40698006 0x24435280690432 0xc3c00181450372 0x278c11485271bd6) (w 0x842034c03107e2 0x1bdc1428a171a9a 0x1a443f81e90bae 0x8a46f3810d003a))) (q (q (w 0xc00b86d91bd6 0x22cc0088031011e 0xec424c8652803b 0x285c2d2891b089e) (w 0x9e452386f70902 0x37ac01c812d03d2 0x1b6400e80d902ae 0x20c2f3806f0a4e)) (q (w 0x7600180110062 0x1a65468a7b1151 0xf0c0348c771191 0x5c018806f003a) (w 0x124454c401d8022 0x1bbc4d1841f0a26 0x3c143b584f30132 0x246c2eb811f0f96)))))))) (q (q (q (q (q (q (q (w 0x40435286471186 0x29c41148017028a 0xec03e830f0342 0x149c008801d07e2) (w 0x5e45980030062 0xe42ce81f70449 0x3640ab81cb1bd6 0x740088003002e)) (q (w 0x36200ec0310a4e 0x149c00e801714f6 0x47a00bc0110062 0xc0a286690372) (w 0x149c1f8830f0022 0x12ec4df401d8062 0x2cc437b848101c2 0x7a4523808304f2))) (q (q (w 0x74479887f025a 0x23c36c8003065a 0x5c33380110062 0x22042ce8224803b) (w 0x398c01888f911ba 0x1c4428403b8006 0x37ac01d4069821a 0x2ef200ec8b3003a)) (q (w 0xa01dc3f10c86 0x1ae00886d90dee 0x23c538803b0159 0x28200bc01d002e) (w 0x22ca00ec5750aca 0xc429382bf002e 0x55446140178022 0xee0018031002e)))) (q (q (q (w 0x16bc6a084ed14e5 0x220401d80718ebe 0x5c04183a303a6 0xdaa01dc0030062) (w 0xf0420b83e90366 0x74c11f803b1cc6 0x4cc0fe80830746 0x5e0188003002e)) (q (w 0x5c43a8a9310fd 0xcd410387d88063 0x3c401883c11236 0x22a201dc0170006) (w 0x94c001407d88ba 0x5c00886d904ca 0x416c19688a8810b 0x58c01d80850062))) (q (q (w 0x5c00886d904ca 0x7a401c403b8006 0xec06c830f12ae 0x1b6413281650a4e) (w 0xee00180170022 0x4247298eeb08d1 0x5940e98163010a 0x5c00886d904ca)) (q (w 0x16bc2268e270fee 0x4b401d800319d6 0x7a4035403b8006 0xc09380e500d7) (w 0xf044f68844810b 0x2140188017065a 0x1aa042c0031c4e 0x1ae001812701c2))))) (q (q (q (q (w 0x1f4035905b0061 0x389c03f8017010a 0xec03c806d001e 0x75442a406b8006) (w 0x389c03588f501b2 0x1fc03c806d001e 0x149c001803b00aa 0xee008801700de)) (q (w 0x236c4ba8c7d11b1 0x72c5388a930462 0x5c293803b115a 0x1b5c429403b8022) (w 0x2ee441489ed109a 0x32a45038b450522 0xc27d80170096 0x29400740558076))) (q (q (w 0x4cc0f48b311036 0x211c823887680d7 0x135441f407d802e 0x416c60585ef0fca) (w 0x6a430e8cc300fa 0x5c0998a0900d6 0x1f6001832f0906 0x231c1eb8a530e49)) (q (w 0x7940de8852810b 0x11a426985ef0eb2 0x9540428511083a 0x9c36a84ed0b5e) (w 0x1b6c0588bf30932 0x12ec019806d1952 0x1b6407080ed142e 0x9e4099801100de)))) (q (q (q (w 0x5c59d8003065e 0x21472288c2810b 0x15602a803b00fa 0x2d1401586d70de5) (w 0x5c00185090096 0x21ea015c34b0a4e 0x2824035884b0826 0x1f60018133002e)) (q (w 0x9542d283d70e49 0x126401386d511c2 0x12ec0198ca917e6 0x3840768a1702b6) (w 0xc1978133023a 0x236a013c0171676 0x2364199817101f6 0x275c85c88e10f9a))) (q (q (w 0x9c43d8ddb0782 0xac45e807d0bae 0xec001832f0906 0x9e02a8011002e) (w 0xae00b82f301a1 0x156464807b0731 0x1ee01d806b0005 0x13ec6dd8dc50901)) (q (w 0xf0402a80030266 0x1bc471807b0072 0x9c00885271512 0x1ee01d80030266) (w 0x17b41d88e5b02ad 0xbfc0f2841b0a52 0x126405885af10aa 0x12040ad86db17e6)))))) (q (q (q (q (q (w 0x37e41bc88c90976 0x7a407880e101da 0x1bc2938017142e 0xc0998a890022) (w 0x281c0198b1680fb 0x1541e08003002e 0x1f401c81dd0782 0x149c01388e300f6)) (q (w 0x9e01d801100de 0x5c59d802b1061 0x7dc1c780108057 0x3802019c003004e) (w 0x173c008806f0db2 0xc03580328077 0x38407681948067 0xce00180270066))) (q (q (w 0x281c45b8ddb1151 0x58401880471bd6 0x1b64132900312ba 0x7c409689830066) (w 0x4400b8003004e 0x283426188c680ab 0x154607803b0aba 0x9c0f880331052)) (q (w 0x1b14806403b8006 0x255c45880c50002 0x3c01585d71676 0xc402383c11bd6) (w 0x994801895d16d2 0x7c409680330db2 0x9c0018983087a 0x6aa000c011002e)))) (q (q (q (w 0x173c0968f7f03e2 0x132c58f402b8006 0x29c1d381cf0f7e 0x27c14a40319efe) (w 0xc42678f4b004a 0xac2fb8109003e 0x3dfc6a08ad10daa 0xcc01d8001181e)) (q (w 0xc0f8812d1306 0x362000c0270b9e 0x55a01dc0111236 0x9404f82951bb6) (w 0xc400f84cf1e96 0x232436a85f70212 0x3dfc6a0802b15a2 0xe41e0803b181e))) (q (q (w 0x4b40f885cf0002 0x1bc29380331306 0x600180270022 0x1faa013c06d0005) (w 0x9c6fa402b80f2 0x19b447740278cce 0xce00b80110063 0xcc015844d137d)) (q (w 0xc333832f004e 0x31f447540018002 0x31f426c4027802e 0x40088017004e) (w 0x401180030096 0xae53d80278022 0x5c00186d70fb1 0x102013c0270056))))) (q (q (q (q (w 0xae0a2804b052e 0x2912019c00111a1 0x1cdc4898a870966 0x8a454983f117b6) (w 0x16a45f580330b6e 0x138c046801711f2 0x44000802711ba 0x401384e314f6)) (q (w 0x1a7c019403b8022 0x5c47c8a930112 0xec16c85e709c6 0x40088027011a) (w 0x9c53d84e28077 0x9e01d80010022 0xe1a01dc04b0005 0x27d4020c42f0a92))) (q (q (w 0x108a023c07f02be 0xdc3d489b30fa6 0x9dc1df83b3059e 0xbfc4f6905914ce) (w 0xcc00c80270696 0xde00b82070022 0x57c09280410ffd 0x7d4078834b00fe)) (q (w 0xec475803710a6 0xcc002802711ba 0xc00880010126 0xc0788062806f) (w 0x440008093006e 0x12c36b884c806f 0x5c1e189ed0006 0x9a020c8dd006e)))) (q (q (q (w 0xc0fa80f1008e 0x1b5c00b40278082 0x9c01d887c8083 0xaa013c0370082) (w 0xdc00b80030dae 0x42e41664027804e 0xcc0028017028a 0xae0088003004e)) (q (w 0xf3c838804b11cd 0xc01380170056 0x4401980191186 0x9e760877a8007) (w 0x44001803b1709 0x15c4019402b802e 0x35c01bc01111f2 0x90201dc0010056))) (q (q (w 0x1b1c1e18a95193a 0x1a8c32e843d148a 0x324c75f86150bd6 0x232446086e90b6e) (w 0xdc001866d0cce 0x44015808d002e 0xde01b8aaf0076 0xdc46e80bb0065)) (q (w 0x2332019c0110056 0xac01988bf0182 0x5c00080030cde 0x16bc36140018022) (w 0x8740df848c8007 0x40438205063a 0x51c6fc89168023 0x5e00088f91c6a))))))) (q (q (q (q (q (q (w 0xae00b845b11f1 0xce00082490ee5 0x18b2015c02b11ed 0x44a08d39067a) (w 0xee0258868806f 0x295445983770dc5 0xdc46e867d0002 0xac00b88d10076)) (q (w 0x25a447d401791f2 0xac47c80170cfa 0xae0008774802f 0x9c418681ff068d) (w 0xa3c54382331426 0x91455683b1076e 0xfc43748bbd1fb2 0x6b47f640378002))) (q (q (w 0xfc40f18aad104e 0xa7c46840418dd2 0x318440183e6808f 0x3ada025c6e918ea) (w 0x105c1e4888105ea 0x5c15f88d107e2 0xbb444040558002 0x78c0eb88d111ba)) (q (w 0x18a02ac00100aa 0x1cc43d406b85ea 0x15602a803a80f3 0x4440806b11b9) (w 0x24b40eb81e300d7 0x15601d805500f7 0x29ba03ec48914b5 0x15447b40858af6)))) (q (q (q (w 0x1544110801080ab 0x2032008c205088e 0x2aaa044c00101ee 0x22ca047c00105ea) (w 0xacc175409180aa 0x884102824b0512 0x400840938002 0x401e88d08023)) (q (w 0xf6000803c812f 0xaea04bc0970121 0x103a04ccebf18c2 0x2e7a050c001063a) (w 0xec455e82f1064e 0x2840078227068e 0x5fc47d865f082a 0x95c47780991632))) (q (q (w 0x2f8c17a831d042e 0x1d6c00080170042 0x25c00b87030bce 0x26601d80910022) (w 0x23e04c808f11b9 0x5c04cc1931101 0x31342ae82808143 0x23ec65385d503e6)) (q (w 0x31e45cf82f3025e 0x23747538b290792 0x2845f187ab1102 0x40088021002e) (w 0xec02a8091011e 0x1d5c2fc4011812e 0xe4a02ac00110de 0x44216867d04ce))))) (q (q (q (q (w 0x17c2047c8dd0002 0x2734368851d0aba 0x10b433e839309a6 0x400880170e06) (w 0x46047803b03c6 0x25c409a8553001d 0x41bb831d080a 0xee09d8a6e802f)) (q (w 0x1de007807704c5 0x23e000823d10d1 0x11bc4df80b7164d 0xa341448129132e) (w 0x6fc04181c500ee 0x410e849d02a6 0x21a4468808f0bce 0xfc4001890a8123))) (q (q (w 0x8e468286c28007 0x4275409787e2 0x2960ee8ea48143 0x2341bf809711dd) (w 0x4404688fb0022 0x22cc468809110d2 0x46c47d409191ee 0x4404680911166)) (q (w 0x9ac355409191ee 0x11cc1cb83f50472 0xfc4525841718d6 0x230a053c82b03c6) (w 0x1edc64740ad8022 0x2f6c6628cc3151e 0xa8c2b585691836 0x16e424240b18002)))) (q (q (q (w 0x2c405bc5ed0be2 0x300c0e38c3b0226 0xfc4525814b082e 0x23447d80b183c6) (w 0x23ea05dc011015a 0x1fcc63c80f5014e 0x78c008808d0176 0x1f2048c0911166)) (q (w 0x9ac2f685f10b66 0x28341e380be80fb 0x24447b40a783c6 0x5b402e80288123) (w 0x362c6678395018e 0x3164245897d1b12 0x15b42f685f10b72 0xfc477c81d913c6))) (q (q (w 0x19f425288688053 0x29a02ec0910002 0x50c42840a78ad6 0x106205dcef915c6) (w 0xa444040bd973e 0x4446183f10176 0x2d1c6e782491576 0x230c47c845711a2)) (q (w 0xd1a014c0010022 0x1b4c03a801f0bca 0x89c218869108e2 0x16bc4c380b5001e) (w 0x23446238cd309a6 0xcc0538ba511f6 0x230c33e81e30052 0x17445980010022)))))) (q (q (q (q (q (w 0x41a0401f8122 0x17600083448053 0xd0a03ac0010875 0x41a340918002) (w 0x2ee00082f4814f 0x3aa05fc00101c5 0x407940c18002 0x31e000833c818b)) (q (w 0xc72068c00101fd 0x410940d58002 0x366000822681af 0x264a06ec00107b9) (w 0x422940df8002 0x38e000847c81c3 0xf4a072c0010929 0x424f40eb8002))) (q (q (w 0x3c600084a481db 0xeaa079c0010749 0x426840f58002 0x3fe00084e081f7) (w 0x322080c0010a2d 0x43d340c98002 0x4260008c1a8207 0x153208ac0010cb1)) (q (w 0x42a9411d8002 0x48600084a2823f 0x169a092c00104b5 0x42e041278002) (w 0x4d600085ca8253 0x18aa09bc0010c1d 0x432b413b8002 0x51e0008f2e8287)))) (q (q (q (w 0x19e20a4c0010ced 0x4348414d8002 0x556000826882a7 0x1aea0abc0010d65) (w 0x408341598002 0x56e0008706820f 0x1c020b6c0010e29 0x40c1416f8002)) (q (w 0x5d600083ac82e3 0x95a0bcc0010aa1 0x43a041818002 0x61600087648307) (w 0x712069c00101a5 0x43c741878002 0x2560008094831b 0x1cea0c7c0010385))) (q (q (w 0x42fc41918002 0x6660008374832b 0xc2a0cdc00106ed 0x4502419d8002) (w 0x3be00080ee833f 0xba07bc00101ed 0x42b3402f8002 0x69600084be8343)) (q (w 0x922085c0010215 0x410e41a78002 0x6ae000823c8353 0x76a0d6c0010dbd) (w 0x401041b38002 0x6e600082048043 0x1c7a0cbc001032d 0x424e41bd8002))))) (q (q (q (q (w 0x21e00080868383 0xf6a0e1c00109f9 0x40d841c58002 0x50600081408363) (w 0x4c20e3c0010a81 0x411741318002 0x62e000818a8393 0x1da000c00102ed)) (q (w 0x6ac0e081bf13be 0x237443480778352 0x115c31f801f11a2 0x67c69c4177815a) (w 0x21a4468809711ee 0x23e400f817711ba 0x23da0bbc0ad08ae 0x21a447d81cb833a))) (q (q (w 0x115c0bb88dd057e 0xa1a0bbc0ad003e 0x1a9c3528a13155a 0xb6437483f11452) (w 0x73e11c808d00c2 0x2ab436383150e15 0xfc4509849b0b8a 0x19b4374823918de)) (q (w 0x237431f807683a3 0x68c0784077803e 0x18403b88d083a7 0x237405681d311ee) (w 0x23ea03bc869003e 0x4430c808d03a2 0x3c05f816083a3 0x2fe0748121129e)))) (q (q (q (w 0x4860cf80e983e2 0x21a403b81d111ee 0x2b400f817711ba 0x5de00f88dc80ef) (w 0x2ef41db83c71001 0x20720e8c2451216 0x7dc09685cf1b6e 0x23420e9c59d01ba)) (q (w 0x23dc046806100b6 0x1dc0bb88ef000e 0xea03bc011015a 0x7c00888c3003a) (w 0x8e45a9401d87e2 0x1dac3d98c88803f 0x44c61d87ad0f4a 0x10640a883c5076a))) (q (q (w 0x22040eb8e031c26 0x7460188f9035e 0x149c04b81a9037e 0x760bb83f100ee) (w 0x18f43698e21014d 0x68406c843102a6 0x38140f6810b0b36 0xf2449e403b8b9e)) (q (w 0x23e401d88810af2 0x7447b844b0cfa 0x1ca400888c302ee 0x7402d88ee803b) (w 0x23da00ec72902ee 0x7415f88fb196a 0xca00ec1770a4e 0x1c47783f1003e))))))))) (q (q (q (q (q (q (q (q (w 0x44461806111ee 0x7c65a88fa803f 0x74468806111ee 0x4403b81771186) (w 0x134462401d9166 0x234c04688d6803f 0xee06280fc8067 0x136435808d10dd)) (q (w 0x21a201dc03b1039 0x2b422b88d105de 0x35447c80ff0412 0x155202dc01d010e) (w 0xec406a814b021a 0x7401081b9010e 0x704007405b80b6 0x740dc81a9026e))) (q (q (w 0x50406cc86900ef 0x1dc02640fd803a 0x237433380b90126 0x4436c80610032) (w 0x234400e80870352 0x68c04980d8809b 0x2b407e804d11ee 0x7401080870352)) (q (w 0x824075814e809b 0x43420b83e906de 0x6e404383b10296 0x2b4026801d0042) (w 0x66c5a3404d80b6 0x3fc34a872080b7 0x6640de832f00a2 0x60409f875910d2)))) (q (q (q (w 0x23e40268729003a 0x7242d786e480a3 0x15a4279811880ef 0x21e3eb83070ed6) (w 0x21c3c98059028d 0x186417c8c6b0f52 0x40da049c0ad009a 0x9c402c82a7010e)) (q (w 0x8c4049841b04ea 0x18641f483ed0f7e 0x2b463c8c7501aa 0x134336801d0042) (w 0x24c11d808680b3 0x2b4026861918d6 0x327403b8880810f 0xbc45cf8087076a))) (q (q (w 0x31d402c8fed082e 0x7409f802118f2 0x23e4028804d0cda 0x740c088ef11ba) (w 0x954624829c80a3 0x16606a8101001e 0x149c15f805111ed 0x5d425d405191ee)) (q (w 0x14ec7bf86950da2 0x7409f801b0a6e 0x6e02888f90b9e 0x1ba42b5807d14dd) (w 0x13cc2ba811880a3 0x3a5a03bc76b060e 0x35409b81991692 0x70c1f487bd003a))))) (q (q (q (q (w 0x21a400e81990002 0x1de30c807680fb 0x3c1c419840b03a1 0x35c3e987ad00ee) (w 0x5ec63c87a90f26 0x31845f186e90c32 0x84056807d18ea 0x604018804d003a)) (q (w 0x6c158801d009a 0x6e00e805b11ee 0x60447a879f11fd 0x4400f804d003a) (w 0x6e00d88d08063 0x16dc139809b0e91 0x219c3cf886a80ef 0x1f6026801d0302))) (q (q (w 0x21e07787631105 0x237403089f501c6 0x4dc22b80210172 0xc2049c01d0332) (w 0x2b403e809301ea 0x4c203ec01b003a 0x186400c8be300a2 0x115c026801d0042)) (q (w 0x237a026c01b015a 0x2b403e804d0796 0x18447b404d8036 0x13600d80ad009a) (w 0xc4028c08d11ed 0x16c00d8011009a 0x186c12f4011803a 0x3740bf80588037)))) (q (q (q (w 0xc6093827c803b 0x5e40188df9186d 0xc604e8ded0182 0x215a026c18b065d) (w 0x23e43748cc100e6 0x2344461804d0062 0x45402088f880b3 0x2fba02dc0310022)) (q (w 0x52c3d487691922 0x105c61d82a3076a 0x22da03ec3f11496 0x1cc01888750326) (w 0x1dba02dc05900b6 0x13e43f387b1191e 0x24e00881e3022a 0x90a02dc05b1185))) (q (q (w 0x9ac0498a3d0c22 0x4243788f1507ea 0x30ec4f181130546 0x1f40a584171806) (w 0x23341f880411fda 0x4540f1805b1156 0x2382020c01100b2 0x1e2018c8bd0062)) (q (w 0x22f420b80310792 0x1cc06d403187e2 0x22f4465804d0062 0x3a018c041115a) (w 0x38a020c15b024a 0x1660dc814102f2 0x23e40c9829110ad 0x16202dc089168a)))))) (q (q (q (q (q (w 0x4409f805b022a 0x6cc02e40599186 0x304071405b81a2 0x50402d8b43001e) (w 0x16401840738372 0x88407f804080b3 0x7140bf836f0412 0x234203cc1b901aa)) (q (w 0x354039405980b2 0x22f401e88ca80e7 0xbf2018c03100b2 0x17c420c85b91016) (w 0x77466783b51a62 0xf61f889e30ada 0x239c01e80a11101 0x22cc43480110062))) (q (q (w 0x202c23f869c807b 0x20c2268ff680b3 0x199c09681ab098a 0x440188509007a) (w 0x4401e8b8510d2 0x2c4459403d91ba 0xf446e8011022a 0xa8c084403d8062)) (q (w 0xf601e88f68113 0x34c44858c550111 0xfa420c8417193a 0x8406a813f06d6) (w 0x20c0c681628113 0x24e0a081b90266 0x80c5f6409d90d2 0x27b41f4810906e2)))) (q (q (q (w 0x2b606a82ff20b2 0x74045c08b001d 0x2b441e81eb034a 0x219406e866f0202) (w 0x15742b581fb09a6 0x32742f685ef0332 0x31d409f85090112 0x76008817d0042)) (q (w 0x31d482c83ed0159 0x25ec04540ad8042 0x20f40f581a50dca 0x19bc0808a47015a) (w 0x23e40a180dd10ca 0x5f409f855d0ad6 0x284432408b8022 0xf8c38740b18022))) (q (q (w 0x2b462c40c18dd2 0x19bc40584790182 0x16e404585f10162 0x4fc0be801d0b5e) (w 0x760108c0b18ea 0x224698819910ad 0x33ac1fd81828113 0x17c2045c199037a)) (q (w 0x19bc2b6834d00b2 0x16e4045886510ae 0x4fc00e80890b5e 0x440108c0b18ea) (w 0x38c069853a803b 0x7404e40598332 0x3c03a817e803b 0x35409f810106d6))))) (q (q (q (q (w 0x2da03ac1410372 0xdac0bf81c50752 0x4540dc813f00ea 0xc406a8509003a) (w 0x76008803d0042 0x2260a680e5001d 0x25200ec01d11b9 0x276435813301de)) (q (w 0x21ac04e80711105 0xf2409e40718042 0xdac0bf81c511fa 0x6e403a8883027e) (w 0x7446f8071022a 0x44018803d01aa 0xc60d8801d91a2 0x67c01ec11510d1))) (q (q (w 0x454050886880e3 0x1c204ec0110062 0x7bc05e40718022 0x61c44081dd07e2) (w 0x274038811510d2 0x276008801d0062 0x4cc00081b50115 0x21a40c3809d1166)) (q (w 0x740188071022a 0x4cc071401d8022 0x7600e88dc8063 0x58a038c2391069) (w 0x2d425d8461018a 0x7600e88d08117 0x27d403c409d8236 0x21ac46288b505c2)))) (q (q (q (w 0x7447c845705a2 0x1fe44a240a1813a 0x31042f59037091e 0x242c67a83ed0d4a) (w 0x1ba42db86690c22 0x2c600888e7015b 0x16dc47781051165 0x28447b80b110d2)) (q (w 0x3aaa050c09d003a 0x3162058c1b90412 0x1de04d80771d72 0x26e0dc82211d59) (w 0x26c044807709cd 0x15c4ec84870bde 0x71433481e302fe 0x149c05788f9133a))) (q (q (w 0x15e00881b90b6e 0x6e402b83630089 0x8e2db85270046 0x7429380790aad) (w 0x6e406a805b1aca 0x22d400e85270aae 0x28404e802311fa 0x158462c4023803a)) (q (w 0x9ac77285ef0572 0x742db81e30bd6 0x6c401180a10dd2 0x1160f480be8047) (w 0x15e00883cb117d 0x1a941e2831f0bd9 0x1c464c90770d4e 0x1c60ee83f10cd6))))))) (q (q (q (q (q (q (w 0x1de00e800511ed 0x23e203ccd4f1f39 0x78c1a6407780ee 0x32ac63a87a88113) (w 0x230a044c08903c6 0x1de00e845700ee 0x263c12c8fc915e1 0x22bc42e80ad20f2)) (q (w 0x2ec50586e90b6e 0x2f8c024409b8022 0x16dc37485eb1926 0x8404d87788093) (w 0x742db8a0b0092 0x282c0b888b48137 0x8c00e809b10d6 0x12400e409b80ee))) (q (q (w 0x8c04d81e30093 0x19bc271409b80ee 0x282c0248021115e 0x126008801d0a4e) (w 0x21c45a812b0129 0x124462886b099a 0xf2c4624087803a 0x1dc04d8049010e)) (q (w 0x41a024c023003a 0x4447340778022 0x25607d822a810f 0x3e7428f86d5030a) (w 0x3dc434409b8022 0x22cc1ae816c813b 0x26c03c88ef00e2 0x1c30b85b7033e)))) (q (q (q (w 0x2204434801103ba 0x23e404e808700ee 0x1c60248023003a 0x244115871b005d) (w 0x66c06a80ed01f6 0x222017c01102ae 0x3440d683e9144e 0x295439588b3005e)) (q (w 0x78c47c81071102 0x8c00e80710022 0x1d5c84540238092 0xbe2db872907ce) (w 0x8c3818049003a 0x1ebc01f85ec80e3 0x1204254890b07da 0x2ec500898f20f2))) (q (q (w 0x282c3748779115e 0x442db81e31702 0x1dc3ab815680ef 0x1c400e87030e52) (w 0xba011c0230092 0x12401180cb0e06 0x1584842402f803a 0x41e405c87b90bda)) (q (w 0x16dc0f180571242 0xbc37486d9003a 0x8c024801d0196 0x8e16888f6803b) (w 0x2372017c26102e5 0x117c222401d803a 0x1eac08884f71e26 0x15e0eb807c8093))))) (q (q (q (q (w 0x18a038c12302c1 0x358c05840638176 0x35402d811d1632 0x196334806480ef) (w 0x1e600e80cf10c1 0x13603c804d11a1 0x4d40b28b6906e5 0x740d581f1025a)) (q (w 0x173c01d407990d2 0x74c4408b3910a2 0xfc400e809711de 0x234447c807910d2) (w 0x17d45ad800e8077 0x60c5f980ff018a 0xc40e180d300b2 0x22cc0998199037a))) (q (q (w 0x234401d8869003a 0x3a400e403191f2 0xd44ca403b8356 0x9d41388a130026) (w 0xabc17980138466 0xc41f8800303a2 0xe6a001c0870cde 0x242c0e885af0c7e)) (q (w 0x40de836d07d2 0x84099819918ea 0xc400188b301aa 0x104400940018076) (w 0x11240e8804b055e 0x41e400e83f1039e 0xec33780310dd2 0x13400088bb010e)))) (q (q (q (w 0x14c077877a8007 0x4e00e81f1082e 0x66400983e902b1 0x4001863b0042) (w 0xc4026801d0bce 0x7c40c3400190d2 0x21a400e88f7033e 0x1512000c00111a2)) (q (w 0x12dc00e85e71a22 0xfc40438bbd1216 0x3c2a001c01d053e 0x4e45ea813b0436) (w 0x714092800f0a06 0x4406a81b90282 0xb1410480fe8027 0x4e06a81c50026))) (q (q (w 0x234402b81af1101 0x22ca018c001003a 0x23e446880310026 0x17c034814a8063) (w 0xc40d7888103ae 0x400e88d111f2 0x4fc0f682f68003 0xc0e688b31102)) (q (w 0x7402388d10002 0xf240eb90768003 0x7c407b80708007 0xfc40c482ae8063) (w 0xd60438001022e 0x108a01dc0630039 0x3843eb815103fe 0x19a401083b10606)))))) (q (q (q (q (q (w 0x1ecc02783008097 0xfb431287a50f5a 0x21c00084170836 0x184400e80610096) (w 0x4334802113b2 0x40c364404b810e 0x3d1c3d484f50d1a 0x192c5de404d9346)) (q (w 0xfc408b8b0106b6 0x16f401b404f8002 0x4043866f07ce 0xf2463c812e806f) (w 0x5ac02640538f56 0x1ba4043861100ca 0x31e4547404d8002 0x1ebc3d487e30092))) (q (q (w 0x31d4630804d0f56 0x21c37490790042 0x14a024c0350002 0xec43a404d83ae) (w 0x401a804d0092 0x12634480848077 0x172026c19901d1 0x115a029c011012a)) (q (w 0x41e435c40579216 0x21c00084570dd2 0xc60d5803080b3 0x230c07b8023006e) (w 0x400e88f700c2 0xdc02688b2806f 0x3d1c1b14037803a 0xf2402488ef02ba)))) (q (q (q (w 0x318483c88810096 0x22cc01081b900ee 0xdc434803b006a 0x230c01186e9010e) (w 0x400e88f700c2 0xde00e8121006b 0x37dc28e8f0f0151 0x27bc2ca802d018e)) (q (w 0x7401a87531a72 0x18c440402d8022 0x23e401b88690006 0x43c001c01d005a) (w 0x6c020403b806a 0x354003811f06d2 0xfa4752401b8336 0x23e403188810036))) (q (q (w 0x8401a801d005a 0xe01d80031166 0x74016c12110d1 0x1c477804f006a) (w 0xc4618457006a 0x224c012403b8002 0x27c1d881490122 0x310c2ae8c67141a)) (q (w 0x15c42885af09d2 0x3540d880591df2 0xec45980210336 0x115c00e81ed006a) (w 0x21a400080031186 0x230c22b8799006e 0x21aa000c0010006 0x2ffa001c1a70356))))) (q (q (q (q (w 0x760f481ab0106 0x96430806f10dd 0xe00081ab0006 0x4a2012c0010049) (w 0x58c4a781b3030a 0xafa01ac0f70106 0x3e405780378002 0x23da01dc8f70002)) (q (w 0x447d4041806e 0x268c1f18d1e8093 0x412a01fc561007e 0x335401f85ed15ca) (w 0x18443e389d9190e 0x74434403f8cd2 0x19a400c801f003b 0x12e0008041010e))) (q (q (w 0x37c01381e5007d 0x640c988570356 0xc443440278cd2 0xec025802711ba) (w 0x19a40208019003e 0x9e4598001010e 0x7c013807b1165 0x10404386690032)) (q (w 0x16d466b40278002 0x9e01388f6807f 0x3ec46b89f50645 0x35403980f700b6) (w 0xca020c0010372 0x401280410126 0x3c0648b14804b 0x27d4071403382f2)))) (q (q (q (w 0x35402d886901ee 0x5a400c40418372 0x94020801f011a 0x400880270c7e) (w 0x35420180a2804b 0x2a6c1b640418372 0x10408e80330442 0x18fc30b805b0092)) (q (w 0x9c01081b901aa 0xe2012c011004a 0x4c48081cd00ea 0x2340b4801911ae) (w 0x9c31f8025003e 0x382009c0110002 0x10c1fe8197019a 0xcc110836d06d2))) (q (q (w 0x6e406a805b023a 0x4c47b40198082 0x1bc01a88608027 0xe0248003011a) (w 0x39a00ec01d0119 0x398c04680050bce 0x20c064816702c6 0x7443f885701ee)) (q (w 0x760468013011e 0x21a4018819311b9 0x23400288f9003a 0x1aa001c0490006) (w 0x45c709808d174a 0xc02480371166 0x64046400391ee 0x44000861711ea)))))))) (q (q (q (q (q (w 0x33402181788033 0xff40cb802900ba 0xdb41b48049011a 0x35400980190436) (w 0x23c200cc0030372 0x6e400c88ff0156 0x4009800301aa 0x149450789b88007)) (q (w 0x6c4001401384ba 0x2ae40ca88688007 0x3a00cc0490076 0x2cc40af806d0056) (w 0x3e0be8ec10176 0x263c12c81bb10a1 0x234433780c3001e 0x2ec1c288f710d2))) (q (q (w 0x3e00188c3010e 0xa00ec3ef0149 0x26446e401f8ee2 0x23740248019001e) (w 0x7c2bf400f9166 0x21a40cf80451102 0x3d44618019001e 0xb3c515400f8092)) (q (w 0x21a200ccca7014e 0x20dc510400f801e 0x7dc0c8818f1d0a 0x96023800e803f) (w 0x28243e0802f129d 0x22043b8885100fe 0x1204012800511f2 0x7c0c880f7031e)))) (q (q (q (w 0x12403786d9001e 0x3c0e580110006 0x1646188690092 0x440018ba50229) (w 0xc17f8b72801f 0x9678c8002803f 0x1446e800f1165 0xec41db8018804f)) (q (w 0x541788fed0836 0x2c641a8885103d6 0x2f8c04c80250176 0x4545c2802303c6) (w 0x9c06a834b0092 0x400180050db2 0x23e200cc8dd0022 0x4a012c8f702aa))) (q (q (w 0x2ec08e8053085e 0x6a009c00301aa 0x23dc0cd8013080a 0x9c00c80250e06) (w 0x3842009c0030092 0x22cc02380010102 0x365200cc013000a 0x13a465383bd0aba)) (q (w 0x1dc4594885105e6 0x20444085d51d4a 0x84023802317c6 0x640b7834b000a) (w 0xc00080130092 0x4e28480059186 0x6600980510091 0x7401f8ca3036d))))) (q (q (q (q (w 0xf246c1856b17c6 0xc00281dd08ae 0xedc4ec8ca68037 0xc5f189ed20b2) (w 0x22c29d401d8002 0x640cf80f1025a 0xf2010c0490bc2 0x237400880030a4e)) (q (w 0x2cac43e40218042 0xa011c011000a 0x8c47788b31996 0x1b3437382df087a) (w 0x1f4447c83d50166 0x1d440ce86d9000e 0x8469d819b0b9a 0x4400980190092))) (q (q (w 0xc335801c8027 0x11400d8880803b 0x640cf88d111ba 0x21a200dc0870026) (w 0x3e00d88dd001e 0x51445980f500a9 0x64009820d0e06 0x6e0028001001e)) (q (w 0xb6c0f58adf0029 0x214412f861b1722 0x2c00480f306d2 0x23ec00b8405003a) (w 0x71c45980d50336 0x4c1068703000e 0x1400080030032 0x3c00d808711ba)))) (q (q (w 0x2600c800711de 0x2132005c01311a1 0x19c333800d003e 0x21942a3887d1baa) (w 0x23940ce87510472 0x2400c800711da 0xc00280110016 0xb400c40018002)) (q (w 0x34428400f8012 0x3c2a3801f1102 0x19ac024875100ce 0x2c00480190472) (w 0x23bc00280030002 0x22ca000c019000e 0x2400c804902de 0x2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h120 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,(R u79 Z1596 79),Z2481⟩,⟨⟨(R u100 Z186 100),(R (R Z3957 u56 56) u120 120),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1029,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u100 Z2689 100)⟩,⟨⟨Z506,Z4167,Z506,Z506⟩,(R Z1205 u56 56),(R u121 Z2102 121),(R Z3155 u117 117)⟩,⟨Z687,Z1435,Z2353,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1732,Z2560⟩,⟨⟨Z336,Z4043,Z336,Z336⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R (R Z2803 u117 117) u120 120)⟩,⟨(R Z538 u15 15),(R u121 Z1271 121),(R (R Z2167 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨Z717,(R u85 Z1478 85),Z2373,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z957 u17 17),Z1785,Z2600⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨Z558,(R Z1336 u122 122),(R u37 Z2278 37),Z3257⟩,⟨(R u79 Z766 79),(R u32 Z1512 32),(R Z2406 u15 15),Z3599⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3930,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z986 u81 81),(R u100 Z1854 100),(R Z2644 u123 123)⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,(R u85 Z1159 85),Z2046,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R Z614 u108 108),Z1373,Z2332,Z3319⟩,⟨Z795,(R Z1547 u96 96),(R u79 Z2427 79),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R Z1601 u96 96),Z2485⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,Z1039,(R u37 Z1908 37),Z2770⟩,⟨Z510,(R (R Z1233 u96 96) u120 120),Z2117,Z3178⟩,⟨(R (R Z697 u10 10) u142 142),(R Z1442 u96 96),Z2358,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z930 u81 81),(R u100 Z1750 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z370,Z4054,Z370,Z370⟩,(R u21 Z1082 21),Z1958,Z2825⟩,⟨(R u79 Z543 79),(R Z1282 u81 81),Z2183,Z3211⟩,⟨Z721,(R u85 Z1488 85),Z2379,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R u100 Z1797 100),Z2610⟩,⟨⟨(R u1 Z420 1),Z4123,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R Z1340 u122 122),(R u37 Z2291 37),(R Z3262 u123 123)⟩,⟨(R u79 Z772 79),(R u32 Z1516 32),(R u79 Z2412 79),Z3608⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3936 u56 56) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,Z992,(R (R u100 Z1866 100) u108 108),Z2649⟩,⟨⟨Z492,Z4145,Z492,Z492⟩,(R u85 Z1169 85),(R u100 Z2055 100),(R u57 Z3106 57)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1389 u123 123),Z2340,Z3323⟩,⟨(R u79 Z804 79),Z1553,Z2439,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3755,Z35,Z35⟩,(R Z906 u17 17),(R u32 Z1620 32),(R u57 Z2490 57)⟩,⟨⟨Z291,Z4025,Z291,Z291⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R (R Z2776 u53 53) u56 56)⟩,⟨Z516,(R u57 Z1242 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z701,(R u21 Z1449 21),Z2365,Z3488⟩⟩,⟨⟨⟨Z87,Z3865,Z87,Z87⟩,Z936,(R u100 Z1754 100),Z2583⟩,⟨⟨Z392,Z4058,Z392,Z392⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2850⟩,⟨Z547,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z756 79),Z1500,Z2383,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3914 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,(R u100 Z1801 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z437 65),(R (R Z4129 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1141 21),Z2009,(R u121 Z2942 121)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1355,(R u101 Z2313 101),Z3296⟩,⟨(R u79 Z776 79),Z1525,Z2416,Z3633⟩⟩,⟨⟨⟨Z178,Z3943,Z178,Z178⟩,(R (R Z1011 u28 28) u148 148),(R (R u100 Z1870 100) u108 108),Z2675⟩,⟨⟨Z498,Z4151,Z498,Z498⟩,Z1182,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u79 Z647 79),(R Z1393 u123 123),Z2344,Z3328⟩,⟨(R u79 Z810 79),(R u32 Z1560 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,Z922,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2541⟩,⟨⟨(R u79 Z331 79),Z4033,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z2798⟩,⟨Z528,(R u57 Z1254 57),Z2150,Z3199⟩,⟨Z709,(R u21 Z1458 21),Z2369,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3871,(R u1 Z92 1),(R u1 Z92 1)⟩,Z945,Z1758,(R Z2591 u122 122)⟩,⟨⟨Z400,Z4064,Z400,Z400⟩,(R u85 Z1107 85),(R u37 Z1973 37),(R (R Z2855 u117 117) u120 120)⟩,⟨Z554,Z1322,(R (R Z2220 u108 108) u123 123),Z3239⟩,⟨(R u79 Z762 79),Z1506,Z2390,Z3553⟩⟩,⟨⟨⟨Z149,Z3922,Z149,Z149⟩,Z981,Z1811,Z2636⟩,⟨⟨(R u65 Z447 65),Z4133,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1154 u151 151),(R (R Z2034 u36 36) u56 56),Z3052⟩,⟨Z603,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2322 101),(R (R Z3315 u96 96) u120 120)⟩,⟨Z790,Z1543,(R u79 Z2421 79),Z3641⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3951,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1017,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2682⟩,⟨⟨Z502,(R (R Z4163 u56 56) u120 120),Z502,Z502⟩,(R u32 Z1193 32),(R Z2086 u33 33),(R u121 Z3138 121)⟩,⟨(R u79 Z660 79),Z1428,Z2348,Z3359⟩,⟨Z818,(R Z1579 u15 15),Z2470,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,Z1597,(R Z2482 u108 108)⟩,⟨⟨(R u100 Z187 100),Z3958,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1036,Z1905,(R u100 Z2693 100)⟩,⟨Z507,Z1214,(R u121 Z2106 121),Z3158⟩,⟨(R (R Z692 u10 10) u142 142),Z1436,Z2354,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,(R (R Z1734 u33 33) u36 36),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u79 Z343 79),(R (R Z4046 u56 56) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1078 21),(R u101 Z1940 101),Z2806⟩,⟨(R u79 Z539 79),(R u121 Z1274 121),(R Z2168 u122 122),(R Z3207 u122 122)⟩,⟨Z718,(R u85 Z1482 85),Z2374,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z959 u17 17),(R (R Z1787 u33 33) u36 36),Z2601⟩,⟨⟨Z405,(R (R Z4120 u56 56) u120 120),Z405,Z405⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨Z562,(R Z1337 u122 122),(R u37 Z2284 37),(R Z3258 u123 123)⟩,⟨(R u79 Z767 79),(R u32 Z1513 32),(R Z2408 u15 15),Z3602⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3931,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z988 u81 81),(R u100 Z1857 100),(R Z2645 u123 123)⟩,⟨⟨Z488,Z4140,Z488,Z488⟩,(R u85 Z1166 85),(R u100 Z2048 100),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R Z615 u108 108),Z1375,Z2333,Z3320⟩,⟨(R u32 Z796 32),(R Z1549 u96 96),(R u79 Z2428 79),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,Z900,(R u32 Z1608 32),(R Z2486 u108 108)⟩,⟨⟨Z286,Z4018,Z286,Z286⟩,Z1040,(R u37 Z1909 37),Z2771⟩,⟨Z511,(R (R Z1234 u96 96) u120 120),Z2122,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z698,(R Z1443 u96 96),Z2359,Z3447⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z932 u81 81),(R u100 Z1751 100),Z2574⟩,⟨⟨Z372,Z4055,Z372,Z372⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u79 Z544 79),Z1288,Z2188,Z3225⟩,⟨Z722,(R u85 Z1490 85),Z2380,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R u100 Z1798 100),Z2613⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1341,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨(R u79 Z773 79),Z1517,Z2413,Z3610⟩⟩,⟨⟨⟨Z175,Z3937,Z175,Z175⟩,Z995,(R u100 Z1867 100),Z2651⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,(R u85 Z1170 85),(R Z2061 u120 120),(R u57 Z3111 57)⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1390 u123 123),Z2341,Z3325⟩,⟨(R u79 Z805 79),(R u32 Z1554 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z908 u17 17),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z295 u69 69),Z4026,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1050 21),(R Z1931 u166 166),(R (R Z2777 u53 53) u56 56)⟩,⟨Z520,(R u57 Z1245 57),(R (R (R Z2142 u10 10) u58 58) u170 170),Z3186⟩,⟨Z702,(R u21 Z1452 21),Z2366,Z3491⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z941,Z1755,Z2586⟩,⟨⟨Z394,(R (R Z4061 u56 56) u120 120),Z394,Z394⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2851⟩,⟨Z548,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z757 79),(R u32 Z1501 32),Z2385,Z3546⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,Z972,Z1808,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1142 21),Z2011,(R u121 Z2943 121)⟩,⟨Z592,Z1358,(R u101 Z2316 101),Z3302⟩,⟨Z777,Z1532,(R u79 Z2417 79),Z3635⟩⟩,⟨⟨⟨Z179,Z3944,Z179,Z179⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u100 Z2676 100)⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,(R u32 Z1187 32),(R u57 Z2074 57),(R Z3129 u53 53)⟩,⟨(R u79 Z648 79),Z1422,Z2345,Z3351⟩,⟨(R u79 Z812 79),(R u32 Z1562 32),Z2464,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2547⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2799⟩,⟨Z532,(R Z1256 u17 17),Z2161,Z3200⟩,⟨Z710,(R u21 Z1461 21),Z2370,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3872,(R u1 Z102 1),(R u1 Z102 1)⟩,Z946,(R Z1763 u97 97),(R Z2592 u122 122)⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R (R Z2856 u117 117) u120 120)⟩,⟨(R u79 Z555 79),Z1325,(R (R Z2221 u108 108) u123 123),Z3245⟩,⟨(R u79 Z763 79),Z1507,Z2394,Z3557⟩⟩,⟨⟨⟨Z152,Z3923,Z152,Z152⟩,Z982,(R Z1817 u97 97),Z2639⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1156 85),(R (R Z2036 u36 36) u56 56),Z3096⟩,⟨Z605,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2325,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u32 Z791 32),Z1544,(R u79 Z2424 79),Z3642⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3952,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1020,(R u101 Z1889 101),(R u100 Z2683 100)⟩,⟨⟨Z503,(R (R Z4164 u56 56) u120 120),Z503,Z503⟩,Z1194,(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨(R Z669 u69 69),Z1429,Z2349,Z3375⟩,⟨Z821,(R u79 Z1591 79),Z2471,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,Z897,(R u79 Z1598 79),(R Z2483 u108 108)⟩,⟨⟨Z188,Z3959,Z188,Z188⟩,Z1037,(R u37 Z1906 37),(R Z2695 u120 120)⟩,⟨Z508,Z1220,(R u121 Z2109 121),Z3166⟩,⟨(R (R Z693 u10 10) u142 142),Z1440,Z2355,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R (R Z1735 u33 33) u36 36),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u79 Z346 79),Z4048,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1080 21),(R u101 Z1941 101),Z2823⟩,⟨Z541,(R u121 Z1277 121),(R (R Z2169 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨Z719,(R u85 Z1484 85),Z2375,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z960 u17 17),(R (R Z1788 u33 33) u36 36),Z2606⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,Z1128,(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨Z565,(R Z1338 u122 122),(R u37 Z2287 37),(R Z3259 u123 123)⟩,⟨(R u79 Z768 79),(R u32 Z1514 32),Z2409,Z3603⟩⟩,⟨⟨⟨Z172,Z3932,Z172,Z172⟩,Z989,(R u100 Z1860 100),(R Z2646 u123 123)⟩,⟨⟨Z489,Z4141,Z489,Z489⟩,(R u85 Z1167 85),(R u100 Z2050 100),(R (R Z3104 u108 108) u122 122)⟩,⟨(R Z616 u108 108),Z1381,Z2335,Z3321⟩,⟨(R u32 Z797 32),(R Z1550 u96 96),Z2429,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u32 Z1609 32),(R Z2487 u108 108)⟩,⟨⟨Z287,Z4023,Z287,Z287⟩,Z1041,(R u37 Z1910 37),(R (R Z2774 u53 53) u56 56)⟩,⟨Z512,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z699,(R Z1445 u96 96),Z2361,Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z933 u81 81),(R u100 Z1752 100),Z2579⟩,⟨⟨Z383,Z4056,Z383,Z383⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u79 Z545 79),Z1293,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3227⟩,⟨Z723,(R u85 Z1493 85),Z2381,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u100 Z1799 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4125,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1352,(R u101 Z2310 101),Z3291⟩,⟨(R u79 Z774 79),Z1518,Z2414,Z3613⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3938,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1001,(R (R u100 Z1868 100) u108 108),Z2656⟩,⟨⟨Z496,Z4147,Z496,Z496⟩,(R u85 Z1171 85),Z2064,(R u57 Z3112 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1391 u123 123),Z2342,Z3326⟩,⟨(R u79 Z807 79),(R u32 Z1557 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,Z920,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121)⟩,⟨⟨(R Z296 u69 69),(R (R Z4030 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),Z2796⟩,⟨Z521,(R u57 Z1248 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3187⟩,⟨Z705,(R u21 Z1455 21),Z2367,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,Z943,Z1756,(R Z2588 u122 122)⟩,⟨⟨Z395,Z4062,Z395,Z395⟩,(R u85 Z1105 85),(R u37 Z1971 37),Z2852⟩,⟨(R u79 Z550 79),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R Z2217 u108 108) u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z760 79),(R u32 Z1503 32),Z2387,Z3547⟩⟩,⟨⟨⟨Z141,Z3917,Z141,Z141⟩,Z979,Z1809,Z2630⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1143 21),Z2020,(R u121 Z2944 121)⟩,⟨Z594,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R Z3312 u96 96) u120 120)⟩,⟨Z788,Z1533,(R u79 Z2418 79),Z3637⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3945,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),Z2677⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,Z1188,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z651,Z1423,Z2346,Z3352⟩,⟨Z814,Z1566,Z2465,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,Z1712,Z2551⟩,⟨⟨(R u79 Z334 79),Z4039,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),(R (R Z2800 u117 117) u120 120)⟩,⟨(R Z533 u15 15),(R u121 Z1265 121),(R (R Z2164 u108 108) u122 122),Z3204⟩,⟨Z714,(R Z1470 u157 157),Z2371,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,Z1765,(R Z2593 u122 122)⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,(R u85 Z1109 85),(R Z1983 u167 167),(R u57 Z2923 57)⟩,⟨(R u79 Z556 79),Z1326,(R Z2222 u123 123),Z3246⟩,⟨(R u79 Z764 79),Z1510,Z2399,Z3560⟩⟩,⟨⟨⟨Z155,Z3924,Z155,Z155⟩,(R Z983 u81 81),(R u100 Z1845 100),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z450 65),(R (R Z4137 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1157 85),(R u100 Z2042 100),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z612,Z1369,Z2329,Z3317⟩,⟨(R u32 Z793 32),Z1545,Z2425,Z3644⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z1023,(R u101 Z1891 101),(R u100 Z2687 100)⟩,⟨⟨Z504,Z4165,Z504,Z504⟩,(R u32 Z1196 32),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨Z671,Z1430,Z2351,Z3424⟩,⟨(R Z829 u96 96),Z1592,Z2475,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3747,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z898,(R u79 Z1599 79),(R Z2484 u108 108)⟩,⟨⟨(R Z270 u5 5),Z3960,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1038,(R u37 Z1907 37),Z2753⟩,⟨Z509,(R (R Z1230 u96 96) u120 120),(R Z2112 u97 97),Z3168⟩,⟨(R (R Z694 u10 10) u142 142),(R Z1441 u96 96),Z2356,Z3441⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z929,(R u100 Z1749 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z349 u69 69),Z4049,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1081 21),Z1957,Z2824⟩,⟨Z542,(R u121 Z1280 121),Z2170,(R Z3210 u122 122)⟩,⟨Z720,(R u85 Z1487 85),Z2378,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z962 u17 17),(R u100 Z1796 100),Z2607⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨Z570,(R Z1339 u122 122),(R u37 Z2290 37),(R Z3260 u123 123)⟩,⟨(R u79 Z771 79),(R u32 Z1515 32),Z2411,Z3606⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,Z990,(R (R u100 Z1865 100) u108 108),Z2647⟩,⟨⟨Z491,(R (R Z4144 u56 56) u120 120),Z491,Z491⟩,(R u85 Z1168 85),Z2052,Z3105⟩,⟨(R Z617 u108 108),Z1384,Z2336,Z3322⟩,⟨(R Z799 u15 15),(R Z1552 u96 96),Z2435,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3753,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z903,(R u32 Z1614 32),Z2488⟩,⟨⟨Z288,Z4024,Z288,Z288⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R (R Z2775 u53 53) u56 56)⟩,⟨Z515,(R u57 Z1239 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z700,(R Z1446 u96 96),Z2362,Z3473⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z934 u81 81),(R u100 Z1753 100),Z2580⟩,⟨⟨Z391,Z4057,Z391,Z391⟩,(R Z1102 u150 150),(R u37 Z1961 37),Z2849⟩,⟨Z546,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u79 Z751 79),Z1496,Z2382,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u100 Z1800 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1353,(R u101 Z2311 101),Z3293⟩,⟨(R u79 Z775 79),Z1519,(R u79 Z2415 79),Z3632⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3939,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1008,(R (R u100 Z1869 100) u108 108),Z2662⟩,⟨⟨Z497,(R (R Z4150 u56 56) u120 120),Z497,Z497⟩,Z1180,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R u79 Z645 79),(R Z1392 u123 123),Z2343,Z3327⟩,⟨(R u79 Z808 79),(R u32 Z1558 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,Z921,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z2797⟩,⟨Z522,(R u57 Z1251 57),Z2148,Z3198⟩,⟨Z706,(R u21 Z1456 21),Z2368,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3870,(R u1 Z91 1),(R u1 Z91 1)⟩,Z944,Z1757,(R Z2589 u122 122)⟩,⟨⟨Z399,Z4063,Z399,Z399⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R (R Z2853 u117 117) u120 120)⟩,⟨(R u79 Z551 79),Z1317,(R (R Z2219 u108 108) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),(R u32 Z1504 32),Z2388,Z3550⟩⟩,⟨⟨⟨Z146,Z3918,Z146,Z146⟩,Z980,Z1810,Z2632⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),Z2026,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z599,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2320 101),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u32 Z789 32),Z1536,Z2420,Z3639⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R u100 Z2681 100)⟩,⟨⟨Z501,(R (R Z4162 u56 56) u120 120),Z501,Z501⟩,(R u32 Z1190 32),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R u79 Z656 79),Z1424,Z2347,Z3357⟩,⟨Z816,Z1571,Z2469,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,Z1729,Z2557⟩,⟨⟨(R u79 Z335 79),Z4041,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1076,(R u101 Z1938 101),(R (R Z2802 u117 117) u120 120)⟩,⟨(R Z534 u15 15),(R u121 Z1268 121),(R (R Z2166 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨Z715,(R u85 Z1475 85),Z2372,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,Z1782,Z2594⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨(R u79 Z557 79),Z1328,Z2276,Z3252⟩,⟨(R u79 Z765 79),(R u32 Z1511 32),(R Z2404 u15 15),Z3598⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R Z985 u81 81),(R u100 Z1848 100),(R Z2642 u123 123)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R u85 Z1158 85),(R u100 Z2044 100),(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z613 u108 108),Z1372,Z2330,Z3318⟩,⟨(R u32 Z794 32),Z1546,(R u79 Z2426 79),Z3645⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3954,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1024,(R u101 Z1895 101),Z2688⟩,⟨⟨Z505,Z4166,Z505,Z505⟩,(R u32 Z1199 32),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨Z681,Z1434,Z2352,Z3425⟩,⟨Z883,(R u79 Z1595 79),Z2477,Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
