import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2753182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (lf 7315267629) (lf 1531274456545771540) (lf 2056371)) (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 33538661720085) (lf 68725718491165) (lf 1720444884026638398)) (node (lf 954862087519248530) (lf 4228358193) (lf 123710025113761) (lf 3309861)) (node (lf 55528894341157) (lf 7315529805) (lf 136904835915945) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 3441023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707709976289488437388) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 44533509398537) (lf 139653010145376) (lf 44533509398537) (lf 44533509398537)) (lf 846777897163456660) (lf 139103322218701) (lf 141304157634784)) (node (lf 1270046982634954770) (lf 13758931077) (lf 59930162520133) (lf 3309867)) (node (lf 1026919682631049348) (lf 5436465223) (lf 13429788191944442740780) (lf 3342685))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 136904298930389) (lf 16980599003)) (node (lf 82814444134824463330082835) (lf 4094124061) (lf 69825498701903) (lf 3358983)) (node (lf 103914654638229) (lf 15503909063) (lf 1892455) (lf 3211583)) (node (lf 22542605918217) (lf 16040845519) (lf 13503584176538181550126) (lf 3424613))) (node (node (node (lf 1140924421) (lf 1474612) (lf 1140924421) (lf 1140924421)) (lf 97318524493969) (lf 1810525) (lf 141304224768189)) (node (lf 5704491029) (lf 103916399665309) (lf 14967070935) (lf 3293463)) (node (lf 999887088542466190) (lf 972891882010476680) (lf 9076870067985174806694) (lf 3342661)) (node (lf 128105521160329) (lf 15101206673) (lf 1657385143260282928) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 4094009357) (lf 121510330785989) (lf 1126035161941164210)) (node (node (lf 95118293049477) (lf 138552693194836) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136010772) (lf 105181121531399715726917660) (lf 9445881521099734106302)) (node (lf 5838659591) (lf 175926021685296) (lf 9445746397716005191888) (lf 3309863)) (node (lf 10773348923201055662084) (lf 7315628109) (lf 15638241449) (lf 3359063))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 8191327264458147414166) (lf 1153058410315186360)) (node (node (lf 10035389090457605734408) (lf 139653278580836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16644513960) (lf 121510330736797) (lf 3227907)) (node (lf 12550643867) (lf 125908377247941) (lf 59930162274341) (lf 3227955)) (node (lf 56627600613383) (lf 7449731143) (lf 139104127393965) (lf 3342687))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 3288719401) (lf 6376104027) (lf 16846119099)) (node (lf 14161191059) (lf 68723570860061) (lf 12913288357932669026382) (lf 3293449)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 13208364209916567371846) (lf 3350935)) (node (lf 10920688686960707141640) (lf 6510223439) (lf 140203773255855) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 126455917625396) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 68725718605909) (lf 1153060609606910140)) (node (lf 46732801187861) (lf 139100905971885) (lf 17114587351) (lf 3424537)) (node (lf 999903581216882830) (lf 1044953874766004360) (lf 57731273498665) (lf 3342663)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 1007699) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 972894631594852500) (lf 17114783975)) (node (node (lf 9731956871) (lf 126458199326806) (lf 9731956871) (lf 9731956871)) (lf 99517816152213) (lf 139103322218715) (lf 9408965512754617893054)) (node (lf 117657878806662) (lf 55531042086981) (lf 9445746397715736690848) (lf 3424553)) (node (lf 99517145063557) (lf 14832738501) (lf 8389501029) (lf 3490135))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 138555109113976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254890043) (lf 8265136760400524181660) (lf 3318163)) (node (lf 12550627475) (lf 56630687948871) (lf 13134568226422339960868) (lf 3391797)) (node (lf 96218610196615) (lf 7449731087) (lf 8523735143) (lf 3473761))) (node (node (node (lf 11208351879) (lf 1376296) (lf 11208351879) (lf 11208351879)) (lf 3288703017) (lf 8255168603) (lf 68726792364093)) (node (lf 14161240211) (lf 4094009373) (lf 15101321435) (lf 3326221)) (node (lf 8117414157133615890572) (lf 14564253893) (lf 128108608413863) (lf 3473729)) (node (lf 10920940892388331913224) (lf 53331750395921) (lf 7449976913) (lf 3506535))) (node (node (node (lf 11342520453) (lf 1753174) (lf 11342520453) (lf 11342520453)) (lf 1378133375302656018) (lf 68725987057749) (lf 2089087)) (node (lf 117108525670547) (lf 1135011022429847708) (lf 53332690051153) (lf 3162395)) (node (lf 123705863938193) (lf 181425459019852) (lf 8121032805) (lf 3260747)) (node (lf 163831125229612) (lf 14698586323) (lf 679987) (lf 3424627)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 52232641470535) (lf 25233924200)) (node (node (lf 11745222791) (lf 125359358771296) (lf 11745222791) (lf 11745222791)) (lf 846777897163571364) (lf 139103053766813) (lf 141304224751841)) (node (lf 18790662164) (lf 1459212463857246212) (lf 194620404039779) (lf 3162411)) (node (lf 125906229502117) (lf 14832738445) (lf 8389500973) (lf 3490139))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 15101272279) (lf 8523833435)) (node (lf 1543675923) (lf 12819325083) (lf 53332690034775) (lf 3449251)) (node (lf 10478020865789331144716) (lf 1468229558850871302) (lf 1062977070778040484) (lf 3522869)) (node (lf 95668787273862) (lf 14027448463) (lf 8523735087) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 125355600674856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 16846135515) (lf 14020088513050138345532)) (node (lf 3556941843) (lf 68723570810925) (lf 140202833862863) (lf 3522833)) (node (lf 14966595735) (lf 15637995657) (lf 9076870068535266394278) (lf 3178821)) (node (lf 128105521160359) (lf 15101206735) (lf 7315726417) (lf 3309933))) (node (node (node (lf 42333143965709) (lf 2031736) (lf 42333143965709) (lf 42333143965709)) (lf 102266662445202) (lf 68725987057693) (lf 69826438225983)) (node (lf 117110136348821) (lf 1432213954964701230) (lf 193520556818512) (lf 3522845)) (node (lf 29139809902597) (lf 14631420108) (lf 136904835916005) (lf 3293521)) (node (lf 12483674284) (lf 14698569875) (lf 2023635) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (lf 4094009381) (lf 1531270608053633044) (lf 1859795)) (node (node (lf 95117487743109) (lf 125358553464916) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136125476) (lf 105181121531399715726983244) (lf 141304358985951)) (node (lf 954862087519248516) (lf 175926021685296) (lf 141302345490593) (lf 3326245)) (node (lf 55528357404677) (lf 6241755205) (lf 15638257833) (lf 3473749))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 1540282755446259734) (lf 141303956185273)) (node (node (lf 10035244958226898321416) (lf 126459138850916) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 136901614280873) (lf 123709890863261) (lf 3162371)) (node (lf 1270064576834273307) (lf 15369674949) (lf 59930162520101) (lf 3326251)) (node (lf 1368103) (lf 6376005711) (lf 139104127590605) (lf 3211615))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 16711885013) (lf 16980598971)) (node (lf 10134659219) (lf 8389107771) (lf 69825364451415) (lf 3383707)) (node (lf 121506840682645) (lf 14430036103) (lf 61029808365639) (lf 3277119)) (node (lf 26940786663433) (lf 16040714383) (lf 140203773452495) (lf 3457381))) (node (node (node (lf 2751537157) (lf 117659824472116) (lf 2751537157) (lf 2751537157)) (lf 97318390276241) (lf 53332555817045) (lf 141304224653533)) (node (lf 3556941829) (lf 139100906021045) (lf 17114587355) (lf 3326231)) (node (lf 999903581619568790) (lf 1044949476048404616) (lf 1908841) (lf 3211591)) (node (lf 8560081976655523119240) (lf 1728595) (lf 1657385142991847472) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3309947) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 121510330671253) (lf 17114800375)) (node (node (lf 112710479093893) (lf 139652204838996) (lf 112710479093893) (lf 112710479093893)) (lf 103916265447603) (lf 105181121517887267174711324) (lf 9445881521099733975230)) (node (lf 1252047976952643590) (lf 21475344432) (lf 8302034753247350751392) (lf 3326247)) (node (lf 10773348927599370608644) (lf 14027432133) (lf 16712016041) (lf 3408215))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 9076798002144061571222) (lf 1153058410315055288)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228358203) (lf 139103053717661) (lf 3252619)) (node (lf 14698127515) (lf 125908377182341) (lf 13134568226422340206660) (lf 3309875)) (node (lf 1324083581899038726) (lf 5302181903) (lf 130307430383788) (lf 3375457))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 3288719401) (lf 6241869907) (lf 1144052860663316666)) (node (lf 10403111059) (lf 4094074925) (lf 12913288357382577635406) (lf 3178765)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 13208364209916567371814) (lf 3375425)) (node (lf 10920940892388331929636) (lf 53331750412305) (lf 139654017630414) (lf 3408231))) (node (node (node (lf 9731907719) (lf 138550545711156) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 51133398294557) (lf 1153060609606779068)) (node (lf 46732801122309) (lf 139100905971869) (lf 17114587343) (lf 3473689)) (node (lf 10805813393) (lf 647245) (lf 8121032807) (lf 3162443)) (node (lf 385069) (lf 6107619411) (lf 1007667) (lf 3539313)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 11879686285) (lf 990909030104334484) (lf 17114783959)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 103916265447589) (lf 123709890977949) (lf 141304359002361)) (node (lf 1543675913) (lf 55530505150469) (lf 9445746396616225063072) (lf 3457321)) (node (lf 125906229469349) (lf 15906480325) (lf 7315693645) (lf 3539287))) (node (node (node (lf 13221798021) (lf 125353990062096) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 123709622509781) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 139654620758136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228341811) (lf 9298167940976811278492) (lf 3326211)) (node (lf 14698111123) (lf 47834057990151) (lf 130307766132933) (lf 3424565)) (node (lf 127005338443943) (lf 14027448519) (lf 7449927759) (lf 3490145))) (node (node (node (lf 11208417415) (lf 116559507521576) (lf 11208417415) (lf 11208417415)) (lf 3288703017) (lf 6376087579) (lf 1711436586065690716)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 123710025162959) (lf 3211535)) (node (lf 10805797015) (lf 15637995717) (lf 127008828350631) (lf 3506497)) (node (lf 101716168335525) (lf 5436448785) (lf 7449976881) (lf 3539303))) (node (node (node (lf 11342585993) (lf 1835104) (lf 11342585993) (lf 11342585993)) (lf 12550840499) (lf 53332555767837) (lf 69827243663455)) (node (lf 117110136283283) (lf 1564735) (lf 1585320401457348688) (lf 3244315)) (node (lf 1351717) (lf 1695949) (lf 7047258153) (lf 3293515)) (node (lf 1433773) (lf 14295916691) (lf 1666398938913718322) (lf 3506547)))) (node (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 52232641372183) (lf 25233924200)) (node (node (lf 13892968591) (lf 126458870415456) (lf 13892968591) (lf 13892968591)) (lf 846777897163571348) (lf 123709890928845) (lf 141304291885304)) (node (lf 153933104447496) (lf 1459221259950268420) (lf 15504023779) (lf 3195179)) (node (lf 125906229436549) (lf 15906480269) (lf 7315497005) (lf 3178845))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 136904298930391) (lf 8523833403)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 69825498701915) (lf 3514795)) (node (lf 10478164998020038606868) (lf 14430101703) (lf 1044961022799544484) (lf 3178813)) (node (lf 126455515504774) (lf 14966972615) (lf 7449731119) (lf 3342691))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 401449) (lf 16846151899) (lf 1711436585126035516)) (node (lf 5704425491) (lf 68723570810909) (lf 15101321423) (lf 3522835)) (node (lf 14966546583) (lf 14027366537) (lf 8781695141208057757862) (lf 3195205)) (node (lf 101716168319113) (lf 14027448465) (lf 7047094321) (lf 3342701))) (node (node (node (lf 24740957888517) (lf 2064508) (lf 24740957888517) (lf 24740957888517)) (lf 1482805) (lf 68725718556749) (lf 1720444884832075870)) (node (lf 117110136283269) (lf 17114325179) (lf 193520556802128) (lf 3178789)) (node (lf 55528894308389) (lf 1679437) (lf 15638257893) (lf 3342673)) (node (lf 1417261) (lf 1744981) (lf 2023603) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (lf 3020201997) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125460) (lf 105180088500219139439820828) (lf 141304358887647)) (node (lf 1237015) (lf 175926021685296) (lf 141302345474257) (lf 3211559)) (node (lf 55528894275589) (lf 7315497029) (lf 16712016101) (lf 3490133))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 122610110881991) (lf 141303956054201)) (node (node (lf 10035389073414974177288) (lf 136354743648356) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12416614568) (lf 139103322218653) (lf 3187075)) (node (lf 1270064576834265106) (lf 14295801989) (lf 55531981545509) (lf 3440941)) (node (lf 25841275035655) (lf 7449747535) (lf 139104127590573) (lf 3244383))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 16711950553) (lf 17114816731)) (node (lf 10403094675) (lf 33539064504349) (lf 69825364418639) (lf 3178761)) (node (lf 121506572181645) (lf 15503777927) (lf 56631493189671) (lf 3309887)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 140203773452463) (lf 3506533))) (node (node (node (lf 2751602697) (lf 123157382692916) (lf 2751602697) (lf 2751602697)) (lf 97318457409704) (lf 68725987057755) (lf 141304224653501)) (node (lf 5704425477) (lf 139100906021021) (lf 140202699579599) (lf 3375385)) (node (lf 999903581619568782) (lf 1044953874094915720) (lf 7047274597) (lf 3227975)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 1657384043480219696) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 90673421238059478307602444) (lf 990910679573217476) (lf 16712130791)) (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973740197) (lf 105181121531399715324264476) (lf 9445881521099197104318)) (node (lf 14429642899) (lf 21475328048) (lf 9445746397716005191840) (lf 3375401)) (node (lf 99517413531813) (lf 14832771277) (lf 1117020816129425576) (lf 3424599))) (node (node (node (lf 13221601413) (lf 1179664) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 9076770979996205891734) (lf 1121531562716496056)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094124083) (lf 139103053652125) (lf 3260675)) (node (lf 102814874558611) (lf 1026937276964839556) (lf 13134568226422340206628) (lf 3326259)) (node (lf 1324114368224616454) (lf 7449862223) (lf 138554371571884) (lf 3408225))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 3288719377) (lf 8255152219) (lf 2072701)) (node (lf 12013723795) (lf 4094074909) (lf 123710025195735) (lf 3244301)) (node (lf 8117414157133615939724) (lf 1035945575865442438) (lf 13208337187768711561254) (lf 3408193)) (node (lf 10920940888539839889416) (lf 5436465169) (lf 131407076245678) (lf 3424615))) (node (node (node (lf 11342520455) (lf 139650057355316) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 68725718605853) (lf 1139548160517701820)) (node (lf 83418980840616371454885892) (lf 139100905906333) (lf 9371954918371161194702) (lf 3490073)) (node (lf 15100813469) (lf 745549) (lf 7047274537) (lf 3195211)) (node (lf 483373) (lf 5839151123) (lf 811091) (lf 3359091)))) (node (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 990910679573102740) (lf 16577781975)) (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 103916265447573) (lf 139103053766869) (lf 141304359002337)) (node (lf 153933104447496) (lf 55531042021381) (lf 1859683) (lf 3506473)) (node (lf 125905424130181) (lf 13758931085) (lf 7315693613) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 126453501706256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 14564384981) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228341787) (lf 9298154428528259072156) (lf 3350935)) (node (lf 14698373275) (lf 56630687883271) (lf 130307497435301) (lf 3473717)) (node (lf 127004935774343) (lf 14966989007) (lf 7449927727) (lf 3514795))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (lf 1220629) (lf 8389107741) (lf 140202833862871) (lf 3440913)) (node (lf 12819112091) (lf 13356277897) (lf 131407143297191) (lf 3522881)) (node (lf 101716705222823) (lf 6510223377) (lf 7449944113) (lf 3178861))) (node (node (node (lf 1155085) (lf 1867876) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 68725987057741) (lf 69827243663423)) (node (lf 99516339626117) (lf 8523341883) (lf 193520556818524) (lf 3293467)) (node (lf 29140078370853) (lf 1794253) (lf 66527500738601) (lf 3342667)) (node (lf 1532077) (lf 14698602707) (lf 2056439) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 1540282755446358086) (lf 3080313)) (node (node (lf 927837190414786694) (lf 136354475212896) (lf 927837190414786694) (lf 927837190414786694)) (lf 828761849185206420) (lf 139103322218709) (lf 141304291885280)) (node (lf 18790662152) (lf 14295867589) (lf 15436906723) (lf 3244331)) (node (lf 810742502202318980) (lf 8707854109071898083468) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 16711885015) (lf 13946306041455445753914)) (node (lf 3422740499) (lf 1548349) (lf 53332690001999) (lf 3522821)) (node (lf 10478164998020038606860) (lf 15503843527) (lf 1062975421309026468) (lf 3277117)) (node (lf 1384489) (lf 16040714439) (lf 69826438291535) (lf 3375461))) (node (node (node (lf 1140924423) (lf 136350717116456) (lf 1140924423) (lf 1140924423)) (lf 3288670225) (lf 14967070875) (lf 141304224768237)) (node (lf 1946329093) (lf 68723570745373) (lf 17114603743) (lf 3277077)) (node (lf 12819030159) (lf 14564237449) (lf 9076843046387410583718) (lf 3227973)) (node (lf 128105521160357) (lf 15101206733) (lf 1657385143260479568) (lf 3211631))) (node (node (node (lf 9887797121270329483268) (lf 2080894) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834789) (lf 51132995575837) (lf 1720444884832075838)) (node (lf 810733704834072708) (lf 17114325167) (lf 141302345490653) (lf 3195173)) (node (lf 55528088969221) (lf 5436448837) (lf 128108608659625) (lf 3375445)) (node (lf 3288703013) (lf 51132995510293) (lf 2056419) (lf 3424633))))) (node (node (node (node (node (lf 141838207991812) (lf 3187075) (lf 141838207991812) (lf 141838207991812)) (lf 7315234853) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 112710479126669) (lf 136353669906516) (lf 112710479126669) (lf 112710479126669)) (lf 1387137825643986964) (lf 105181121531399715726983196) (lf 9445881521099734106334)) (node (lf 5838659603) (lf 21475344444) (lf 141302345474209) (lf 3227943)) (node (lf 10773132750418941878276) (lf 5167947789) (lf 136904835899561) (lf 3539285))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 9076798002144061571270) (lf 1153058410315186392)) (node (node (lf 10035389090457605750792) (lf 138553766936676) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16644513972) (lf 139103053717709) (lf 3195139)) (node (lf 10537361555) (lf 15369543813) (lf 57731139018789) (lf 3522863)) (node (lf 56628003282983) (lf 6375989319) (lf 130307497500845) (lf 3318163))) (node (node (node (lf 79187223900077411688054791) (lf 125354795368476) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450033) (lf 1794139) (lf 17114816699)) (node (lf 12013707411) (lf 68723570860085) (lf 12913153249393756520526) (lf 3211529)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 61029808136231) (lf 3326271)) (node (lf 57727649128457) (lf 1712209) (lf 131407143362735) (lf 3539301))) (node (node (node (lf 9740061023700435124228) (lf 125356405981236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318457409680) (lf 53332555816989) (lf 1153060609606910172)) (node (lf 5704687637) (lf 103915996946589) (lf 14967038159) (lf 3408153)) (node (lf 999903581619536014) (lf 1044953874766020744) (lf 66527500755045) (lf 3293511)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 1007715) (lf 3457393)))) (node (node (node (node (lf 9798992004) (lf 3391869) (lf 9798992004) (lf 9798992004)) (lf 11879686309) (lf 990910679573217428) (lf 16712130775)) (node (node (lf 1216014783430647814) (lf 125358687682646) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 101716973740181) (lf 123709890978005) (lf 9445881518900173848766)) (node (lf 14429642887) (lf 1613893) (lf 9445746397716005126304) (lf 3408169)) (node (lf 125905692598437) (lf 15906513101) (lf 1941613) (lf 3473751))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 9076798002144061472918) (lf 1153058409375531192)) (node (node (lf 7674638247921714299016) (lf 139653412798566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094124059) (lf 9298167940976811344076) (lf 3293443)) (node (lf 120407060603027) (lf 1630279) (lf 13134550210374361710628) (lf 3375413)) (node (lf 1324114368627269638) (lf 6375989263) (lf 1957999) (lf 3440993))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 401455) (lf 6376087635) (lf 68727731888189)) (node (lf 14161207443) (lf 8389107765) (lf 140202833862875) (lf 3293453)) (node (lf 8117414155484147122316) (lf 14027382981) (lf 13208364209916567142438) (lf 3440961)) (node (lf 10920940892388331929608) (lf 6510223437) (lf 139654017433774) (lf 3457383))) (node (node (node (lf 9731907717) (lf 1736788) (lf 9731907717) (lf 9731907717)) (lf 3959840787) (lf 53332555767885) (lf 1153060608667254972)) (node (lf 99516339626131) (lf 851282596235411612) (lf 1843297) (lf 3522841)) (node (lf 15100813457) (lf 745551) (lf 66527500754985) (lf 3244363)) (node (lf 483375) (lf 14430150867) (lf 811059) (lf 3391859)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 1761367) (lf 2039929)) (node (node (lf 13892722831) (lf 139652339056726) (lf 13892722831) (lf 13892722831)) (lf 101716973625493) (lf 121510733455517) (lf 141304358969569)) (node (lf 153933104447496) (lf 1459221260487196741) (lf 6913040483) (lf 3522857)) (node (lf 99517413499013) (lf 15906611405) (lf 8389501005) (lf 3391835))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 136903762043093) (lf 8389615675)) (node (lf 1204243) (lf 12819341499) (lf 1826911) (lf 3416479)) (node (lf 1286173) (lf 1468220762757849094) (lf 1062977070778040516) (lf 3506485)) (node (lf 127005338427527) (lf 16040730831) (lf 8523735119) (lf 3539297))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (lf 401453) (lf 14967087323) (lf 1711436586065559612)) (node (lf 1946329107) (lf 33538661785629) (lf 15101321431) (lf 3457297)) (node (lf 12819112087) (lf 15638077639) (lf 9076870068535266394310) (lf 3547567)) (node (lf 101716168335497) (lf 12396644407632502292496) (lf 7449747505) (lf 3260781))) (node (node (node (lf 15944059559941) (lf 1884262) (lf 15944059559941) (lf 15944059559941)) (lf 12550824083) (lf 53332555702301) (lf 69827243532351)) (node (lf 117108525670533) (lf 8523341871) (lf 1585320401457348688) (lf 3490077)) (node (lf 55528357437477) (lf 1794255) (lf 8121032745) (lf 3211601)) (node (lf 1532079) (lf 14430134419) (lf 2023651) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 1540282755446358038) (lf 25233924200)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 123709890928797) (lf 141304291852512)) (node (lf 18790645768) (lf 15369609413) (lf 1876069) (lf 3260715)) (node (lf 1026915284316102788) (lf 1695823) (lf 68726792429613) (lf 3293533))) (node (node (node (lf 1543626759) (lf 1277980) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 15101272277) (lf 17114833147)) (node (lf 5570224147) (lf 4094124085) (lf 69825498701911) (lf 3547567)) (node (lf 10478164998020038557708) (lf 13893165191) (lf 1062977070777794724) (lf 3326269)) (node (lf 26940786663461) (lf 13893165199) (lf 69826438291503) (lf 3391845))) (node (node (node (lf 2751537159) (lf 139649252048936) (lf 2751537159) (lf 2751537159)) (lf 401425) (lf 9224371956933029675162) (lf 141304224768221)) (node (lf 3557007381) (lf 95509714816837451367415836) (lf 140202699612375) (lf 3277079)) (node (lf 855771900466610318) (lf 1044953874766020804) (lf 9076870068535266164902) (lf 3293509)) (node (lf 128105521225897) (lf 14027432081) (lf 1657385143260479536) (lf 3285391))) (node (node (node (lf 9887797121271134789636) (lf 117661971955796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 29140480991253) (lf 68725718556701) (lf 1720444884831944766)) (node (lf 954848892909928580) (lf 139650796044462) (lf 141302345490641) (lf 3227941)) (node (lf 29140078338053) (lf 6241787981) (lf 16712016103) (lf 3391829)) (node (lf 4094042157) (lf 1531274456545771588) (lf 2056403) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de19884bd0839 0xdc245cc56b10ed 0x13ec27a83cf0972 0x1ba43ff87ae9177) (w 0x65c17382a0917b 0x64415048bf81ea 0x18cc33f48c181ea 0x23161f2841e9187)) (q (w 0x231e32985e907fd 0xd8a464c5e90cfd 0x20443df48cb8b06 0x108a467c7e3119b) (w 0x47437286c30f12 0x234e073828491a3 0x235630984e5084d 0x203a46bc81d0f11))) (q (q (w 0x236e3d688d99022 0x11d446ec4f50ca6 0x16c433e48df8b3a 0x17e42ff868691c3) (w 0x239646b86e491c7 0x107a473c4d106f1 0x3c400748e98be2 0x1034207803111d7)) (q (w 0x23be2ff840e91db 0x18fc33348f18cce 0x23d61f2840091e7 0x206a47bc6130855) (w 0x23ee40688f9903a 0x10a621485f9085d 0x45247ec4d30676 0xc9420848ff81c2)))) (q (q (q (w 0x1f8a481c0fb1203 0x37c142490591b2 0x24262f882cd120f 0x1522485c69311e5) (w 0x20743fc490d8a2e 0x162c317490f9036 0x1e2440e877c9223 0x2456408874c9227)) (q (w 0x1b4c48bc8090ed9 0x2466000808f06e2 0x19aa3ebc7df0fad 0x20743d5491b8c7e) (w 0x13e448fc81b123b 0x1b0c3f685f29243 0x18fc174866a8fdb 0x1a4c31349238d2a))) (q (q (w 0x249e3ff8732924b 0x178a494c8090e35 0x1fa43c7492b8ad6 0x20443bf492d8f9e) (w 0x14da498c7ad125f 0x24743c449338b12 0x24d61a0855c923b 0x1d4c49bc7b50f65)) (q (w 0x1cc249dc4f91273 0xd04216493d922a 0x25063ff8780927f 0x10744a1c5e90cf5) (w 0x251e40887ac928b 0x19a24a4c31d0819 0xd0c217494b8c7e 0x10a2217c61309d2))))) (q (q (q (q (w 0xa8c488494d8686 0x254640e874a929f 0x20324a9c6951235 0x249c1444955903a) (w 0x1052181c3030e9e 0x163c3364957863a 0x19ec17c495988c2 0x23a4adc5eb04d6)) (q (w 0x1f82047c22f075e 0x257e3e4895d903a 0x1bda358c6b10dc1 0x20443f146e18d76) (w 0x187435d880292c3 0x1eac27c49638f66 0x1c843d3877292cb 0xa6a4b3c1f106e2))) (q (q (w 0x3cc007496984ea 0xeac1d8894492d7 0x25162c5862c8763 0x1c8a4b6c343001d) (w 0x1fea391c1f10d6a 0x14ba4b7c7311022 0xbac33549718bde 0x25d6255840e92e7)) (q (w 0x25de24b84a906f1 0x25e61b2838b06cd 0x1cc2371c6b50dc5 0xf94201497b9022) (w 0x25fe3da873692fb 0x260e14389818f0a 0x1fa43c149858806 0x14bc20189878f86)))) (q (q (q (w 0x262e49884fa9313 0x10524c6c3430859 0x263e18e84a901e2 0xc324a8c9511035) (w 0x262c2034991927a 0xa7c30384129317 0x26560c983231327 0x18a24cbc7b50f09)) (q (w 0x18a24ccc60b0d26 0x163c337499b8546 0x267e3ff87fc933b 0x268e30d89a18e9e) (w 0x24bc3fd49a58616 0xf9430e8403134f 0x26ae40e87c89353 0xde24d6c64108bd))) (q (q (w 0x17c420149af8932 0x1c8639081f09363 0x206a4d9c60b0c55 0x26d633e895d92ba) (w 0x26de2c181b503cd 0xde24dcc4a512e5 0x144c1dd84570722 0x4bc22f49bb8a22)) (q (w 0x269c30c412f87f2 0x1b0c3e48548937b 0x27064a888e0937f 0x204a4e1c479027d) (w 0x271e14289c5924e 0x37c23c82db0cae 0x23b64bb88ec9393 0x25aa4e5c7ff1025)))))) (q (q (q (q (q (w 0x2644144496b81f6 0xa7a4c8c17b04b6 0xe341788369004a 0x3c18e8415094e) (w 0x181c1f883f306f2 0x273e22c8608939b 0xc74007837904ea 0x2734208840f064a)) (q (w 0x3dc20a49cd92d6 0xde400784a9063a 0x274647683f107e6 0xde44e9c4a912ad) (w 0x96c18649d587e2 0x116c341864a93af 0x2454407468383ee 0x1c3a4ecc307122b))) (q (q (w 0x277639889db9022 0x13b24efc3930b59 0x59c0af83bb08ba 0x2786191853a82bf) (w 0x18224f1c3f106f1 0x3e44ea46498c92 0x7cc0fb89cd11da 0x110c31682a30372)) (q (w 0x1e363ff878c91db 0x275620e89cd9042 0x1a1a4f2c2cd0619 0x1fdc35449e78c7e) (w 0x27ae003871d13d3 0x14dc29d821b0b59 0x27be17481f893db 0x1f94388c7ff0e21)))) (q (q (q (w 0x27be17189ee93e3 0xdc400389e90edd 0x27ce46d865693d3 0x14b24fac7f70edd) (w 0x12fc20e49f78bce 0x4ac24c845e93f3 0x27f62d1853693f7 0x27fe13b86430c11)) (q (w 0xb9617282ed03f1 0x14ba4d7c4ad135d 0xae417f4a0182f6 0x1aca15cc16702c2) (w 0x8544ef42ff8d6a 0x64c29c81e90a76 0x17b429546b38546 0x1adc3bf87bf07fe))) (q (q (w 0x1efe3d684f48d6b 0x25a23c8c7b50f21 0x2304007896981de 0x280e0bd81ca93bf) (w 0x1eac27a4a058ae6 0x1074503c7890d86 0x11c4505c3e51413 0x283e3198652941b)) (q (w 0x284623980e90801 0xde4509c5a903f1 0x19bc33586410c86 0x1cc250ac9af05ca) (w 0x236c27d4947928e 0xa8c505886291b7 0xcbc3138629084a 0x154430684b708e2))))) (q (q (q (q (w 0x282e02b823b0372 0x11c450bc93109e9 0x10041f288709433 0x39c25b84711432) (w 0xa12505ca0b09d2 0x164443a4947928e 0x286e1f2841c9433 0x14dc50d8591111d)) (q (w 0x1e2440786530b1e 0x1eac3d686c30d6e 0x189c212835109ea 0x12dc50586890c62) (w 0x15542a8860d065e 0x195a212c4710aa6 0x282e16789d993b2 0x286e142893d060d))) (q (q (w 0x282e2388a0b10c1 0x282a50ec0e710c1 0x8ec31481b90546 0x1a1c347863105e6) (w 0x154402b860d084a 0x27cc27a44258aaa 0x282e21b862693e7 0x21ba50fc4430c4d)) (q (w 0x288e3138a218886 0x6e2512c60d0aa2 0x28920eac23503aa 0x191c0fc4425884a) (w 0x289e48a86548c8f 0x1952514c2cf061a 0x28b61678a2b8b32 0x28a2377c6bf0ddd)))) (q (q (q (w 0x472517c25b0b22 0xf5427c4a31820a 0x28d61a088709467 0x194a51bc40107ca) (w 0x38441e4a398b22 0x28f61e384fa9477 0x101c51fc9411025 0x14ec2c7830f0ca6)) (q (w 0x17a42004a418a72 0x204c3c28a438cae 0x1ccc39b86b90d76 0x205c4cb8a368f0b) (w 0x21f431982cf0cae 0x266c43080e708e2 0x1a51bc60d0aa2 0x22a2522c6ab0d52))) (q (q (w 0x17ac0b9817b1482 0xb3c3c282850512 0x1e042004a4788e2 0xa1440985f10d72) (w 0x217a524c7850cae 0x28dc2a98551148e 0x291e51280e7084a 0xf94200891313f1)) (q (w 0x276e4ed877e9227 0x2922525c5f10801 0x39c2388a4d859e 0x291e5238633144a) (w 0x28320b1c12902c5 0xd044318a0d897e 0x12fc4384863865e 0x1adc3d6834109ea))))))) (q (q (q (q (q (q (w 0x18cc50c8653101e 0x109443e8a2508e2 0x2946032811c949f 0x182406780d102d1) (w 0x3c1ba84ed0c96 0x14ec146819b0b5a 0x13bc19e83510a6e 0x8f411d83410c9a)) (q (w 0x218c0dc81f303ee 0x189c3148a4f10fa 0x10945128a37148e 0x154c2a880570c1a) (w 0x3460738a4c819f 0x101a0b4c3850ca5 0x1afc38b428d81aa 0x13b613a800e884b))) (q (q (w 0x7e2325c29b1182 0x1afc39c47178366 0x218e4f581f08d7f 0x1e162f587850509) (w 0x34606882cf01ce 0x1c740f849eb88e2 0x289651f84008e3b 0x17a43294a378ca6)) (q (w 0x1df44068a478802 0x17ac2f88a36949b 0x294e2f3852a949f 0x7e252ac76f06e1) (w 0x192c52bc2e705c2 0x296648a865a8c97 0xffc52dc5e90cad 0x297635b877f101e)))) (q (q (q (w 0x1ec43f3c7e90fcd 0x13ec530c5e514bf 0x229c34988a894c7 0x299e095845e94cb) (w 0x7e2534c64509c6 0x20443734a6b84c6 0x96c5024a6d8e62 0x29be4d88286940b)) (q (w 0x1822538c0e7050d 0x28ea330c2990cc2 0x4a415d4a3b81ce 0x29ce2d285388577) (w 0x1b9a53ac5eb0cfd 0x11bc1ff4a77925e 0x1a94351800694f3 0x277e15189de94f7))) (q (q (w 0x29f635b877f0801 0x1c4a53fc74d0619 0x2a0637587138fd2 0x1a943ac8a050635) (w 0x17c08380070d46 0x47c08c84030032 0xf94372870d0efa 0x13d2541c46f01ce)) (q (w 0x176427d4a8588e6 0x1adc38787ad0396 0xffc428877f04b6 0x14e418781730326) (w 0x11c42c78a190a6e 0x18940d9864a8bb3 0x16c02f836910a2 0x1aa40038109023a))))) (q (q (q (q (w 0x22ec41f876f0d56 0x35406d80e501c2 0xf1c18784010792 0x1eb43c084fb07fe) (w 0x204c35b86b90dce 0x2822325c3e5101e 0x6e411d8691096e 0xb54318883f13be)) (q (w 0x192c32d8653057a 0x15c30688610bb2 0x11c42a985550aa2 0x21f419781a307ca) (w 0x192e53b81188bb3 0x28342ec46a98802 0x1a722ecc9eb065e 0x12dc3df46ab89de))) (q (q (w 0x1764438476f8d6e 0x33e1a0887b019e 0x39c197891310e1 0x21f22ecc69310fa) (w 0xf54033477f8d26 0x1a8c35286c51506 0x41c0848019000e 0x46408f840309f2)) (q (w 0x1b0c372877d0f56 0x1dfc25f89f90f12 0x39c0d1832f07ca 0x1ffc37445d98bb2) (w 0x1a9608c874f0d47 0x176443846e98616 0x57c02d8a308bb3 0xf54416816b0166)))) (q (q (q (w 0x1b943d584f9078e 0x12fc4fc87890d86 0x1e0643e84ef065e 0x6e411e823b046a) (w 0x15c41f82eb13be 0x33c34985d910c2 0x27e22ecc3e50682 0x21f43dfc4bf140e)) (q (w 0xcbc1f285d908e6 0xd0443880cf0d26 0x22ee31f86888bb3 0x244e2398a171421) (w 0x2854151883f10c2 0x1a1c11d84b70372 0x27e443e863f0d12 0x15c197887107ca))) (q (q (w 0x176419e86290aaa 0xd042a8860d019e 0xf944fc49df8f12 0x285e508884e940f) (w 0x13d4518c473107d 0x279c11d84b7142a 0x29de306887d1176 0x285411e823b0f01)) (q (w 0xf943df8473107e 0x15c19781d510e2 0x242450847818ce2 0x15543c08a768f7f) (w 0x33c2ec833d0c52 0x1eac1a085510c1a 0x2884067c9df0d86 0x17662a8860d0c4e)))))) (q (q (q (q (q (w 0x28d23c0c0cf10dd 0x25241bc49df897e 0x1824320865f142b 0x29de1e38368946b) (w 0x13e251ac9e31469 0x1d343d6830d0bae 0x242433d87310d6e 0x1e2440d89f90bd2)) (q (w 0xc741b44789859a 0x13e413483c7146a 0x1b0c39787ab050a 0x218416680df0f12) (w 0x2744438832f107e 0x15c3068341067a 0x75c4ef85530aa2 0x1544306862d054a))) (q (q (w 0x1e0422185d90f02 0x1adc39882848d87 0x1764361877e8f13 0x183419e88ec8bb3) (w 0x154e02b85530aa2 0x18b22ecc7810bb2 0xcac29d46c38886 0x33c2a9886e8657)) (q (w 0x1adc4078652819f 0x206e16786548aa7 0x2742476c0e3023d 0x1aaa4e8c0570886) (w 0x20b2355c5d90ce2 0x17ac32b49df82d6 0x1cc44078a35850a 0x1d341834a838d6e)))) (q (q (q (w 0x1a4435b82f3150f 0x272414286310e62 0x20b24e4c0df059e 0x91c1e38075015e) (w 0x13ec4e1805b0142 0x1eb437b811f061a 0x1adc35d86e70e9a 0x28623c880f102e)) (q (w 0xa144e4876f0e61 0x2be23c80df059e 0x1b2c378c8070de1 0xf3c229807d024a) (w 0x270c09d801704ae 0xc3427d84f50512 0x1ccc37b809f023e 0x274373874d0f5a))) (q (q (w 0x1adc35c86bb047a 0x203c40988170142 0x17ac136826b0cae 0xb3c06f8479015e) (w 0x2744e8883e813b 0x183443d887d067a 0x1e042ec855500ae 0x25fc142409d8d56)) (q (w 0x13e2050c1190dda 0x2182057c423123a 0x183450f80cf013a 0x28d204ec7810aa2) (w 0x1c32067c8170e6e 0x3140b04453903a 0xdc448b87a28aa3 0x1d4c18644cb8996))))) (q (q (q (q (w 0x155627d87b30f6a 0x177a2ecc25f1059 0x92c355c67b12ba 0x111443946b78b72) (w 0x1aee4e386548d73 0x183437bc4450c4d 0x1cce26b850a8e63 0x177a3b7c30f0829)) (q (w 0x10940e547818b1e 0x1a96352830c8f67 0x14b248bc2d50619 0x271e143897f8bde) (w 0x1d5c3ff87390f82 0x177a39cc8191026 0x17b42a449b5936a 0x20fa4e8c4211393))) (q (q (w 0x11fc47a4a3581c2 0x14f2545c0e11513 0x2540594a8d8c0a 0x2a462d8867a951f) (w 0x178a549c47f0801 0x2a5633d895d92ba 0x1c1254bc7ff1041 0x24a60d781f11252)) (q (w 0x157254cc4410c55 0x2a6e30685790a36 0x1f0254ec08502a1 0x134c2134a9f9396) (w 0xfd426684269543 0x2a961fb842c9547 0x1f2208bc6ef022d 0x16442a5865512aa)))) (q (q (q (w 0x20243ad49558a2e 0x11142c2862c8eb7 0x11fc5128656954f 0x384554c633144b) (w 0x9cc0cf82989557 0x12d428441f583ea 0x2abe1de85ce955b 0x2ac62de85bf12cd)) (q (w 0x257e2ef895f0a91 0x1114559c57f0c59 0x177c3ff87e4956b 0x25523f2c54b0f9a) (w 0x1f924aac6330b62 0x2ade28b85b10b22 0x152255cc8cf0bbd 0xf742894abb8bce))) (q (q (w 0x196255fc4a1157b 0xc442ce8405147e 0x1f063ff87c08cb3 0x19a24c3c9870a55) (w 0x2a5c3e64ac18b1e 0x2a563198a94952f 0x14423e7c7e90f9d 0x128c2894ac389ae)) (q (w 0x114e22987c8958b 0x1f0a3e4c5910ca9 0x15e431647c38fd2 0x272c3fe4ac78c1a) (w 0x18644e5c6570ffb 0x1fe2565c6331593 0x243c30c4acd91ae 0x1864566841e921f)))))))) (q (q (q (q (q (q (q (w 0x230a568c3e5159f 0xc3c2974ad3921e 0x8c01282a095ab 0x18644d3840095af) (w 0x2b6602981b8934f 0x16c4442423b8476 0x2b76027855c95b7 0x179256fc4b702cd)) (q (w 0xa62570c653120a 0x18442ae4ae38c0a 0x2b9e302829c95cb 0x1a574c38f0a25) (w 0x18cc57042ff85fe 0x2bae26a842895c3 0xbc2576c0910165 0x25443404aef83ee))) (q (q (w 0x2bce28b854a95e3 0xd9a4dec9bd1525 0x135447b4af5868a 0x2be62d885de95ef) (w 0x203e40789610bbd 0x5423aac7570ea9 0x145c2a649618056 0x2bf6319865695f7)) (q (w 0xf1257fc21b0cdd 0xf945554b01812e 0x3400480fe9557 0x1f363ff87cc9607) (w 0x2a4a582c49d081d 0x26841854b0781d2 0xb5441f4b098c3a 0x27d43ae4b0b90f6)))) (q (q (q (w 0x1a2a4fac31b06e2 0x2c3632381f905f6 0x1a3634685f50d1d 0x8660158219033d) (w 0x282a347c43911f9 0x43c21748fd8c1e 0x26de03689b6885f 0x2ada505c60d1569)) (q (w 0x15944aa4ab58aca 0x196623d865892ab 0x1a1d8c4c50761 0x1a9c00346af8d5e) (w 0x1e35680068d4f 0x11a010c6bd0041 0x1b6c06040478d82 0x1ab638c81f08183))) (q (q (w 0x7c235ec71b03e1 0x1c9410641f18e3e 0x8ce3938232841b 0x9c2360c72904e1) (w 0x1cb413846db8e56 0x1c663b5837084e3 0xdc238dc76d06e1 0x1dcc1b8471f8ee2)) (q (w 0xdc63ba83708e4b 0x1152393c79508a9 0x1e6422a47298f2e 0x1cae3dd851888ab) (w 0x17ca28cc7b90a31 0x1fc42f9472d8fde 0x1db63fa85f28ed7 0x18f22f9c7f30be5))))) (q (q (q (q (w 0x2074023463d9016 0x1c9e40e8726808f 0x1cb2394c8110e51 0x1fa436b472d9022) (w 0x1dae3ff876a8daf 0x1152376c7b50dd9 0x1d5c37c44558f6a 0x1b663ab86d88df3)) (q (w 0x302010c7570041 0x1d5c11940c18eae 0x1ab640386ac8467 0x1bf238cc8070e31) (w 0x202435346fd9012 0x1af640486bc8d4f 0x1bfa38dc8090e35 0x1fdc38346ff8fee))) (q (q (w 0x1d5e3fb875c8e0f 0x1b023aec7f70ec9 0x1f7c00346c18fee 0x7c63ef81f0800f) (w 0x1b2238fc7df0e3d 0x1e9c36746c98f4e 0x1bd63d386f48d9f 0x1d9a3afc7a70ebd)) (q (w 0x1e9c3bc47658f4e 0x1dc63d3879e8ecf 0x1c92357c7a70d5d 0x1d243a347258f4e) (w 0x1c0e3a487028e8f 0x1cfa385c7490e15 0x1d24368473f8e92 0x9c63a482708da3)))) (q (q (q (w 0xa1a359c5870d65 0x5ec4e347498bde 0x1dd64d1830c8ee7 0xa0a3bcc17b0a61) (w 0x3a3cac17b12e2 0x1e661f98797864a 0x1e7e24e840f082a 0x1e9e16682cf1099)) (q (w 0x1ed6136826b10c5 0x1ee6144828502f2 0x1e564bd88cd0f29 0x179c3a688cd0a59) (w 0x5ec2c88a2f061a 0x2a0c3a647bb8ae6 0x1f044bf82828fbf 0x195440c88130d7e))) (q (q (w 0x1fa60bd85730b22 0x1fbe26784d906f1 0x16ac3f8c21d0cd5 0x1fd61c985ff0fe7) (w 0x1274478840f082a 0x79410781a08fef 0x6860da8583136e 0x83e30d896f0509)) (q (w 0x64c3ffc2750539 0x20261878410900f 0x1dd2405c9a1060d 0x202c30d4811859a) (w 0x20762d888689017 0xa72434c25f1349 0x15c443a496f8322 0x1fce3f9866692e3)))))) (q (q (q (q (q (w 0x17924d0c9a10c39 0x1941ea81d113e2 0x1f0c29649a384ba 0xa0c2f389c78e6a) (w 0x16440bd85730fd2 0x28be187841293e3 0x1eee12d82cf0f75 0x1fa63f485eb13e1)) (q (w 0x279a4f8c2bd0619 0xa6255bc61309d2 0x7d41398b0f805e 0x2c463ac831883eb) (w 0x14b4295871902fa 0x11c423a83c91627 0x196c2f285e70c6a 0x233446c87e70f92))) (q (q (w 0x15cc186874d0ea2 0x24a258ac25b0b22 0x14b417b803b0a2e 0x1f0418581cb03a2) (w 0x20644098755084a 0x194a494c6330ca6 0x1a3431885af101e 0x179c329480f8d16)) (q (w 0x2c5e46688d90a5a 0xc2c17984e9101d 0x22cc3098b170e9a 0x96c2c885731252) (w 0x24a658a82c305a6 0x2c661f483e713d1 0xc2c2ef82310e45 0x18d43aa87e706e2)))) (q (q (q (w 0x262a58dc7870f06 0x298a4c5c47301c2 0x259a58ec593079e 0xf9c0bb822b0556) (w 0x7440e7830d0616 0x24bc389874f0802 0x47c37386eb0d46 0x2c8610d85aa963f)) (q (w 0x1fb2591c05f1631 0x17c58c84011636 0x29345278b1f00c6 0x29362c8825b0ae6) (w 0x25ec49789b10509 0x1e163c28a48949f 0x29260d381a910c5 0x177a58dc63f0d15))) (q (q (w 0x67a592c58f0b5e 0xa6414d802f0436 0x2c9e337866b0c02 0x7d613981f50535) (w 0xdc2594c3410861 0xdc2595c3c9079e 0x18e433d4b2d8b26 0x18043364b2f9656)) (q (w 0x214043829f0b56 0x1772598c1510432 0x37408f4b338b26 0x1c36f810a966b) (w 0x13ec4ac85e48dbf 0x2cde0de82a892b3 0x27ea59cc2730575 0x27ee32084e107ea))))) (q (q (q (q (w 0x2cee1fb810d01a5 0x2cf6077812704ea 0x1b7a59fc0e10801 0x2d0e06d8b418082) (w 0x47c08e81cf01ca 0x2c8a5a2c4250dde 0x38408f840100c6 0x1f642d04b2388e6)) (q (w 0x13041b84b478e4a 0x2cac27d84f908de 0x2d2e48f84f49693 0x2d3631087131001) (w 0x2d3e2bb85731149 0x13d25a8c46307fd 0x2d562318b538976 0x14945abc1af0395))) (q (q (w 0x177c35b872d0b62 0x19bc335858f0c62 0x2f423084f10636 0x36c08c84010806) (w 0x18c02f8b19148a 0x29543858b450eae 0x24bc21286ef1692 0x1ade5aa83cf0792)) (q (w 0x26725acc6131635 0x13ec2f28b5b88c2 0x2d7e29087ec96bb 0x8ac0d783370a91) (w 0x1a9c0e587090ec6 0x36c29485210d5e 0x19b4230840107fe 0x201421285df0b1e)))) (q (q (q (w 0x1fe44d587fb125e 0x148631088010fce 0x14842d784e90d21 0x2d14031805f1632) (w 0x25641e783c9100a 0x20043f38803126e 0xbcc309863f0c42 0x3d40cb829e8a43)) (q (w 0x148443a4b6183f2 0x3540b9829e8a43 0x1d54290830a96c7 0x21bc4388621100a) (w 0x1adc4024521969e 0x20043f38b5d0ff6 0x21f43108803126e 0x2d3c27785210d3e))) (q (q (w 0x16542ef452190de 0x2d96321866a8d6f 0x2c25a4cb551691 0x7c439e4b67812e) (w 0x11bc58e4b6985be 0x47c5b181d0963b 0x21e25b1c7110d46 0x43400745218a42)) (q (w 0x1b725b6c10f16d7 0x119c5a94007800e 0x35c06e8b408dbb 0x1bbc08f811d039e) (w 0x5f418c4b41884a 0x1c8a5a9c52b0a5a 0x1f409c82ab05ee 0xb441864b6f8da2))))))) (q (q (q (q (q (q (w 0x35c08c80bb16de 0x2d04031805f05fe 0x201437c86ef0eaa 0x1b7459583cf07aa) (w 0xc2c3108803126e 0x103a5a0c8050eaa 0x2dc607c8b6f886a 0x18825b9c3ef0956)) (q (w 0x2dcc41f887d1682 0x24dc277869f16ba 0x188440087e71006 0x20fa5a0c521169e) (w 0xcec1bc4b5d8956 0xfbc21a842716e7 0x129c24a84e90c26 0x16bc2ef858f0cda))) (q (q (w 0x13a418582f30d22 0x1d545a0863f0c26 0x188440087e7100a 0xd82290c521169e) (w 0x14844384b41867e 0x2dd607c840e8a43 0xe5c3354b778956 0x2dee19d88d496f3)) (q (w 0xde25bec4a71291 0x2e062738b7f89c2 0x1aba290c52110f1 0x16c42a44b8381ae) (w 0xf2427d4b858a2e 0x2c742398b23170f 0x2e263aa830c9647 0x148415e8b4f0ee9)))) (q (q (q (w 0x1bc05a452190f2 0x1ac5764b8b8102 0x2e361e784fa95db 0x17725c7c3ad0bb9) (w 0x43c4a64b918b62 0x148612d8520929b 0x21ec50c8471141d 0x11c427d4b9390de)) (q (w 0x2e5e31987c8972b 0x18d415887231655 0x2e6632d865309f6 0x2e6e2c88471162d) (w 0xdc42f183ad09f1 0x18d45894b9d9656 0x8c45cc4b138bce 0x16440bb85df0616))) (q (q (w 0x21d423888d91736 0x200c49b875510f6 0x20043f388050ff6 0x11945ce4b9f8c42) (w 0xf3c11887231732 0x17942ef82c305a6 0x220c2c8830d0616 0x1d5412d8b9f1112)) (q (w 0x200c49b88d9100a 0x18843fd88010fce 0x26325cccb4f0a42 0x18c18c498d821e) (w 0x2b4a5cfc1d10a62 0x2e862e087230556 0x5dc5d082310615 0x1f745a98517173e))))) (q (q (q (q (w 0x2e7438c871b0eb2 0x1f24329846509e2 0x177c1e483cf1626 0x23343aa85910bca) (w 0x200c49b87fb11b2 0x20043f38805084a 0x18dc32b4b138c42 0x1a425cfc2c916a7)) (q (w 0x2c4c43a4ba18c26 0x2e641fd825b10f6 0x3a589cb4f0a42 0x14aa576cb8b15da) (w 0x3c28b80f31012 0x240c1a083431156 0x16c08a480987de 0xc74208836101aa))) (q (q (w 0x10b426f810506f2 0x22cc3098b7b084e 0x2e8e15482a09733 0xb4c526817301aa) (w 0x179c15886a11252 0x13bc32d8653057a 0x298c1e48b1d037a 0x24a645885911126)) (q (w 0xbcc33c868d1165 0x16bc25b86a10616 0x1f9c49b85df09ea 0x206440a88170eaa) (w 0x22c42c884ef1252 0x103c5bd89769253 0x293607c83ef086a 0x212a5d2c1a70fc9)))) (q (q (q (w 0x18cc4598a4d05aa 0x1644449865b0ca6 0x2db42164a4d910e 0x2e642d888ab0c2a) (w 0x20242f285df078e 0x205437787c10fce 0x240c52688191026 0x24a444383ef086a)) (q (w 0x22942c88893169e 0x96c2908b131162 0x24a61f78b709013 0x11c423c88871096) (w 0x224c458880908c2 0x19f2290c5211626 0x109a404c2270452 0x1d82526c6150682))) (q (q (w 0x74589c31905fe 0xfbc21a842a96e3 0xacc360871c9733 0x2e9e0ff865a8d83) (w 0x2ea62ce83110d69 0x3b25a9c2c316a5 0x10c2a64007800e 0x8a41128af281db)) (q (w 0x18c072811e9757 0x2ebe3e18800975b 0x2ec628b861f0a5a 0x100420383111631) (w 0x11e02386e49767 0xe9c5dac3ad0a91 0x10602080ec976f 0xc62076c6ef1009)))))) (q (q (q (q (q (w 0x13a445a4bb986fa 0x2eee28b852a916b 0x2ef61c183890a61 0x1e7406d80d70915) (w 0x2efe52a871f148a 0x2f0614f86010cd5 0x2f0e17a863b0cfd 0x18825e2c3890a55)) (q (w 0xd042ab4bc781da 0x2f2e28b80409793 0x199a5e6c5150a59 0xe9433d4bcf8b1e) (w 0xc1a5e8c4c109f2 0x294c32a4bd385ea 0x2f56274887c94a7 0x1002019c033001d))) (q (q (w 0x2e9a5ebc0db017e 0x18c0e84ba78402 0x10d449f4bd982fa 0x1bb408c4bdb87de) (w 0x47c54081d097bb 0x2d365a681d097bf 0x1ad25f0c2bd0ee9 0x19f235ac37d0702)) (q (w 0xe442594be38c76 0xe0446344b38822 0xf1c1b34be586fa 0x2fa6169886297cf) (w 0x41427a88bd0239 0x2fae213842d096e 0x1c825e9c2c317a5 0x19fa5f6c24904a2)))) (q (q (q (w 0x2bb25f7c74b11f2 0x1d0c17c4aed82d6 0x2fbe5f783068e87 0xc1a5f8c3e707fd) (w 0x1fa5f9c6a30e9e 0x29c17b82091232 0x1b54185830d0152 0x23e434040a98e9e)) (q (w 0x2466578830a8dab 0x100408c83e90dbd 0x1eb449787b70dde 0x1bbc5d64af189ea) (w 0x2db45c0842897eb 0x2fe654f852a97ef 0x293621a83ef1499 0xd9a5fdc5af0cf5))) (q (q (w 0x5ac0564bfd8682 0x2d2e5a588c297ff 0x27ca600c1770a61 0x17f42ac4c038c66) (w 0x11e416a89d8980b 0x289e513830693b3 0x301e26084bb0e49 0x12ee26084bb14a9)) (q (w 0x1eaa5a8c3e716a1 0x10dc20746d58daa 0x24e427a4c0987de 0x302e349894a9273) (w 0x73c540ca810239 0x5740ab80ac981b 0x303e23884f482bb 0xa72608c47909e9))))) (q (q (q (q (w 0x11c443d4c1381fe 0x305e16a8b14982b 0x21ea60cc37d0a55 0x157a60bc875182e) (w 0x1a161a08a4d0d0a 0x240a60dca5f09ed 0xc841b44c1d87de 0x12bc610c3df183f)) (q (w 0x51c0a8812b183a 0x3c03780f50102 0x20fc15e816b167a 0x21ec4168c17162a) (w 0x2daa257c4ef10ea 0x194a611cb99183a 0x29641864c258c6a 0x309e169859914b3))) (q (q (w 0x12ba614c9150619 0x188c21e842f0d26 0x139c21344af8a42 0xc745b94c2b8676) (w 0x10445cc842d08ba 0x9d4079810d01a6 0x263400740d387de 0xfbc60e80d308bb)) (q (w 0x30b6035836681a7 0xf6c1b34c2f8686 0x2cc425683790676 0x2cc6175806f01ea) (w 0x1ac4bc832d06c9 0x27ec598800f0686 0x2cc60b58b3d0d3a 0xd941e3830f1315)))) (q (q (q (w 0x24dc591498b86ce 0x1f2c3e886ef125e 0x13ea591c5730fa6 0x2c7c5a283c90f6e) (w 0x2c7e12d8573163a 0xcbc1a08b8510ed 0x2c8c58f805b1316 0x11cc070825b0ae6)) (q (w 0x34c4378b31107e 0x13bc43e8875105a 0x188c21e860f037a 0x6e2257c4af0a42) (w 0x188e2ae8557047e 0xd9a4c5c06f1841 0x9c1af4b1f876a 0xcb41af4b2386ce))) (q (q (w 0x10f430780d29663 0x2a43008b629843 0x132c17586d10cda 0x163c41f887b173a) (w 0x11cc2388463075a 0x13ec2f185e508c2 0x2c743db87eb09f2 0x9642b983d5168a)) (q (w 0x12bc032887510de 0x1482054c5211842 0x3cc20842599842 0x1b464988400895f) (w 0x2c3c14d493189ea 0x2d8e58a887a961f 0x3c58782bd10ea 0x109c5cec60707ee))))))))) (q (q (q (q (q (q (q (q (w 0x10bc27486930c1e 0x2ffa610c521087a 0x7e44168219012a 0x3d445f83d50542) (w 0x2864238883f14c6 0x6f4437887b182e 0x21ec58a82bd03ea 0x3c3498563037a)) (q (w 0x13a421788f7021a 0x96c307843d0c5a 0x30841ab835910ea 0x183c054862d04b2) (w 0x2a45ce8521087a 0x148421e842f0d26 0xd5c1ce8b7283eb 0x190432e821906a6))) (q (q (w 0x1824330842d0cbe 0x26340078275021a 0x12b410d866c86a7 0xa6c14c80ff033e) (w 0xbac0cf8c128cbf 0x139c1bc865f05d2 0x3c1a1810f0852 0x17fc30383f707ea)) (q (w 0xe34336435386a6 0x2c3c1b08601071e 0x1a9232fc32115ae 0x197c15e82eb146a) (w 0x10b4270810506f2 0x1c8a32fcc2b084e 0x177c17a82f70b2a 0x24dc3f0830b1692)))) (q (q (q (w 0x1f4c3e889ab0eaa 0x11cc0708a7c8cc3 0xbac186883f0e9a 0x181c1f18b0f057a) (w 0x19842a4832f0cbe 0x21f42d8851706a6 0x14742b1886f10ee 0x13bc34e857f037a)) (q (w 0x2a4316825903ea 0x96c290843d0c1e 0x10bc61140a990ea 0x7d6307843d09d2) (w 0x7e4416808302b9 0xbec17e83d5001e 0x298c59e835906ae 0x10bc47b8427101e))) (q (q (w 0x2f5450c8471107e 0x19c42b1887b182e 0x189c12d81f510de 0x148421e860f0152) (w 0x7cc2e68ab68107 0x302c33583970b56 0x20c31f86090516 0x15fc28e862b16f6)) (q (w 0x10f430780a90c4e 0xbf45b040838a42 0x10bc407800f05f6 0x2864238883f057a) (w 0x21ec60b8b6317aa 0x7d443786710ac6 0x2a4313825b10ea 0x181c290843d0c1e))))) (q (q (q (q (w 0x17320aec08307ee 0x2d644f382598482 0xd4e5bc8c0a8517 0x11cc32fc93709e9) (w 0xbac186883f0ea6 0xa2c25b8353057a 0xd82407c60f06f2 0x279c21483b70096)) (q (w 0x203c1b984e5065a 0x189c2bf800f0686 0x23de21e860f10de 0x90414f81971619) (w 0x2d644f382eb01ea 0xdcc27287f30962 0xfd40ae88f7101e 0x20c2ff860707ee))) (q (q (w 0x15fc277886f04b6 0x7d421e860f0c4e 0xc62041c5210152 0x2e4c329838307f6) (w 0x233446c8bd90a56 0x1fac3f1875f084a 0xb0c2ef81a70e42 0x28643198ab505a6)) (q (w 0x2c5412d85b10a2e 0x21d443b887d10f6 0xc2a0aec5630afe 0x5720cbc6331382) (w 0x183c05486270106 0xcda0aec521087a 0x7d626084bb0eba 0x11842398973107d)))) (q (q (q (w 0x1f9c35b8a488977 0x13d457887b101b6 0x43c00780110976 0x109c21485ff07ee) (w 0x2bcc0d48b85065e 0x16c448c82f50cc2 0x3d40a546b784b6 0x1184239883f05d6)) (q (w 0xd841ef882c901f 0x203c5f5805b00ca 0x43400783790642 0x2634216815902b6) (w 0x2b020acc4e709c2 0xc340e0852d057a 0x1eb43aa8b45119a 0x17fc25d84f50f6e))) (q (q (w 0x6a40fa86b702b2 0x2c745c28af3065e 0x145c069886f0cc2 0x21dc43e825b0b62) (w 0x189c2bf856310ea 0x148421e860f0152 0x177a041c15d0106 0x1f9c2968af3037e)) (q (w 0x34e1fb800e8153 0x56627a891f0cf5 0x21c20adc6330cf5 0x17e420740838106) (w 0x173a0aec6c301f2 0x38454941f5876e 0x19864b184fa8a43 0x61a35bcbab0615)))))) (q (q (q (q (q (w 0x2edc27c480f8dfe 0x247e022833691ef 0x258e18d875f0fb1 0x24bc2ce8311118d) (w 0xe842a4459d91b2 0xc32463c8f7074a 0x137c213425584aa 0x27063fd861c91ef)) (q (w 0x29f618a80e5080d 0x1862549c5e91591 0x13d43d7c7af133e 0x2ad649b8802933f) (w 0x14420cfc323033d 0x2b0626d8ab787b2 0x2b262d886330d55 0x26ca56bc6990c55))) (q (q (w 0x51404649b38d2e 0x2cc10980290732 0x18cc4da4029815a 0xf944d341458b22) (w 0x2bc624e8414936b 0x1772587c5330fe5 0x1f9c2f14b1d8fce 0x2b760268adc968b)) (q (w 0xb3c2c88bf90cb5 0x13d448e841e9693 0x2d662b88858923b 0x298a5b0c3d50bc9) (w 0x1a025b1c25f07aa 0x297c27d4b798b62 0x12dc4a64b938bc6 0x2ede54f865a973b)))) (q (q (q (w 0x14ea0cfc325033d 0x1d6418d4beb95ce 0x236c32d4bf994f6 0x259a5ffc3d511b7) (w 0x19fc1d485b90c76 0x235c47c841d0d02 0x305e30686289827 0x30862ab809d0ab1)) (q (w 0x14da611c32f140d 0x3a618c5790a36 0x67c20a4c3381de 0x177a61ac443033f) (w 0x308261bc5af048e 0x30e630685790a36 0x152261dc5b70cf5 0x30f6211892d925a))) (q (q (w 0xd7a58ec58f1639 0x103261fc43d0682 0x10f43164c4187de 0x182c58d4c438b0a) (w 0x2ace21e8ab2988b 0x10fc623c3230819 0x67e21f819e9893 0x274646b89ab13a1)) (q (w 0x100a625c49d0cdd 0x15942964987930e 0x3d46194c4d8a2e 0xb4c5d3830c9867) (w 0x11242278400974f 0x2b36566861c889f 0x1cda627c51b0c11 0xc42074bdd97ba))))) (q (q (q (q (w 0x24bc1ff4c51881a 0x3156377811898a7 0xa8414d82750065 0x315e25f8a848067) (w 0x59a62cc9810509 0xa7a62dc68d0486 0xc9420a4a8d951a 0x2ebc2954c5d81ee)) (q (w 0xf842854baf8c36 0x2b36566842098bf 0x18442e1833d0aad 0x318e30a8bc898c3) (w 0x314e30e8c530ff5 0xa12632c3230821 0x185449f4c6781d2 0x31a629a8412927f))) (q (q (w 0x2cc2635c4ab0cd9 0xc8c29f4b319646 0x1ece3d987c698db 0x1f1a637c6991371) (w 0xcec2164c718d7e 0x183c21b842a98e7 0x1fb4397828498eb 0x31163498c4498ef)) (q (w 0x15fc63cc60d0c4d 0x31f6230840498f7 0x1e2a63fc4411609 0x12cc2074c81949e) (w 0x5cc12381e28967 0x25e2642c1a31907 0x189a643c3410afe 0x189a644c60b0d2e)))) (q (q (q (w 0x15e463c4c8b8b0a 0x323e222862e991b 0x1442648c49b0829 0x1542154c9382de) (w 0x183c4c64055884e 0x16aa64ac43707de 0x10f43134c978726 0x10dc02a4c998d26)) (q (w 0xde264dc60f07de 0x10b421483b507ea 0x183c21e836712f2 0x10c2026c04d00a6) (w 0x1342ae4979821e 0x14ac46785dc809b 0x327e0b6850c993b 0x1422650c0e70805))) (q (q (w 0x32961e38ca3896e 0x189a653c4db0a11 0x23c457885f90a66 0x1a1c12c868a9953) (w 0x2b04655c60b04b3 0x137431f8c4502aa 0x3116191853682ab 0x2df2656c2cd0509)) (q (w 0x19aa657c3ef086a 0x139c4a64cb18bfe 0xa6c0ee829e9967 0x146c0da8ae483bb) (w 0x17fc02a4ae5868a 0x2ba433740558bea 0x135c21c894c95d3 0x32de1ee850a996b))))))) (q (q (q (q (q (q (w 0x105265cc8030c39 0xfcc2074cbb8646 0x26864d0830c997b 0x319265fc21f0b59) (w 0x146c29d4cc187e6 0x315662a87929987 0x26b2662c4db0a15 0x316420149ad899a)) (q (w 0x331e2ff866698b3 0x33261c5838f081a 0x332e30a83410abd 0x275a515c2d31455) (w 0x13746494ccd85aa 0x333e10e85ac9927 0x178a668c5810c59 0xb3c32d4cd384b6))) (q (q (w 0x335e3f385e099ab 0xa9266cc81719a9 0x1343114cdb84f6 0x1362bf83410c1e) (w 0xd9266ec9210d01 0x146c0264cdf83b6 0x338e191835e99c3 0xd9a672c1730a7d)) (q (w 0x6d40f24ce7867a 0x31061918c4099d3 0x2e22675c3f50855 0x96c1824b8984b6) (w 0x18ae349862a99db 0x23ca677c49d0819 0x15c43104cf18d2a 0x33d6167830699e7)))) (q (q (q (w 0x2ce267bc06f06c1 0xd2c0694b3985f6 0x34e30a84290856 0x33e625180870291) (w 0xa6267dc2390b9d 0x281a67ec19304e6 0xf945664cff8662 0xc4205832c959b)) (q (w 0xe2422483709a03 0x2f6e30a8bda9a07 0x6aa682c4410c4d 0x341e2a4854d045a) (w 0x2c025d7c591175d 0x18cc0ac4b0187b6 0x11c452e4d0988e2 0x1546061855094bb))) (q (q (w 0x26b624883f51359 0x342e1ec83dd06f1 0x199c10e82b703f1 0xa3c13c4d0d8cd6) (w 0x1ed41424279818e 0x184c1fa88f6851f 0x14f62d3853c8f6b 0x180c2d3c49b1291)) (q (w 0x90c1e185cc91ef 0x343e1d083389293 0x18f2688c5730a59 0x2f1c08c463d8e4a) (w 0x1dac410867e9a27 0x3456221840e8ed7 0x345e23c82d513e5 0x46268cc4451365))))) (q (q (q (q (w 0x3ec4b74bf397e6 0x307621a8c1c92df 0x1874076c0ed023d 0x4643768cb89a37) (w 0x250e4a1841e9973 0xa7268ec065023d 0x10d46324d1f8c0e 0xaf43364d2187de)) (q (w 0x17943ba84610b1e 0x348e12f83d509f6 0x2aca5e4c51b1791 0x12dc3464ab38c1a) (w 0x10ec4d94d258b5e 0x34a625b8a909a4f 0x34ae31984bf0cf5 0x104a47ac47111e9))) (q (q (w 0xd142ae4d2d8646 0x186a698c1b51a5f 0xe3c1b44d338aee 0x34de1c785369a6b) (w 0x16aa4cec2bd1339 0x11bc5c64d39843e 0xcbc1e3835e9a77 0x3543b74d3d861e)) (q (w 0x34fe26e850c8edf 0x144a547c261151d 0x12fc27a4d41876a 0x35161bf848a9a87) (w 0x2f441d085e913f1 0x35264c084009a8f 0x12ac5b7c3ef16dd 0x2ba62508ae89a97)))) (q (q (q (w 0x35361f784331609 0x32fa54bca971521 0xe446804cbf8736 0x31d61f78c749a03) (w 0x3102315c60b0c55 0x10fc47b4c41886a 0x2bee2b38afa91ef 0x2f2a6a7c56715e5)) (q (w 0x18346104d518ace 0x321e21e8c869843 0x33e2664c38d1991 0x10fc3cf4cf982e2) (w 0x2e162b28b848f3f 0x16725d8c5671761 0x18fc1a9459d88f6 0x68600481a086a7))) (q (q (w 0x1a12145c6130515 0x15c45d746858c2a 0x309e12b8c26975f 0x40a0aac69502a9) (w 0x157a080c1010016 0xd4a081c55b0bee 0x1b40d043538d26 0x156e1bf86b48343)) (q (w 0x5522afc47b17c9 0x1cc41b4155888a 0x30c55246b590ba 0x118c2378370954b) (w 0x280628b8a0097cb 0x31a25c1c0dd1705 0x19ac3378bc10bfe 0x31a607c82eb0956)))))) (q (q (q (q (q (w 0x17fc10d8c970825 0xbac4b98bc10cde 0x1fea6a9c4ab01f2 0xa1a6aac61f149e) (w 0x1a544f34d57830a 0x10044c082889ab3 0x199c3348461057a 0x8640b681509303)) (q (w 0x190424c89728433 0xfb408384209ab7 0xa1c638852e9abb 0x46447288c49abf) (w 0x1abc2dc872091cb 0x17ac136826b0cf6 0x35862ca8529050e 0x7940f4823514d5))) (q (q (w 0x2dc2535c19319fa 0x358e08f811d0172 0x13ea6b2c107083d 0x27a255ac619156a) (w 0x10740838d678662 0x1e8c2644d69918a 0x11a41ff47a38e36 0x35ae17f8bf906e2)) (q (w 0x24bc23d816907fd 0x745f4416991b2 0x24bc20083ff0cae 0x8b42e04be991b2) (w 0x17060fe818a845b 0x1a426b6c5c50205 0x27dc3e44d6f8b8a 0x2ede5db8c4c93ef)))) (q (q (q (w 0x279a6a0cd410a19 0x17a461d4d718d26 0xf6426c850e9877 0x35d646687729ae7) (w 0x187c40287fb0d7e 0x2d1a6bcc0e71aef 0x35ee2ee85e30402 0x18726bec9211521)) (q (w 0x13c21449cb9396 0x4340694d7f8096 0x1a02005c00b09ae 0x16544b3495d92ba) (w 0x3606297852d070a 0x360e30a83411545 0x19ea67bc32519ed 0x5826c2c6390986))) (q (q (w 0x1da419c416182de 0x130c26289669b0f 0x20643aa83049b13 0x363613588d29b17) (w 0x363e3f985a50ccd 0x13d26c8c6030825 0x21da6c9c4f906fe 0x365e3168d958c1a)) (q (w 0x351438fc71f0f39 0x2f262bd8bc88f3b 0x1b126ccc7090355 0x5ec362c06714f6) (w 0x1c026cdc2871aae 0x5c6cec1890d5e 0x39c5388d9b038a 0x1c7438381aa9b37))))) (q (q (q (q (w 0x36863058d709b3f 0x2b5a6d1c4c50d01 0x113431e4ad78876 0x18f6497872d1766) (w 0x369625c84631261 0x369e305860d115d 0x5426d4c17b050d 0x36726d5c21f043a)) (q (w 0x36b614182850036 0x16dc33d83a30bb9 0x20043f387f911f2 0x36c614085309b5f) (w 0x36ce0f981f705dd 0x42400b81fd051d 0x36d608c811f0512 0x15720f8c1f10e85))) (q (q (w 0x1d0e30a81b50696 0x36de25e84b914a9 0xce2633c2cd18cd 0x23826dcca550eba) (w 0x39c08d4dbb8c66 0x310e3078c429b7b 0x323a6dfc59912cd 0x1ecc2964c8f8b0a)) (q (w 0x370603281ce8f67 0x3a6c3c2ff1b0d 0x2682018c031018a 0x111431640c5857a) (w 0x2b5656a84129b87 0x14b26e2c30f175d 0x1c8a6e3c2030416 0xc126e4c2bf0596)))) (q (q (q (w 0x9b4524493d927a 0xb4c4b34dcb84d6 0x373e10187749b9b 0x194a6e8c6ff0e39) (w 0xa626e9c63508d2 0x16d44b34dd58bf6 0x3766140830c9baf 0x114e501845315e5)) (q (w 0x2a426edc6330ca9 0x11945584ddd8bd6 0x26ac3e080a89bbf 0x145c4068813102a) (w 0x177c18088e08153 0x23643f088230f92 0x16443e589ab0f9e 0xc32411c6330b62))) (q (q (w 0x164c4b349399272 0x27545484de18b2a 0x378e4118b8493ab 0x10026f2c17b0505) (w 0x25441824de787c6 0x9ac1414de99b76 0x5dc12881d09bd7 0x41c06d811a9bdb)) (q (w 0x5f418a852e9bdf 0x6a419a8afa9be3 0x35560738d549be7 0x1cca6fac2f517c5) (w 0x30ec20e47338872 0x2f5c36f4c3b8742 0x2f2630a8bc89bef 0x17926fcc06507ad)))))))) (q (q (q (q (q (q (q (w 0x11243294dfb84b6 0x11945954dfd8c6a 0xbfa6ffc4f509f2 0x1952700c1070212) (w 0x259a701c637058e 0xf8405a4e058792 0x38261c085a09c0f 0x2a42705c1ff12cd)) (q (w 0x2cac27c4e0d8c66 0x384618789a89c1f 0x1792709c43f0a15 0x9540334e1586fe) (w 0x194c1bf85dc84ab 0x1f9c3fd88d90b2e 0x16442ee4e179002 0xbdc17a87209c33))) (q (q (w 0x38761f281689c37 0x387e14481750f71 0x152a710c3a906e1 0x16c45488e238bce) (w 0x389e1e48be49c4b 0x152a714c4b906e1 0x178a715c22b0462 0x1d8c68783390752)) (q (w 0x107408381090d4e 0x235c716c3e5118a 0x42408d4e2f8ff2 0x38ce17f8e3180be) (w 0x38d601e8045039d 0x38042108e378672 0x38e638d83710ec6 0x38ee1d683a30bc5)))) (q (q (q (w 0x38b471cc44f1c72 0x20043f38e2e9c5b 0x235c2128e390c3e 0x100420183830ff2) (w 0x1f9c3fd892f07ca 0x187c402825b1002 0x24bc1f28403062a 0x38b2717c61f0ff6)) (q (w 0xf9420084030706 0x38e634a8b1a9c5b 0x8ac15582030e41 0x1dd40e781d10d5e) (w 0x38f608981091612 0x373e0e58dcf0315 0xe046818bf907fd 0x373c2a3892b0bbe))) (q (q (w 0xcd435782ff0e02 0x38f446284211c76 0x24bc402842507ca 0x3943fc88d70ff6) (w 0x20043f3825b01b6 0xcd421045478c3e 0x179271fce0105fe 0x2fc2720c55f0b2e)) (q (w 0x1d841b8831b0892 0x73c01c8acc97e3 0x201421281a9066a 0xab41824e438c3e) (w 0x14aa722c6db0566 0x295418883ff1a06 0x231421083a708a2 0x201421283e51c7a))))) (q (q (q (q (w 0x235c3fd88cd125e 0x36c072861f0ff2 0x1abc5228e450fda 0x20143aa83e51c7e) (w 0x39430f87f911ae 0x114628b8e4301b6 0x2f161888bc507fd 0xb0c3f682b3060d)) (q (w 0xf9435787210c6e 0x1fb2721c0db01ca 0x1e847228489089a 0x391e46b8e3f0d5e) (w 0xe9c724c71f0911 0x41c4628421089e 0x235c40287551c8e 0xc54200838304f6))) (q (q (w 0x1fec49783e50806 0x1fe44d58df30a2e 0xcc45da4e478c3e 0x38fc5dac3711ad2) (w 0x392e4d588d707ca 0x7044b3859f1761 0x5dc5584e4d834e 0x9bc7268af30396)) (q (w 0x145c4d586330fda 0x231421083a70f46 0x11a472581071bde 0x201421286ef07ca) (w 0x26ac6f9851711ae 0x2ed2137c61f0ff2 0x391c2358d131c02 0x235c28b8df304de)))) (q (q (q (w 0x10041c187f91356 0x24bc1f28403062a 0x1094716861f0ff6 0x1f9c3fc88d7100a) (w 0xf9420183151002 0x9be30f87fb125e 0x2cc1df80910699 0x96c1374bb586c6)) (q (w 0x113c3d0848884df 0x235c210841d1c02 0x100420183830ff2 0x37be3fd892f07ca) (w 0x144a723c36f0911 0x22dc5f24e4d82de 0x344c700825b1c5a 0x1fe446b8805084a))) (q (q (w 0xc5420088010fce 0x1fec49783e50806 0x21441378e2d8c3e 0x9ec12d845084df) (w 0x38d4210445184de 0x38da71ace0105fe 0xf944628421074e 0xf9471a87691c7a)) (q (w 0x1fe446b8805084a 0x393e06d80e50c3e 0x394623486351395 0x393a71ec25b1c79) (w 0x9be137845104b6 0x13d41d0846314a9 0xf9427c841d1b26 0x156e2ad8ab488a3)))))) (q (q (q (q (q (w 0x114425e8db717ca 0x235c0848e01148a 0x394e2cf86549c9f 0x214272ac03d0239) (w 0xacc36d426f84de 0x74411281ae8567 0x1940e84e57839a 0x1e6c1d387189cb3)) (q (w 0xe0c22784891bde 0x24bc1f284010806 0x38045f2479b8ff6 0x100425e8d131bdf) (w 0x187c3fd892f07ca 0x108402281cc9cb7 0x2fe20e6c10900be 0xe0c0848e5d820e))) (q (q (w 0x39860d1855c9cbf 0x398e33686310cf5 0x399600f825b03a1 0x18dc32a4e678032) (w 0x100c7338e5e9cd3 0x24bc40284250802 0x2b4430f83e50ff6 0x73c0f581ae9cd7)) (q (w 0x151c72b85c10316 0x1a9c35787050e02 0x39ac07281130a8f 0x2014212826f04f6) (w 0x187c5688109020e 0x642128e649cd7 0x100c71883831cba 0x100440286ef04de)))) (q (q (q (w 0x187c3fd892f07ca 0x36c2a34e6d9a26 0x2014212810901ca 0x39b4089861f04f6) (w 0x17040e6454784de 0x17063818e3505fe 0xc1c2a182ad0fd9 0x2fb470d863b17c6)) (q (w 0x1fb271ac8f904a2 0x373c72286770a8a 0x361c3808e351612 0x373e08e805f0d5e) (w 0x1ea437787550992 0x109407280db0b82 0xe9c13d826f100a 0x1fe446b85470842))) (q (q (w 0x39b4735844907ca 0x10841d38be50c3e 0x36c2a385c11cd6 0x1fe446b8e6d01ca) (w 0x9bc30f8805084a 0x2fc271ac3e504f6 0x373a264c4c906da 0x10841d386ef0eaa)) (q (w 0x109407280db11ae 0xf9430f87f9100a 0xe9c3fd892f0992 0x36c2e087a90842) (w 0x10943fc88d701ca 0x39ac1f2861f100a 0x9ec1378e6d0a8e 0x13ec1be831a8993))))) (q (q (q (q (w 0x1d8440189370992 0x39b407280db0b82 0x201421287f911ae 0x38d41ff827b04de) (w 0xf9430f87fb125e 0x13261c18bf884df 0x47c2a3c01917f1 0x2fc600c811e8f53)) (q (w 0x46c1d3801913e9 0x2fc472d4dcf8842 0xf9420188050dde 0x38d630f87fb125e) (w 0xe0c462844f1b9d 0x39161f284010806 0x1792137c26f10a1 0xdf455a4e5b84be))) (q (q (w 0x39ae1b88be507fe 0xb2c736ca491409 0x21840bd828904d6 0x11346c385170fda) (w 0xa22737c48906de 0x35e66bc817b0ca2 0x39bc2348d691c5d 0xe0c08486bf084a)) (q (w 0x1fec49784010806 0xf9420e8e330f42 0x2b4408387f911ae 0x4dc30f88050dde) (w 0x10042018ad11cbe 0x187c3fd892f07ca 0x39c616682889c5f 0x1094737886102f6)))) (q (q (q (w 0x42420083830d7e 0x235c20e8e330f42 0x1bbc56881070ff2 0x24bc1f28403100a) (w 0x20f2719c61f0ff6 0x1afc7198a891af2 0x24bc1f28401100a 0x397c717861f0ff6)) (q (w 0xf94200840315a2 0x399c30f87fb125e 0x201421283e50806 0x20f630f87fb125e) (w 0x109441e80e51c79 0x187c5688107100a 0xb343cd483d84de 0x201435f817b0512))) (q (q (w 0x373a544c8610c3e 0x38be71888d71cba 0x201437787f91512 0x10042018383089e) (w 0x187c3fd892f07ca 0x1afc6bc88609513 0x2a241f28401100a 0x187c3fd892f107a)) (q (w 0x113c7174a8984de 0xf9420084030706 0x24bc40286ef1512 0x20f430f87f90ff6) (w 0x1b6e35786da907b 0x13143198e1d06e1 0x9bc50e4a898986 0x3994201426f907a))))))) (q (q (q (q (q (q (w 0x1fec49783e501ca 0x18c30f8805084a 0x38b472f426f84de 0xf94200840315a2) (w 0x2eb430f87fb125e 0x20f630f88050dde 0x114253cc31114f1 0x42441e80e5148a)) (q (w 0x200c49b8ad1020e 0x114630f87f911ae 0x20f65f283a109f1 0x38046bcc05f0239) (w 0x1bbc6db8371148a 0x12e425e861f100a 0x114471a80db01ca 0x1fec49783e514f2))) (q (q (w 0x17047354a798c3e 0x38d407280db14f2 0x24bc402842507ca 0x187c3fc88d70ff6) (w 0x9bc22884b9097a 0x29e60738e348b83 0x9be13784510b82 0x114616581810511)) (q (w 0x19fc340844d1c41 0x38042e0c6af1c36 0xe0c073831508a2 0x344a710c109020e) (w 0x9bc4284e2d9c02 0x38ce1698e529c5f 0x18442e282fd1175 0x6fe0df8af29c7b)))) (q (q (q (w 0x1a42729c3a91c31 0x1fb272ec1671292 0x11346c283390a86 0x72a226c8f906de) (w 0xb0c734418b8316 0x170617f85c09cbf 0x399619881a712cd 0x742733c6311521)) (q (w 0x26e2735c0150036 0x18fc439883f0d2a 0xe841d485dc9373 0x5d416582889cdf) (w 0xea431c83709ce7 0x1a0273ac6810cfe 0x24402c4e778b72 0xacc1d487249cf3))) (q (q (w 0xace2f58a750cf6 0x19fa73dc2530e45 0x1fb273ec63b0556 0x92c38e4e7f8a32) (w 0xe242d0424b84a6 0x11ec2348a5484a7 0x37ae1638dea9d03 0x100a723c36b1c8d)) (q (w 0x1792264c4010992 0xe2470a4e83870a 0x385671d84491c92 0x38ee5958e8306e1) (w 0xa22741c27d0fd9 0x122216bc17505ae 0x39fa742cbbd0892 0x1c02339c6730b62))))) (q (q (q (q (w 0x14da73fc31b0ebe 0x17146ac4e878bfa 0x16940ce4e898c22 0x2d5e1018b569d17) (w 0x2d7a137c1bd04dd 0x16aa138ca0f04e2 0x544336839b1b56 0x16aa5afc63f05d6)) (q (w 0x248c284866707ba 0xde2491c6950c7e 0xe3c3f94e8d87b2 0x1c240f781aa9d1f) (w 0x152c19a86af0db6 0x26ac3f68517121a 0x39c4d341ef8a2e 0x2e3a748c86d134f))) (q (q (w 0x16446fe87a30746 0x3a4e3f385de971f 0x7e274ac5170a59 0x1046834e9785fa) (w 0x3a6e04080349d33 0x3a764308cd510f5 0xbfc74fc03d0841 0xf9406d8e01023a)) (q (w 0x64c2c48bea9d43 0x3a8e2f5828297d7 0x2ad4750837d06e1 0x1fe446b88050dde) (w 0x1fec49783ff003a 0x12e44da83e50c32 0x2e3c18d4ea5897a 0xe9c2108e010ec2)))) (q (q (q (w 0x1fe446b88d90f46 0xffc00e88010fce 0xf9430c87fb125e 0x2a32753c9b51d4a) (w 0xaf42c888750326 0x3a9c6fe8e510b1e 0xc3c46c89b501aa 0x18643fd892f07fe)) (q (w 0x14ea546ce2f07ca 0xaf4753c29f0c0a 0x196c42881930b12 0x2a34188838510ea) (w 0x23644da80d504de 0x1fec49783ff061e 0x330a546c3e50c32 0x2a3443d4ea98afa))) (q (q (w 0x15242be8876951b 0x21d41d383ad0a7e 0xa0c0b985290f46 0x195c72885eb0bce) (w 0x218474e82cf0b1e 0x1afc752826f10a2 0x1fe44d588d9100a 0x1fec49783ff061e)) (q (w 0x3aae1f28a8d0c32 0x236475583851d39 0x18643fd892f07fe 0x1c8274ec3e5151a) (w 0x21aa755c2bf0596 0x24bc2008e9d01ce 0xf9454686190ff6 0x2196073886490d7)))))) (q (q (q (q (q (w 0x622546cea30cad 0x26e44354e9d9cfe 0x1fec497840101c2 0x21f475283e50c3e) (w 0x3a9e2c48ea69d5b 0x59a757c3d51059 0x184417d868d1292 0x316a758cb0d03f2)) (q (w 0xbf43464c5b85fa 0x3ad60b6850e9d67 0x17742d78eb305c9 0x1a540b6850f078e) (w 0x254c333858f094a 0x18fc40087e7096e 0x219451d84a50d2a 0x24bc2008e911d4a))) (q (q (w 0xf94756861f0ff6 0xbf46b7486b90d6 0x2240074d6f8c22 0x52c094812703f2) (w 0x316c758408982a2 0x3a460728ea098b7 0x1fe446b88050dde 0x21ac25e8be50c32)) (q (w 0x21c1bc4e359c6a 0x4ac03a80a5105a 0x1462052c14b02a2 0x153c0f68e43171e) (w 0xc3411381ab05f2 0x1d1405282bd1016 0x4240b686af0e12 0x9bc43980e50226)))) (q (q (q (w 0xebc1d1839f08c2 0x201436c8755075a 0x1fe44d587fb11b2 0x35430f88010fce) (w 0x1e8c1d38acd0172 0x1d16435847b0892 0x22e007808b06f1 0x163c0c985890a7d)) (q (w 0xe8c5c785dd10ea 0x1d14201830f075a 0x24bc46c87e7107e 0x1e8c30f87fb1002) (w 0x11ec717844907ca 0x21ea3a2c87b10d6 0x1d16435874508fe 0x20041d183ad1639))) (q (q (w 0x1a5430f87a30cce 0x11244dc887308fa 0x21ac23087450c7e 0x164429843ad9c6a) (w 0x2c760c98ea88e8b 0x21825c7c0950155 0x11c443943ad875a 0x29e41d64e3590d6)) (q (w 0x100c5f8879a94f3 0x1fec49783e50f37 0x3a8630f88050dde 0xb34408824f1b69) (w 0x187c40286bf0dde 0x9ec53c88651d42 0x222432ce35075a 0xafc31e408985ca))))) (q (q (q (q (w 0x145c522826d050a 0x18f64978403062a 0x52c042812903f1 0x62253cc2e502a2) (w 0x29ec29482070df6 0xa242f5801f0caa 0x4240838d55041e 0x2364107c26f01ce)) (q (w 0x20143fd8acd0d7e 0x1e8c1d38619059e 0x219427783ad0892 0x1e6a6aac86b08f6) (w 0x20143fd86ef125e 0xf946aa80e70c3e 0x1e6e43284ef075a 0x1f46aac24d1021))) (q (q (w 0x49409c8205051e 0x7c52286cd0de6 0x41c1668d8d0512 0x1e8c1d384210212) (w 0x1be449788d70806 0x20143fd87f90d7e 0x13bc22483e50c3e 0x11f41d680e910ca)) (q (w 0x341a092c86b0f36 0x49443e42058a2e 0x38045f88402824b 0x107441e83e51d22) (w 0x1bbc49788d7126e 0x20143fd87f91006 0xf944cf861915a2 0x26402c43ad824a)))) (q (q (q (w 0x171445d40998362 0xc265d583088d9b 0x14642cc824f1c85 0xea470c85dd0bc6) (w 0x1abc6b483710742 0x20143aa80e51c02 0x107402188010fce 0xf9430c87f911ae)) (q (w 0x394a28ccad1020e 0x35a43b483711a1e 0x20043f383151c02 0x235c20e8ad10086) (w 0x1e6e1f286190ff2 0x21da41ec38f06c5 0x27bc00c8e891ad2 0x19ac26e8403023e))) (q (q (w 0x1a5423e846b01c2 0x118443d863f1372 0x21961f2841d0086 0x1462394c6350e51) (w 0x20043f3824f1c82 0x20143aa8ba70e3a 0x291437981210e52 0x235c20e804301ca)) (q (w 0x38446c8b530ff2 0x2b44083892f0802 0x1ca61f2861f0ff6 0x1464201879b0f51) (w 0x1bbc394847b08d2 0x10c3fd892f100a 0x187c3fc88d7083a 0x1466568810707ca)))))))))) (q (q (w 0x21ec4328b3f1371 0x2b4428c887307ca 0x1fec49788050dde 0x218430f87f911ae) (w 0x107228cc3ad024a 0xb3c10747298f22 0x1fec46c88050d7e 0x7c264420f8c3e)) (w 0xeb61d688728f37 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389360799403214108672004),(5,1040455223477985427),(16,130868728892618215167950853),(20,66800826099900788803485832),(24,108312298430598),(25,7268863942938726662278),(32,13208337187768711176199),(35,84929621543246900267909127),(38,1121523315976626344),(42,1130525566757953671),(65,1026920227353051177),(68,76472675441732034132869254),(69,8043708243982064656518),(71,1216024130420334598),(76,7305698876042572267655),(78,1121523314164293729),(80,270245118055989268),(82,45198214496888064648986519372247973896),(84,115154243088435586265817129),(87,3579091736498750930966),(96,130869245464505973024653331),(98,12684566576),(103,15790975927630359339028),(104,68725651447861),(105,8523395679932774531204),(118,25300205576),(128,116560313417877),(129,1071984270166769830),(139,238045743972360),(146,4649124499310699536469),(151,9224371956933029240979),(162,38388006954236044078727216),(170,9408979025202230599835),(172,4686022494356415168604),(173,1720444885033402462),(174,616564265379197312453949431965),(175,628941247698974383220416757902),(176,8302034716959037333646),(177,8191210155471317213334),(180,15385147574503101579341),(197,49187358565167906820731697376048496644),(203,572025879065509936),(207,68010194880076613185478804),(208,8523422683936004055175),(223,886398317425758372751909134373),(230,846840451219166216171825692679),(234,101716705206406),(238,8597029514596345782420),(247,4605269959570625664384845656098149547634737156),(248,567488191557648428),(250,139654017458350),(258,886453928013460645695354896390),(262,126941195826498353548787724),(263,37783396443445195128086551),(268,564568668108900889777277214868),(278,13503584176538181550119),(281,130870278536229392593764366),(285,105014636109975),(293,217707195015209),(297,13429788191944442880044),(298,792361416460549914280184561668),(300,77380661420849021262217422),(311,544992735355641897),(312,37729572033247332838427897157503514560703867813906),(316,102266997989525),(325,77380661434351023514378446),(326,1531305793096949828),(327,762589200042650530362150666244),(345,7748194933777994105727335526719506),(348,9371945884229978734734),(349,9224227824150620029085),(363,11363433064927097757716),(370,139100905914525),(383,224851335888900),(385,2287666510257906286612),(388,886461786031288140784453779503),(405,8560320698775009263749),(425,1148557009912176828),(440,224306412503116),(470,8264708865102361321557),(472,14094852773211485626383),(530,3547433),(532,999917878962077846),(535,140202229817479),(550,68628007662391953244709155911043006470),(551,1531276106215890964),(552,1387164214124453908),(553,272378244514577812723161440294),(554,129661795582611912733114394),(558,9076770979996205465732),(599,7969952822025031950483),(601,623989487689483388551901184148),(605,77380587633836983369572437),(612,841829452995864751357164568580),(613,4649007398023202455628),(630,99517815898244),(652,77073670124931920050167860),(656,1531292598487629853),(670,8449626711987856973988),(675,3689691126247949672454),(680,999887088206897294),(681,1878069772278399068),(682,436899746759016496),(685,1032478566607428176024844279885),(687,14021056788617746849869),(718,1878069770868924493),(723,1013428677710069965),(736,63473212897510234408483039206506020868),(748,1179697),(761,1927607717301207090),(785,74357498236005667501834374),(789,1148557009912266936),(798,312072712520559653168584845181208004384691762694881286),(803,140204578291884),(804,9076816018191502762162),(805,22884302868),(812,309521885785468468857410125844),(815,235851754487900),(816,66526963794000),(825,1022660578643478133876143570994),(833,1157563659545469103),(834,77682892794679637919309990),(838,1153061708313116862),(839,123709488226454),(849,3449113),(850,32988570238996),(851,216055242866692),(852,414377900465373204),(853,38387896273773801046261808),(854,213858904293420),(855,222652312633348),(856,3318039),(857,76171514145718916993065096),(858,1116968032187777040),(859,108210667240147478123102255),(860,16711884896),(861,37783433354932895502188564),(862,216057927548972),(863,3547445),(864,2324523968508660645906),(865,1121531562716471480),(866,1475820599486753849348),(868,3318025),(870,77380661434359820211175599),(871,3318029),(872,1589821251701587988),(874,1589840494832894014),(875,3481873),(876,3547409),(877,2140056527769685770244),(878,1585336894333083677),(879,387322213545590788),(880,3514653),(881,3350807),(884,34088081866772),(886,3514649),(887,3547417),(888,3186971),(890,3318043),(891,1153058410315186401),(892,3547421),(894,3219749),(895,3252517),(897,3350821),(899,3252519),(901,3350823),(904,3449129),(905,3481897),(907,1040433780048076967),(908,213861052039244),(909,216060075294796),(910,217707194990636),(911,191870819483724),(912,222105241501740),(913,224854020571180),(914,222657145061452),(915,124826092304153396034289690),(916,1932095923027591238),(917,224307217989731),(918,1878068121400131634),(920,1153058409375654113),(921,1013430876867526816),(924,115154169283443240294711316),(927,3350845),(929,8560329705974398263431),(930,13134644787616005259300),(931,3350847),(932,1387163114612752404),(938,3547457),(939,3252549),(941,3219781),(942,3252551),(943,3318085),(946,3318087),(947,3318097),(949,38387896219722907459764274),(950,1945622115810689074),(951,990910679572062229),(952,3318109),(953,881506399244266231986032812052),(954,66527433293872),(956,107598382910851808959569961),(959,141304224751742),(960,1657454962383061040),(962,4612100396326377136148),(964,1878034033519509524),(966,3449175),(968,3514711),(970,126034354072493372836585513),(971,117111210000518),(972,117112149942406),(973,6896266878942124263804720187064326),(974,307037240588872628475169177628),(975,1139534415078260870),(977,4649011904371877331020),(979,138548934582325),(980,84628497064150290313396230),(983,23690420328),(985,267426484283635801780595769380),(986,1148538315999994054),(988,762589200042650530363560067078),(989,68726255165481),(991,12545173132139743846429),(992,3449189),(993,3481957),(996,1711436586065633340),(998,3449191),(999,3481959),(1003,3285357),(1007,11843372695856515293204),(1010,33249445004553216239992870),(1011,3481969),(1012,563005482785480745),(1014,1860053722890649650),(1015,140202833862860),(1016,9445872513899875238061),(1017,9445872513899271258316),(1018,77380587575316034992365765),(1019,77380587534781988810170516),(1022,3121529),(1023,828761848245551251),(1027,8449437547607555735699),(1028,1720444884831576111),(1029,66527433310268),(1031,14646949005897947717636),(1032,544992733073637405),(1037,1711436586065690677),(1038,1035926878865449012),(1041,13245334270802591015013),(1054,8744801638765108428936),(1073,2140029502323630850052),(1076,66527433310225),(1114,1135029716073300092),(1115,12618036870511105556559),(1116,15436030057),(1117,9445881522749001547966),(1118,2892057),(1119,828761848849604741),(1120,6936804533563372576901),(1121,1720444885033271358),(1122,1540282755446382614),(1123,108211847831768195333365839),(1124,1720444882952806462),(1125,8523332619641111781512),(1126,3416421),(1127,3023205),(1128,423386198426435592),(1129,1387155418501259314),(1130,9408812373322977894598),(1131,3383639),(1132,3416445),(1133,4612172460519632535612),(1134,4612235516962065334364),(1135,4612235513113774637133),(1136,1720444884832018494),(1137,1153061708313116883),(1138,423386199433068564),(1139,123710025089228),(1140,1540282755446104086),(1141,959353042293014660),(1142,153935184723973),(1143,1130524467246309524),(1144,77380587570808037050065044),(1145,1153061709319864540),(1146,12544348973408069525524),(1147,124809670992077),(1148,3383679),(1149,3137917),(1150,1153058409375523029),(1151,1261054626854256648),(1152,972894631594459269),(1153,972894631594729605),(1154,3121521),(1155,1387141674136125469),(1156,169330361147421),(1157,1148557009912430812),(1158,13208364209916567396422),(1159,25703686248),(1160,1153058408301527209),(1161,3579091735399373381661),(1162,3121473),(1163,175930249445405),(1164,572017632124321840),(1165,1153061709319733436),(1166,3579091739247999860758),(1167,1468220762757849127),(1168,210562987049040),(1169,631425893006363295082123821237),(1170,9408979025203304399064),(1171,3449141),(1172,990910129817165981),(1173,13577348634285194215472),(1174,12654961887705280823366),(1175,3416405),(1176,3579091739247865643028),(1177,1062975421309026473),(1178,9076843046387410722982),(1179,3514721),(1180,436900847075950640),(1181,176478126587984),(1182,169878707732528),(1183,1040450275608510614),(1184,3449173),(1185,115465033918161135642271766),(1186,1121531561642492073),(1187,1589803657367797780),(1188,16040902799),(1189,1153061709319864508),(1190,122060287959175),(1191,1153058408301502633),(1192,3137857),(1193,1148557008301686972),(1194,4686036001307274739750),(1195,990910679573176468),(1196,7464798320405253933122178593194032),(1197,945882303675396962261567692846),(1198,38387453524886736060530736),(1199,33249445004553216240173104),(1200,66497856797758229383905413),(1201,1643868844672458756),(1202,226505905651792),(1203,3320765255823988736044),(1204,846777897163399315),(1205,117110136283270),(1206,118210855846020),(1207,7859141737249454235781),(1208,15301812329),(1209,9445872513898734067869),(1210,9335025395928627650708),(1211,121510330744989),(1212,9076798001593970114695),(1213,3416373),(1214,1531271707766587412),(1215,13134568226422339821604),(1216,5192923331761277002917761473871892),(1217,1535756613347213332),(1218,25692699239112873404039188),(1219,267426484283635822124312592404),(1220,257522057164249056065618214932),(1221,1044953874564259973),(1222,1108004270019068039),(1223,972894631258988691),(1224,454896551270359060),(1225,66498779274588898083504276),(1226,69219120699700039325655188),(1227,3514709),(1228,1148557009912398008),(1229,9445854497302006636713),(1230,1153060607592603709),(1231,544992736026804316),(1232,8120664112),(1233,3984965147611575386129),(1234,66527433310256),(1235,4464580490782197825589),(1236,544983389372448788),(1237,3383655),(1238,1139534415481462938),(1239,139103053660317),(1240,1531270607113969684),(1241,1148554809278398648),(1242,4464580490782332067860),(1243,1040432680804884615),(1245,77379554463061318557016224),(1246,37783396443444095414935572),(1247,15237506058024618049606),(1248,3407993),(1249,85838345315539249942134796),(1250,3121461),(1251,11400574283493642354724),(1252,13208364209916567248966),(1253,563017031751532604),(1254,3137879),(1255,9076816019291618558130),(1256,124825649627337670324174870),(1257,972894631258988692),(1258,38387896242240905932324934),(1259,21475328041),(1260,563017030140674077),(1261,2793769),(1262,2531625),(1263,10805813264),(1264,1044961022799683748),(1265,117112150016204),(1266,175925417607197),(1267,9445881522749001547998),(1268,3320765255821304053764),(1269,68725986992181),(1270,9298203974172413624516),(1271,139100905971886),(1272,21476384816),(1273,4612235510914550038588),(1274,3689754181594427990020),(1275,940942028867007175288410308644),(1276,12618144956902162448454),(1277,139102919516317),(1278,9335097462319832735940),(1279,9335160511064274591891),(1280,107598235332395619655786537),(1281,89464348029142593159110694),(1282,1333121018595975206),(1283,12618144956902162473030),(1284,3579091739247999860806),(1285,136904701649080),(1286,4686035998007800537158),(1287,1711437685778645084),(1288,12544222866021097578525),(1289,1139541011611467950),(1290,8117549295912521187534),(1291,841875999259555773766445973557),(1292,15301845101),(1293,279256165802983444),(1294,12080291861),(1295,1153058410315186389),(1296,16711884884),(1297,1153058410315186260),(1298,37783433251362199170162708),(1299,563017030878871612),(1300,563017030878797872),(1301,208915598884909),(1302,1711436586065240109),(1303,990909030103941189),(1304,85768417288277),(1305,193520556818449),(1306,10469679125),(1307,37783433354950489835978772),(1308,1711436586065633372),(1309,98966516178965),(1310,193528073035868),(1311,3121493),(1312,4706086072895540145821421006397460),(1313,114860497212360430753120276),(1314,218254266122244),(1315,114860497212369227316109332),(1316,31131979875570177766735876),(1317,1531274456545517588),(1318,127008492937429),(1319,15384967400829514850324),(1320,153934379532305),(1321,940942028867007175288410374204),(1322,217709342736460),(1323,103915996954781),(1324,563009333223718960),(1325,1711436584052219964),(1326,15385147560759206117436),(1327,3023201),(1328,1589830049069662256),(1329,3984965147614998298672),(1330,9482747975546707083364),(1331,9224371956933029675165),(1332,1148538865957093533),(1333,574473396168393918636818047112),(1334,2531609),(1335,102770058244436240212721684),(1336,1387155418031472676),(1337,9335097462319832473764),(1338,1720444882952634419),(1339,1044953873960206417),(1340,76472675441732034132869265),(1341,213856219611140),(1342,1531279404817883141),(1343,27917778992),(1344,19931512840),(1345,15385147558008749203476),(1346,1585320401457291293),(1347,27917795388),(1348,126045569810015116986081365),(1349,1531292598621872157),(1350,114859316620739711664037924),(1351,7674633757517434462344),(1352,1720444884832018526),(1353,4612231011163079073852),(1354,38388006954236043609112624),(1355,1616862093402497118),(1356,9445854497301537136824),(1357,1121523316177813670),(1358,66497856833787026402869393),(1359,3121509),(1360,74357239914028594649227462),(1361,9076811514592278274246),(1362,9076770979995400183955),(1363,1121531562515243192),(1364,38388006841633956014825492),(1365,4686035992510107975709),(1366,42540407589477549259031706479166587036),(1367,139654017376430),(1368,38387490413869084560539692),(1369,136904701567160),(1370,544992736026787920),(1371,9445746397715736682656),(1372,1607845547359404080),(1373,13208422760010325221446),(1374,9445746396616225038496),(1375,9445872500154570481824),(1376,1153045214162182304),(1377,9445746394417134698656),(1378,77379554463061318959366301),(1379,1121523316177961144),(1380,38388006945228844958466096),(1381,4686036011203080978492),(1382,544983389372465174),(1383,4464580491881843671062),(1384,4464580491881843695638),(1385,4686036011203080994878),(1386,7221082576900328431826064871538724),(1387,9335174032859279843512),(1388,95668787273879),(1389,1035944471051493460),(1390,9076843046387410083975),(1391,855771900198109279),(1392,38388006945228844220153904),(1393,1022420481855627428),(1394,9408884439714383601799),(1395,1022418282630906004),(1396,77380587521266241387331744),(1397,9408852906269715513494),(1398,936845490053595281),(1399,1135011021691650204),(1400,9335065929974743072916),(1401,13208364209916567396390),(1402,8560329700476370092167),(1403,9408852906269715611798),(1404,13577375654783514107952),(1405,13208413748962578186278),(1406,1711437685778513980),(1407,9445872497403912102053),(1408,1071978770998018193),(1409,116558702747783),(1410,9335065929974743187604),(1411,12544348966810663952413),(1412,8120680496),(1413,16912711741),(1414,9445881518899099713708),(1415,633901773896644844117984641221),(1416,1747442840008957956),(1417,3099395315889243996164),(1418,563005485268566057),(1419,126035128867289459990429732),(1420,3136320334185749331972),(1421,9445881522749001416894),(1422,1040457421158785193),(1423,8560293671679284527240),(1424,130307430383781),(1425,1044953874766020741),(1426,1657456070417514544),(1427,633901773084911518939671339176),(1428,9076838537839242789014),(1429,224306882363473),(1430,1837528578129608782),(1431,123324527485182122243375185),(1432,70126110225840185393381574),(1433,13577299091390624038989),(1434,153933574111237),(1435,16644513833),(1436,9408965480865357799581),(1437,968371786755506323),(1438,118209647976595),(1440,7969930302377627287687),(1441,3173222808088389787652),(1442,1914090321751965744),(1443,37480722248671019093557292),(1444,37782769240641937905057845),(1445,4686035998008270356542),(1446,4464580466589988847624),(1447,136354743525417),(1448,1531277205727518788),(1449,208915598639163),(1450,1585336894333083733),(1451,49187399129987718919023747011690438662),(1452,1026913082138239016),(1453,1153060605445120093),(1454,139103053717532),(1455,631425893006340754539971584148),(1456,13577290084191100600337),(1457,486445940870971409),(1458,1153060607593251003),(1459,7674777876553801015436),(1460,37478951172067865758367772),(1461,118207634522244),(1462,14429642884),(1463,120960709206164),(1464,3099395315889445421062),(1465,119861197504711),(1466,8117540287063797440669),(1467,9335025395928627847325),(1468,1720444883556876350),(1469,1148536666665402575),(1470,1139529467276443853),(1471,122609976590540),(1472,14967038156),(1473,222653050953734),(1474,1612358492500041798),(1475,193520556802127),(1476,29058629673),(1477,7674638256169058181253),(1478,193520556802125),(1479,6494042131851214160008),(1480,13577375654783514107984),(1481,4058752123909836505136),(1482,1585335794821406800),(1483,1711437685778587708),(1484,1108007568553975958),(1485,126035128849273411945013284),(1486,118761685311583),(1487,1711436584052023325),(1488,9408965508355497582782),(1489,9150431836806961201300),(1490,272379453477299947438021664809),(1491,1711543788650594349),(1492,126035128849273411609469005),(1493,13208337187768912715823),(1494,153937332477957),(1495,563016480653590596),(1496,544994935452770340),(1497,841829755485587614731245502468),(1498,4706088545150464891001834642219144),(1499,37782916823603376103587876),(1500,1459212464192790532),(1501,13134568226422474448964),(1502,13134550210374026240036),(1503,307037240588845604124800106500),(1504,77380587498732848476881044),(1505,210015244501051),(1506,881516070503235683983752314957),(1507,18858582120),(1508,130857387729111),(1509,13208337187768912502791),(1510,13135104156977221902372),(1511,1153060609606778989),(1512,14094897809210108289103),(1513,175930384293947),(1514,14967038078),(1515,1531274456545288211),(1516,10920940921525859852293),(1517,127008023158934),(1518,20736819220),(1519,3837138962656104972296),(1520,103911969849392),(1521,1720444884026376251),(1522,1837521980522930254),(1523,1044953874094424145),(1524,69288544883574374349713679558920781830),(1525,8449491592453157101716),(1526,222105241526313),(1527,572024229194088508),(1528,153936258564101),(1529,34088887173140),(1530,238049972002821),(1531,972895730703843460),(1532,3689691126247949647876),(1533,1720506457818873950),(1534,8560329700476840444040),(1535,4612172460519632371729),(1536,107598382910851808959504425),(1537,4686035998008270356540),(1538,9261373541367982907558),(1539,1824027674583752780),(1540,1121517267924459668),(1541,1148557009912430780),(1542,3837138962656239206408),(1543,1585335794821480533),(1544,1585335794821480477),(1545,8376949631491195938415345142317100),(1546,138544975421525),(1547,1153058409375654072),(1548,107598382910851810973065293),(1549,1661881595122647120),(1550,118211795656837),(1551,8560262142083711697029),(1552,9187550532977523703905),(1553,12618469232568678670421),(1554,1711436585126035547),(1555,8389361709),(1556,25568968752),(1557,1108004270019068111),(1558,8560262142083242008711),(1559,8560262145932203794567),(1560,1121526065091354820),(1561,99516339626118),(1562,75263749797764388233715860),(1563,1657456066391015528),(1564,1121527164602982497),(1565,115465033918152339079438415),(1566,272378244514564324466885181462),(1567,9187523510828929777860),(1568,125908847091925),(1569,136904567349432),(1570,1062977070778040533),(1571,1031445275444158674),(1572,1031448024491663570),(1573,9445872506202488479932),(1574,1603340847884836900),(1575,9224480049372071608498),(1576,990910679573217413),(1577,544986138151632964),(1578,23018520596),(1579,12987079838376353505309),(1580,25692699239116721896177684),(1581,9445881505701604622486),(1582,990910679572783237),(1583,8302034753247350358161),(1584,1148545463832297679),(1585,1071984270166999255),(1586,1031443076219551892),(1587,1387155418031472669),(1588,9445872502353392214173),(1589,9335178530960543547549),(1590,1062977070777933988),(1591,9335178538108174377117),(1592,2924853),(1593,9076770979996205965462),(1594,1121518367436087446),(1595,36875853429412795251048468),(1596,1153058409375654104),(1597,140754200355032),(1598,12544781312374891642900),(1599,9335174021313602404500),(1600,12654849277920501211156),(1601,8560050449806849876005),(1602,8560050433308336906277),(1603,1121523315238346888),(1604,1148554809748234456),(1605,1153058410315161816),(1606,1153058409308528856),(1607,1153058409174278328),(1608,8302007727800557535380),(1609,9445881507353825247377),(1610,136903627808903),(1611,130307430326444),(1612,9408979025203304399063),(1613,1121518367436087431),(1614,33249445004552116728627268),(1615,9445746397716005191837),(1616,1531270608053633077),(1617,9445746396616225063007),(1618,9445746396616224137297),(1619,9445746396616225063119),(1620,42540427931310390674857142852433633428),(1621,77380661420850670529659086),(1622,1387137825643929620),(1623,139102651064525),(1624,1153060607593439420),(1625,118761685901447),(1626,15101255815),(1627,8302034753247350726816),(1628,8120352788),(1629,1031445275444158612),(1630,990910679572709523),(1631,16913375373),(1632,1031443076219043987),(1633,1044962122512498852),(1634,8302025743848535875744),(1635,1153060608667254995),(1636,9445872495206566863053),(1637,1071984270166909094),(1638,175930249388061),(1639,138554371571901),(1640,9187586561223779877033),(1641,1657385142991847465),(1642,1711436585126035509),(1643,1914090322020401200),(1644,1927609367239819317),(1645,12416516149),(1646,4685968444013859700798),(1647,70125667422908825434661029),(1648,1121523316177952936),(1649,8560320693277451485382),(1650,1062977070777794597),(1651,8560329700476370673800),(1652,70126220762165797121491079),(1653,9076798003793396162710),(1654,175926021685289),(1655,9335065929974743187652),(1656,1148557009039925468),(1657,25233924197),(1658,175930249560117),(1659,7969952820925654245509),(1660,8301958157414907936913),(1661,139654017433777),(1662,8449455565305607004329),(1663,103367843513969610435764303),(1664,125359158239381),(1665,1837528577726980174),(1666,9445854497302006997205),(1667,886453928013460644046087454726),(1668,4686036005155297280085),(1669,15101280465),(1670,9445872513898734149806),(1671,1468229559052197894),(1672,13134568224772870971428),(1673,66527432982548),(1674,1121517267790217364),(1675,563017030140936221),(1676,140204444491960),(1677,8120336392),(1678,153934379515921),(1679,950360688592978068),(1680,125908511531156),(1681,911230263721344437424438910993),(1682,1153061705090981983),(1683,1148554809278390456),(1684,1720497661725851751),(1685,14093884498193632993367),(1686,1031445275242807444),(1687,9076843046387410321543),(1688,9076843046387410346119),(1689,25233924137),(1690,8744801644812892143752),(1691,8560320698774741164228),(1692,130307430383757),(1693,193520556744781),(1694,1044953866242154565),(1695,9445881507354093748384),(1696,9445746396616225054880),(1697,1585336894333091927),(1698,105181121517887267174752284),(1699,945892588104301574292467490895),(1700,1391662868097286164),(1701,1139528917520195732),(1702,1139534415213011092),(1703,13208413752811003355174),(1704,13208413748962577801223),(1705,9445872501803636400285),(1706,4464580469339170512913),(1707,11363649242107861958661),(1708,9408979023553500029150),(1709,1153060607526084765),(1710,188022327394323),(1711,257522057164172478927826354196),(1712,520002634509167612554314797401548288737284),(1713,10330555025432120459270),(1714,1540282755446358035),(1715,255042852133805447216663412740),(1716,56826586140754261115400559110198968324),(1717,56494725369673081613575009960063975428),(1718,9408884439712303276198),(1719,1148555359436914863),(1720,9408979025203304448222),(1721,9445881507354093674656),(1722,1032535084037082625523725967380),(1723,36573991008492343938850836),(1724,153934379532295),(1725,7464233776522854902899843476865100),(1726,4686022490508124471376),(1727,999917878961578119),(1728,7220795340957158942497085518626852),(1729,1040455223679320279),(1730,1720444884026613847),(1731,3763487110841554223108),(1732,38386900045993434027507756),(1733,209461126332464),(1734,1387155418501308469),(1735,9445872513898734256301),(1736,1022438075987951764),(1737,193520556818509),(1738,16712130662),(1739,1121523865061097574),(1740,1819479540909793286),(1741,51177001973772329043757186844962398214),(1742,30224768984008543076139012),(1743,2140029502325107515398),(1744,1148557009912447198),(1745,14093884489945752133694),(1746,3579078225700204462100),(1747,136905774579814),(1748,11363649242107862130708),(1749,8744747577974843482260),(1750,6247229764068414440926157362839558),(1751,13909417055807135875151),(1752,881445952805698018997334089749),(1753,103915929854108),(1755,1783478785128718412),(1756,3763541157889266212870),(1757,1720444885033345086),(1758,1261054628464869384),(1759,37782953658532082909397038),(1760,10920940892388331929617),(1761,1121531562716569784),(1762,887277854189723746),(1763,13134550210374361653293),(1764,224854221955118),(1765,31131795439656287464644612),(1766,37782252628212985899728942),(1767,465552802956172486250120404995662097334292),(1768,161082346160172),(1769,1711436585126027349),(1770,1112492474403037348),(1771,33551491928951996283306028),(1772,1441181021038223381),(1773,1711437685778645052),(1774,1720444883556876339),(1775,2576175538225075449395465706487852),(1776,4021845121114304888878),(1777,4686036001857165107270),(1778,11363649245956354228265),(1779,1531339877957410836),(1780,4686036001304657494064),(1781,1387177408666705956),(1782,10920940921525658525704),(1783,29319882611912369523318788),(1784,107598235323386772274356229),(1785,108203325431501441642864647),(1786,210015244632123),(1787,102762089255509341149118468),(1788,101553310987325458780332041),(1789,1657384043480219689),(1790,1711436585126060123),(1791,1837662170403053662),(1792,224855966539780),(1793,1711436585125765173),(1794,29319771904421380357472300),(1795,8301827554674377588872),(1796,13429788191944442781740),(1797,27203708975711765798461486),(1798,1720444885033345118),(1799,1837662168523980890),(1800,887275652884635668),(1801,8302034753247149424800),(1802,911161349451803100959029461020),(1803,13909408048608015351885),(1805,222109872152620),(1806,15385147574503235821645),(1807,93089501958331363368271878),(1808,4259861581898938805436655489726794380838608919),(1809,13208422760010325221414),(1810,115465624213968196417077286),(1811,1837521980522930257),(1812,15052980065543490486348),(1813,13208337187768711503919),(1814,15089981645029768331268),(1815,756671264831758421),(1816,1261055727171174407),(1817,1711436586065633325),(1819,807226369962101599172454383657),(1820,9408979023552627589310),(1821,1010270297069634516180458315824),(1822,1153061709319823535),(1823,123625283092460846325055492),(1826,846853755896494440585397190676),(1827,12839492374438441771036),(1828,37480242601799905253621788),(1829,562163752206666398175705646815244709838852),(1830,9445746396616225063057),(1831,4650267578852274558972236141952045688524259332),(1832,563016479982395452),(1834,153936392798215),(1835,732949363142068955020605325318),(1836,10920940892388331913233),(1837,1657384043480219665),(1838,631424986976103888759909777558),(1839,208915598770235),(1840,9076843046387410583591),(1841,945862663279975253389777682526),(1842,2089311044680134223620899460161575),(1843,1720513054888484958),(1844,1711436585125773371),(1845,10920940892388331790341),(1846,6003848288856504240121924827627524),(1847,1657384043480211527),(1848,1387137824704405524),(1849,1387137825308483604),(1850,123324527485173324740878398),(1851,1720444882952634415),(1852,7305658333200229924999),(1853,1842004136720449577),(1854,1720444882952626235),(1855,1319609671501783044),(1856,1783494178157273166),(1857,124826092322162294972129317),(1858,59157704398011392666285937046048768028),(1859,1130533264413204676),(1860,9408979015306290380975),(1861,76473302878739515617616004),(1862,123709689569484),(1863,77380587633867778487451857),(1865,1914090322020597808),(1866,13134568226422474448932),(1867,140200551858348),(1868,886453928013460644046087454743),(1869,59243416400319521383055493),(1870,30225949706237499448532996),(1871,12617964804666367746055),(1873,1387176309222187044),(1875,69218235143390661486870676),(1876,1040457421158686884),(1877,222105442885678),(1879,9664471121),(1882,9445746397716005126301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753182,get4 s2753182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x396a432c0e70a31 0xf84337882d0b1e 0x316c28782ed078e 0x1a54082883f02da) (w 0x3554033486b89ba 0x1abc22886c70e42 0x47c00f85470d4e 0x319c166826b0512)) (q (w 0x1bbc137887b10d6 0x20043f388050d7e 0x235c20e820f0086 0x10041c184610ff2) (w 0x1fec49783e50806 0x219456881070c3e 0x4960928519075a 0x27a2107c473109d))) (q (q (w 0x49443e43ad862a 0x38041d08370824b 0x39427c8b551b26 0x38045444519897e) (w 0xff418a8e2c90cb 0x49425f887290d7 0x36c07282fe9373 0x26d44358dce93d3)) (q (w 0x2a2426188050dde 0x38741f287f911ae 0x49431986190ff6 0x27d45a98270967f) (w 0x2cfc06d80e507fa 0x2a2426284c311b2 0x1fec70e83e50ff2 0x9c609286330c32)))) (q (q (q (w 0x9c42018e5513d1 0x108454488050dde 0x24bc1f287f911ae 0x9c609286190ff6) (w 0x26c1ec85c70789 0xdc43b80890116 0xcbc1f289e91c7e 0x12940b680e501b6)) (q (w 0x21d40c98ea6967f 0xce262dc30f0622 0x59a6aac0371722 0x26c1ec83c50482) (w 0x3554044808b0222 0x316c1ff8d0306fe 0x49c59f876906e2 0xbac0a581510256))) (q (q (w 0x105c51a816d094a 0x235c3fd892f07ca 0x186440087e70ff2 0xcbc26284c3096e) (w 0x21ac1b84089824a 0x26d42018e450706 0x24bc40286ef0112 0x108426284c30ff6)) (q (w 0x49430c87f911ae 0x38bc138887b07ca 0x341c43b40899372 0x162429d85150a36) (w 0xc3c18a88750326 0x219438589e90806 0x24bc13783e51512 0x18643fc89ab0ff6))))) (q (q (q (q (w 0x22e084841b024a 0x3a140c381fd1c29 0x177413486728137 0x26c43a8193053e) (w 0x316c1ff838906fe 0x1abc3d083710df6 0x3844f482eb14f6 0x26e43d8a3501ca)) (q (w 0xdc4088cbf11c59 0x26c4da84030706 0xf9408381090116 0x24bc40286ef04de) (w 0x1f9c3fc87fb119a 0x12fc71786191002 0x22409284c50986 0x201437781108113))) (q (q (w 0x130c4da838306e2 0xf9406a8403098a 0x49430c87fb125e 0x16e433e40898112) (w 0x19d40d58af28117 0x394700409b85ee 0x18cc70e846906e2 0x24bc1f2840307fe)) (q (w 0x49456886190ff6 0x107447c815b0752 0x18643fc88d707ca 0x145c5e24111824a) (w 0x2e420b3c8cd125e 0x12246c3838906fe 0x1da43d0844d1c8e 0x39407089e90db6)))) (q (q (q (w 0x20043f387f907ca 0x10c47c8bc30c32 0xffc3fc88d7083a 0x24bc1f284030172) (w 0x49456886190ff6 0x100c28c80890222 0x200c49b87fb125e 0xf94044841d15a2)) (q (w 0x49430c87f911ae 0x2e41fe8be88223 0x1cb405e82b284d3 0x26d42348db90a86) (w 0x387417b83a904d2 0x1fec3198ad302b6 0x107402188f91786 0x18643fc88d707ca))) (q (q (w 0x29205ec12515a2 0xce4687839f0762 0x35a404d8726814b 0x316c5fc8e75014a) (w 0x28d40b682eb094a 0x1b64137887310f6 0xff406a89ab100a 0x1a9c38282ff0ed2)) (q (w 0x1bcc07081210226 0x1074021801d148a 0x2b4405c88d707ca 0x18643fc88f91786) (w 0x24dc1fe8d43024a 0x49430c8e2f1006 0x26e0448111017a 0x2fc2052c1931985)))))) (q (q (q (q (q (w 0x95407642698dde 0x1b1c226848905a2 0x1b6c2e087690f42 0x20143aa82ff0d4e) (w 0x107402188f91786 0x9563fc88d707ca 0xe0c12a801901d9 0x2b4405e809b136a)) (q (w 0x9bc09286190112 0x22456881070222 0xf9472784c8817b 0x2f40838bf1125e) (w 0x1bbc3fd81110136 0x10c4018937100a 0x1fe446b83e5083a 0x21840448ad10c32))) (q (q (w 0x26e10382828113 0x386c33e85d30609 0x18cc1678655145a 0x3b62628725017b) (w 0x18643fd892f1941 0xc12088c08907ca 0x386c6c482559012 0x2f4044426f88a2)) (q (w 0x23e446c88050eaa 0x1fec70e87250ff2 0x130c26286330c32 0x16e42ef4271824a) (w 0x7c137831a8567 0x319c14485eb04d6 0x1fe43aa86bf11f2 0x2241668619100a)))) (q (q (q (w 0x1c643ac872507fa 0x49426184c50706 0x130c25f83831c92 0x9c40888125098a) (w 0x9be04483e5134e 0xff471081070f51 0xf9420e80430706 0x201435f86ef118a)) (q (w 0x18643fc88d711f2 0x49413781110112 0x49611581aa8223 0x22408883e5134d) (w 0xa1410181888113 0x2fe2137c2870223 0xa1c1c1801f0a4a 0x162c6e142718806))) (q (q (w 0x1706070884a8763 0x2442339c0e11089 0x1bce34b86db888a 0x1d6629f8cbf0069) (w 0x1aba3d4ca5f0bc5 0x146420e48658212 0xf943c88937118a 0x21ae1c18e488a33)) (q (w 0xf9462b84730da1 0x18cc16a8a248da3 0x246e349891a9223 0x269e2f385151481) (w 0x29ca4dac581182d 0x24143e449b9831e 0x7e43238b38920b 0x35bc2e28c048c8f))))) (q (q (q (q (w 0x28960d986110b06 0x3922520c4db06f1 0xe3c2874a898622 0x1a5426e87f30cce) (w 0x138c1bc450f8c7e 0x2aee2d88aba95a3 0x7e2569c5a503f1 0x22443c4a7394e6)) (q (w 0x2cfe2c18ce89673 0x27bc67e8ae314e5 0x29ce0f281e9046a 0x36da323ca570c8d) (w 0x1d543f54b91948a 0xd4c2d58c0a978b 0x29ce0c98a7297e3 0x301643d8de310ed))) (q (q (w 0xdc260bc8090565 0x45c3c94c5b93d2 0x32863068cd0822f 0x7bc0b987bd1899) (w 0x35406d80e5053a 0x2dc00741ef87ca 0xd94522806d00e2 0x261c740830f062a)) (q (w 0xcd419881ef146e 0x145c31985b1065e 0x21d443e8a19180a 0x162c43b81bd10f6) (w 0x17ec36d869907ca 0x1bcc50584450762 0x1b459f41ef9672 0xdcc19688ca8de7)))) (q (q (q (w 0x40c11c8cfb03ea 0x1b40da89b7068a 0x182c349899a9197 0x230e17b88c2936f) (w 0x41c16188f917d2 0x27cc3d687ab0212 0x11c41f28c0f123a 0x7e259fc4bf0c66)) (q (w 0xa6c1508273031a 0x34ec7144be994ae 0x1eb445b8e3f181e 0x6cc5cd88770f16) (w 0x9840f481e702e6 0x28d406d80e517d2 0x203a5cdc3e501aa 0x196c18a8db705a6))) (q (q (w 0x261c2968c0f1a76 0x179c3e187ad102e 0x28dc3c1892f132e 0x20b40398b9b0802) (w 0x21d42388a1916c6 0x162c0de83e510f6 0x203e59c81ef10e6 0x2ba5cdc78b1c7d)) (q (w 0x2be25e83c90662 0x3892602c4710d51 0x232c35788771b32 0x2fa40078223006e) (w 0x28d417588c112d2 0x19c42c581bd07f6 0x146441287d101aa 0x36c0728873097e))))))) (q (q (q (q (q (q (w 0xc441c489869987 0x33a62c588ca99a3 0xd8c385832f1a0d 0x231c18783c717ca) (w 0x1f3c3d5840309f2 0x1e2c3c788d7125e 0x60c70d8c128f1f 0xc5420189890efa)) (q (w 0x1e3c67f8d690e4a 0xf946d284bf08de 0x33a443b89310a2e 0x25a4007803700da) (w 0x1b4441f82eb1182 0x6f41f283fb10ea 0x21cc25f86710b16 0x162c4db887d1986))) (q (q (w 0x60e59c81ef101e 0x7be29c831f199d 0xec42fb8dd50a76 0x1aca1d8c1930b16) (w 0x2fac57386b386ba 0x1e3e2c5862d0326 0x162c28d86b30149 0x1ace2cb8dbe814b)) (q (w 0x64c14e85fb0f1d 0x196c2e8854a8f1f 0x29ac0f282bd0346 0x21dc1ea882d00e6) (w 0x1eb440b80a509f6 0x24bc4cb862d1356 0x269c200860b0efa 0x21ec59f847110fa)))) (q (q (q (w 0x1e3c43980d507ca 0x2ce42c581930762 0x1a6436d41a38306 0x1f3e403800e8f1f) (w 0x201e00780ef107d 0x101c03c807717f1 0x42437c892f027e 0x315c48e87b70f5a)) (q (w 0xf9443e882d097e 0x9d414c82bd08e6 0x201c09b80ff016e 0x21cc3e780d507f6) (w 0x1b403880730f1e 0x64c0d18a73136e 0x2ce42c581830a3e 0x124c251837880ef))) (q (q (w 0x1de03b886080f3 0x2de2f283a50bbd 0x3fe0f081df0165 0x21e20c1c5c90d21) (w 0x1de04480770546 0x1a5c0d1c58b0ded 0x129464f41df8c16 0x1de03b886083c3)) (q (w 0xe962e186111ab1 0xde2407c4eb15a1 0x14ba4d3c4910942 0x2334396840304fe) (w 0xbdc12a427f925e 0x11440c2828f04ab 0x207c3c386bf0512 0x29ae2018a4f0e9a))))) (q (q (q (q (w 0x2c1c23f899719b1 0x231473787a295a3 0x205446b87e70842 0x177a3d1c3e5101a) (w 0x380412783710b76 0x1f9c0c28181051e 0x206440a87390d7e 0x9ec15345bb8212)) (q (w 0x2cfe12782b2960f 0x36244b383330839 0xa141358b3f051e 0x2fae07380768667) (w 0xc5419985bb0f45 0x1964201845108d2 0x25043f38beb146e 0x204c40a86bf11ae))) (q (q (w 0xf943e48819101a 0x16ee03b8591059e 0x13bc2dd863310f9 0x9ec50e45bb8d2e) (w 0x11a40c283328f47 0x1e1432c873908a2 0x1afc46b87e717d6 0x1f2440c880d102a)) (q (w 0x1dc16783e50c66 0xecc1a643338b22 0x1df21a6c36506d2 0x196620189891d06) (w 0x1ce626283311879 0x21ea61ece0106e1 0x16ee43a8b390b76 0x391262bc8e90509)))) (q (q (q (w 0x1cdc46b86ed132e 0x1afc3b64cc38e5e 0x100c51f881a8edb 0x14ec29c830f0b1e) (w 0x293c373811a999f 0x320266cc01f002e 0xdc466c8e3f13ea 0x146c43b85b10e72)) (q (w 0x17bc1368173199e 0x11ec23482850512 0x1ce650e80d11986 0x147c13d83e50c66) (w 0x41403b82cf0b0e 0xf9439c4c8190fa 0x18cc167851f04f6 0x90c56f841c8e73))) (q (q (w 0x2abc19788d70482 0xa242ac855d0e5e 0x282c667817303a6 0x161c1f2860d0a36) (w 0x3b47064adf859e 0x1afc47c874d1032 0x293a076c72f12f6 0x33665228ccf803e)) (q (w 0x13142a48e810f96 0x33647404ce98836 0x27547068331103e 0xa1414485ef19d2) (w 0x2b7c43b85b101da 0x42423d846902da 0x244441f80d1020e 0xf9431987390f46)))))) (q (q (q (q (q (w 0x21f403b82cf0b0e 0x1a5c2dd80ed9902 0x14ea2ddc87b1672 0x16ec43947398bee) (w 0x1b422ddc07713d6 0x16ec43d40e981d2 0x1e8e01d854c8b77 0x259a488c2350375)) (q (w 0x11a44b34adf8b6e 0x161c3164c8188f6 0x1496292840299b3 0x18cc69585d1146d) (w 0x1eb4279847107ca 0x10043be892f11f2 0x33a625f847107ca 0x58a67dc3d509f5))) (q (q (w 0x137464f416385f6 0x21f441f8445193f 0x16440688ad108c2 0x2ce42dd83e50666) (w 0x3224076433380ee 0xccc43a8587088a 0x21ca076c87b1672 0x21ec076807713d6)) (q (w 0x3a643838db681db 0x16ee36d88728667 0x178a36dc3351acd 0x7c2014ad187aa) (w 0x25ec49782870992 0x59c31e8db699fb 0x193403b83e512f6 0xc2a31ec4bd01da)))) (q (q (q (w 0x16245724d0384be 0x48c37886fa95cb 0x1bc604b80b28247 0x319c2018a890801) (w 0xeb2544c97b125e 0x9840fc43ad8622 0x36947074d2b84c6 0x35561f282cb0e46)) (q (w 0x4626b3cdd10311 0x36660738a890dce 0x17bc2f5865914d5 0x29ae13683ad0cb3) (w 0xdc438e8593167d 0x1afc6ab82ff148a 0x31643c382cb057e 0x41c1d6c3ad0806))) (q (q (w 0x29ac5448d990fc6 0x39c076864d07ca 0x3a7c08d4d9980ee 0x36d608486e70f16) (w 0x21ae201886b0801 0x1abc70d464b8c96 0x2e4669d8b909b7f 0x24bc35f87ad1aae)) (q (w 0xc546f74dc38f0e 0x373e1f284030802 0x23926e8c24f0bc9 0x386603b8de381ce) (w 0x29ac54487e30759 0x1d3412b830c875b 0x319c50d897b1c36 0x1abc3d08489059a))))) (q (q (q (q (w 0x100c20083151c02 0x42408380e707ca 0x368c18085e28913 0x23e43f382851876) (w 0x1df43c186bf11ae 0x16dc1b584890f0e 0x38640838109075a 0x1dc076864d01ce)) (q (w 0x93c119448987ca 0x1c8470d83ab035a 0x1c14228841d1ad2 0x1a9c35786bf0f1a) (w 0x19ec18a88271042 0x12242f5826b0cb2 0xf941d6836b0b6e 0x39c076864d037a))) (q (q (w 0x3864084810700ee 0x9c470d876a835b 0xc54357840108a2 0x113420e42338806) (w 0x1da4119872f11ae 0x100c20083151c02 0x42408380e707ca 0x36fc33f42338c72)) (q (w 0x1afc47c84511aae 0x39c11987870efa 0x8ce31c8109020e 0x93c138c5b91231) (w 0x271a1d5c7211c36 0xeac22881810b2a 0x9ac32c83150d5e 0x4240d682330bde)))) (q (q (q (w 0x39c1f28e19020e 0x37bc27a41ad80ee 0x24bc35f87ad1aae 0x11360738dcf0f0e) (w 0x1c82126c24d1231 0x1abc15f85291ba2 0x355c1428a710806 0x1afc49787e708a2)) (q (w 0x13e43db87ad0f62 0x39c1f2844d0792 0x35a2226c109020e 0x261c3c581850b26) (w 0x39c1f2827f1312 0x424083854684ff 0x1da612f8b608913 0x1b6c2d9892d116d))) (q (q (w 0xf94237846317ca 0x22de2d2894a8ed7 0x16dc1e489210cf5 0x369422685eb14d6) (w 0x12fc472810907ca 0x1e6c144492181ce 0x1e6e4bd892f149e 0x199a496c30d0e9a)) (q (w 0x261e2d1831f1d0e 0x3622544c0170511 0x11f617b825708fa 0x2ce4076869910e5) (w 0x2d8425f877e96c3 0x28ca633c0ed1672 0x37461ea825f0f52 0x36e4712812516f1)))))))) (q (q (q (q (q (q (q (w 0x364c59583c90e16 0x23e43d68a0709f2 0x1df449788d71356 0x37be17b8d54824b) (w 0x23e43db82bf14ea 0x1b94377879b19fa 0x132400c811f0dce 0x6f449081250806)) (q (w 0x41c08483e51b4a 0x2d8463380e711ca 0x3b4349887d00ee 0x1cc443b4b619672) (w 0x462398c58b10e6 0x42419a89d10dca 0x1aa46c6847c98cf 0xf946618bf30d4a))) (q (q (w 0x95c6cf447d859a 0x386617a82f71987 0x1f2c183830d0a9e 0x41c20d879b0e9a) (w 0xb346338d9908fa 0x21cc22281e1107e 0xf9425b84c50986 0x16c403b8beb037a)) (q (w 0x2ce40768b610e62 0x337e66f873888fb 0x17ac6cf82cb18b1 0x2de454882f505ee) (w 0x1df44d588f91c4a 0x33f43c54c598806 0xcbc4ea841d0bd6 0x42462c830f19be)))) (q (q (q (w 0x21d43138de3020e 0x16ec0d684450b16 0xf94398847d10e6 0x2d8459c8077037a) (w 0x235c61141ad97d6 0x47c0e986e51536 0x146c18784890a76 0x4944da88750806)) (q (w 0x6f42c588771242 0x4246d28b611672 0x12fc498846f11ca 0x6b41f2807717d6) (w 0x33f447c8ddc824b 0x122408f86e70dca 0x11bc0928c591242 0x239449881070212))) (q (q (w 0x6f41f281ad097e 0x68a092cbeb00ee 0x68e43e88730c16 0x9ac127827d1b01) (w 0x370c18583070bde 0x41c08487550f86 0x100435487870f06 0x2c6c1798d0d08c2)) (q (w 0x18fc6d384b7097a 0x68c1f28da510fa 0x2ce45b0812501ce 0x19aa0d6c07701da) (w 0x24c441f846105ca 0x18fc1f281ad1226 0x49407381a310fa 0x1dc0768b3916c2))))) (q (q (q (q (w 0x49443b887d1c7a 0x261a0d6c0ed16c2 0x12dc407893108c2 0x146c2e289b9161a) (w 0x21dc0d688751872 0xf946d3858b10fa 0x2d8409280e70346 0x6b603b80ed1672)) (q (w 0x18f420d87cb1219 0x16bc2308c670d52 0x12dc58d8d711a1a 0x18fc30581a307ca) (w 0x2d8407381ad10fa 0x3b409280771672 0x2c6c1208d7088fb 0x21f430584b708fa))) (q (q (w 0x2ce409280ed16c2 0xc54700876a88fb 0x42422685eb04fe 0x11f44728931020e) (w 0x68c1f285171b4a 0x2d8409280e7035a 0x26fa13fc0771672 0x1004354877d0836)) (q (w 0x34344dc84610a2a 0xbec17e85af03f2 0xf9425b8b1b1ae2 0x32aa226c63f0c16) (w 0x203c1728d710b92 0x20fc23089870cd6 0x21d422689131262 0x182c31f858b04fe)))) (q (q (q (w 0x68c0d6854110fa 0x2ce403b83e501ce 0x3b60928b6101da 0x4962ee8a5f09f1) (w 0x10020d6cbfb1841 0x11360bd827f9306 0x11f6337858f0ef1 0x171c1e083c30571)) (q (w 0x90c0af8a9a8573 0x57e2e7823f0482 0x2c6a1e1c58510e9 0x16ee31f86890782) (w 0x34720afc2b902bd 0x26222e4ca33117a 0x45c462463d8bde 0x744383824a822f))) (q (q (w 0x15fc37b49839cae 0x1afc3e18772936b 0x1ee252fc7870f06 0x115c1bc4b3985ae) (w 0x100c6b0877296c3 0x1afc49788cd104a 0x1e2c3c8806300be 0xf9420f81170f26)) (q (w 0x1afc1444beb81ce 0x2bcc1358a4897f7 0x297c4d587ed0b2a 0x1dca611c5170efa) (w 0x1bda62cc289133a 0x22dc58646f78b0a 0x22de58d82fd13de 0x2d5402f83c9177d)))))) (q (q (q (q (q (w 0x47448e84f91a76 0x1e4c37780e507ca 0x12fc46288d70f56 0xaee15d81f899bf) (w 0x355a67ec073151d 0x36e26a4c0eb1a92 0x18f46a44d999cde 0x14ea6a4c0eb062a)) (q (w 0x14ea6e1c5371d16 0x15726eec3270336 0x15dc5ac4e1d80a6 0x38862bb885e96b3) (w 0x216a714c5c50ab1 0x654754485b8aee 0x17f46e14e2d864e 0x26ac47c8e249c5f))) (q (q (w 0x10045ad87729c4b 0x1dce4bd892f119a 0x1daa5adc0970159 0x5ec4c4831505fe) (w 0x1dae2b683e50a2e 0x15162f3854513a9 0x2fe271ac26d0991 0x18744d4880504d2)) (q (w 0x29b6536828884d3 0x38a2720c56b1145 0x38a630881f90e2e 0x19aa4fec31f13f9) (w 0x29d41434e438932 0x394e22288a09c9f 0x18a272ac0e71261 0x15a474a4629854a)))) (q (q (q (w 0x1cd42c787c31caf 0x396e0bd82891302 0x19b2737c95114e9 0x3a5a73ac6410932) (w 0x1afc70f42fb85f6 0x3a062b98a5e9c3f 0x170c1bc4e839152 0x18347418d711d0b)) (q (w 0x15fc19e8e609ae3 0x22a41bc85fd140a 0x35c42c78c0b0cd2 0x35c63c384250c1a) (w 0x74401d81070759 0x96c502857302f6 0x12fc26284c31132 0x107421084b71ae2))) (q (q (w 0x1e1c212864d07ca 0x2282743c77d11ae 0x3a042004e8b9caa 0x3a0472a88989d03) (w 0x12dc7458c0b0b1e 0x35c61f284011ae2 0x24c2740c3e51d01 0x3982745c3e5097e)) (q (w 0x19a42fe8a050afe 0x10943068e810b1e 0xcbc1f284010f0e 0x226425f8e549cc3) (w 0x3a1c6b88e611d23 0x2e226b8c3e50802 0x10046b88787057a 0x22ba6b8c3e501ce))))) (q (q (q (q (w 0x163c6884e619cda 0xafc2f78e611816 0x10940bd828904fe 0x1afc73987830f86) (w 0x21d4688c4010f0e 0x1bbc08c8bad020e 0x3a1e1f284010f0e 0x9b468885731a91)) (q (w 0x3a1a688c17b04fe 0x9b46114e879d16 0x352413f85b10bd6 0x226c2b6817b1a22) (w 0xf942008e871132 0x88c19a87b89847 0x2924172856d0a9a 0x17bc136826b1146))) (q (q (w 0xa24142817902f6 0x26ac7398c23057a 0x10043c3877d0d7e 0x12b46b880e707ca) (w 0x2b224cc4610932 0xf947484c2387b6 0x3a1e71e82e49ae3 0x19aa748c2bd1321)) (q (w 0x15fc3144e879d0e 0x18c40d646298c1a 0xaf45fd41ad8bfa 0x5ec2008d110f0e) (w 0x1fb4136876a9a23 0x395c3d987bd0352 0x22bc12d856d0a2e 0x163c318863f1142)))) (q (q (q (w 0x5ec1f2866f0cd6 0x6a61f28d111d22 0x1ee420e80431189 0x1f8435f88d71ce6) (w 0x22ec2d785df0fd6 0x88c65584b705fa 0xaf4172858f06e6 0x182c33586670fe6)) (q (w 0x22a412d856d0c7e 0x1ee61f281a91146 0x7344fc8a911b31 0x1c3c3c587e3103e) (w 0x11bc23185730ee6 0x36660bd83e5097e 0x1dcc72bc7e30bbd 0x226c12d85730b62))) (q (q (w 0x163c3188e811b32 0x3a441f2866f0cd6 0x163c31886aa9b33 0x27d2355c66f0cd6) (w 0x235c0e8801f19fe 0x1f8402d8425149e 0x177c05687eb0fc6 0x1fcc2c7839b071e)) (q (w 0x3744419825b0cce 0xe3e25f856d0b62 0x275441383351c3d 0x118c1c786310cf6) (w 0x88c04a8e8b08de 0x5ac35582bd05ca 0x15b42d88dd11066 0x2264451825b097e))))))) (q (q (q (q (q (q (w 0xf9431487b91b32 0x297a1c7c0e70932 0x213c2b98c0b0b1e 0x5ec14482bd059a) (w 0x279224cc7870d7e 0x1d5424c884704b6 0x284442346ab8f0e 0x1afc73847b99132)) (q (w 0x10047458787108a 0xb344c849e587ca 0x211c2398d709423 0x11840d44cff9132) (w 0xf9435584010f72 0x27942308d988353 0x6a467f81a902f6 0x6a6073838f0c52))) (q (q (w 0x144a1c7c60d1369 0x163c72b451382da 0x18a62b9866f0ee6 0x9b45c28d850db5) (w 0x1cbc63b89ab11f2 0xaf472d82890c62 0x262418a83110c52 0x5ec1f285170b62)) (q (w 0x239a314c57304b6 0x5b40f08ac1157e 0x22ea3dcc1a9088a 0xbcc1b988bb8b9a) (w 0x254c18187f31b66 0x212445782cd0c7e 0x328c6b443039b4e 0x1e2c6da8d0b08d6)))) (q (q (q (w 0x1dcc320884f1ca6 0x13bc1f2866b12a6 0x7ec730446b88c2 0xbbc389826d04d6) (w 0x18fc321873518ee 0xaf472d82890c62 0x5ec181851708d6 0x12642018311062a)) (q (w 0x3444230857304b6 0x7ee43a83e5071e 0xa241668a491091 0x109435f8595140a) (w 0x1e1c52f826d04d6 0x5ec200827f1a92 0x284442443038ae6 0xf9418184610c52))) (q (q (w 0x1d34083879a8607 0xf9418686a518ce 0x96c2b685b1059a 0xe3c18188a3108e) (w 0x6a60d487b903f6 0x6a20fdcab91899 0xf2427c41a981ce 0x11ae1ec8ca68607)) (q (w 0x2cb20d4c1a910a1 0x1aa474184bd1c02 0xf946d284011caa 0x15cc12d8bdf00c6) (w 0x25c1bc449982f6 0x8540a680ab0256 0x2ae0b585ab010a 0x2d4056823704c9))))) (q (q (q (q (w 0x2ac1ef80870b52 0x2145ad40ab82d6 0x5ac0fa81f90b9e 0x2cc1ef8378829b) (w 0x53412182390b8e 0x19b42fe86431842 0x15fc0b580ab1cea 0x9b43b68a70829b)) (q (w 0x22bc31885170ed6 0x1184055814d0cda 0x17c03288390932 0x26445ef82bd00b6) (w 0x5ec2b9825b07ca 0x1a643268a651142 0x15cc49040ab8d26 0x358211bc875029b))) (q (q (w 0x1df432c86bf11f2 0x3a0413f8d490f0e 0x15cc0bd83e50802 0x9960328bde8487) (w 0x41c08486af0755 0x2f644ed84028757 0x1afc2284499862a 0x9ac3c983ab0c53)) (q (w 0xeb46c38233083a 0x380412187a11c8e 0x19345f58109020e 0xf9412d85730932) (w 0x24bc6da8a6a8467 0x13141f2840104fe 0x23345de427f8986 0x9fc70a8e490fc6)))) (q (q (q (w 0x9fe32684c50986 0xf5c2ca8e1b12b9 0x1e8466881fb1c8e 0x16c412186af0ef6) (w 0x4240838e010a2e 0x126413f8beb0466 0x96c32683e504ca 0x8dc44c857302f6)) (q (w 0x2ae34c81370156 0x8ce3558a171141 0x3a6074814d108d 0x3a444c8a111089) (w 0x1a641f280ab0466 0x2b7a055c1a90d26 0x39c05540e98b72 0x1edc3148e1a8157))) (q (q (w 0x2cac2db84f91232 0x395470086af17ca 0x41c08483e51b4a 0xbd46f7414d91ca) (w 0x1d543d6830b061a 0xc542018787125e 0x21420a6c3e5029a 0x33944c040ab8156)) (q (w 0x6a64c385a30722 0x7e41cf822312cd 0x190432185a506f2 0xb2c15f866b0cde) (w 0x147c4968233857a 0x8de1f28109020e 0x11bc2c2898711ca 0xf946d28e5508c2)))))) (q (q (q (q (q (w 0x1eb45d68b908487 0x24bc08481070dde 0xf9420086a90f0e 0x9fe3218ad284cb) (w 0x3aac335866f0446 0x1c9411b86a5057a 0x994230846f130e 0x12f41f28da504b6)) (q (w 0x8de12d82430b0a 0x161464789991141 0x8de0558237054a 0x1a9408481071259) (w 0x380408c424387ca 0x8de3bf82368757 0xeb62d184ad0ccd 0x8de42880e7046d))) (q (q (w 0xc1c27c82f51c09 0x93c12b874d0f5a 0x261c11982430f36 0x11842378109020e) (w 0xf9472a88e51b4a 0x8ce2c284bf0a3e 0x96c1858bad1b7d 0x1e1c314c6ef0eaa)) (q (w 0x44717866a8c87 0x100c2648461061e 0x147c1f286430802 0x17c08b44c9857a) (w 0x161426441178212 0x41c6f144c9822e 0x323a264c2cb0992 0x13241214659854a)))) (q (q (q (w 0x190a264c25b0a3e 0x41c32546438596 0x21ac4978db50c86 0x131432683e5059a) (w 0x96c26482430986 0x2ac11b82330a3e 0x132432c88568993 0x39c11b80ab0466)) (q (w 0x1ec41298cd68467 0x369449887d51656 0xbdc35687231aaa 0xb2c25f864d07ca) (w 0x57c61c4253857e 0x47c244840282bf 0x23941f286e50efa 0x29d41658a1a8913))) (q (q (w 0x94a264c8f91826 0xbd4165830115be 0x1c8c707425385ee 0x90c3cd82570f5a) (w 0x132417a82f704a6 0x11bc08481070912 0xf9472a8da511ca 0x122628f8253897e)) (q (w 0x21ca264c381168d 0x21da244c6990912 0x190e2d785b11872 0x8dc11980e70911) (w 0x380471340ab8156 0x4645d684f509f2 0x1d3c3a986a3126e 0xd4c5b0866a8467))))) (q (q (q (q (w 0x2ae0558860846f 0x7240e8856d035d 0xbdc3848e1b0406 0x44c185830d0d5e) (w 0x337c3a987150212 0x193428c80db01ca 0x3a4a0e4c4bf04b6 0xc3470d87510b2a)) (q (w 0x1f4c2a444899232 0x15b4083841b0c52 0x1f9c2c782b28c53 0x3344375866f1b12) (w 0x18a4354811908c2 0xf9415e82d10582 0x145c2b68c6704b6 0x18a62308e868567))) (q (q (w 0xb94335827f0cdd 0x192e2dd88ba84ff 0x199a15bc2b705dd 0x19e42f146599d1e) (w 0x1cd61278eaa8d57 0x375a3b5c0ab10f1 0x21c1ce476d8b66 0x168c18f84ad07be)) (q (w 0x1dce49d830c873b 0x286a3bdc1750505 0x10e46c1477d9cde 0x1e2e3078ad68eff) (w 0x2be23c9c5691401 0x159441147b18ad6 0xec63c783b08f73 0x369215cc5c30571)))) (q (q (q (w 0x15a422947d387d6 0x7ee2b281fa88a7 0x30ea054c56d0151 0x2c646b548238746) (w 0x22ee175896890af 0x104c29a821b192d 0xa6c300866d0c0e 0xbac07c82a10956)) (q (w 0xe4c587862e9243 0x199c22085f9081a 0x1a6454c85f5093a 0x24ee6348d52925b) (w 0xec22a3c03d0a8d 0xf946b443b18546 0x26062bf899892bb 0xe3a132c2651261))) (q (q (w 0xf9413249878d32 0x19ac230887304cb 0x27ba4c4c6930c7e 0x262634989891c7a) (w 0x266658d8e891a19 0x21f4349838f1311 0x9924c4c0ab10a2 0x996349863f0976)) (q (w 0x1944a481611059 0x13740aa811f1b42 0x100408287870dde 0x248a0aac3e50d52) (w 0x1bdc0aa846109ba 0x182c13288730d72 0x262443e88510d26 0x12dc32f41558156))))))))) (q (q (q (q (q (q (q (q (w 0x361a0b0c8b70ea6 0x2eb450384f90742 0x2094377878d126e 0x99625f88271042) (w 0x38045958a6109f1 0x163c12d85730932 0x20fc23082eb0cda 0xf9436889310fa6)) (q (w 0x277a25dc4bf11ca 0x11cc41f815f0b92 0x6b425d88751262 0x2394082810704ca) (w 0x261c43984bf022e 0xf9420b85410afe 0x235c4ae415f8ce2 0x177c5ef87e100c6))) (q (q (w 0xbdc5b4820b0406 0xc34237846305ea 0x16c411989311232 0x193409b856d04b6) (w 0x9ec25f811707ca 0x20fc2398930822f 0x57c43b83e5022e 0x2ba41bc4117897e)) (q (w 0x12940b68d5b08d6 0xb4424441ad85d6 0xbd417b86af0e42 0x8ce4728919020e) (w 0x1d3408381671c95 0xacc18686a50e96 0x126463382330986 0x145c2b4825b0b62)))) (q (q (q (w 0x6b441f83e510ea 0x347441641678d32 0x2b043f5816f0dde 0x12842c783790bbe) (w 0x6b633586690922 0x8ce3a8858f1d25 0xaf4149830d0a72 0x15b412d85b1035a)) (q (w 0x1bdc64785f50bee 0x1ae434c81670b0a 0x57c43b811710e6 0x45e42880ab02aa) (w 0x20fa0aac4c90bc5 0xf944898e550c52 0x13ea0afc6930c7e 0x1d543d6830b0bb6))) (q (q (w 0x11842008787125e 0x2c6c2e282f31a1a 0x3b40af84b71b42 0x21f4439863f0d26) (w 0x57e30683e510c2 0x32aa0b3c56501d9 0x302c17284b106ee 0xbf46868b0d0b4a)) (q (w 0x21d40d4880f1636 0x18fc349858b02ce 0x218443e88770c16 0x57e0af83e507f6) (w 0x57c34c84ef0345 0x17ac6cd415f822e 0x1afc47c811f0cf6 0x13e43db87ab0dde))))) (q (q (q (q (w 0x97c12b85db0baa 0x4240838253029a 0x53607684bf11ca 0x12940f0846b11cd) (w 0xd9c4dd836882cf 0x20b403983e102de 0x20fc166824304be 0x159443a81a902ce)) (q (w 0x1a6431387310bea 0x3b40a688730d72 0x45c2c583e510c2 0x26dc43e40ed82be) (w 0x29cc465414d8b16 0x22ec460800f00da 0x1b4441f415f85d6 0xa8c4db83fb02be))) (q (q (w 0x1c440387ce82cf 0x21d42398a7300da 0x21dc03b85651262 0xa8c13d83e502ce) (w 0x1e3c0a68873097e 0x1da0a6c58b0546 0x53407640778aca 0xc3c63e40ed822e)) (q (w 0x3b60768878822f 0xd9c08183b90b9d 0xd140da80590132 0x26610585de80b3) (w 0x53627585c31601 0x393a0b3cc55083d 0x1d2c3a688f912f6 0x6a626c8ab68347)))) (q (q (q (w 0x21420d6c77d060d 0x3b4439887d0392 0x20b40b58b668393 0x15cc5318b63078e) (w 0x87c43a837904b6 0x2fc4230858f042a 0x356c4b9894b06a6 0x28d4349863f05d6)) (q (w 0xbcc0b0830a83c3 0x182c1bc825b0b76 0x25cc23083ad1ab6 0x3b451a86930c7e) (w 0x1dac07681e10ed6 0x58643c88510392 0x60e27582fd0305 0x21ca0e4c0971845))) (q (q (w 0x8645e0416182c2 0x28d434c84a505d6 0x3b406a81610156 0x31bc2fa86f683c3) (w 0x5840768a350d32 0x2ae43c81e10156 0x5320b0ce2311c1 0x2874076414d867a)) (q (w 0x866305892483c3 0x64c03bc07710e9 0xbac0af82a110ee 0x3b406a83fb146a) (w 0x162c4db82a304f6 0x1c8a055c0ab03c2 0x21e2076c257049e 0x12fc28c40ab8156)))))) (q (q (q (q (q (w 0x7862bb885082bf 0x22210fc3d91989 0x94e055824383c2 0x200a132c0e70231) (w 0x373a159c61d02be 0x27e427c85470742 0x24bc46b8937023e 0x200c083846f0dde)) (q (w 0x24c440287fb0ff2 0xf9430e89a911ca 0x2d940fc43ad897e 0x25c404443b993de) (w 0x390224cc0ab0913 0x13146c344a18ae2 0x391408482688977 0x1afc377828704da))) (q (q (w 0xe0c3fc88d7100a 0x18743fd892f0802 0x5cc43089a907ca 0x147c4d4830f1d52) (w 0x12640558253143a 0x9a605580891172 0x7b60f682bf1b59 0x9a40558e111639)) (q (w 0x34ba264c2530932 0x9cc13a800f0e2e 0xbac14f8e2d0bf6 0x146c4dc8193146a) (w 0x126413480d50ac6 0x2ac04484c904a6 0x94c45c808884a7 0x233462c42538156)))) (q (q (q (w 0xc2a134c17b12f6 0x2f7414341a38346 0x68a24cc26d020e 0xafc1658bed1c36) (w 0x18c35741a382f6 0x26445ef81a300be 0x5ec24c857304b6 0x9c439041a3897e)) (q (w 0x41c0b342719c36 0xb2c138416787da 0x61414744c9857e 0x107228cc4510512) (w 0x1d943928d0f0896 0x132639a84c88b93 0x17242258109083d 0x386c0d645d58e4a))) (q (q (w 0x197e4bd8d748c53 0x3412368c3c90ba9 0xec0d747318d32 0x8ac35e8705035f) (w 0x1fca3b5c2bf0596 0x260443e477d8c82 0xa9449688730346 0x214443a886110de)) (q (w 0x30d20d1c25310f2 0x370c10d8663005e 0xc8c4f08a1f0a6e 0x183428d825310de) (w 0x2bc20d1c1a30af2 0x278421f8dc3005e 0x1e3628d857b0646 0xde20d1c1a310f1))))) (q (q (q (q (w 0x13e23c7c495094e 0xfcc4ba47a98f52 0xbc4b047cf81e2 0x15ec19189e11b86) (w 0xa22017c51b0956 0x201435f89a1038a 0x2f1c08f48078c3a 0x18fc3f888f2916f)) (q (w 0x2d6450188748fe3 0x5ac584802f0456 0xafc755883f17da 0x214440382bd059a) (w 0x398a017c6af10c2 0x2c222e8c58f0ba2 0xf84726480785ee 0x228441c849d087e))) (q (q (w 0xc1c39a830a9177 0x20b2465ce1b0e6b 0x21bc0328063005e 0x46401c810710a2) (w 0x201421286ef023e 0xbe12981a30c3a 0x27820d1c2f70115 0x7c2472c51b0af6)) (q (w 0x94c51148f3849e 0x1462489c5810c1a 0xb341868923849e 0x1edc41f87550d7e) (w 0x21d400784f90f9e 0xd9c4728325078e 0x2740eb81d306ca 0x18343618443036a)))) (q (q (q (w 0x1ec106409d8b02 0x386c4938de104ae 0x6b414482f705ea 0x20fc17f84c9030a) (w 0x111c3e783710e4a 0xc941bc8875001e 0xda419e8323063a 0x20b4039805906ce)) (q (w 0x13e451983c70792 0x3a03dc87d1b26 0x20fc35787cf0022 0xa22106c2cd0992) (w 0x164106830d1906 0x1bbc35f811f00b6 0x27403d87b70eaa 0x21bc08281090886))) (q (q (w 0x12fc0b3858104a6 0x80c138407b90fa 0x175c2ea82850556 0x13d41d488c9050e) (w 0x23a42118d9309f2 0x23e43db8943083e 0x1b94377897b11ae 0x12fc03d81190dce)) (q (w 0x21cc489869310fa 0xbc2a0887910c2 0x18342c0873080f7 0x94c03d887910de) (w 0x350c427407b805e 0x27623084ab108a 0x78a106c2571c35 0xcaa0f1c21b042a))))))) (q (q (q (q (q (q (w 0x21021d4c51b032a 0x14ba464c49d094a 0x23a600b80190e92 0x14bc29683851b11) (w 0x17bc13e8a750116 0x3614596408b8bd6 0x1c742dc8b3f1b46 0x22c6ab8e01148a)) (q (w 0x4240838451057e 0x22c49183048117 0x361a045c5710212 0x1d540454385807a) (w 0x1fec46688050d7e 0x20043f387f911f2 0x41c432408b8c3a 0x1c82432cd570232))) (q (q (w 0xc32489c2c105a2 0x14ba106c307041a 0x47c2f7827d0032 0x386c28c88650d5e) (w 0x1bbc4b8808b05ee 0x42408387fb119a 0x201435f887508a2 0x13744cc408b8c3a)) (q (w 0x9f631f86110d2a 0x232c10681eb1d55 0x162432c6af0a33 0x17e41f9800f15ba) (w 0x146c082843f1892 0x9f443e808b0752 0x94c4378cb9093a 0x1722045c8610b06)))) (q (q (q (w 0x232e25f85190792 0x350c25f84f91b26 0x1fe446b87550a82 0x4640848803126e) (w 0x249630e88050dde 0x25c469188e90d89 0x125422f48e990ea 0x203c1bc83f30262)) (q (w 0x2b944fe8c61001e 0x146c4dc83a91c52 0x94c43781bd11d2 0x21f431f8109020e) (w 0x21cc08c811f124a 0x201435f86ef0116 0x200c49b87fb119a 0x160c30e88010fce))) (q (q (w 0xbe017807b10c2 0x9f203dc26b0509 0xf841b4408b9192 0x249621f83230263) (w 0xc32493c60d0e61 0x2576165828903fa 0x18344b0c57f0d85 0x18342bf8a1e9303)) (q (w 0x1fda4ccc6931313 0x10fc65d49b5887e 0x26d624e89b5136f 0x23c24ddc02f01aa) (w 0x12ac4ba84150fea 0x26ee4dd88728feb 0xde24edc25f1341 0x17c43249df8652))))) (q (q (q (q (w 0x1dd24f2c0d901c6 0x21ba140c1d10502 0x14624ddc2531376 0x350c27c8d930da2) (w 0x200c3aa88d7126e 0x150430e88050ff2 0x1b464dd8879097e 0x364071810910c9)) (q (w 0x26dc0d0879e90cb 0x1a7c46480d5054e 0xbc06f86d10ce2 0x1e3443a49bb84a6) (w 0x96c4f281d102f6 0x1d54212885103c2 0x1a7c017861d100a 0x26ec43c86d10ce2))) (q (q (w 0x1b46430825310de 0x299a3c6c1091af1 0x26ee255864107e2 0x27962c0892710e5) (w 0x12fc20f83e31a29 0x29e24f2c8d713ca 0x20b41e3816b19fa 0x1d4c49b8a3309f2)) (q (w 0x27944398865097e 0x249c06f80d5107e 0x1e5c20a48658b02 0x1abc01b84430f9e) (w 0x21943a5883f0a32 0x36407180df01aa 0x37c5ae86d1005e 0x1e5e129886f005e)))) (q (q (q (w 0x1e62432cdd903a1 0xd9c1b4840f068a 0x3a3ccc57f0886 0x9c30183f315ba) (w 0x110c3cc840f082a 0x25823ccc60d0afe 0x1e5c368860d054a 0x1e5e129886e8da3)) (q (w 0x390c1bc46d18da2 0xb441608270924f 0x2fb24b0c20d04b6 0x2796186830705ea) (w 0x9f2368c6d110c1 0x1a544da427d893a 0x21f2500c84f108a 0x26dc3fa4a078da2))) (q (q (w 0x281c34a84ab087e 0x1e023fac02f01aa 0x1fd44394a118462 0x35436880df1402) (w 0x22c44047f5805e 0x1b4412987f51116 0x20fa045c02f01be 0xbf412247f581be)) (q (w 0x6cc500c261012a 0x285e0b58a790b8a 0x107c21084bd0709 0x31ac0f185aa870b) (w 0xd4418e8d6d05ca 0x18fc20989751a5a 0x25d41ae85830956 0xa020f1c4ab0826)))))) (q (q (q (q (q (w 0x34e40a7428184b6 0x3c172812718d6 0xc9418e81a10366 0x18fc2098d2d03c6) (w 0x4741c283e30956 0x235c40286ef0a82 0x13e20d0c2a70ff2 0xf5468180a7011e)) (q (w 0x285c369882d04be 0x68408481130d4e 0x12ac06c80e301aa 0x24dc40286d90eaa) (w 0x2cac4ac408f9006 0x17c4d082ff057a 0x34b45ac885104b6 0x4741c283e307d6))) (q (q (w 0x235c40286ef0956 0x1f9c40189370ff2 0xa020d0c61d1002 0x684089885103c2) (w 0x109406c80e301aa 0x1504047861d100a 0x22c3fa861d0c7e 0x21bc43c8a07005e)) (q (w 0x1094432408b84a6 0x13ac6d0408f8eaa 0x266450341a18b86 0xd4c49341e38116) (w 0x18fc71e81a105ca 0x78c44588410d26 0xbc06f86d104a6 0x22e430802f8116)))) (q (q (q (w 0x9e01680270159 0x68626183eb083d 0x29e20f1c3c90e49 0x12ac50b428182d6) (w 0xd4e12d8810854f 0x2b21c2c47712cd 0x160c02c44138122 0xe2c1db837880b3)) (q (w 0x16ae15e87948717 0xa22368c0d5145d 0xa22369c7950ede 0x37923b7c1d113ba) (w 0xfc420647f5927a 0xf8c4ba4865892a 0x235c62b492781aa 0x46437386e512f6))) (q (q (w 0x1b463688778927b 0x26661f185ed15a9 0xde24eec2cd107d 0x37c49e4a078b46) (w 0x288e536811e942f 0x1032517c30f0ef1 0x31c41444a618bfe 0x6dc1a4856094cb)) (q (w 0xf6428443498b8e 0x3f2535c43f14cf 0xf742844a6d8186 0x17fc6774a73887e) (w 0x1cc62fa873094eb 0x110424e8ca918fd 0x19ac2998a749533 0x33ba299c49d1896))))) (q (q (q (q (w 0x12744ef8a07198e 0x19ac299873094eb 0x192a299c441093a 0x1fc40a082b71b66) (w 0xe92398c49d12a6 0x11dc27d43a589b2 0x926124830a8fe3 0x11f255bc9130ee9)) (q (w 0x364c27a8b7108c2 0x2dc42d5447d84a6 0x2b3c0e680b908fa 0x118413480d51332) (w 0x10941298d9309ea 0x235c3fd88cd100a 0x186440189370ff2 0x2ada05cc17b0aea))) (q (q (w 0xbdc12441cd97da 0x11f60d781ca8493 0x9a646686d104d1 0x1d54186825b10a1) (w 0xaf45ac8621100a 0x175c6c287248b57 0x351c368c30d041a 0x20143aa84f91b26)) (q (w 0x12fc46b8803126e 0x2d6431087f911f2 0x119c3928912956f 0x2e4436893b109e) (w 0x18fc2ef88a90462 0xf24337866b0b1e 0x13d427c8d9308c2 0x20043f38803126e)))) (q (q (q (w 0x1d5412d830b0eea 0x213a05cc621100a 0x1c9443681cd1276 0x22a41e7823104d2) (w 0x17fc31f8dfb0bbe 0x96c337866b0b1e 0xa7c06a83aa839b 0x5f42c786690c02)) (q (w 0x8c40e585df02e6 0x1bbc59589670456 0x218412d8805084a 0x12f425c83cf06a6) (w 0x9a631088010fce 0x2d1c4b382310bbd 0x1934168826906a7 0x96c31088010fce))) (q (q (w 0xf3c25c84bd0556 0x252c592868c84d3 0x12ac27d8269109e 0x12f425c81cd08c2) (w 0xaac17980b9096e 0x1fec12d87750616 0x200c49b88050eaa 0x2d6431088010fce)) (q (w 0x1b7439240b990a2 0x2d5a0e6cd9312c2 0x232c2e48b690e12 0xfac4fc841f0086) (w 0x2a440e6879d04d3 0x19ac318867f0602 0x13e46c984611a8e 0x193455b824909ea)))))))) (q (q (q (q (q (q (w 0x2014212875504a6 0x235c4288803126e 0x23e405c84bf1786 0x16ac5ac86210ff2) (w 0xeae3188bce8173 0xde22d5ca610cd5 0x15dc3ba43498692 0xaf442885c984b6)) (q (w 0x1ec470485e28cd3 0x349427a46dd8b62 0x19ac2c784610bbe 0xd4a384c63f1296) (w 0x13ec25e84b9079e 0x7c2465c46109ea 0x19bc2c785df0462 0x147c32682d11196))) (q (q (w 0x1d5418585c90556 0x20043f3825b100a 0x232e3108803126e 0x21b411182cb03e1) (w 0x274427893b04fe 0xaac17987091196 0x20143aa85c90616 0x1f9c12d8803126e)) (q (w 0x2e442886211002 0x31843c7409d8cd2 0x18fc42d866b0a36 0x2742b18e210ad6) (w 0x9a204ec6690172 0x17440e6879d0f62 0x364c27c84610792 0x19342e4824909ea)))) (q (q (q (w 0x10943aa825b04a6 0x1f9c4018937100a 0x23e45e188d71002 0x12fc2bb86210ff2) (w 0x276334809d10a2 0x1ec205cc25b17c1 0x1fe447c8a910756 0x21ca0e6c8010fce)) (q (w 0x2844336409d813a 0xc2c134c2bd1226 0x4c09c427f8eea 0x1be437780dd023e) (w 0x1c941e7895881bb 0xeae3ba827f057a 0x2efc01e89990841 0x61c08c811d01aa))) (q (q (w 0x1bfc15a80dd1c02 0x11dc6db837112ce 0x61e25c84bd0dde 0xad409e80dd00f9) (w 0x19a61e787f0827b 0x1c2625580f916bd 0x3802245c71f0915 0x18c59a48cb80c6)) (q (w 0x258603188ec9297 0x24362d983311219 0x23e446b8d4709f1 0x200c49b87f913f3) (w 0x29862c98dfa9423 0x2ade502822b1d55 0x1724584872504d1 0x1184233825b0792))))) (q (q (q (q (w 0x15d46c984f509f2 0x20043f38803126e 0xfb421042698c3a 0x38dc02f8e0105fe) (w 0x72c0e78d4f02fa 0x259c3ae822b0462 0x20142128db706e2 0x12f43fc89ab11ae)) (q (w 0xb041688b090972 0x96c2ba861d0b92 0x1a7c334863f04d2 0x2144277809d0c2e) (w 0x73e30e8803126e 0x1d846c38bb91775 0x38042c78043020e 0x2f64336841d083e))) (q (q (w 0x118424582bd07d6 0x193427a84f90b92 0x2014212857504a6 0x200c49b87fb119a) (w 0x96c30e87f911ae 0x1a7c31f8851039e 0x9a6277809d0c2e 0x9a4530c3cf14c1)) (q (w 0x24dc42885750606 0x187440087e71006 0xb7c2ca8c0084d3 0x1d5c39d8ab71772) (w 0x12f46db87190e4a 0x13ec5ec82ab0972 0x201421285c91612 0x200c49b848b04b6)))) (q (q (q (w 0x12f42ba87fb119a 0x12e40e788510c3a 0x2984326825304d2 0x18742ba88010fce) (w 0x284430e41cf90a2 0x9441864269897e 0x119c1d5473b85a2 0x24dc402875508c2)) (q (w 0x188440087e71006 0x13d425c83529423 0xb044ac83c91422 0x172418582bd05a2) (w 0x185c34f863f0c9a 0x73c12d84ef013a 0x24dc402875510a2 0x188440087e71006))) (q (q (w 0xb2c35e4a6196b2 0xbe4384874110ce 0xaac423867102d6 0x31ac2c785df0462) (w 0x96c2e4830b057a 0x348c41988050eaa 0x200c49b88010fce 0x2984423863f0c42)) (q (w 0x27430b869f10a2 0x73e0e78b5909de 0x37ec384c38909f5 0x24dc3f381cf079e) (w 0x2d6431088031002 0x10c6dc41cf90a2 0xde2433c41d083e 0x13d2530c3df07b6)))))) (q (q (w 0x2efa55bc4b908ce 0x46408e8423007a 0x202c15a80dd1c02 0x93c12b891312ce) (w 0x1934595872504fe 0x1f9c40286ef0eaa 0x235c3348ab71002 0xf2427a84610ff2)) (w 0x1884401893709f2 0x4ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,25389360799403214108672004),(5,1040455223477985427),(16,130868728892618215167950853),(19,7674732831760427630725),(20,66800826099900788803485832),(23,1139537711398051893),(24,108312298430598),(25,7268863942938726662278),(32,13208337187768711176199),(35,84929621543246900267909127),(38,1121523315976626344),(42,1130525566757953671),(44,76775312914161444718706823),(59,8412476462579269148724),(60,123709890871453),(61,1387141674538803220),(65,1026920227353051177),(68,66527433515093),(69,139103724535895),(71,130870057134768111030018056),(76,13577299091387939422253),(77,11363685274753373192237),(78,77380587516760990008942679),(80,270245118055989268),(82,76171514154727767931265193),(84,14056914439506230026281),(85,139096274690133),(87,463924093772226582),(91,1657384043480211504),(92,103911969849385),(94,122115602805093649527840821),(96,130869245464505973024653331),(98,12684566576),(103,15790975927630359339028),(104,68725651447861),(105,8523395679932774531204),(110,1950091625946628101),(116,4685972943763988234284),(118,27448000561),(127,70427603671345663134802062),(128,116560313417877),(129,1071984270166769830),(136,6247705145132758223095811149037572),(139,12544781373947744239636),(145,1319604172735348763),(146,4058770142156972343376),(151,9224371956933029240979),(152,8560302678877800636552),(158,589416252536829360949844221490565189181456),(162,38388006954236044078727216),(166,140203236384913),(170,61147003097276738669449030132455309356),(172,4686022494356415168604),(173,1720444885033402462),(174,616564265379197312453949431965),(175,15827878425727624454165),(176,945894393560854487196821340198),(177,9408839379524223475862),(179,51682885140499),(180,15385147574503101579341),(193,1148555360443424943),(195,11955024530969633339104255132604530569770792982547500490984673069360283677),(197,49187358565167906820731697376048496644),(203,572025879065509936),(207,68010194880076613185478804),(208,1540300897656692758),(209,210015244730415),(212,9445881507353825239200),(214,4685896367176086364180),(215,1324114368627269641),(223,886398317425758372751909134373),(228,932333093527847048),(230,7647102322349469094570269631823920),(231,76472970765281994583318615),(234,101716705206406),(238,8597029514596345782420),(239,140204444491945),(240,11275280489),(241,1824011181439459404),(246,762601289522239134035681099782),(247,76170886956420411942215844),(248,567488191557648428),(250,139654017458350),(253,4058770141607484588068),(258,886453928013460645695354896390),(262,222122824687676),(263,9371648620262064889941),(268,1148557009912398040),(271,1013430876934627488),(278,13503584176538181550119),(281,1445785779896647728),(283,633902378470293671466279485628),(285,105014636109975),(289,92367097618517),(292,175930383654953),(293,217707195015209),(294,4685968442362444505105),(297,16979255381),(298,14094753694022032130095),(300,77380661420849021262217422),(306,153937332576278),(308,572023679639806031),(311,762659319474213650280250245124),(312,14905541220390932971564),(316,102266997989525),(318,1148557008704381141),(319,626473222206708826953956909085),(320,9335043388883103547537),(325,77380661434351023514378446),(326,1531305793096949828),(327,762589200042650530362150666244),(339,631425893116989687187566133393),(345,4686017983609291055125),(347,860291444757594268),(348,1076487318427402390),(349,75564874335436931207626909),(363,11363433064927097757716),(370,139100905914525),(381,17114325164),(383,224851335888900),(385,193520556818511),(388,886461786031288140784453779503),(405,8560320698775009263749),(409,487301631484059938329678574418238856560663),(420,74357461319995124302078087),(422,70126184012817578937352326),(425,500916249251174298405457207007356421275692),(440,224306412503116),(450,240188478467435059386320781341),(453,131406270963909),(455,140754200355041),(462,1139536613564719249),(466,1148557008704381135),(468,8560329707623531487365),(469,33618463025369180073672723740537152290935848435741),(470,4686017983609291055124),(472,1121522216397611177),(476,9445872497403442348204),(481,16712015972),(521,7674566190327542120583),(530,3547433),(532,999917878962077846),(535,140202229817479),(550,250091696365813768841123405844),(551,1531276106215890964),(552,1387164214124453908),(553,33249260523574189116170278),(554,129661795582611912733114394),(558,9076770979996205465732),(565,1153045214430691535),(574,6004321182859828911059495989575689),(580,125352446451797),(581,37480131907821365579317276),(588,391842307055452179),(592,126459139006569),(599,7969952822025031950483),(601,623989487689483388551901184148),(605,314467601092159989074599395332),(612,1819524074754777141),(613,4649007398023202455628),(630,99517815898244),(647,9408979013657022922912),(649,9445746396616225063069),(652,222122824687669),(656,1531292598487629853),(658,102762421355449467036540948),(665,77380587629359780612186300),(670,8449626711987856973988),(674,38387195247951706459881511),(675,3689691127350883926025),(680,999887088206897294),(681,1878069772278399068),(682,436899746759016496),(685,1032478566607428176024844279885),(687,14021056788617746849869),(718,1878069770868924493),(723,1013428677710069965),(725,77380587498748243787415740),(733,9445881522749001294014),(736,1116978477548609557),(740,8120664105),(744,945862662689535294306683437137),(746,8215222671296874528748168660238412),(748,1179697),(761,1927607717301207090),(785,74357498236005667501834374),(788,122106193677443622750224404),(789,1148557009912266936),(798,257522056684620191652565516308),(801,1121522209820368993),(803,1148517422460141725),(804,9076816018191502762162),(805,77380661434359820144066734),(812,9445872513899271258321),(815,126034501659974902867107860),(816,66526963794000),(820,193520556679197),(825,1008892084881104917),(833,1157563659545469103),(834,77682892794679637919309990),(838,1153061708313116862),(839,123709488226454),(849,3449113),(850,32988570238996),(851,216055242866692),(852,414377900465373204),(853,111225861345967199717154864),(854,213858904293420),(855,222652312633348),(856,3318039),(857,4612176960270029504558),(858,1116968032187777040),(859,108210667240147478123102255),(860,16711884896),(861,37783433354932895502188564),(862,216057927548972),(863,3547445),(864,2324523968508660645906),(865,1121531562716471480),(866,1475820599486753849348),(868,3318025),(870,77380661434359820211175599),(871,3318029),(872,945882908765464552782170783804),(873,567642167764628043597491691458048284762148),(874,1589840494832894014),(875,3481873),(876,3547409),(877,31133160660864922755940356),(878,61151870917676110505084581731675537452),(879,387322213545590788),(880,3514653),(881,3350807),(884,34088081866772),(886,3514649),(887,3547417),(888,7674777876553801015432),(889,1040432680335081607),(890,3318043),(891,1153058410315161825),(892,3547421),(894,3219749),(895,3252517),(897,3350821),(899,3252519),(900,1585326998728343629),(901,3350823),(904,3449129),(905,3481897),(907,1040433780048076967),(908,213861052039244),(909,216060075294796),(910,217707194990636),(911,191870819483724),(912,222105241501740),(913,224854020571180),(914,222657145061452),(915,124826092304153396034289690),(916,1932095923027591238),(917,224307217989731),(918,1878068121400131634),(920,42540468506038256411704352203871625365),(921,1013430876867526816),(922,222122824155189),(924,1112516666678870180),(925,175924880678941),(927,3350845),(929,8560329705974398263431),(930,13134644787616005259300),(931,3350847),(932,1387163114612752404),(938,3547457),(939,3252549),(940,623991905946860888497117528197),(941,3219781),(942,3252551),(943,3318085),(946,3318087),(947,3318097),(948,1657384043480358929),(949,3763419551351934607369),(950,4095641104608263618604),(951,257509664014224383754369138696),(952,3318109),(953,436900846270644272),(954,66527433293872),(956,107598382910851808959569961),(957,11363464594523139973161),(958,9445872501804106473676),(959,127008694296791),(960,1657454962383061040),(962,4612100396326377136148),(964,1878034033519509524),(965,1139547610023649464),(966,153937466695687),(967,139103053717710),(968,3514711),(969,13134545706772720951337),(970,126034354072493372836585513),(971,16980279383),(972,9187519001181854236820),(973,8458012418423302845925057982775302),(974,307037240588872628475169177628),(975,1139534415078260870),(977,108202698242201285109555207),(979,138548934582325),(980,4058752123909970722864),(983,23690420328),(984,13577375661930608123952),(985,267426484283635801780595769380),(986,1148538315999994054),(988,1616862093603823717),(989,68726255165481),(991,12545173132139743846429),(992,3449189),(993,3481957),(996,1711436586065633340),(998,3449191),(999,1139529467276009619),(1001,436899197473169428),(1003,3285357),(1007,11843372695856515293204),(1010,33249445004553216239992870),(1011,3481969),(1012,563005482785480745),(1014,1860053722890649650),(1015,140202833862860),(1016,1585320400517701661),(1017,9445872513899271258316),(1018,30527664611779644701933609),(1019,77380587534781988810170516),(1022,3121529),(1023,828761848245551251),(1027,69827108929583),(1028,1720444884831576111),(1029,66527433310268),(1031,17114587340),(1032,544992733073637405),(1037,1711436586065690677),(1038,1035926878865449012),(1041,14094852773211485642831),(1054,8744801638765108428936),(1067,6896328780477671077391603794493444),(1069,1035920281392980070),(1073,2140029502323630850052),(1074,1139531116745236676),(1075,846781817947993538733074399308),(1076,66527433310225),(1077,6896326303388851185985661870243860),(1114,1135029716073300092),(1115,66527432966152),(1116,15436030057),(1117,77380624540853523803013136),(1118,2892057),(1119,828761848849604741),(1120,6936804533563372576901),(1121,1720444885033271343),(1122,1540282755446382614),(1123,108211847831768195333365839),(1124,1139534415614607388),(1125,1842020079101992969),(1126,3416421),(1127,3023205),(1128,423386198426435592),(1129,1387155418501259314),(1130,9408812373322977894598),(1131,3383639),(1132,3416445),(1133,4612172460519632535612),(1134,4612235516962065334364),(1135,4612235513113774637133),(1136,1720444884832018494),(1137,1153061708313116883),(1138,127008962683044),(1139,123710025089228),(1140,2256099859137498658287929885998950887455483053727362916358),(1141,959353042293014660),(1142,153935184723973),(1143,1130524467246309524),(1144,77380587570808037050065044),(1145,567488191557673004),(1146,12544348973408069525524),(1147,124809670992077),(1148,3383679),(1149,3137917),(1150,1153058409375523029),(1151,1261054626854256648),(1152,972894631594459269),(1153,972894631594729605),(1154,1661896990164557884),(1155,1387141674136125469),(1156,169330361147421),(1157,1148557009912430812),(1158,13208337187768913027151),(1159,25703686248),(1160,126455716831366),(1161,222105442828317),(1162,3121473),(1163,175930249445405),(1164,572017632124321840),(1165,1148557009912299708),(1166,3579091739247999860758),(1167,1468220762757849127),(1168,1139527816062607517),(1169,93091014622874453770665990),(1170,8560320698225253294216),(1171,9335025395925070274581),(1172,990910129817165981),(1173,13577348634285194215472),(1174,1139547610023633080),(1175,3416405),(1176,3579091739247865643028),(1177,1062975421309026473),(1178,9076843046387410722982),(1179,3514721),(1180,436900847075950640),(1181,1153060607123431581),(1182,3468379732013882720276),(1183,1040450275608510614),(1184,3449173),(1185,115465033918161135642271766),(1186,1121531561642492073),(1187,1589803657367797780),(1188,16040902799),(1189,153934379589637),(1190,122060287959175),(1191,1153058408301502633),(1192,3137857),(1193,1148557008301686972),(1194,4686036001307274739750),(1195,990910679573176468),(1196,7464798320405253933122178593194032),(1197,945882303675396962261567692846),(1198,1441321209106374676),(1199,33249445004553216240173104),(1200,153935184994309),(1201,1643868844672458756),(1202,226505905651792),(1203,3320765255823988736044),(1204,846777897163399315),(1205,117110136283270),(1206,118210855846020),(1207,7859141737249454235781),(1208,15301812329),(1209,9445872513898734067869),(1210,9335025395928627650708),(1211,121510330744989),(1212,9076798001593970114695),(1213,3416373),(1214,1531271707766587412),(1215,13134568226422339821604),(1216,136904701550776),(1217,732891939091652125456364273670),(1218,25692699239112873404039188),(1219,139104932913377),(1220,140754200355029),(1221,1044953874564259973),(1222,1108004270019068039),(1223,972894631258988691),(1224,454896551270359060),(1225,66498779274588898083504276),(1226,69219120699700039325655188),(1227,3514709),(1228,881479806750249125659288428580),(1229,9445854497302006636713),(1230,1153060607592603709),(1231,544992736026804316),(1232,8120664112),(1233,3984965147611575386129),(1234,66527433310256),(1235,139103322218702),(1236,544983389372448788),(1237,3383655),(1238,1139534415481462938),(1239,139103053660317),(1240,1531270607113969684),(1241,1148554809278398648),(1242,1153060607929000084),(1243,1031448024491663508),(1244,9335097462319832473769),(1245,1139532766214004893),(1246,37783396443444095414935572),(1247,15237506058024618049606),(1248,3407993),(1249,85838345315539249942134796),(1250,3121461),(1251,11400574283493642354724),(1252,13208364209916567248966),(1253,563017031751532604),(1254,3137879),(1255,9076816019291618558130),(1256,124825649627337670324174870),(1257,972894631258988692),(1258,38387896242240905932324934),(1259,21475328041),(1260,563017030140674077),(1261,8120664081),(1262,10469482549),(1263,1031444175731146949),(1264,1044961022799683748),(1265,117112150016204),(1266,1819630179841441833),(1267,9445881522749001547998),(1268,224855832305670),(1269,68725986992181),(1270,9298203974172413624516),(1271,139100905971886),(1272,21476384816),(1273,4612235510914550038588),(1274,3689754181594427990020),(1275,940942028867007175288410308644),(1276,124834577955048839111696463),(1277,139102919516317),(1278,1139538264443338957),(1279,9335160511064274591891),(1280,9408911430521795690641),(1281,89464348029142593159110694),(1282,1333121018595975206),(1283,1139541013222342862),(1284,3579091739247999860806),(1285,136904701649080),(1286,4686035998007800537158),(1287,1711437685778645084),(1288,5132068636317358710406264639586333),(1289,1139541011611467950),(1290,8117549295912521187534),(1291,3468379732013882777622),(1292,15301845101),(1293,279256165802983444),(1294,12080291861),(1295,1153058410315186389),(1296,16711884884),(1297,270245117116448776),(1298,1148544913472086185),(1299,563017030878871612),(1300,563017030878797872),(1301,208915598884909),(1302,1711436586065240109),(1303,107601666449312979251273769),(1304,85768417288277),(1305,193520556818449),(1306,10469679125),(1307,37783433354950489835978772),(1308,1711436586065633372),(1309,98966516178965),(1310,193528073035868),(1311,3121493),(1312,123710025187532),(1313,114860497212360430753120276),(1314,218254266122244),(1315,114860497212369227316109332),(1316,31131979875570177766735876),(1317,1531274456545517588),(1318,127008492937429),(1319,15384967400829514850324),(1320,153934379532305),(1321,940942028867007175288410374204),(1322,217709342736460),(1323,103915996954781),(1324,563009333223718960),(1325,1711436584052219964),(1326,15385147560759206117436),(1327,103064911087296948547690516),(1328,14631444625),(1329,3984965147614998298672),(1330,1607818055877165076),(1331,9445746397716005191887),(1332,1148538865957093533),(1333,9445746397716005167311),(1334,810733704968315012),(1335,102770058244436240212721684),(1336,1387155418031472676),(1337,9445746397716005167309),(1338,633901773121827541580049457358),(1339,1044953873960206417),(1340,76472675441732034132869265),(1341,213856219611140),(1342,1531279404817883141),(1343,27917778992),(1344,19931512840),(1345,15385147558008749203476),(1346,1585320401457291293),(1347,27917795388),(1348,11363464594521126412293),(1349,1531292598621872157),(1350,114859316620739711664037924),(1351,7674633757517434462344),(1352,1720444884832018526),(1353,4612231011163079073852),(1354,38388006954236043609112624),(1355,1616862093402497118),(1356,77380587629359780612186260),(1357,1121523316177813670),(1358,66497856833787026402869393),(1359,3121509),(1360,74357239914028594649227462),(1361,9076811514592278274246),(1362,9076770979995400183955),(1363,1121531562515243192),(1364,38388006841633956014825492),(1365,4686035992510107975709),(1366,42540407589477549259031706479166587036),(1367,139654017376430),(1368,38387490413869084560539692),(1369,136904701567160),(1370,544992736026787920),(1371,1585320401255981085),(1373,13208440781555660283974),(1374,9445746396616225038496),(1375,9445872500154570481824),(1376,1153045214162182304),(1377,9445746394417134698656),(1378,77379554463061318959366301),(1379,1121523316177961144),(1380,38388006945228844958466096),(1381,4686036011203080978492),(1382,544983389372465174),(1383,4464580491881843671062),(1384,13577299091390355341329),(1386,7221082576900328431826064871538724),(1388,95668787273879),(1389,1035944471051493460),(1390,9076843046387410083975),(1392,38388006945228844220153904),(1393,1022420481855627428),(1394,1148544913941799047),(1395,1022418282630906004),(1397,9408852906269715513494),(1398,936845490053595281),(1399,1135011021691650204),(1400,9335065929974743072916),(1401,13208364209916567396390),(1402,8560329700476370092167),(1403,9408852906269715611798),(1404,13577375654783514107952),(1405,13208413748962578186278),(1406,1711437685778513980),(1407,9445872497403912102053),(1408,1071978770998018193),(1409,116558702747783),(1410,9335065929974743187604),(1411,16644513845),(1412,8120680496),(1413,16912711741),(1415,633901773896644844117984641221),(1416,1747442840008957956),(1417,3099395315889243996164),(1418,563005485268566057),(1419,126035128867289459990429732),(1420,3136320334185749331972),(1422,1040457421158785193),(1423,8560293671679284527240),(1424,130307430383781),(1425,1044953874766020741),(1427,633901773084911518939671339176),(1428,9076838537839242789014),(1429,224306882363473),(1431,123324527485182122243375185),(1432,70126110225840185393381574),(1433,13577299091390624038989),(1435,16644513833),(1436,762589200042650528713487319046),(1437,968371786755506323),(1438,118209647976595),(1439,1657394489109315631),(1440,7969930302377627287687),(1441,3173222808088389787652),(1442,1914090321751965744),(1443,37480722248671019093557292),(1444,37782769240641937905057845),(1445,4686035998008270356542),(1446,4464580466589988847624),(1447,136354743525417),(1448,1531277205727518788),(1449,208915598639163),(1450,1585336894333083733),(1455,631425893006340754539971584148),(1457,486445940870971409),(1460,37478951172067865758367772),(1461,118207634522244),(1462,14429642884),(1463,120960709206164),(1464,3099395315889445421062),(1465,119861197504711),(1466,8117540287063797440669),(1467,9335025395928627847325),(1468,1720444883556876350),(1469,1148536666665402575),(1470,1139529467276443853),(1471,122609976590540),(1472,14967038156),(1473,222653050953734),(1474,1612358492500041798),(1475,193520556802127),(1476,29058629673),(1477,7674638256169058181253),(1478,193520556802125),(1479,6494042131851214160008),(1481,4058752123909836505136),(1482,1585335794821406800),(1483,1711437685778587708),(1484,1108007568553975958),(1485,125743375140492324460707844),(1486,118761685311583),(1487,1711436584052023325),(1488,9408965508355497582782),(1489,9150431836806961201300),(1490,272379453477299947438021664809),(1491,1711543788650594349),(1492,126035128849273411609469005),(1493,13208337187768912715823),(1494,153937332477957),(1495,563016480653590596),(1496,544994935452770340),(1497,841829755485587614731245502468),(1498,4706088545150464891001834642219144),(1499,37782916823603376103587876),(1500,1459212464192790532),(1501,13134568226422474448964),(1503,307037240588845604124800106500),(1504,77380587498732848476881044),(1506,3023169),(1508,130857387729111),(1509,13208337187768912502791),(1510,13135104156977221902372),(1512,14094897809210108289103),(1513,175930384293947),(1514,14967038078),(1515,1531274456545288211),(1516,10920940921525859852293),(1517,127008023158934),(1519,3837138962656104972296),(1521,1720444884026376251),(1522,1837521980522930254),(1523,1044953874094424145),(1524,6789217066326523355284),(1526,222105241526313),(1527,572024229194088508),(1529,34088887173140),(1530,238049972002821),(1531,972895730703843460),(1532,3689691126247949647876),(1533,1950091627557322772),(1534,8560329700476840444040),(1535,4612172460519632371729),(1537,4686035998008270356540),(1538,4612122914325990129684),(1539,1824027674583752780),(1540,1121517267924459668),(1541,1148557009912430780),(1542,3837138962656239206408),(1543,1585335794821480533),(1544,1585335794821480477),(1546,138544975421525),(1547,115465993148859566548385839),(1548,107598382910851810973065293),(1549,1661881595122647120),(1550,118211795656837),(1551,8560262142083711697029),(1552,9187550532977523703905),(1554,1711436585126035547),(1555,8389361709),(1556,25568968752),(1557,1108004270019068111),(1558,8560262142083242008711),(1559,8560262145932203794567),(1560,1121526065091354820),(1561,99516339626118),(1563,1657456066391015528),(1566,3320805789321354469380),(1567,9187523510828929777860),(1568,125908847091925),(1569,136904567349432),(1570,1062977070778040533),(1571,1031445275444158674),(1572,1031448024491663570),(1574,1603340847884836900),(1575,9224480049372071608498),(1576,990910679573217413),(1577,544986138151632964),(1581,3320796782122099712006),(1582,990910679572783237),(1583,8302034753247350358161),(1584,1148545463832297679),(1585,1071984270166999255),(1586,1031443076219551892),(1589,9335178530960543547549),(1590,1062977070777933988),(1593,9076770979996205965462),(1594,1121518367436087446),(1596,1153058409375654104),(1597,140754200355032),(1600,37782363340203724858834988),(1602,8560050433308336906277),(1603,1121523315238346888),(1604,1148554809748234456),(1605,1153058410315161816),(1606,1153058409308528856),(1608,8302007727800557535380),(1609,9445881507353825247377),(1610,136903627808903),(1612,9408979025203304399063),(1613,1121518367436087431),(1614,33249445004552116728627268),(1615,9445881507354093748381),(1616,1121523315305283753),(1618,9445746396616224137297),(1622,1387137825643929620),(1623,139102651064525),(1624,1153060607593439420),(1625,118761685901447),(1626,15101255815),(1627,8302034753247350726816),(1628,8120352788),(1630,990910679572709523),(1631,16913375373),(1632,1031443076219043987),(1633,2140043014223501254662),(1636,9445872495206566863053),(1637,1071984270166909094),(1638,175930249388061),(1639,126033652911562739270451205),(1641,1657385142991847465),(1642,1711436585126035509),(1643,1914090322020401200),(1644,9187586560124268249257),(1645,12416516149),(1646,4685968444013859700798),(1648,1121523316177952936),(1649,8560320693277451485382),(1650,1062977070777794597),(1651,8560329700476370673800),(1652,4686035998007800537108),(1653,9076798003793396162710),(1654,175926021685289),(1656,1148557009039925468),(1657,25233924197),(1658,175930249560117),(1659,7969952820925654245509),(1660,8301958157414907936913),(1661,193520556802065),(1664,125359158239381),(1665,21475344401),(1666,9445854497302006997205),(1667,886453928013460644046087454726),(1668,4686036005155297280085),(1669,15101280465),(1670,9445872513898734149806),(1673,66527432982548),(1675,563017030140936221),(1676,140204444491960),(1677,8120336392),(1678,153934379515921),(1679,950360688592978068),(1680,125908511531156),(1681,911230263721344437424438910993),(1683,1148554809278390456),(1684,1720497661725851751),(1685,102266461036689),(1686,1031445275242807444),(1688,9076843046387410346119),(1689,25233924137),(1690,8744801644812892143752),(1691,8560320698774741164228),(1693,193520556744781),(1694,1044953866242154565),(1695,9445881507354093748384),(1696,9445746396616225054880),(1698,105181121517887267174752284),(1701,1139528917520195732),(1702,1139534415213011092),(1703,13208413752811003355174),(1704,13208413748962577801223),(1707,11363649242107861958661),(1708,9408979023553500029150),(1710,188022327394323),(1711,257522057164172478927826354196),(1713,10330555025432120459270),(1714,1540282755446358035),(1715,30225285519868054475153412),(1718,9408884439712303276198),(1719,1148555359436914863),(1721,9445881507354093674656),(1723,36573991008492343938850836),(1725,7464233776522854902899843476865100),(1726,4686022490508124471376),(1727,999917878961578119),(1728,7220795340957158942497085518626852),(1730,1720444884026613847),(1732,38386900045993434027507756),(1733,209461126332464),(1734,1387155418501308469),(1735,9445872513898734256301),(1736,1022438075987951764),(1737,193520556818509),(1738,16712130662),(1739,1121523865061097574),(1742,30224768984008543076139012),(1743,2140029502325107515398),(1744,1148557009912447198),(1748,11363649242107862130708),(1749,8744747577974843482260),(1750,6247229764068414440926157362839558),(1751,13909417055807135875151),(1752,881445952805698018997334089749),(1753,103915929854108),(1755,1783478785128718412),(1756,3763541157889266212870),(1757,1720444885033345086),(1758,1261054628464869384),(1760,10920940892388331929617),(1762,887277854189723746),(1763,13134550210374361653293),(1764,224854221955118),(1765,31131795439656287464644612),(1766,37782252628212985899728942),(1768,495453140125728785),(1769,1711436585126027349),(1770,1112492474403037348),(1773,1711437685778645052),(1774,1044961022799421573),(1775,2576175538225075449395465706487852),(1776,4021845121114304888878),(1779,1531339877957410836),(1780,4686036001304657494064),(1781,1387177408666705956),(1782,10920940921525658525704),(1784,107598235323386772274356229),(1785,108203325431501441642864647),(1786,210015244632123),(1787,102762089255509341149118468),(1788,101553310987325458780332041),(1789,1657384043480219689),(1790,1711436585126060123),(1791,1837662170403053662),(1792,224855966539780),(1793,1711436585125765173),(1795,8301827554674377588872),(1797,27203708975711765798461486),(1798,1720444885033345118),(1801,8302034753247149424800),(1803,13909408048608015351885),(1804,4685756748439470006278),(1805,222109872152620),(1806,74357498236005667501695111),(1809,13208422760010325221414),(1810,15237582619218283315238),(1812,77077581330138582339649705),(1813,13208337187768711503919),(1814,127008962322565),(1816,1261055727171174407),(1817,1711436586065633325),(1818,6896266878942124191754822730432516),(1820,9408979023552627589310),(1821,1010270297069634516180458315824),(1823,123625283092460846325055492),(1832,563016479982395452),(1836,10920940892388331913233),(1838,631424986976103888759909777558),(1839,208915598770235),(1841,945862663279975253389777682526),(1842,2089311044680134223620899460161575),(1843,1720513054888484958),(1844,1711436585125773371),(1845,10920940892388331790341),(1846,6003848288856504240121924827627524),(1849,1387137825308483604),(1851,1720444882952634415),(1852,7305658333200229924999),(1853,1842004136720449577),(1854,1720444882952626235),(1855,1319609671501783044),(1858,1148549312122929356),(1862,123709689569484),(1868,886453928013460644046087454743),(1869,59243416400319521383055493),(1870,30225949706237499448532996),(1873,1387176309222187044),(1877,222105442885678),(1879,9664471121),(1882,9445746397716005126301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c4b3813d1015 0x201437c824f04ae 0x19a438c86cb0e4a 0x4f63108803126e) (w 0xc2c16882c106a5 0x12f4428825b0b92 0x19a434f863f04fe 0x27430b864d156e)) (q (w 0x1d540e7851f09de 0x1f9c4018937100a 0x8213fc6211002 0x82410180631cd6) (w 0x1d6c35e86a7062e 0x8c408382f90e82 0x10742c780430bbe 0xaac1f5866d083e))) (q (q (w 0x1724185879d057a 0x19c431f885104b6 0x364c23083c90d3e 0x94c32684f509f2) (w 0x147c277809d0c2e 0x20142128755039e 0x200c49b87f911ae 0x9fc31088010fce)) (q (w 0x7ac3a382f88043 0xf3c15583531656 0xc2c15e863f12b2 0x214412d85c90d3e) (w 0x8425f84bd0972 0x13bc04e86170c9a 0x20143aa81cf0a3e 0x20043f38803126e)))) (q (q (q (w 0xa4469640218c42 0x318433189e30c12 0x239404589fd0a6e 0xc8c31f851b0c22) (w 0x185c2b5869f10b6 0x158c0e784ef013a 0x119c59540218042 0x361204ec4f909ea)) (q (w 0xf6c67341cf8b62 0x17741c4848a8407 0x38c06c82fe8413 0xe842338bbe84ff) (w 0x13e427a8d930846 0x36dc1e887f08523 0x1a9c36380670522 0xa4600a80d7148a))) (q (q (w 0x2d7a17cc3db0de1 0x3e4175816b132a 0x24dc10484fa862f 0x82640087e71006) (w 0xd4e2c4832306c5 0xd8e2f684190a91 0x4741f680e30d89 0x20143778acf1a26)) (q (w 0x235c21183350c3e 0x2efa1d0c61f0ff2 0x2b3c68983eb01c6 0x200c49b8d9309ea) (w 0x108c1e5803d0c3e 0x201437783a1023a 0x24dc27c87f911ae 0x248a1e5c6211006))))) (q (q (q (q (w 0xf4640882cd01be 0x29e406a88e9023d 0xf4441f816b151e 0x1afc37781bd10ea) (w 0x24dc3fd88cd100a 0x188440087e71006 0x1e721e8c1070212 0xcbc20e83eb1212)) (q (w 0x20b403983d106a6 0x1afc01082530c9a 0x364c3fc88d7100a 0x348c27a8461078e) (w 0x13e41e488010fce 0xf463108803126e 0x840de8d230742 0x200c49b88010fce))) (q (q (w 0x1a1d0c63f0c42 0x5401e829107da 0x47408c841f0846 0x1c2c0d58d4e800f) (w 0x284404e85d7049e 0xf2427a87f91356 0x1884401893709f2 0xe861d088608de3)) (q (w 0xf423a3c8ed0d5d 0x6f41e5887d1cce 0x1fe432688f90042 0xc040e643cb8c42) (w 0x9a43688b790d3e 0x185c1d083cb10da 0x23e4402875509de 0x11846c984f90ff2)))) (q (q (q (w 0x1884401893709ea 0x3a621d0c08b10ee 0x106c70080170e92 0x37c1e5cd13023e) (w 0x36dc1b8848b0e0e 0x1afc37784b9097a 0x187c3fc89ab100a 0x13ec104866907a3)) (q (w 0x200c49b84b9097a 0x1bbc1e547498c3e 0x1fe44d588050d7e 0x38fa1e5c70b0c3e) (w 0x235c1e580e301b2 0x1d221e5c61f0ff2 0xd8c1e584b91656 0xd8e30f87f91356))) (q (q (w 0xc8c1bc83db1769 0x1cc0b589bb0b12 0x91c416883f10ea 0xe241bd85e51776) (w 0x13ec1e884770706 0x348c25b808b082e 0x233440087e70c7e 0x188440189370ff6)) (q (w 0x94c01081bd0742 0x3aac3ba43cb8c9a 0xf2c1e785d70e4a 0x94c32683630b6a) (w 0x12e425e8021037a 0x12fc43e43638742 0xd8e1d083630797 0xe8648981871015)))))) (q (q (q (q (q (w 0x95c12787251af6 0x82449584610cd2 0x201425c84bd09f6 0x1fe446b87fb119a) (w 0x20043f38803126e 0xd8c43042098c42 0x153a1b1c08b10ee 0x93c1a981ab065e)) (q (w 0x284438588750bae 0x26ac0de809d0de2 0xf241e384f50ff2 0x348c416807309f2) (w 0x200c49b88010fce 0xc5c41f43538c42 0x1f9c691882d06a6 0x13d4230863f1002))) (q (q (w 0x1fe446b80070212 0x20143778803126e 0x6f41b1827b0c42 0xc5e32682530042) (w 0xc0431883ab0f39 0x1b445488b791b0a 0x118443e82690b62 0x1f9c27c84f51b26)) (q (w 0x20043aa88f9126e 0x188440287f91006 0xc5e129864d062e 0x4f412b8461030d) (w 0x202c3ba883f0446 0x193415e82eb13de 0xd8c13d8021037a 0x233440284b9097a)))) (q (q (q (w 0x18843fc88d70ff6 0x5cc1878992830f 0x19b42c78bb10a56 0x1b6c3d143538a2e) (w 0x20fc1e780d70522 0xd4c23084ab09f6 0x344c08e80d5002a 0x1bbc25c81bd0c9a)) (q (w 0x235c3fd88cd100a 0x61c28b87f91356 0x24dc40087e71a46 0x841b186211006) (w 0x164c5dd4187862e 0x1c14353871b0626 0x106c08481071d32 0x12f40de8517030e))) (q (q (w 0x26ac3fd88cd0972 0x8418b86210ff2 0xa740ec8538830f 0x3542fb85fb0cca) (w 0x4e4348868d048a 0x82406e807d0b5e 0x1c6427882b50d96 0x95c334813d12ce)) (q (w 0x88c13082fd012a 0x27bc4058775107e 0x94c32682bd05d6 0x12f425b827b037a) (w 0x20b440286f90972 0x24dc40087e71a46 0x21d40c986211006 0xd8c31f8317030e))))) (q (q (q (q (w 0x16244f0407d8042 0x106c334833281bb 0x35407c8119107e 0x3743028515053e) (w 0x61c43a819300fa 0x26ac40286ef037a 0x188440189370ff2 0x18fc0108363062e)) (q (w 0x1f618b84bf10fa 0x27bc38b85c51401 0x14aa09cc2e905c6 0x38042f68999003e) (w 0x20fc55b809d10ce 0x364c3fd88cd054e 0x19b42c784f90792 0x1f9c691882d0272))) (q (q (w 0x1fe446b80071002 0x6f413d88050dde 0x1f443b864d04a6 0x118431f802106c6) (w 0x1884401893709ea 0x5c00c8530830f 0x61c06a811f0d8a 0x41c08487fb119a)) (q (w 0x20b409c866d0b1e 0x1c40087e71a46 0x201437787f911ae 0x193412981bd04f6) (w 0x841b1807d10ee 0x24dc27a84610c7e 0x2392003c6211006 0x61e43a81398326)))) (q (q (q (w 0x21dc1b18021000e 0x2cfc489400780fa 0xaf449d85d1107e 0x1184368869f0baa) (w 0x1f9c27c84f51b26 0x1d5446b88f9126e 0x20143fc88031002 0x1c43e82690c42)) (q (w 0x1f41b184ef0c2e 0x95c12783a0800f 0x193427d895908c2 0x27bc13d8021037a) (w 0x201431f84b71ade 0x1fe446b87fb119a 0x19a439288010fce 0x200c49b887d06c6))) (q (q (w 0x12fc03e88770c42 0x76600384b9097a 0x12542538e850d21 0x4f418583ab05e6) (w 0x12f425b81d909e2 0x20143aa86110972 0x18fc40087e71a46 0x1884401893710fa)) (q (w 0x1c25f807d10ee 0x12ac07c8280827b 0x20fc09e818683b3 0x1f9c691882d03b2) (w 0x18844018801126e 0x12fc43e863f1ade 0x8443b8007096e 0x22e2003c07d06c6))))))) (q (q (q (q (q (q (w 0x25c203ec0070116 0x8403e88b90272 0x4246ce4007800e 0x4644ae828904da) (w 0x1d5416680df050a 0x187440286bf0dde 0x84544811e8043 0x1afc37782cd01be)) (q (w 0x22a010c61d100a 0x46203ec8e50326 0x2fb45c186af020e 0x1d54405830d05ea) (w 0x4e631088050dde 0xd4c0b985ff15a9 0x4f628b86171746 0x61e12d89f112a5))) (q (q (w 0xc320eccdf51cc9 0xe044118b470416 0x1f9c6c287b119a6 0x20043aa88d711f2) (w 0x96c31088050ff2 0x21a41eb42098b62 0x1c9438d8e1b0eee 0x177c2f185950b26)) (q (w 0xa462f78e2a84d3 0x81c3bb8df903a1 0xe044118b470e36 0x201421287b10bc6) (w 0x361440087e711ae 0x18843fc88f90b62 0xb8e1f88a68854f 0xda2189c00710e5)))) (q (q (q (w 0x16c43283179a16 0x5ec3c981d1061e 0x164c0ec4333887e 0x2e145798d850b2a) (w 0x96c436881d0f62 0x73465285e283b3 0x7362d888010fce 0x61c0e68d1d1175)) (q (w 0x1c3fb80d504b6 0x1bbc3aa843f093a 0x218a0c3c621100a 0x41c16082d11c56) (w 0x213c08c830d0616 0x27c409e80d501f2 0x233440286ef0eaa 0x18843fc89ab0ff6))) (q (q (w 0x3614134413d8a2e 0xccc0ec813d0b62 0x1c6f9890d17b2 0x23344028425093a) (w 0x1fe447c89ab0ff6 0x1a5431088010fce 0x15ac30b858d030e 0x4f6428825b0626)) (q (w 0x1a5409e82091151 0x21442b5864d030e 0x2e42d5413d8626 0x127421f83230ad6) (w 0x2e64288313027a 0x1a5412d82a710f9 0xc4c09e851f0172 0x1c326856b10a2))))) (q (q (q (q (w 0x37c68940b990ee 0x367c0fe87b0827b 0x361419a8de11b02 0x16c45c2890d15e6) (w 0x26ac3fd88cd0a2e 0x20043f387f911f2 0x42419a8422830f 0x7661f68d64839b)) (q (w 0x143c3ba816f0bb1 0x21f424e8953057a 0x317a104c4a10626 0xbdc0c342a782e2) (w 0x61e31081bd05ea 0xcd41348bab1985 0x2e146c28af317c6 0x1c0c385b1121a))) (q (q (w 0x20043f388f9037a 0x1e31087f91356 0x61e084833513a1 0x1284104800710e9) (w 0x166c3d840078172 0x367c38282570e36 0x180c06e41ab8356 0x7b2104c1931892)) (q (w 0x1cc46b941ed84d6 0x26dc4328a750bf2 0x1a5421f83231892 0x1c189827b093a) (w 0xc0436e426990fa 0x7b43568dad0faa 0xb2c04d87b08667 0x179c470833304ae)))) (q (q (q (w 0x7b40d5854b0bde 0xabc091409b8b62 0x364060828504de 0x30635f800304da) (w 0x7ac1278155167d 0x1064060809b8136 0x1afc4e889430662 0x20043f389ab11ae)) (q (w 0x20140de851f0042 0x23e42d88d85030e 0x26a060c6210ff2 0x26e2d88d850662) (w 0x238426282f70355 0x15242f385ed0a8a 0x41c0f6809b0a9e 0x16c40c38d850182))) (q (q (w 0x147c0de864d04d2 0x201435f80b9000e 0x1f9c3fc88f91356 0x218204dc6211002) (w 0x26c189849d0412 0x21dc2b580b9000e 0x108425d841e800f 0x1e7c582803707c6)) (q (w 0x47406a801501ae 0x396204dc43f0232 0x371c5b440b984ba 0x48e04580068183) (w 0x180c2fc85831a61 0x19b4590829e82ab 0x1e7c1a489ee830f 0x7b657f83b88357)))))) (q (q (q (q (q (w 0x2c9a104c27d10bd 0x9a6154825b13e2 0x61a0f6c9ef03d9 0x180c1f8831d0356) (w 0x2bc42fc85ff0c0e 0x6ae21f849d160a 0x82443e869504d1 0x1d5424e80070c2e)) (q (w 0x244c09c42098626 0x18c08386af107e 0x1d54124811f0232 0x1bbc06a8e3101f2) (w 0x8244288621100a 0x1c31088050356 0x1b3209cc3130246 0x27bc43e86110d2a))) (q (q (w 0x6ac179880a8357 0x254c43e41ab857a 0x5543cf41ab8356 0x162104c43f160a) (w 0x20fc04d806d020a 0x1c21f8541001e 0x3ec07c81ab0ce2 0x1bbc46b820901e6)) (q (w 0x4e431088050ff2 0xc4c24e80070246 0xd141af405992e2 0x2194079800f1a16) (w 0xc4c24e843f033e 0x1f42d281230336 0x2394191857b0a6e 0x1e00380590a36)))) (q (q (q (w 0x42402f833511a1 0x31ac1c9818680b3 0x2ddc20a85ff0c0e 0x2484175862500fb) (w 0x29fa04dc4ab01f2 0x10e421341238f2a 0x160c2ae413989aa 0x10ec64441878682)) (q (w 0x6ae3fe861a833f 0x8261f78433084d 0x103a134c57f0aad 0x123c285427d891e) (w 0x15cc2ef42a989a2 0x15c0dc42af8b22 0x14c2189c5590aae 0x1a5414543338ae6))) (q (q (w 0x19646ee800e8517 0x19621a4ccb506ae 0xd4e24886411892 0x19ac6c7834905dd) (w 0x4d467584290bee 0xdd44d681530266 0x1424286816d0c82 0xfc41a943498922)) (q (w 0xd244494363910e 0x1244284836304a6 0xd8e5e285e08693 0x196437b860f10e1) (w 0x21ba1d0c6410922 0x196437b85f906a6 0x19041a483a10156 0x19aa055c4910a12))))) (q (q (q (q (w 0x1c417825f018a 0x316248864104a6 0x1ce41a4c19b001d 0x10a41a7835719d6) (w 0x276c418434f996a 0x31432c834f06a7 0xaf4284816f0156 0x4d417781530266)) (q (w 0x199c10e850d02da 0x4ce32084910cd6 0xaf409989ad06a5 0x2ac06286410cd6) (w 0x2ae248850d02de 0x3162f8826d0f35 0x299a099c33b084d 0x23345dd413589a6))) (q (q (w 0xbbe4e38da882a7 0x4ce26984390265 0x185421386030ac1 0x1ce43018426869f) (w 0x184c6ac43538a76 0xe8626680aa86af 0x101a09cc6130271 0x1bbc072811f0032)) (q (w 0xeae3d6892f0f6e 0x462171c49705c5 0x362200ac11d002a 0x1c721dcc2d30586) (w 0x38e21e8cba716a6 0x2eca1f6c61309aa 0x29f408c811f0072 0x19b431f869e8833)))) (q (q (q (w 0x6fc296441b8cde 0x207c41088cd0f9a 0x145c70685b11592 0xb643bd41bf8b22) (w 0x108e23283708843 0x100401c80191631 0x10ce08c811f080e 0x47401d803d0a99)) (q (w 0x181c21344919aa2 0x1e5c43844a78bf6 0x1c8c3ed85a08977 0x14c61e78b328a1f) (w 0xc122a2c5790a75 0x1c440459b859e 0x137c1bc45d184a6 0x243c33e45d589ca))) (q (q (w 0x13541ab45d78c66 0x176616a880a86af 0x178620a84610cb5 0x1782312c56b0111) (w 0x32da2f0c30f0a52 0xfa420046598946 0x19be2b7861e8ccb 0x6fa362c49b1579)) (q (w 0xe8c21941bf8ad2 0x152c48f85488d97 0x1b462328c248d9b 0x1fec49788d9148d) (w 0x25fc6ab46db8c3a 0x1b760c2897b119a 0x18c378c25b17bd 0x15646448aae8e2f)))))))) (q (q (q (q (q (q (q (w 0x1cc630685791536 0x16c431989050bbd 0x14323a4c5910aca 0x2a4c4de475b891e) (w 0x97c186477788fe 0x61e30a81868ef7 0x1cca3cac03b0235 0x165c329479787c2)) (q (w 0x36c07286ae8f37 0x155c11f85ce8f47 0x10f44a247d58aba 0x20462bf86228fe3) (w 0x27b240ec085028d 0x16446bb48238b0a 0x1834408482f8aee 0x20c6221840c9023))) (q (q (w 0x259a42dc697193d 0x11b416482dd182e 0x1a5405542c98902 0x218e69b89ec90bf) (w 0x283c6d782c90f91 0x1fec46c85910c66 0x20043f387f911f2 0x219e06c86a68593)) (q (w 0x1d5428b8e2b0611 0xc263fc89ab100a 0x1ade28b8e2b0d6d 0x21b622286971a7d) (w 0x275a45dc06b0825 0x238632d88d1922a 0xcf459848e985aa 0x236454649058afe)))) (q (q (q (w 0x2a643fb490992f6 0x2c3c31347f78882 0x23c42fc85ff0726 0x259a478c40f082a) (w 0x2a040e8490d8d6e 0x244e23a84fa921f 0x1f2248fc25b0b35 0x1afc40a82830bd6)) (q (w 0x164462687c70f86 0x10341c683689243 0x115c1dd89de9247 0x18541f780d3085a) (w 0xef41e084288777 0x251670e862288af 0x2a824bfc49706f1 0x357a4c9c615068e))) (q (q (w 0x8044d049958a2e 0xb6c14449998416 0xfcc25749ad81be 0xb742cc865a895f) (w 0x26ee24f89b685bb 0x26524dec1270291 0x146c2a2499582f6 0x271e27089de8a8b)) (q (w 0x384a4e8c497081d 0x3cc20749db893e 0xe1c5fc49f187e6 0x4fc2038bd700be) (w 0x265c08c894b023e 0xe1e07086ed0dc2 0x28060ff81fd0511 0x26ce31589b3113d))))) (q (q (q (q (w 0x1986238855f0cc1 0x300a508c58519c5 0xedc4824a47897e 0x9a613487d506e6) (w 0x176e66e85db1231 0x208a3eac3291921 0x17e42fb85a70646 0x299e3dc8b84920b)) (q (w 0x29d622b81570a21 0x29e65be8c490fe5 0x3f2069cb6d01a5 0x135c28640098012) (w 0x5f40728bde94fb 0x29fe23f88e882fb 0x16543d881fd1899 0x2a062b28bba8f63))) (q (q (w 0x17a44984a898b22 0x9746e04a8d91ba 0x156402b81d49527 0x116c30440578aae) (w 0x75606180c70856 0x11641dd80cd0c11 0xfbc0ea840f0822 0x283a066c51b0c2a)) (q (w 0xd6c20a43bb8356 0x116631989ca86b7 0xedc1d988e311a9 0x10dc1f784268767) (w 0x180c411445b8c1e 0x155e2218c650646 0xd7a46ac01d13e9 0x10d4657832316e6)))) (q (q (q (w 0xffc46a840091c7 0x109c197854891ab 0x15724e5c3e30bda 0xd0428d857b047e) (w 0x8fe2e585cf0c2a 0xa2a2e5c3e11925 0x54c3f1428b89aa 0x2a8607b88ea82a7)) (q (w 0x326c63a80c3001d 0x2ae624d8378956f 0x56c1188e7d1b99 0x2233fc6330cfe) (w 0xc422f4009801a 0x2440584031881a 0x2c632282588123 0x1a2c686824113cd))) (q (q (w 0x2adc60442418c7e 0x279e1f7843718a2 0x294e46688d914a5 0x16c42b281530bbd) (w 0x28c1e9807e82a7 0x15f44dc407f814e 0x32c0a440a38a36 0x32e1fb8aa5085a)) (q (w 0x76c2ae83550a89 0x183428d858503ae 0x386c1c487248293 0x19f432a8657098a) (w 0x23e440c8d8502b6 0x2ade319872f0d7e 0x27e2433c0e310cd 0x17ac21049f9897e)))))) (q (q (q (q (q (w 0x236440286bf1456 0xf7c45d44218ff6 0x2af606f88429177 0x121a564c0190631) (w 0x273a243c48d06da 0xfe4324448d87f2 0xd24195800e87f3 0x93c12b81f08657)) (q (w 0x14f60cc853c8693 0x224a324c9df0a6d 0x30c24e7c88704a6 0x30c21cdc39b072a) (w 0x2b741a2831f107a 0x20f628d85790c1a 0x27b24efc48f1571 0xe044b34ab9872e))) (q (q (w 0xc34183865b044e 0x2912567cba716a6 0xa6a569c94b0f1a 0x13b6150819b09da) (w 0x6e256ac6950481 0x40c1e28051047a 0x8f62be83a88373 0x29ca1d4c4cf10bd)) (q (w 0x1a6454c485f8936 0x14ce34c853294e7 0x4d22d3c43f0b4d 0x5bc3cb41358872) (w 0x1fde34c87f68f2f 0xeca508c4431421 0x146c39843b389ca 0x241622189048e63)))) (q (q (q (w 0x12624cac5691329 0xdfc3ce449981b2 0xb262b882c88f3b 0x9a20bec06302f9) (w 0x159c24842698c1a 0x2a6618f83688923 0x1bbc08d85471599 0x24bc2008383100a)) (q (w 0x26a41f2861d0ff6 0x2b5e129887a8a8f 0x231400183a713e9 0x1fe446b8acd0a8e) (w 0x163c67245478c3a 0xc3c1fe8cd51212 0x151a1fec2cf11b2 0xe0c29380c50212))) (q (q (w 0x394414482851352 0x22416780e701a2 0x18743fd88050d7e 0x11846d540c595ae) (w 0xffc2d6816d01aa 0xc3c18f883f1352 0xf940c98b1d0a72 0x2a2c45c851b0ac6)) (q (w 0x18743fd892f15ae 0x1224044824304a6 0x3ad2062c0c510c2 0xde2121c49309a2) (w 0x7cc577431f8256 0x183c15187f08913 0x18d422486568a4f 0x1fc626a8ad48a8f))))) (q (q (q (q (w 0x231625f85b102b1 0xcf42e381f506bd 0x14b20fac57f1842 0x18cc51c45c783fa) (w 0x241e16d89069213 0x15ec4d4c3270a75 0x146c2bd89349517 0x2ae420a49358c2a)) (q (w 0x21c45d4ab98a36 0x2b360788cbc9177 0x21ec43e8a6710e9 0x94c003888495ab) (w 0x3504473850c95bf 0x22ac34c8441094a 0x2244129888515be 0x14040558e8c91cf))) (q (q (w 0x110434c8cc911ce 0x94c4428adf1156 0x129434c85131122 0x221456f88ab0882) (w 0x29f2280c89104a6 0x10ec34c84a502da 0x239e26b85008a27 0x5b44fd8e8d0a15)) (q (w 0xde253ec501094a 0x140453e84d3099a 0x239c0b6865894fb 0x10e428048e794fa) (w 0xe0c3cd450191ce 0x1d6e268875a8f37 0xae2473c3b30a21 0xe445984a7d928a)))) (q (q (q (w 0x18f44c24ae986be 0x111434b85ca8c7b 0x2bbe2b68af88b97 0x3172578c173121d) (w 0x19645b94af9893e 0x4ac249845e95ff 0xfc42478c4888bf 0x1bbc3db89f8961b)) (q (w 0x2fd43c34b0f8dca 0x6343794b1b9c02 0x1bce5f486471866 0x25be4b786071205) (w 0x34a58ecdb70139 0x10fc03e40d389ae 0x12ac175809b0d3e 0xd9a03ec0f91276))) (q (q (w 0x5cc5db4b21867e 0x164414d829d057a 0x17c023878c964b 0x11e07289e91c02) (w 0x11c2008b1b1809 0x2fb4185822b045e 0xf941b8872512ce 0x47a023c4b9097a)) (q (w 0x2962117c1191196 0x167e12882d30b3e 0x12e41b88b2b1225 0x245a465cdff097a) (w 0x154407e491384be 0x38cc6c4815a8aa3 0xbd446c816911f2 0x5143f187e105ee))))))) (q (q (q (q (q (q (w 0xf943198573055e 0xbd46c58e68828b 0x1c6458841698586 0x29661a28c2c8e33) (w 0x30fa0d2c1a51819 0x69c2a54b118afe 0x5b45624b1b8b6a 0x2c9e0388368958b)) (q (w 0x1c460f4b2d864e 0x9446148e329667 0x25441244b3585a6 0x1d4c49b89f892a3) (w 0x11e42aa49f98e96 0xbdc356455585aa 0x2d5e31f86a0967f 0x194a5accacf09f5))) (q (q (w 0x13ce23a84f30702 0x276a5adc3f1081d 0x2c24edc4dd02da 0x10e457f40b186ee) (w 0x7600e871895ff 0x160028db91ab9 0x22ea5aec9eb10c1 0x2aec54848bb82d6)) (q (w 0x2d7e26f80b09577 0x24025b0c4710801 0x32d4007490181ee 0x117e268845e96cb) (w 0x49c5cc85fb1675 0x3a2fdc10d01e2 0xfbc4a685fb1202 0x4bc4b645fb886a)))) (q (q (q (w 0x1052097c64509be 0x137e2308651145e 0x1062480c49b12ad 0x6ac6ed4957970e) (w 0x4d410484b48357 0xdcc1bb833b09a6 0x8261878ce4826b 0x221219dc43f1201)) (q (w 0x259a480c891018a 0x81c1444a2f9c06 0x2d9e011800e9677 0x223256fcadf1121) (w 0x11d46ef45d18ba2 0x20b40b78e0696db 0x75c40c87550ef6 0x1a7431987311036))) (q (q (w 0x32fc0f98c8d10fa 0x63c29c82150b1e 0x146c4dc887b059e 0x2b1c15188610af2) (w 0x27ac06e886e96ef 0x21ec5bb8c8910e6 0x15e428d818f1372 0x37656382a310c2)) (q (w 0x151429c83290b59 0x16b2194c5790a36 0x76c62285351a6a 0x21ec4f5886f0652) (w 0x146c644821910e6 0x2b1c15188610af2 0x2adc43841db81ba 0x1a0c40c89e71456))))) (q (q (q (q (w 0x9e41448c4f0d7e 0x123c1f8840f01aa 0x2abc0fb85af02e6 0x146c30685790ab2) (w 0x323434e81d31536 0x2b1c1518861059e 0x76c43e887b0c66 0x206c4e2828883ef)) (q (w 0x19243ea858f01aa 0xb3c31981f706f2 0x2184646887b0d3a 0x5cc0ed887d0546) (w 0x74c2ac8a9b077a 0x146c3068579158e 0x334503864883ef 0x22c4388743001e))) (q (q (w 0x2a6c2ac83bd03ee 0x15e428d860d03a6 0x33611e8ac70546 0x302400780c70c11) (w 0x22c438874307de 0x14e4194865d0cc6 0x146c306823d019a 0x2b1c1518c8d0af2)) (q (w 0x2c7c21340c781ba 0x5241a0823f07ee 0x1d0c563860d001e 0x308471685790a36) (w 0x16b434c84bb10e6 0x146c2a285390726 0x76c06e8c8d0af2 0x61c25d40cd818e)))) (q (q (q (w 0x2b1c06681d3018e 0x34c43840dd8a36 0x1afc40c8a2b156e 0x1a7416786330512) (w 0x15642d780dd10f6 0x3340b9819503a6 0x21f4063886f143a 0x15e428d860d03b6)) (q (w 0x2b1c1518861191a 0x31c1528ac6818f 0xa5c1498150819b 0x16b41cb83930a8a) (w 0x87c1bc40d3997e 0x5440a5839b0256 0x29f40dc40dd82da 0x124c2828379067a))) (q (q (w 0xa4c06e84fd0946 0x146c3068539052e 0x2b1c0638c8d0af2 0x2b6415c40dd82da) (w 0x7cc18987310b9e 0x18340b680dd01a6 0x2b1c06385790a36 0x2aa2069cc8d0d2e)) (q (w 0x34c585883f146a 0x21ec646869710fa 0x21c4066886f07ca 0x275c1c3875281a7) (w 0x235206ecb0b107e 0x12e425e8597125e 0x275c49c88e10e9a 0x52623883e504b6)))))) (q (q (q (q (q (w 0x2eb469d80db17f1 0x24dc47a83ff0f1a 0x1d3c3a9892f0d46 0x52e23883e50e9a) (w 0x53c0fc812d001d 0x32fc0cc8397107a 0xc3c618854513da 0xf9447a83ff01aa)) (q (w 0x15e428d8ddd08e2 0x27a4117412d94ae 0x1eb43c6814f9196 0x4b43c3892f0dde) (w 0x308423885c501ba 0x21bc06988730d3a 0x32342bc851b0a3e 0x21c443d80c710a2))) (q (q (w 0x2ae461840d3819a 0x15e44728323052e 0x338406680d3158e 0x338425d40cd818e) (w 0x31e06680c707f6 0x27f40fa886506f1 0x15e410c851b0646 0x3234066869910e6)) (q (w 0x12ea063c0c710de 0x31c066c443087a 0x4b635c80c681a7 0x4b40a8c9eb10f5) (w 0x34c43780a510c2 0xd8c18640a5818e 0x31c22180a4830f 0x6e622180c6814b)))) (q (q (q (w 0x21ba0edc43d018d 0x34c43d81b913d6 0x53a0dcc861025a 0x24bc01b86ef0f5a) (w 0xd441ff88110f0e 0x11a0a7c3e5061e 0x20f446e8623065e 0x30c4411858f06f6)) (q (w 0x309c0a582c3029e 0x146c28f860d0292 0x76c43888510af2 0x294069887b10de) (w 0x31c221812d018e 0x208c29e8646808f 0x214428f80dd029e 0x18cc43e85c5014a))) (q (q (w 0x6e40ed8871008e 0x31c096851b1842 0x21bc069887b0af2 0x2882023c0c70886) (w 0x21ec063804708e2 0x3632023c12d01a6 0x3aac4f240a5857e 0xfe41bc40c78492)) (q (w 0x1a6421d83a081a7 0x21fc53f884281bb 0x17ac3c4412d90aa 0x206a0a4ca290e9a) (w 0x6cc6b6414b8bd6 0x38447a414f8de6 0x204c361894110de 0x2c2c41f84790cb6))))) (q (q (q (q (w 0x11c43a8591029e 0x1834151887310f6 0x149c438414f8b02 0x28fc47a414f829e) (w 0x1bcc5858a350cb6 0xcbc50484b7144a 0xf9443082a3029e 0x21bc438847113d6)) (q (w 0x21d42c88443087a 0x53e439887b008e 0x10dc39188cb10e1 0x2f4c43782f704ae) (w 0x1d544f58cf51452 0x206c40b89371032 0x1a744cd863310c2 0x1604306814f10fa))) (q (q (w 0x21d443d859110e6 0x301c28c414f808e 0x53e066814e8373 0x53e0a784ef0d71) (w 0x21ec65082a316b9 0x13e20edc873029e 0x146469d8b5503c6 0x1bb437787530f6e)) (q (w 0x109c08284b70232 0x21841348603127e 0x21f42938341143a 0x18340ed82190976) (w 0x21cc0a78581008e 0x25d441f41db87f6 0x20b20f1c0d501be 0xf1c1ea836700e6)))) (q (q (q (w 0x3144552845c83e7 0x1edc27b846116de 0x293425b83ef0dde 0x2dfa0fac34103e6) (w 0x45402d8367076a 0x293408281e303ea 0x2f6c1a083ef195e 0x18342c0808b10e2)) (q (w 0x3284151886110e6 0x22e0a781db10de 0x75c3da8c8706f1 0x1a141a083ef16f6) (w 0x75e2c08c791942 0xd9c1b282e30715 0x3c0da806d0206 0x11e441f8c5d159a))) (q (q (w 0x78e0f988db08c2 0x11846808a7711b5 0x19141ba880f0062 0xa240c28e0083e7) (w 0x37c37786bf0232 0x236c41f88191656 0x103c230849719aa 0x21d42c8844703e6)) (q (w 0xc7449141f3859e 0x2ffa0f9c1f306f2 0x1cc206882d08c2 0x21d42c881f306aa) (w 0x97c0c341f3859e 0x262c2d783c7105a 0x3c61083791666 0x7cc30183f307e2))))))))) (q (q (q (q (q (q (q (q (w 0x21c40f18345067a 0x1a742c882cf03ae 0xa8c430808b10f6 0x76c4378ca118f2) (w 0x11c43a858110e6 0xfcc196408b829e 0x2d40168395001e 0x55403983e106d2)) (q (w 0xd9c5578056805b 0x1cc1f0802d151e 0x1d543bd882d02de 0x1644167881b1032) (w 0x21f4430887b0c66 0x31e464482a30d32 0x160430686031942 0x22c0a7804710ea))) (q (q (w 0x1e4566832c805b 0x2e2c05a800f072a 0x3544be415587c2 0xde447b8cf910de) (w 0x15c09485fd08be 0x29640b781551a56 0x21c41b4830f067a 0x1cc1f083670682)) (q (w 0x169c154837880af 0x15c41f8aab10de 0xcf4557834110e2 0x1cc1f08a8f06ce) (w 0x25043bd882d02de 0x2e5c40c88130eaa 0x53c2c0860d0ce2 0xb3c0238875005a)))) (q (q (q (w 0x261c43d82a310c2 0x322443e402d8116 0x22c0a78581005a 0x53c2c085411b2e) (w 0x1f2448a8916805b 0x137a02bcb0b107e 0x233458b865f01aa 0x2b34007408b82f6)) (q (w 0x2f34408412998ba 0xde4409833d0f82 0x118425484971472 0x164442885730252) (w 0x53e221804710ea 0x1afc13680d91b51 0x1de412587c7148a 0xf1c031830f0bca))) (q (q (w 0x1ac52c898306ca 0x1f8c0a78037068a 0x22c416883f0e1e 0x1fa44d182db058e) (w 0x21442b9854102f6 0x15fc02388750b22 0x233c199408b8886 0xd941e3830f1bf6)) (q (w 0x268c416806b14b2 0x103a0aac3450ae6 0x18143038c6112fe 0x5540a7418793a6) (w 0x3e40c3829f02e6 0x1a7458a82bd1616 0xb4428808b10c2 0x11c43a85910c9a))))) (q (q (q (q (w 0x13bc4c484430afe 0x8b43f182ae8117 0x5cc3ee87b3162e 0xf3c1e4829f0e36) (w 0x193c07c8a63030e 0x96c58a82bd1616 0x18cc31a887d054a 0x15cc2a0808b0bce)) (q (w 0x1644326802d10a2 0x110c2bf804710ea 0x1e641f88d0a8117 0x110c07c849f081e) (w 0x21f412d863300ae 0x22c4398c89054a 0x21d4326857f0886 0x15e0168851008e))) (q (q (w 0x1a8c52a800515a5 0x27e4233847711ae 0xc3449c874b0e9e 0x1e343574005897e) (w 0x1c4435181d917b2 0x22e3a5874f11ae 0x235c0a7c1d915a5 0x2743db87ab0dde)) (q (w 0x22c124871d0e46 0x1416082d104e2 0x1f4041883f097e 0x21cc43e82a504b6) (w 0x15042bf89870432 0x21d401688510ae6 0x110c02b887b008e 0x10a43018944800b)))) (q (q (q (w 0x15e1a384d31326 0x3c53f80cb107d 0x2c8c2c8804b072a 0x21ec1bc83671622) (w 0x15c28184fd09fe 0x11c43a89870efe 0x10b4213857f10a2 0x31ec301860d0682)) (q (w 0xa92026c43d009a 0x21c402688730106 0x21bc023802d10a2 0x1f4c61e404d800a) (w 0x21ec23883e50d52 0x12e446e405784a6 0x17c0d2407d8c6a 0x2cac4b38e0113d2))) (q (q (w 0xf3c1e4805700fa 0x2c540be8a630586 0x15cc12d80578b3e 0x94c43d84710b22) (w 0x16e459a89668117 0x18cc0a281690b6e 0x11a423d859104b6 0x1072065c25310f6)) (q (w 0x16c1978ded1b12 0xc3c188836906be 0x109446b894107fe 0xf1c40c880d1026) (w 0x2b8448481690b72 0x15fc644887d028a 0x16441f285730d72 0x96c439804710ea)))))) (q (q (q (q (q (w 0xe3a0a2c25310f6 0x514065887d0d2e 0x21bc026808b10e6 0x21440238875000a) (w 0x11c402b4005805a 0x282c559887310e2 0x11c43a85730b22 0x2acc25d404784b6)) (q (w 0xfec428804710f6 0x21ba016c005005a 0x16002802d1302 0x1aea016c2d30e45) (w 0x11e16785f10bd2 0x205c026c14b0509 0xb3c3c389970d7e 0x22e23080d080af))) (q (q (w 0x32e0bd897b0da5 0x232a0a2c2ff1195 0x1dac0e8414b845e 0x1c3c4eb830b140a) (w 0x96c2b9817b0e9a 0x5a62558c0882ab 0x1fd2041c08310c1 0x5f613582bf05ea)) (q (w 0x9920c3c7bb1129 0x11e447441a5820a 0x233446c89f683af 0x345c41f41db8b22) (w 0x7ce4f5808283c7 0x259a0fac25b055d 0x23d443d41f78abe 0x10dc206422d84a6)))) (q (q (q (w 0x97c3b9423d87de 0x40c1c583668497 0x3dc007426986ca 0x28ba07bc1690f9e) (w 0xb2c0744169945a 0x9c654f890881d3 0x76a13cc3f113a1 0x23642c88a530bc2)) (q (w 0xa5e56e8af48527 0x592152c6930481 0x2072154c09505fa 0x49c154864714ae) (w 0x214323412781de 0x2c8a157c2a9028e 0xb5455542b99a16 0xc4e2c888e88623))) (q (q (w 0x14e025805304d1 0x2cc05682130119 0x128c4748840811b 0x118444183790b22) (w 0x9a62db86b28427 0x8da194c6d509e9 0x255a11bc63f0d26 0xafc50d432d88e6)) (q (w 0x34e13b80d28667 0x9de68e88bd19f5 0x1a5c43681a900f1 0xecc53a4079888a) (w 0x6a626a828b06ae 0x1a1c1b983b71559 0x21821a3c0b104b2 0x180c49943518546))))) (q (q (q (q (w 0x11fc43783231892 0x206c32b858f08c2 0x18cc548881f11b2 0x21dc41f89dd10fa) (w 0xd8e00283b110c2 0x21f443a82d5172d 0x1cc3bd8834870f 0x21f470688768717)) (q (w 0xd8c1c3880d11f2 0x140ef84b710f6 0xe1e47d8b9686c7 0x367a1b1c363107d) (w 0xde21c7c045044a 0x13441f080731532 0x2e5c416887509b6 0x207c3aa88d90ef6))) (q (q (w 0x21dc43e8e0d104e 0x12dc002858b088a 0x2b521c9c87b03be 0x365c27f8367065e) (w 0x162c4a783b100da 0x25a400781df0546 0xa8c1b182bd1182 0x21ec1c982cf10c2)) (q (w 0xdfc3b64363888a 0x29e21c9c5df0bca 0x21c4129886f093a 0x17d42fc860f072f) (w 0x1a642c584450c4e 0x18cc514436386c6 0x2ae34c80aa8737 0xe864f3848f16e5)))) (q (q (q (w 0xece15180f30ffd 0x21f21dac49f1599 0x45c1b443bd83be 0x20d40b783e10a16) (w 0x34f42ee41178716 0x16c453385651502 0x15c40987c1022e 0x16443e4877b008e)) (q (w 0x1d343f1863301ce 0x4342154047859e 0x22c285405787ee 0x22e22283e102de) (w 0xebc0c48017014d 0x151c1b886ff0746 0x1c8c38e815b0512 0x23e44bd88d90dae))) (q (q (w 0x16642cb82f505ee 0x37a43a5874d0ea2 0x20b412f877b0736 0x39c0de85b10116) (w 0x22e0028877059e 0x22c3e488d9008d 0x11142c58363000a 0x21ec16783bd0c66)) (q (w 0x189c30784ba808f 0x11142c580470d32 0x21c403b8876808f 0x11c43083b10a4e) (w 0x1a643134047800a 0x11e023886e80ef 0xfbc22d85a70741 0x155c59685508117))))))) (q (q (q (q (q (q (w 0x162c002887715aa 0xf6424f864d088a 0x123c1bc83bf065e 0x11c1b181df0936) (w 0x6ec13381e6814f 0xd542448217011a 0x3c20880330766 0x29c151896f12d6)) (q (w 0x1934222858b000a 0xefc19f83d9093e 0x11c24d848f06f2 0x241456a8d948067) (w 0xcbc01985071a0a 0x11c326858b03be 0x29e3bd882c8067 0xb3c57e88190eaa))) (q (q (w 0x21dc5928874822f 0x45c43082a304ea 0x1cc0368d01001e 0xd9c1af8a111646) (w 0x45e230858b000a 0xfcc2048b27001d 0xf6408b833f0066 0x111424d848f06f2)) (q (w 0xce2c58047077a 0x21dc416825f0e91 0x218462482cf10ea 0x1b400789f107e6) (w 0x386208bc07100e6 0x1d2451381bb866a 0x21d450c8ad512aa 0xc5a10bc6330c9a)))) (q (q (q (w 0x85a133c323161a 0x193443b88711616 0x45c13381bd000a 0x162c0458445000a) (w 0x162c151815c8117 0x1d246428920822f 0xb3c43a887712aa 0x1b4133811710c2)) (q (w 0x22c57c8acd001e 0xef40ef80050066 0xd8c2c58047088a 0x217c53583788067) (w 0x21ec34c849d0156 0x11141b180470066 0xde46858b208067 0x18cc23888c4808f))) (q (q (w 0x2ae1878a808117 0x95c2ca818103f5 0x5762f58946822f 0x2a8a0efc63902b1) (w 0x12ac62e42178c1e 0x1254018840e84af 0xfbc09942a38c82 0xdd43be43178c1e)) (q (w 0x182c26780b086ab 0x12541aa4363800a 0xdd662387f286ab 0x10421c5c5e902b1) (w 0x2c341bc439b8bfe 0x10a21d0c3dd07b2 0x253400743af96d6 0x17b42928a708763))))) (q (q (q (q (w 0x24bc40286bf0bde 0x2b3a1d9c0e70ff6 0xe7c19b43bd8a8e 0x3e607c886087bb) (w 0x1e121f8cb2510c1 0x165c46d43f9859e 0x17fc0c14409879e 0x9d4430442b96f6)) (q (w 0x18d423289f284eb 0x27642f58a1a885b 0x1aac1854489859a 0x20043f388050eaa) (w 0x133e06f895c8947 0xc3440d81fd1d45 0x290a0fec2cb1332 0x7c2268c7871032))) (q (q (w 0xc1c15ac24f056a 0x4ec3aa8c27122e 0x218226dc2d50df2 0x63443042e785ce) (w 0xa6614c8860831b 0x218214ec29d10c1 0xa6c43044df917e 0xa7e14f88608537)) (q (w 0x3f2150c2a110c1 0x3d443040fd84f6 0x3be077886081eb 0x2182079c0f310c1) (w 0x3ec4304295852a 0x6460c8886081f7 0x2182139c27310c1 0x64c43042e185c2)))) (q (q (q (w 0x6660cc88608327 0x6720cdc19b10c1 0xbac430419d84f6 0xba6174886085d7) (w 0x218227bc97310c1 0x27bc43044fd94ae 0x140e571886089ff 0x2182282cae710c1)) (q (w 0x240c4304507967a 0x149e5e088608a4b 0x218229ac92910c1 0x3074430453d9866) (w 0x154649d88608a8b 0x4022acc96b10c1 0x3754430410184f6 0x15e613d8db28abf))) (q (q (w 0x21822bfc27b1475 0x9ec01745818c8e 0xade13d82b6805f 0x21820eec1dd10c1) (w 0x9ec53641ed83da 0x26e04d88608b33 0x21822e7c9f110c1 0xcac43044af895e)) (q (w 0x2613d80088657 0x218213dc4ed10c1 0x49c43044ed9a3e 0xabe1578860824f) (w 0x355a2f0cb7510c1 0x29ba304c3151362 0x2212306c019002e 0x2a2a311c887000a)))))) (q (q (q (q (q (w 0x16c436646418a36 0x333c14446478a2e 0x201435f87fb01d6 0x193e0ba82888c93) (w 0x382a32bc7550371 0x177c6fe82ab1012 0x1fec46c81ab1b5e 0x56c2eb88010fce)) (q (w 0x186c70b87f911f2 0x160c101415b8c66 0x2d5c346420380e6 0x9f22ebc6110d22) (w 0x6a41f6427d87e6 0x94c448465d8976 0x1fdc32e46238c46 0x1434b844510f6))) (q (q (w 0x197e4d387f08cbb 0x198e1ab86130b86 0xfb434a84390351 0x10e433181a88d07) (w 0x26d434a89cf07da 0x6a632e88b10d2a 0x6a4326855710f1 0x13b4292465d8676)) (q (w 0xda406f858d01fe 0x9c015813f067a 0x2b4046807519ee 0xae4eb885c804f) (w 0xefc45580ab06c1 0x212c45280270406 0x9c4898836804f 0x1d5437c87c10056)))) (q (q (q (w 0x277c32d88191026 0xcec21f850b08c2 0x212c16a88a50b22 0xa4c3a68912804f) (w 0xde203ac84b05aa 0xcf41a2800f04fa 0xda41b388ab064a 0x20dc03a85630aca)) (q (w 0x9c0b7833b087e 0x1974452833b0fde 0xa4c3a640278352 0x1cc35a802b169e) (w 0xae452843f013e 0x11842f589070b9d 0x25ec46c865b0caa 0x1b400789130e9a))) (q (q (w 0x1d45a7885d00e2 0x164421f802b106e 0xae42582d5114a 0xf644ef8b5b06f1) (w 0xcec21f802b004e 0x22aa013c1a90cba 0xa4c5408563052e 0x1dea015c591119a)) (q (w 0x180c685802b0e9a 0x103c09482790bf2 0xa9c41b8415061e 0xcec3f7843f093e) (w 0x170c0fd88aa8057 0x7742c640758b5e 0x12402880470ac2 0xcfc0b98075078a))))) (q (q (q (q (w 0x180c6858379053e 0x4a413c85f90c0e 0xac15e82cf081e 0x127c153883704be) (w 0xcec3f7843f004e 0x6a432e88a50b22 0x20cc189882a804f 0x214450c88e88057)) (q (w 0x127c2308033107e 0xd8c1bc84d914d6 0x20a2024c6970676 0x1f7c4eb402b8056) (w 0x1974024802680a3 0x164409640278352 0x2e243c34049911e 0xf9441f852105aa))) (q (q (w 0x84c429407590a2 0x142425a837300ea 0xcc326804909ba 0x9c34b83631a16) (w 0xd2024c4450352 0xac007806515e2 0x118401985cb021a 0x135428483990722)) (q (w 0x4d41bc8d0b088a 0x1a5c1b1864d0c16 0x32242b1825b020a 0x172c0154035888a) (w 0x28e440c87551226 0xd6401a88591076 0x154230813915ee 0xd1c28485ff0c62)))) (q (q (q (w 0x1934644804909aa 0xcc3058445000a 0x9c34b83631a16 0x5b403c402b8352) (w 0x2ea44b3402b8056 0x164446c8dd31902 0x13f454e85808067 0x12621c8bfc806b)) (q (w 0xb3c12f81490ef5 0x9cc170829e80ab 0x2362838b6480eb 0x1564195860318c9) (w 0x12bc1af8369009e 0x27e282853a809f 0xb2055c4bf1c49 0x8ec348402d8586))) (q (q (w 0x31842e18583069e 0x109c30185ff0852 0x13f2056c3410c2a 0x248207fc2af0552) (w 0x1022096c2d90302 0x3174475413588ea 0xfbc21a8b7a827f 0x235c351814e8293)) (q (w 0x386a0a7c74b0e9e 0x29540a783070e76 0x11dc23384bf0e4a 0x29145c18166829f) (w 0xbd470d871d0f1a 0xc1c39d82491296 0x12fc0a789f9161e 0x35e06b8166829f)))))))) (q (q (q (q (q (q (q (w 0x6064bd88d90099 0x26dc1f9800916cd 0x169a004cc4904ce 0xc41bc41a987de) (w 0x17d462885990d1e 0x33ac0d483ef0872 0x30c3478379099a 0x6a421c800d0b9e)) (q (w 0x10e4628800e801b 0x360068cb507de 0x3c421c8c5d16c9 0xfbc21c840f001a) (w 0x164425083ba801b 0x22b445588af1146 0x21ec1388a888063 0x1a3a061c87d10ea))) (q (q (w 0x126c2478379021a 0x35fc5b341a9801a 0xc8c63281dd86c2 0x102c0ee420387de) (w 0x80c0a480c283bb 0xc41f78411061e 0x134c4c9820303ba 0x342c5b983170292)) (q (w 0x11841f7843906f2 0x3424d848f093a 0x8042e3400d8352 0x30e23087968063) (w 0x239a0d4c461054d 0x1cfc3ed41dd89aa 0x84e5e889668407 0x1ea211dc3871b75)))) (q (q (q (w 0xff452e425d84ba 0x9c623883f9059e 0x9f616d84791505 0x2d02154c4670709) (w 0x12742e842af87b6 0xc5e3778d1c8627 0x3302195c4f30cfd 0x1ac157433d81e2)) (q (w 0x235c47c8942855f 0xd3e1678050868f 0x3a1accb470bc9 0xe16690854501e6) (w 0x232c117878d04fd 0x26ac4e4841c845f 0x12f42d9833111ae 0x24dc00a8144870f))) (q (q (w 0x5163c881cd0dda 0x73603181790de1 0x364c4128d850915 0x107c48e87ab0f22) (w 0x2bc25f85b1068e 0x12fc2d883468733 0xeee037800e868f 0xa7a1dfcd0b0a15)) (q (w 0x2f4c10941998332 0x268423a84650402 0xb3c57e881b04aa 0x23e440287550c66) (w 0x187440189370ff2 0x2adc40c8a2c8403 0x1782109c6330d7e 0x2c468543c5893e))))) (q (q (q (q (w 0x2c630580050a12 0xa921eccd0b0a11 0x1146cf42a58c16 0xfe615f807a808b) (w 0xff630786990ded 0x17ac15e88d305d5 0x902204c67b1cc6 0x90634a861309aa)) (q (w 0x102e32283f508bd 0x270220fc2f71ced 0x894711427184e2 0x136c26842259012) (w 0xdf407289f48937 0x10ca1ffc3ff0802 0xef21bec40706fa 0xa7a1dec3a3059e))) (q (q (w 0x34a44e5428d851a 0x67a257c5b10bd2 0x35414f44b58b0a 0x88e11181f0899b) (w 0x1822268cd0b0e65 0x50c05840eb81d6 0x1e601580790d2e 0x18fc32585790cd5)) (q (w 0x642c98b128163 0x2e1200cc52f0a5a 0x1abc0634143952e 0xbdc6c444d392c2) (w 0x36ec7068e171bea 0x28ac3fc88f90b62 0x136631987fb11b2 0x16c44d588f902c1)))) (q (q (q (w 0x152c1c7854889b7 0x11c436d438f8bbe 0x13ce60a886e89bb 0x225a292ca3110dd) (w 0x1fea129c88b04a6 0x314c30e85e90aa6 0x21bc06288708a5f 0x4e22acc8730aa7)) (q (w 0x18c51145618682 0x2bcc18d457981c6 0x1d7c23789851562 0xbd412881c70386) (w 0x2d541368bd707d2 0x134c183830d018e 0x26ac511805f0af2 0x1d3449b89970e5e))) (q (q (w 0x1cdc376811912f6 0xddc25841c38512 0x195c3f541c786e6 0xdce12d8cd30f52) (w 0x386c26481750385 0xf2427887251232 0x15b4237846306e6 0x5d607385b104b6)) (q (w 0x19a0e1c38b1261 0x2d621b9c10b0006 0x1fec46c88050eaa 0x21421bbc803126e) (w 0x181414d41e983d2 0x64e0c988508717 0x222258ccd910a1 0x794428458d8aee)))))) (q (q (q (q (q (w 0x32bc1518b7283cb 0x29a151c34307de 0xbd473d43439616 0x9246e48307061a) (w 0x280c0d78b4c8b8f 0x11f45a641af82f6 0x133c113828e88fb 0xe43aa86bf060e)) (q (w 0x346c65c89a1100a 0xc1e06f82cd0c3a 0xed22e5c43f15f1 0x34c00743b5887e) (w 0x2b944fe8c611c52 0x784308851b0146 0x38b42b188b912e2 0x28e45c897103c2))) (q (q (w 0x34e43880070975 0xd8a0f0c43b042d 0x2b7c31142178d2e 0x173e5068ad686c7) (w 0x2b5a2f0c61316bd 0x10fc362460999d2 0x2b627280ac8c47 0x2b5a272caab15ad)) (q (w 0x26c2a8464b981e 0x195e2b68b1a8137 0x10aa32ec43701ed 0xc4456b442b8c26) (w 0x32606481d48623 0x175a0eac2290449 0x16e41344225800a 0x60616781808453)))) (q (q (q (w 0x95203ec46500f9 0xf5412542558c66 0x3fe0b580fe8497 0xd2015c6170055) (w 0x394306403582d6 0x2621f800884d3 0x1242232c5650c8d 0x98c42844918a2e)) (q (w 0x6360c6885084c7 0x21422c3c58710a1 0x15f4428458b8b16 0x16262c488508afb) (w 0x21422c1c58310a1 0x1cc428426184c2 0x1a6034885080e7 0x2142036c06d10a1))) (q (q (w 0x6c442841918322 0x6ce0d988508363 0x21420dac1b510a1 0x654428418f831e) (w 0x1c60388850832b 0x21420e9c1d310a1 0x79c428435186a2 0x6760de819c83cf)) (q (w 0xcb20dec1bd19b5 0x2b5c1cc432d81c2 0x13360b984cc8733 0x14dc29d821b0339) (w 0x18743fe8200833b 0x14de3c684d28403 0x1fec46c854706ed 0x200c49b84fb0746))))) (q (q (q (q (w 0x1b4450784ca86ef 0x1adc52283d08a8f 0x5c14343d18922 0x38d22ebc0e30236) (w 0xe0c18d460d8be2 0xec6de46478806 0x231c48646639aa2 0x1a9c136826e8cd7)) (q (w 0x38445b467f8dfa 0x201400b8bfa8d0b 0xb3430e83071a36 0xb5424d401781be) (w 0x892183c84b0b82 0x16022e0c2fd0b8a 0x199435746878306 0x6dc49a46918f46))) (q (q (w 0x17c42f682ee836f 0xbbe0bd8a5f0802 0x17b641287d11575 0x1a9e0ca83270eb1) (w 0xc1a08ac0410229 0x622183c84b08fe 0x2c8c007401b8036 0x146c11f83b7052e)) (q (w 0xd0430a8bc90af6 0x3641368286847f 0xf4021811a852f 0x10e4bb8c5c807b) (w 0x10c3da8497025d 0x26bc20d412f8292 0x39c6908880876f 0x6f42a8449781aa)))) (q (q (q (w 0x26cc10c86930b16 0x6d4081455190f6 0x5dc1c94345868a 0x76c4748e690c6a) (w 0x96c2b685910f92 0x1d443f3874d11b2 0x18b20bbc2d513ae 0x398a30ac58b06a2)) (q (w 0x1c3406588f9057a 0x180c0ce46a98e1e 0x7a448881e4833b 0x84e2d882128d57) (w 0x1b0a03dc2c700f5 0x5e43b742c78b16 0x37d452446bb80c6 0xc143a588f909b6))) (q (q (w 0x16c42b6825b1c36 0x1bb43a684d2860b 0xc14739873712f6 0x96c2b686bb0d5e) (w 0xc8c0ce8830860b 0x3245b9419d8b0a 0x32bc604800f154a 0x147422183ef131a)) (q (w 0x19434244db800a 0x1aee3ad8a408d0b 0x1444286848f1a15 0x98c110448f887e) (w 0x14e2110c18f010a 0x7a20c7c5a5031e 0x21c210ac2150436 0xdc210dc86f0112))))))) (q (w 0x24c1bc40ed81da 0x21e04880b3010e 0x24641f8b0b0eed 0x93c0b58eaf0bc5) (w 0x257408281f11cba 0x19c407380a504ca 0x9385e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(3,139102516093015),(4,70126147159865127840481333),(5,1040455223477985427),(6,15101255893),(10,18790662149),(11,8120606749),(12,7220795340957158915452395325562886),(13,10773348923201055662101),(14,3320792278522472734741),(16,4464562473632761446429),(19,1148541614333001848),(20,66800826099900788803485832),(21,1148554809479798932),(22,224858516987950),(23,139103723774005),(24,13134550210374361554989),(25,8458074321168365846986829611778092),(26,77077138351537698848776244),(30,153936392781831),(32,13208337187768711176199),(33,972894631326097541),(34,2619698892536864374823),(35,70125999554385141145075847),(36,8560329705424642769032),(38,114859316620748507757060116),(39,70126147119328882568233012),(40,4612100382582011928596),(41,70126220915314025257164935),(42,563009330606145553),(43,1108007568621101203),(44,463922444504473607),(52,79723788034088),(54,9195020328),(56,9195003944),(57,9731907624),(58,842263300809064500),(59,9335174032859749687512),(60,631424684080543680452680196216),(61,1387177408666705940),(62,563009333559517271),(63,5517478962563044594105171172196356),(65,1026874047126208553),(67,539804727765020336780639010951),(68,66527433515093),(69,4686036001307006525525),(70,1013428124195520564),(71,130870057134768111030018056),(72,76168082582889116241403924),(73,18481749333769237829343956194236733486462138675597421058711605),(76,13577299091387939422253),(77,9335174022962869411892),(78,1837662168523980829),(79,70126147029240944149037108),(80,270245118055989268),(81,140204712075369),(82,169330495414325),(83,21476016188),(84,14056914439506230026281),(85,124826276816636177120157734),(86,1148544913069760719),(87,463924093772226582),(88,5192928284428498097129128608366645),(91,1657384043480211504),(92,1333122667058069521),(94,122115602805093649527840821),(96,59153161088741666315492940120982929436),(97,123709487718493),(98,123703179010133),(99,1819630179841384489),(100,74357276821028091041325203),(101,8458309563629885174702225714749481),(102,16980582617),(103,15790975927630359339028),(104,68725651447861),(105,16980295801),(107,51682885214227),(110,1139547610023682263),(116,38387490355314591816695861),(117,12545173134338767101957),(118,405366852517576753),(119,86321663205428),(121,117107988783156),(122,86321663090740),(123,76473745542069733964357766),(124,117108525670452),(125,117107988668468),(126,702643465285042229),(127,77077212061951150754242612),(128,116558702747701),(129,1071984270166769830),(136,6247705145132758223095811149037572),(138,886449696773091992840620277767),(139,495452590638014509),(145,31435797858561011438977065),(146,4058770142156972343376),(147,77077212075463598836686900),(148,990910679572783238),(150,563006585048571949),(151,9408825884671951413405),(152,8560302678877800636552),(153,1108009217821393103),(154,68725986926652),(156,1148541614467727558),(158,544992733073481750),(159,8117540287060240408710),(161,4686022490508392906822),(162,1062190336439185413056065880082),(164,140202162692303),(165,106395802865771930297114644),(166,140203236384913),(167,38386973859997374078066717),(168,138544975355957),(169,4685959440113609506864),(170,1873553526857572393),(172,4686022494356415168604),(173,4686036011203483762792),(174,1589838292453859348),(175,15827878425727624454165),(176,945894393560854487196821340198),(177,9408839379524223475862),(179,51682885140499),(180,7707625171273678506501643878965294),(186,38387195238943957314871337),(187,563006585048473629),(190,4685927890723740713001),(192,1878069771338424340),(193,1148555360443424943),(195,9298122839000980299817),(197,49187358565167906820731697376048496644),(198,95118829191208),(199,9335097462319832473640),(200,90718635196456),(201,125905154768936),(202,125905155432488),(203,572025879065509936),(204,8449455560357066211380),(205,125905155432500),(206,75264081870705449968771113),(207,1148554809748234455),(208,1540300897656692758),(209,210015244730415),(210,153941762023477),(212,8302034751044367556701),(213,4686036011203349512252),(214,4685896367176086364180),(215,49187399172078286230508192345773948969),(216,96218475716648),(217,127005338427432),(218,127004801294376),(219,1040457422433804423),(220,11806488217659478999093),(221,314467903028394925562536460327),(222,12415574057),(223,4686036001307275018281),(225,38387453493361539474432020),(227,1008927826794635420),(228,932333093527847048),(230,468403501056294917),(231,1720444883556851799),(233,101716034101288),(234,115465624213968196416708655),(235,563009333559107613),(236,188022797295635),(237,15385147564608570490916),(238,77380661308242536896782496),(239,4685968444013859799131),(240,1121520016971980998),(241,702630269534609502),(242,8560118003803140194344),(243,8560118009300832550952),(244,8560118009300698333224),(246,9445872497402972512308),(247,76170886956420411942215844),(248,567488191557648428),(249,8412278300897062854697),(250,1657393389731881001),(251,63145226128560959319472702295252516908),(253,4058770141607484588068),(254,114859760166774358537576493),(256,572025880273756213),(257,2990397),(258,886453928013460645695354896390),(260,1062977070776754213),(262,222122824687676),(263,9371648620262064889941),(265,93394205601231410081267765),(266,8744801627218558124072),(267,140204444491995),(268,1148557009912398040),(269,117661972242536),(271,1013430876934627488),(272,71335072812820728521039912),(273,788199208250720300),(274,9408911461311812714686),(276,4686036005705858367546),(278,1531277205459083284),(279,106395802865771930297212969),(281,1445785779896647728),(283,9408979025201760682172),(285,4686036001307274756156),(286,1121517267924459716),(287,9371986446866953461906),(288,1148557008301686999),(289,1153045214363517085),(292,175930383654953),(293,53332622671889),(294,4685968442362444505105),(297,1144053407936053374),(298,14094753694022233456687),(299,1139529467276009605),(300,77380661420849021262217422),(302,33249297399070480161644561),(304,97318524297256),(305,97318390079528),(306,153937332576278),(307,8560320698225455177864),(308,12545173125540526235653),(311,762659319474213650280250245124),(312,70126146709450731492646965),(313,12550823988),(314,12013690932),(315,436899744141443089),(316,986407079945412756),(317,8449455563653923258420),(318,15385147560757058314260),(319,224853684822022),(320,9335043388883103547537),(325,9408979014756534509774),(326,841856052795360005665344487476),(327,762589200042650530362150666244),(328,13208337187766362595375),(329,1032507282617245916112880443452),(330,103916265185332),(331,169328347742227),(332,846777896962129972),(333,846777896961998900),(334,828760198978109492),(335,846774597487591476),(336,846777896022474804),(337,9335052419175995318471),(338,1148557009912316124),(339,8302034753247350333585),(340,29319882571365127322697757),(343,972891332120027271),(345,4686017983609291055125),(346,567488190953652251),(347,860291444220592181),(348,8560302679978654875781),(349,75564874335436931207626909),(355,1121531561441165352),(356,13909417057457275707421),(363,11363433064927097757716),(366,1711436584051908637),(368,103916399468596),(369,140202431127709),(370,139100905914525),(371,103915459944500),(372,139100905906228),(373,139100905775156),(375,267426484283608800524601991188),(380,932341890627543176),(381,17114325164),(383,224851335888900),(385,193520556818511),(386,314467902032189668692353761286),(387,9150287691379429539925),(388,13909313462569875767343),(392,69824827531293),(393,9335047914476721348704),(395,238047019040785),(399,113263389155483),(404,4685968444013859799102),(405,520014602124716410714799112222355755745341),(406,106398017173120917380440093),(409,279255616047169556),(413,123709353992340),(414,1031443076219117715),(417,175938773155984),(418,1071984270166253608),(419,15237582618668124790806),(420,69273460883505),(422,70126184012817578937352326),(423,563000534513295380),(424,136901613223976),(425,574473397422916649530787659940),(426,1153060608130375893),(427,1148557009174143191),(428,61147003082418737598331421264403890220),(429,8117540287063730061449),(433,1139537163924963430),(440,224306412503116),(441,688374454119786135678038908934),(442,633901773896568273578000793804),(443,13909408034863113273404),(446,102769025258302657597653012),(450,1031442526463115316),(451,15237479035876695269455),(453,1022420481855356980),(455,61151749181123690928886845327548973096),(457,7464194160628172116295756655493164),(459,77380587633861180612329682),(460,314474250479360819511074979862),(461,1130522268021588116),(462,1139536613564719249),(464,125909182619857),(466,1148557008704381135),(468,1148557008301678808),(469,194069977014277),(470,4686017983609291055124),(471,8191327264457341583492),(472,999917878961651844),(473,1697912591500353589),(474,123709353599123),(475,76473708738658526425481373),(476,38388006886672702141603886),(477,80274080735366),(478,114859759342599132108431413),(479,8302034753247485034656),(481,16712015972),(482,8302007727800892760116),(485,139644487065687),(488,4237628925245048396378707072887123501822132228),(492,9445746397716005208280),(494,1468287283748200454),(502,1148557008301646014),(504,455615737116792044564228309044),(508,169328750534676),(510,1139547610292166871),(511,841829453254155232924540739662),(516,63476884407356652264681572502118056021),(517,1148541614736203933),(521,7674566190327542120583),(524,102769025298838902803120148),(525,9335169523762027266236),(527,210015244501039),(528,1697925782552551465),(529,15053106167432971141196),(530,3547433),(532,999917878962077846),(533,1148536666665377967),(534,563003286044237884),(535,140202229817479),(537,102769025258302657396310036),(550,250091696365813768841123405844),(551,1531276106215890964),(552,1387164214124453908),(553,33249260523574189116170278),(554,129661795582611912733114394),(555,1076479072627450006),(556,572025880273715260),(557,1121518367436087494),(558,9076770979996205465732),(559,1126023616599310493),(562,108210888704659154067439694),(565,1153045214430691535),(574,6004321187997837674593444545503268),(579,12839492374438441811996),(580,4612122901679660310548),(581,37480131907821365579317276),(582,9076816019291618295955),(583,1153045214564884640),(584,13209129831199069216775),(587,8449617710279448502293),(588,47832312872979),(589,38085775418257145380184084),(592,126459139006569),(593,13909417045910658613296),(595,999917878962077875),(599,7748766908019974302307960388116563),(600,9187586560124268249128),(601,623989487689483388551901184148),(602,1148554809546907863),(605,16980295892),(612,1819524074754777141),(613,4649007398023202455628),(614,846774589970489365),(615,1441321209106374685),(616,1013430877068910752),(617,96724396317837903811198982),(620,13909417057456134873175),(621,626472924587498455705931391108),(622,4612231013362437890068),(623,828757449729155124),(626,572004987136606237),(630,950360687451996212),(633,138552692973661),(635,9445872513898733871156),(638,103915527053364),(639,139100905914420),(640,1139537164662710374),(641,1022420481855488052),(642,1022418281489924148),(643,118208037281844),(647,37480722248663321169739820),(649,1139547610023649437),(652,222122824687669),(656,1531292598487629853),(658,116558702321757),(659,77380587498732847335899188),(663,4612231013362102345796),(664,13577299091390624178253),(665,9335174023513430991036),(666,990910129816969268),(667,96724396317856596314365970),(670,86321663098932),(674,118211795263540),(675,7707625167042032332006515546898508),(680,77078208451875945281716320),(681,123709421158521),(682,563003285104361501),(683,9298280535365206507668),(684,117661972242528),(685,1032478566607428176024844279885),(687,1112492474402897972),(688,1148544913673740498),(700,270245117452124165),(702,128108608659496),(703,85767611654165),(704,1148513574035103796),(705,15638257704),(707,136904835899432),(708,15638241320),(709,16712015912),(710,66526292647977),(716,702644564997996597),(717,1441220604396478512),(718,1878069770868924493),(719,563005484932898857),(723,123709354033357),(725,77380587498748243787415740),(733,9445881522749001294014),(736,1148544913606688943),(739,1842148177978236969),(740,8120664105),(741,123709353599109),(743,572010484829167686),(744,1139533865389334624),(746,140202699579596),(747,11364455386441161293829),(748,563016480854622237),(749,4685968448412107653182),(752,1153061707776221399),(758,15790984941429569863750),(761,1927607717301207090),(765,122060220833949),(772,572010484829167636),(774,841829452995734164010535272452),(778,1121531561641410600),(785,1153045213960839328),(786,66527366406229),(788,122106193677443622750224404),(789,1148557009912266936),(798,257522056684620191652699734036),(800,127008962281605),(801,1121522209820368993),(803,841897153395215068136558723076),(804,1697903792789823493),(805,1585320401457307733),(807,11363464594522804396052),(811,1612345298024521769),(812,8302034751047588905117),(814,9335174015816043831430),(815,9408979023552627531982),(816,114860497212376374477234253),(817,7261795921103104352259071338143751),(818,1531274456545263635),(820,193520556679197),(821,3992312561280835680733041777860036674491727916),(823,206716307038249),(825,1008892084881104917),(831,973113961856006750030899757060),(833,1148557008637272279),(834,4464580486930953904145),(835,77078245480468783993954356),(838,1153061708313116862),(839,123709488226454),(840,14943393974161281957892),(849,3449113),(850,32988570238996),(851,76170886956377526894633000),(852,27131945508485612067761173904537886140139250819113),(853,70126183868674899044253736),(854,213858904293420),(855,222652312633348),(856,3318039),(857,4612176960270029504558),(858,1116968032187777040),(859,13209309965838315200559),(860,16711884896),(861,77379554494590914934702240),(862,216057927548972),(863,3547445),(864,2324523968508660645906),(868,3318025),(869,841883855026727362878847418388),(870,886463599641382996314285588558),(871,3318029),(872,1711436585126076507),(876,3547409),(878,126034501659974902866935813),(879,387322213545590788),(880,3514653),(881,3350807),(884,34088081866772),(886,3514649),(887,3547417),(890,3318043),(895,3252517),(897,3350821),(899,3252519),(900,1585326998728343629),(901,3350823),(905,3481897),(907,468396903650983941),(908,3320792278522472734724),(909,216060075294796),(910,217707194990636),(911,191870819483724),(912,222105241501740),(913,224854020571180),(914,222657145061452),(915,124826092304153396034289690),(916,1932095923027591238),(917,224307217989731),(918,1878068121400131634),(922,222122824155189),(924,1112516666678870180),(925,175924880678941),(930,13134644787616005259300),(931,14943123736738666708998),(932,4686036001307274739760),(938,3547457),(939,3252549),(940,623991905946860888497117528197),(942,3252551),(943,3318085),(946,3318087),(947,3318097),(948,1657384043480358929),(950,4095641104608263618604),(952,3318109),(954,66527433293872),(957,21475328017),(959,127008694296791),(960,1657454962383061040),(965,1139547610023649464),(966,153937466695687),(967,139103053717710),(969,13134545706772720951337),(970,1261029337617039367),(971,123709823836305),(973,1711436586065436741),(974,37480131907821365780660252),(975,1139534415078260870),(977,222656809050118),(979,138548934582325),(980,4058752123909970722864),(983,23690420328),(984,111234310058350045316292653),(988,1616862093603823717),(989,68726255165481),(991,12545173132139743846429),(993,3481957),(996,1711436586065633340),(998,3449191),(999,1139529467276009619),(1003,3285357),(1010,33249445004553216239992870),(1011,3481969),(1014,1860053722890649650),(1015,140202833862860),(1019,1139547610023633044),(1027,69827108929583),(1029,66527433310268),(1047,4612231009511194042388),(1048,1121517267790217412),(1067,6896328780477671077391603794493444),(1069,9408960997608910422173),(1073,9298203974172413665476),(1074,1139531116745236676),(1075,216057591799814),(1076,66527433310225),(1077,6896326303388851185985661870243860),(1114,1135029716073300092),(1115,66527432966152),(1116,15436030057),(1117,112710479126663),(1121,1720444885033271343),(1123,108211847831768195333365839),(1124,1139534415614607388),(1125,1837662170403053655),(1126,3416421),(1128,25568968745),(1131,3383639),(1132,3416445),(1135,4612235513113774637133),(1136,563009333223718953),(1137,76473118411319672397537488),(1140,563009333223563293),(1142,153935184723973),(1143,1130524467246309524),(1144,77380587629354832205881492),(1145,567488191557673004),(1148,3383679),(1150,1153058409375523029),(1151,1261054626854256648),(1152,8486515701484524347494),(1155,1387177408264028189),(1157,1148557009912430812),(1159,3837138962656104988680),(1163,175930249445405),(1164,572017632124321840),(1165,1148557009912299708),(1167,1441220604396478505),(1168,4612149944718371233828),(1170,8560320698225253294216),(1171,9335025395925070274581),(1173,13577348634285194215472),(1174,1139547610023633080),(1175,3416405),(1178,127008962699430),(1179,3514721),(1180,436900847075950640),(1182,3468379732013882720276),(1184,3449173),(1188,16040902799),(1189,153934379589637),(1190,122060287959175),(1192,210564999929897),(1193,1148557008301686972),(1194,4686036001307274739750),(1196,7464798320405253933122178593194032),(1197,945882303675396962261567692846),(1198,1441321209106374676),(1199,33249445004553216240173104),(1200,153935184994309),(1201,1643868844672458756),(1202,226505905651792),(1203,3320765255823988736044),(1206,118210855846020),(1208,15301812329),(1211,121510330744989),(1212,9076798001593970114695),(1213,3416373),(1222,1108004270019068039),(1223,972894631258988691),(1224,454896551270359060),(1226,31133566403653505653219348),(1227,3514709),(1228,8121065517),(1230,1153060607592603709),(1231,544992736026804316),(1232,8120664112),(1234,66527433310256),(1235,139103322218702),(1236,1044961022799282309),(1237,3383655),(1238,1387177408263913501),(1239,139103053660317),(1243,1031448024491663508),(1245,1031448024021442708),(1246,8117288054694178087052),(1247,15237506058024618049606),(1249,85838345315539249942134796),(1251,8449613206687674122437),(1253,7261711771709979369254528056352851),(1254,3137879),(1257,972894631258988692),(1258,38387896242240905932324934),(1259,21475328041),(1261,1148541614333493405),(1264,1044961022799683748),(1265,117112150016204),(1267,1121518367771648213),(1269,68725986992181),(1274,3689754181594427990020),(1277,139102919516317),(1278,1139538264443338957),(1279,9335160511064274591891),(1280,1387137825576951828),(1287,1711437685778645084),(1289,1139541011611467950),(1290,8117549295912521187534),(1291,3468379732013882777622),(1292,15301845101),(1295,1153058410315186389),(1301,208915598884909),(1302,1711436586065240109),(1305,193520556818449),(1306,10469679125),(1307,37783433354950489835978772),(1310,193528073035868),(1314,218254266122244),(1315,4686035998008136097852),(1316,31131979875570177766735876),(1317,1531274456545517588),(1318,127008492937429),(1319,15384967400829514850324),(1320,153934379532305),(1321,126035128867289459990233148),(1322,217709342736460),(1325,1711436584052219964),(1328,14631444625),(1330,1607818055877165076),(1331,572025879065829446),(1332,1148538865957093533),(1336,1387155418031472676),(1337,9335174023513430990996),(1341,213856219611140),(1343,563009332753801245),(1345,15385147558008749203476),(1346,1585320401457291293),(1347,27917795388),(1348,1603350193733673028),(1350,37782916796577930048872468),(1353,1333122667058085905),(1354,38388006954236043609112624),(1359,3121509),(1360,117108525670534),(1363,1121531562515243192),(1368,38387490413869084560539692),(1370,544992736026787920),(1374,963856087936049173),(1375,9445872500154570481824),(1376,1153045214162182304),(1377,9445746394417134698656),(1378,9445746394416664912029),(1380,1459212463857246217),(1381,4686036011203080978492),(1384,13577299091390355341329),(1386,1144052859118870598),(1387,8322211925),(1389,1035944471051493460),(1391,1139537163924217958),(1396,70126110248360382821957830),(1397,9408852906269715513494),(1398,936845490053595281),(1399,13577375654783446548521),(1401,13208364209916567396390),(1405,13208413748962578186278),(1406,1711437685778513980),(1407,68010268689594547740868765),(1408,1071978770998018193),(1409,116558702747783),(1410,9335065929974743187604),(1411,16644513845),(1412,8120680496),(1413,16912711741),(1414,125909182669013),(1420,3136320334185749331972),(1422,123325045007318954772365341),(1425,1044953874766020741),(1428,9076838537839242789014),(1429,224306882363473),(1431,123324527485182122243375185),(1432,70126110225840185393381574),(1434,563017030408970281),(1435,16644513833),(1436,762589200042650528713487319046),(1437,11363685274753373151252),(1439,1751970078263820332),(1441,3173222808088389787652),(1442,1914090321751965744),(1443,37480722248671019093557292),(1444,37782769240641937905057845),(1445,4686035998008270356542),(1447,136354743525417),(1448,1531277205727518788),(1449,208915598639163),(1450,1585336894333083733),(1456,12544348973407935283220),(1457,486445940870971409),(1460,37478951172067865758367772),(1462,314474553005990655443782287404),(1463,120960709206164),(1464,3099395315889445421062),(1465,119861197504711),(1468,1720444883556876350),(1470,1139529467276443853),(1471,122609976590540),(1472,14967038156),(1474,1612358492500041798),(1477,7674638256169058181253),(1478,193520556802125),(1479,6494042131851214160008),(1481,4058752123909836505136),(1482,1585335794821406800),(1483,1711437685778587708),(1484,1108007568553975958),(1485,125743375140492324460707844),(1486,118761685311583),(1487,1711436584052023325),(1488,9408965508355497582782),(1490,272379453477299947438021664809),(1494,153937332477957),(1495,563016480653590596),(1500,1459212464192790532),(1501,13134568226422474448964),(1508,130857387729111),(1509,13208337187768912502791),(1514,14967038078),(1515,1531274456545288211),(1516,10920940921525859852293),(1517,127008023158934),(1519,3837138962656104972296),(1522,1837521980522930254),(1523,1044953874094424145),(1527,572024229194088508),(1529,34088887173140),(1531,972895730703843460),(1539,1824027674583752780),(1540,1121517267924459668),(1541,1148557009912430780),(1543,1585335794821480533),(1544,1585335794821480477),(1548,107598382910851810973065293),(1549,1661881595122647120),(1555,8389361709),(1557,1108004270019068111),(1559,8560262145932203794567),(1563,1657456066391015528),(1566,3320805789321354469380),(1568,125908847091925),(1569,136904567349432),(1574,1603340847884836900),(1576,990910679573217413),(1581,3320796782122099712006),(1582,990910679572783237),(1584,1148545463832297679),(1585,1071984270166999255),(1586,1031443076219551892),(1590,1062977070777933988),(1593,9076770979996205965462),(1600,37782363340203724858834988),(1604,1148554809748234456),(1605,1153058410315161816),(1610,136903627808903),(1612,9408979025203304399063),(1614,33249445004552116728627268),(1622,1387137825643929620),(1623,139102651064525),(1624,1153060607593439420),(1625,118761685901447),(1626,15101255815),(1628,8120352788),(1637,1071984270166909094),(1638,175930249388061),(1641,1657385142991847465),(1643,1914090322020401200),(1646,4685968444013859700798),(1654,175926021685289),(1656,1148557009039925468),(1657,25233924197),(1661,193520556802065),(1665,21475344401),(1667,886453928013460644046087454726),(1668,4686036005155297280085),(1669,15101280465),(1673,66527432982548),(1676,140204444491960),(1677,8120336392),(1678,153934379515921),(1681,911230263721344437424438910993),(1683,1148554809278390456),(1689,25233924137),(1693,193520556744781),(1698,105181121517887267174752284),(1701,1139528917520195732),(1702,1139534415213011092),(1713,10330555025432120459270),(1715,30225285519868054475153412),(1726,4686022490508124471376),(1732,38386900045993434027507756),(1734,1387155418501308469),(1736,1022438075987951764),(1737,193520556818509),(1743,2140029502325107515398),(1744,1148557009912447198),(1748,11363649242107862130708),(1751,13909417055807135875151),(1752,881445952805698018997334089749),(1755,1783478785128718412),(1762,887277854189723746),(1764,224854221955118),(1765,31131795439656287464644612),(1768,495453140125728785),(1769,1711436585126027349),(1773,1711437685778645052),(1776,4021845121114304888878),(1779,1531339877957410836),(1780,4686036001304657494064),(1781,1387177408666705956),(1784,107598235323386772274356229),(1786,210015244632123),(1787,102762089255509341149118468),(1792,224855966539780),(1798,1720444885033345118),(1805,222109872152620),(1810,15237582619218283315238),(1821,1010270297069634516180458315824),(1839,208915598770235),(1841,945862663279975253389777682526),(1845,10920940892388331790341),(1846,6003848288856504240121924827627524),(1849,1387137825308483604),(1852,7305658333200229924999),(1855,1319609671501783044),(1869,59243416400319521383055493),(1870,30225949706237499448532996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa361c25f15a1 0x19c0f886c70d6e 0x22dc4ae82690072 0x1b0c07380a504ca) (w 0x19c41798ba10b5e 0x201435f86ef0eaa 0x20043f387f91356 0x13a431087fb125e)) (q (w 0x9a401c80668cff 0x99439a88b70d92 0x1bbc3aa8d0301ce 0x1fec49788050d7e) (w 0x19fc43b46c38c42 0x21cc0a8863f0d86 0x7c73f826e8cff 0x1b0e200840308de))) (q (q (w 0x379a33fc8b90cfd 0x129409984610afe 0x906309828b0482 0x11ec10385291d39) (w 0x6043248289149e 0x1afc3fd82cf01a2 0x21ec103c0e7100a 0x18843fd892f0482)) (q (w 0x906437867f1172 0x202c3ba895d11e5 0x1d5433880e7014a 0x15fe30e88050d7e) (w 0x1b0c23185170cd5 0x9b414b83e90cca 0x34ec13480390dbe 0xafc0738265116e)))) (q (q (q (w 0x2234448857f0596 0x1afc37787550112 0x26ac3fd892f100a 0x187440189370ff2) (w 0xd8c13888ac8aff 0x158c250856b1136 0x81c44f43638afe 0x9041b1457f8ba2)) (q (w 0x81e103861c86c7 0xd8c480856b0435 0x169411042418482 0xd8e1938e9a8443) (w 0x7c2120c24110dd 0xa4603d82850522 0x341a2d2c5890d4d 0x19ae28b8491066e))) (q (q (w 0x27ec2c0818306f1 0x184c175839d0442 0x1b2c55a439d8c7e 0x20fc2928a35150a) (w 0xf6c1ef831e8cff 0x2e844a480b302ca 0x202c4d082f3048e 0x1b8c08540b382d6)) (q (w 0xf9c58c8371002a 0xab4158872d07d2 0x124446380b30182 0xe7443a85170d6e) (w 0x20b4039867f026e 0x21cc6918d3b17aa 0x22412086710c7e 0x24bc40286ef0eaa))))) (q (q (q (q (w 0x1fe44d587fb119a 0x20043f38803126e 0x3a00ac87b0c32 0xdc353829f04ea) (w 0x21d442b85890326 0x35406d80e507a2 0x20b41be82bd00e6 0x34ec67d83a306ee)) (q (w 0x21cc2798b95181e 0x24bc40286ef0eaa 0x1fe44d587fb11b2 0x193430c8803126e) (w 0x86c43b8241002a 0xd9c2498afe802b 0xf8403982a702e2 0x19441c940b38872))) (q (q (w 0x7dc2f240c188d2 0xa32072cdd3016e 0x14fc29c830f0c0a 0x177c2da80e482cb) (w 0x97c06081650b1e 0x20b415e82d30586 0x64c2c480b3014e 0x24651a80908167)) (q (w 0x1d5426a88770166 0x1fec46c892f100a 0x21ec31088010fce 0x29c0d4865a8167) (w 0xb4c3b6838e8183 0x145c6e98e5f0182 0x21d40488a190b3a 0x2364402875510ee)))) (q (q (q (w 0x20043f387f91356 0x21ec05986210ff6 0x592059c43909aa 0x1a0c05940c18b1e) (w 0x1db200ac241002a 0x272c5cf82dd0f36 0x11fc20385e907ce 0x86a059c0e10a42)) (q (w 0x2d8200ac8b9002a 0x11c449788d914b6 0x5600a886e81cb 0x3020b2c8b90435) (w 0x65432040c1857a 0x7e41fa89ff001e 0x160c4fe818f06f2 0x24d40d981b50a36))) (q (q (w 0x5c4103887a82e3 0x160c308851b18c2 0x7a42948c368353 0x180c0b9840318c6) (w 0x1b7c218829707d2 0x344c02d8039020a 0x21d40758bd5116e 0x39c1a084170b06)) (q (w 0x1fec49788050d7e 0x25c431088010fce 0x19c430b81a9160e 0xaea02dc0150c22) (w 0x170417d860705ca 0x26bc1bc8a6909c6 0x210c31f818f13fa 0x9c46308ad710f6)))))) (q (q (q (q (q (w 0x1efc00a85830a36 0x201435f87fb125e 0x3ae02d861d0afe 0x3ac0c7c9710435) (w 0x14c007405b80b6 0x158457582b907ee 0x3ae21c877f0682 0x16c00a85830aa6)) (q (w 0x6a607384dc80b7 0x5c20fbc58301d5 0x160c308851b18c2 0x6d429e803482e3) (w 0x31842ae85c5135e 0xd042c1861118c6 0x4145ea8430806b 0x170c1db42079a26))) (q (q (w 0x74c29681030b1e 0x3541c5829f02e6 0x18143018515040e 0xbac0b88875006a) (w 0x34ec691867f105a 0x24bc46689370fce 0x1fec40188010dde 0x21cc0518621100a)) (q (w 0x184433886170c7e 0x541a0858300b6 0xc3c297403590f6 0x64c29c853b0b1e) (w 0x23642a340a38a36 0x1fec1e483cf181e 0x28643108ab50f5e 0x21cc27980a312e2)))) (q (q (q (w 0x5401a85830c9a 0xa6201ac41700b6 0x1c4007417184e6 0x98c05a41d380da) (w 0x28a05ac16b010a 0x34c43d40a38afa 0x63a120c035040f 0x5412084710146)) (q (w 0xd6439803500b6 0x6d4034810f1cf1 0x7dc00a405b8696 0x5601a8553006a) (w 0x37ac03d85910035 0x93c38187231cbe 0x1d544d088cb03fa 0x1fec46c88050d7e))) (q (q (w 0xb3c30e8803126e 0x25413082448037 0xd62e281b305fa 0x24a00ac01510dd) (w 0x29418581f10b6a 0x39c5ea883f1ce6 0x184c31f867110ee 0x24bc3f387bf04b6)) (q (w 0x20043aa86ef0d7e 0x15dc31088050ff6 0x5440b28873002a 0x824203406990e6) (w 0x24bc40286bf050e 0x1a0c43d40938ff6 0x39c148406980d2 0x19c41678421123e))))) (q (q (q (q (w 0x26ac40286bf0eaa 0x19bc2b780690ff2 0x1a60b28877002a 0x25634a81dd0515) (w 0x28e2ef858f0835 0xde40b18a130cd9 0x20b40a6816b135e 0x24dc4fd82e51a46)) (q (w 0x188440087e71006 0x69441f85c10c7e 0x1fec49787bf0dde 0x13a431088050d7e) (w 0x54400a857700d2 0x15ec075414d90e6 0x26742ef40eb90ea 0x1d543f3825b19da))) (q (q (w 0xbcc31088051002 0xd5c1f689a70b5e 0x5340348695074a 0x54643d80150aee) (w 0x54400a87bb01d5 0x27f2075c14d00d2 0x34a0a6c51b0af6 0x15ec04940d381d6)) (q (w 0x2d842c7888f0be2 0x21ec23881a9105e 0x1fec49780e701a6 0x15dc034888d0c42) (w 0x154c07580150b1a 0x80c16f406981d6 0x16bc2ef820b0b42 0xc2c17982ab1742)))) (q (q (q (w 0x24e12d89d71a76 0x105c049851f0105 0x20043f388050eaa 0x15dc3108803126e) (w 0x24e31f8069002a 0x19b40e382230b99 0x2e842d785df0b1e 0xc2c15e82c105e6)) (q (w 0x24c09b89d70e76 0x20143aa825b0ce2 0x15dc31088010fce 0x1682049c63f002a) (w 0xb7c35b873d0fae 0x177c1c0820b16d2 0xaac5d085af1256 0x15dc4eb830b05e6))) (q (q (w 0x26ac402875504b6 0x188440087e70ff2 0x1a431f80150aee 0x1b7a049c0931136) (w 0x163c33684610cca 0x17c5d085af0bbe 0xc2c45b82bd05e6 0x38408c894b13ae)) (q (w 0x1d5412d84170126 0x1fec49788050dde 0x15dc31088010fce 0xf5a049c63f002a) (w 0x13a404940d3816e 0x16844b18b508127 0x177c1e4820b168e 0x22d434640e19256))))))) (q (q (q (q (q (q (w 0x34ec17980e10b5e 0x1dd41858bad0a3e 0x227c45686a10106 0x24bc49b87e70126) (w 0x200c40087550dde 0x96c31088050ff6 0x105c03486710c2e 0x25e2049c0150aee)) (q (w 0x20a070c00f12da 0x132c2238379029a 0x163c336846109ea 0xf242d785c30bbe) (w 0xaf41798959044a 0x19c44eb8d3b0616 0x1d5412d8093082e 0x24dc40087e7100a))) (q (q (w 0x542bb86211006 0x3ae274863f00d2 0x100408283e31651 0x11844d786731a26) (w 0x170c2ef858f0cda 0x18fc30982250b5e 0x20043f387fb125e 0xc2c17989d7057a)) (q (w 0x1884402875504b6 0x24c00a84e90aee 0x113a049c87b01d6 0x7c411581cb099a) (w 0xe8c34586010996 0x2ad415e82f3096e 0x19844eb830b09ea 0x184c20b8671184e)))) (q (q (q (w 0x2014212875504b6 0x2d4c4978803126e 0x15dc31087fb11b2 0x193430b86a108e2) (w 0x24e03480150126 0x21ca075c0db10ad 0xb9c0cc40938126 0x191457f8138829b)) (q (w 0x1a1a09cc4d50bfe 0x102c046837909be 0x196409c8613166e 0x5403486170872) (w 0x21ea09cc09309aa 0x26ac21c86830166 0x1fec3fc892f11b2 0x4e443b883f0c3e))) (q (q (w 0x135400a85770c26 0x2cdc14e40b38126 0x12c0078023004a 0xde4285839106c2) (w 0x129c57583f71a16 0xd042b0877f015a 0x5430b80b30872 0x8e04984d500d2)) (q (w 0x21ea025c53d04f5 0x96c18582f307da 0x15dc31088050eaa 0x242034c0150126) (w 0x5b4034864d0aee 0x8e00a80930046 0x1a60cd806f06c5 0x542c6802310e1))))) (q (q (q (q (w 0x342c3f78510802b 0x8e34a83a9157e 0x197a048c4751719 0x24e309835708ae) (w 0x3fa00ac01510dd 0x62a056c4e30256 0x39ac118822b03ea 0x52c1698703005a)) (q (w 0x96c18587751196 0x201421286ef0eaa 0x20043f38803126e 0x100a059c5770c42) (w 0xa8c21340ff8636 0xfbc3098caf0baa 0x35465c412b886a 0x2e6412c81050736))) (q (q (w 0xde418e84350c26 0x13a400a81490bc2 0x5430b812b0d42 0x304423c83768273) (w 0x546401893705aa 0x293400a800d0271 0x263c5b94139802a 0x10d4021812f12da)) (q (w 0x13a409c40438292 0xd6c09f8598825f 0xd7c0298071071a 0x10d41a08bdb06ca) (w 0x83c4454053863a 0x4fe13583328273 0x337448c83c901d9 0x3b45a2875082c7)))) (q (q (q (w 0x59626084f10372 0x4fc0d680e902c5 0x183c2c58c9881d3 0x3a20b1c87910fa) (w 0x11bc231813f02ca 0x1afc47c840881d3 0x1edc3d5858f02cb 0x13041e484f9024a)) (q (w 0x7c4fa418b8b62 0x25ec5278289031f 0x372428c81170e9a 0x62c5f2872512ce) (w 0x16c407482f505ee 0x11bc231846110ee 0x58c43c800501ce 0x1d5435f895c81d3))) (q (q (w 0xa24228818e8317 0x2a1c0c7c97b149e 0x118c5f289671b92 0x335a0ccc13f08de) (w 0x1f643a881eb0b42 0x301c0dc819901da 0x4fc2ed84c109e2 0x1d3209fc46f08c6)) (q (w 0x259c6e48519031e 0x11bc2318be50e4a 0x1edc0b287aa8333 0xf241bc84f90b46) (w 0x27ec0cc839f0982 0x21d409f82f505ee 0x21dc07385650b62 0x193421e821910fa)))))) (q (q (q (q (q (w 0x3a443c80050ac6 0x3da074c86f08c2 0x21e40748437192a 0x2e041518bf681d3) (w 0xfbc21a8caf18a2 0x11844258473110e 0x16a415b40f781d2 0x246c34985d50162)) (q (w 0x183c002890b054a 0x5960748524827f 0x3261bc851d0191 0x3f46398caf1882) (w 0x302462883ef0b32 0x5940ccc3ef086e 0x3a407b80050c1e 0x15f429c40e988c2))) (q (q (w 0xc742ea869c81ef 0x596307858b143e 0x13bc23089e7047a 0x3a6074887909e6) (w 0x183c41f80f108b9 0x1e4a078c3ef087a 0x2dfa0d2c17b14ca 0x279c11e831d1856)) (q (w 0x6a621e860f07de 0x220c0d6c1bd1885 0x11c443c81a90f76 0x271a0d4c46101d2) (w 0x39cc1ac41b589ce 0x1d343a8897b0fce 0x109473641c784b6 0x48c3e382cb057e)))) (q (q (q (w 0x48e2b6825b0f26 0x71c3f385b319a5 0x21da0e3c56d0ea2 0x77643c81cb800a) (w 0x5f408b8a4908a5 0x21ba0f5c5b104b6 0x21e423080d51812 0x302462880f083eb)) (q (w 0x118409b83ef086e 0xc8c45340f190de 0x22243d3823d1322 0x22a20fbc0f108c2) (w 0xb3411e89910646 0x4e6230884f0272 0x118430780050331 0x37d416b89668333))) (q (q (w 0x25ec1e484f1083e 0x1d2c3a681c711f2 0x119c166830d1322 0x2b6c420825b08ee) (w 0x7dc09f81390332 0x3a423081f501e2 0x77443c80050352 0x6f4315887c81e3)) (q (w 0x3c40ba887b019a 0x77443c81a901d2 0x26542f8863c81d3 0x226a078c56902f6) (w 0x6d444c41398a02 0x183c62084da827f 0x5d621b83ef18a2 0x5d444081bd0f15))))) (q (q (q (q (w 0x666006887282eb 0x220421d858b00ed 0x11840ba860f0332 0x69409f417581d2) (w 0x135c18782cf1136 0x35411e89e7000a 0x135c0b2413f9812 0x21ec4f3823d027e)) (q (w 0x3a4230817510de 0x183c21e8c8a827f 0x696176822082eb 0x144c0d4c0e910e5) (w 0x183c0de8aa6836b 0x6d443d87bb10ea 0x6544d441c78352 0x1542fe8a190b0e))) (q (q (w 0x20b400783f508be 0x39c1538cb51a16 0x135c285860f00ae 0x21f202ac16d0876) (w 0x71c02a419590b6 0x4fc0da887b0352 0xc74064405588c2 0x166407e8c731882)) (q (w 0x8f421b8c0918a2 0x326307800507de 0x135c1ec413f90de 0x21ec06e86990876) (w 0x20fa0d4c87308c2 0x118409f81a908fe 0xefa02ac05501d2 0x3a626b816d13f6)))) (q (q (q (w 0x2e3a02ac05510f1 0x1142f6413f84c2 0xb6432741a99c4a 0x71e2c5862e836b) (w 0x18ec2ca82270351 0x1ea466e87ab126e 0x16c427c8d7d024a 0x14544af41258aca)) (q (w 0x9429f853b0b1e 0xc9c5918369065e 0x1f8419789be804b 0x218c2f181e10a2a) (w 0xc9c01283c71a16 0x13d20d4c43b0b0a 0x1edc28c8d3b180e 0x77637686ef0ea6))) (q (q (w 0x19c49787ad19f5 0x1ac4085800317ae 0x37da0f0c0390d92 0x1d344bd892f04d2) (w 0x99401c81e10a32 0x77607381dd023e 0x1edc27a83bd09f5 0x1bb437788d90ea6)) (q (w 0x292c6d441e18dce 0x16920fac97b125e 0x117c1bc407180e2 0x10e425280e883ef) (w 0x7f63c9850e81d3 0x47a101c5870c4d 0x234457e41e183c2 0x55c0494209859e)))))))) (q (q (q (q (q (q (q (w 0x23f2049c09507da 0x32204ac58b0d3a 0x2634615865d0f1e 0x3261f7843d0c1e) (w 0x3240abc1dd10dd 0x21e402a816310e6 0x55c4394163882e 0x105c0b1809510fa)) (q (w 0x4c204ac05510f2 0x55e187813180e6 0x101418781311059 0x1dec07382850be2) (w 0x250440c86bf0eaa 0x21ec1678afd1026 0x21f4437858b00ee 0x183c02a8095001a))) (q (q (w 0x103204ac879087a 0x10c4bb845b02ca 0x10f42c58219033e 0x21ea021c3ef0292) (w 0x58e21e858b0432 0x1b8418682b50275 0x122413e80cf0e9a 0x19c4021883f01be)) (q (w 0x21bc0b18c27059e 0x67c439816313d6 0x21e404a80550b16 0x12bc6e5844c8087) (w 0x207c2ca831515e6 0x7d417780f10f96 0x39c2d8856d10de 0x21ec43a80c910de)))) (q (q (q (w 0x21dc0de82091886 0x15421e860f000a 0x25643e88790086 0x37c6048977108d) (w 0xb3c3dd805101aa 0x10f4315814910f6 0x1eec0f988828193 0x6f431580c910f6)) (q (w 0x3260d6843d082e 0x3240de8d2710e5 0x21e402a8043012a 0xe241c18c9c8087) (w 0x275202ac48b0f3a 0x327204ac331098a 0x120a064c38306fe 0xe2406440f18e3e))) (q (q (w 0x112425f80f08193 0x37c31440f195ae 0x32402a8725059a 0x2bcc35b8d9e80ab) (w 0x1d5439687cd04d6 0x209c40f8821066a 0x18e422581cf0286 0x45c56b80f100aa)) (q (w 0x1562d885170192 0x50c2f685e90e51 0x3c619884c50193 0x386c0c7817f1735) (w 0xa24076826d1bd2 0xb3c10980a5050a 0xdc439283e501ce 0xf3c60d85308277))))) (q (q (q (q (w 0x58e00f87188287 0x233436e87191511 0x5962c881190dce 0x1db440a863702d1) (w 0x2eec64e87c30b6a 0x23b20b4c5170b22 0x1c6456486dd0dce 0x16440968169003a)) (q (w 0x596057816482d3 0x740a287c51775 0x2bc2c8816501b2 0x2be28d80f6803b) (w 0x259207bc2cd142d 0x276a0a2c3870792 0xd220b2c2e31a16 0x2845f986a504d6))) (q (q (w 0x5fe4e681a08143 0x63e06f847903c1 0x1c7470d85bf0499 0x1740308a450d5e) (w 0x6b62558280833f 0x15e20eec04310e1 0x70414441e182f2 0x1bbc35f80ab023e)) (q (w 0x380404e87b70f56 0x15b406f893d03c2 0x4641a386e4813b 0x7065be83748157) (w 0x57627a815d02b1 0x287c2fa85f90381 0x10541f980fc8383 0x291419180111062)))) (q (q (q (w 0x51402a8a5510ea 0x2b5c437800510ee 0x46230887b019a 0x20c41ef83db13c5) (w 0x159443a832306d2 0x118423b84670022 0x20b42c5807302ba 0x92c04e80d70212)) (q (w 0x3342d882cd01ee 0x21f443b887b10de 0x21e40028ad701be 0x162a008c1dd0796) (w 0x287c315809d837a 0x21ec43780cd0d26 0x4456b88790c16 0x291458e401183ba))) (q (q (w 0x19a408481071c02 0xb6c523887c81af 0x4c06b40f788f2 0x1eb437080a11386) (w 0x37c13e80cf031e 0x3dc338847905b6 0x862008c1dd0022 0x1aba009c62b013a)) (q (w 0x42418284c9039a 0x12fc2b680ab02ce 0x21cc008883e813b 0x28626286b28023) (w 0x1dc2fa85f9072d 0x1a6402184450b16 0x6f449640cf90f2 0x10c06784bb01af)))))) (q (q (q (q (q (w 0x33e43c801110f6 0x4c4541874d014d 0x26004832308c2 0x2b541098335051d) (w 0x1d343e586b710fa 0x24840968181030a 0x2443a85650b22 0xb6c32680df10ee)) (q (w 0x11140028c8903ba 0x33c43c858b0022 0x21f4272886e8013 0x80c01540f785b6) (w 0x40407b860b0d2e 0x21e400481dd088a 0x152a004c0cf0022 0x17bc0bc8dcb0452))) (q (q (w 0x6d403d856d10fa 0x60443b8907135a 0x346423689ab12f6 0x6f4028874b0e9a) (w 0xb6c00280df122e 0x33c008887904b6 0x162c0e040098012 0x26004883e8023)) (q (w 0x14643282af06f1 0x4dc05589270731 0x1bbc0cf874680f7 0x1edc16582bf0992) (w 0x1c92067ca330496 0x56470d80f78c72 0x1540a181170652 0xc8c43a856501e2)))) (q (q (q (w 0x33c41688bb00a2 0x16c425f807b020e 0x162c10c887d006e 0x21cc22184ab0252) (w 0x15643c804310e2 0xda4418860310c5 0x21ea03dc4430646 0x21e400481cb00aa)) (q (w 0x1abc071871680ab 0x246c45784bf0992 0x12640aa80cb057a 0xdc451857302f6) (w 0x110c12b8129033a 0x7f2065c4ab000a 0x1e345778b710596 0xf3c17b82f513ae))) (q (q (w 0x1b943de87e101b2 0x2ac3d489190e96 0x2b5c2d884bf068e 0x142055c56d04b6) (w 0x1d841878ac906f6 0x18c41c82ff0246 0x5ec24c890f00ca 0xdc2b6825b1152)) (q (w 0xaf406a86a4819f 0x33c349891b11e2 0x110c12b8129033a 0x12ac12d8ad70156) (w 0x209c0e740ab8196 0x44c13f808f1656 0x16c43d48109013a 0x27612d856d097e))))) (q (q (q (q (w 0x9fc3f58e3b0245 0x96c5ef808f01c6 0x38ea067c17b0ada 0x380409188cd0fc6) (w 0x12f406780630032 0x41c2b6825b0972 0x660bd85170212 0xdb409186ed1ac5)) (q (w 0x74406780e30e2a 0x5ec2b6825b17be 0x22ec1878050819f 0x19403188390246) (w 0x22a400c8145019e 0x27408481070ada 0x95c094819d0026 0x12ac06580ab0886))) (q (q (w 0x10c4388ad70012 0x672009c05510f2 0x4c43d401998ba 0x37840bf81ce8027) (w 0x3c422981fb034e 0x22642d8817b02fa 0x110c2a880191142 0x226c2b6887104b6)) (q (w 0x21ec2558043000a 0x3624354405190f2 0x69c5ec858f0b26 0x45c22981eb03f6) (w 0x22642d8817b02fa 0x110c2a880191142 0x15b42558051020e 0x14009889b10f6)))) (q (q (q (w 0x21e402188710012 0x2222009c05504b6 0x1464388ad70976 0x42009c0130086) (w 0x35c2208699094a 0x21e4004801310f6 0x10c4388ad710de 0xd3419f89768023)) (q (w 0xcf40e9807b06ca 0x110c2c580050646 0x13c45dc8b488027 0x15944908169030a) (w 0x36dc3ab88750a2e 0x12f425c82cf026a 0x740c28c3c80ab 0x21d42b28921028a))) (q (q (w 0x4d443b8055085a 0x14021801303ba 0xfec326800910f2 0x764398011059e) (w 0x12a42ab80d5069d 0x61c447801908c2 0x2443c80430886 0x8ba02ac0110c9a)) (q (w 0x1d3c3a986a3126e 0x4402a82cf13ae 0x11200ec873003a 0x255409682f705ea) (w 0x21d443e8ad50476 0x4c64482cf10ee 0x2400280430b16 0x7422080110c9a))))))) (q (q (q (q (q (q (w 0x1eec43a401390f2 0x110400880130032 0x2400e849f10f2 0x444f5886f0027) (w 0x18cc04a813a8033 0x344234847b07ca 0x6600c8872803b 0x65200ec01d0395)) (q (w 0x21bc00e80d108c2 0x2443c81dd088a 0x2600880190026 0x38340e780a115dd) (w 0x203440a88f90fce 0x4e56083788023 0x22b200cc1ff0131 0x1c421401d95be))) (q (q (w 0x359c1444043909a 0x1142a540559b1a 0x93c2e980458a92 0x18e2f782910b36) (w 0x1ee00480211091 0x1ec0578021108d 0x5cc3e486550b1e 0xb3c14282890bd6)) (q (w 0x1dec414407b8012 0x5c0044099859e 0x17bc0d18044802f 0x21f204ec5b10bd6) (w 0x2ae43880a1825e 0x2be446812f1141 0x32e00481d5100d 0x13616c8b3b0099)))) (q (q (q (w 0x21dc4388bc910e9 0x143c06985e4819f 0x22b409c884881a3 0x378459585e481a7) (w 0x3c6291872c81af 0x3f613582c50509 0xa1a080c039116d 0x201435f87fb01e2)) (q (w 0x1bbc080811881e3 0x332a080c621100a 0x30642ee41078b06 0x1f9c3fd88cd0b26) (w 0xf5425141139002 0x200c49b825f1466 0x22dc0808372822f 0x188440286ef0232))) (q (q (w 0x4a62d780ce8247 0x1772096c6391655 0x1c8c28781b9165e 0x1c242ee41319bea) (w 0x4a60948131079e 0x20fc41681ad10dd 0x21c209ac1b310f6 0x16bc43b8135020e)) (q (w 0x19ec09684f8820f 0x37d429887230372 0x3540738129020e 0x1b2435881170246) (w 0x23e440287550a32 0x1f9c40189370ff2 0x2400b86211002 0xf4c22a8724820f))))) (q (q (q (q (w 0x3c41d985e5090e 0x2ec33c86750e5a 0x97c434826d017e 0x200c3fd81230216) (w 0x1b2400b88010fce 0x1bbc08c85b70d62 0x240808621100a 0x21ba05dc5af019e)) (q (w 0x40c09a883f1542 0x21c42c18341068a 0x3c41e680f6819f 0x177c2f1826f0b26) (w 0x97c030826d017e 0x1f9c35f81230216 0x46435886c91002 0x22dc31088050dde))) (q (q (w 0x3c637f80090202 0x3de4378a4d10e1 0x1c743d080bb01e1 0x1afc1fc87230e42) (w 0x240838621100a 0x47401f807e8177 0x1abc067825f00ba 0x1bbc3aa85190d9e)) (q (w 0x34c31088050db2 0x3640738017020e 0xfe00480bb01c6 0xaf418087811cc5) (w 0x1e7c34f405d8d02 0xc64295858f0cce 0x17414181890226 0x1e3c4ad86310bce)))) (q (q (q (w 0x12dc1e086810cf6 0x185c43d80f710de 0x1fec46688050d7e 0x20043f387f911f2) (w 0x18842d780090ce2 0x1d0401b86ff0012 0x1af438e87610d5e 0x16bc6fa87230e42)) (q (w 0x39c07180d9007e 0x41c06980bb01aa 0x18843fc88f9002e 0x340c091403f8012) (w 0x1884402875503e2 0x17639086b10d92 0xfe004803f0155 0x1fe12788070011))) (q (q (w 0xfc03f80ab0011 0x3542308b6e807f 0x2c0e940bb89ea 0x10e43bf8d0b0092) (w 0x28f447140498b06 0x33e6208461092a 0x34ec39281b90605 0x33c44280e396aa)) (q (w 0x1d542b185190942 0x18744018937100a 0x22b400b80d30012 0x2ec08c40cf807e) (w 0x138402983788177 0x2ea029ca4d09ce 0x2f6c5268105096e 0x1464071886e8177)))))) (q (q (q (q (q (w 0x200c49b88050eaa 0x14c069c0090c3a 0x33e067803f0ac6 0x97c37d8b3f0615) (w 0x9a4033860d04de 0x46408f86c90072 0x24bc37787550a32 0x1afc05280e70ff6)) (q (w 0x21bc004861d100a 0x33c00485710332 0x21c400480ab007e 0x19e1038008807f) (w 0x212201fc03f082e 0x39c06f88851a96 0xb2c4d040cf81aa 0x187440286bf1402))) (q (q (w 0x2445680cf01c7 0x14e2c18052819f 0x21ba071c0e30011 0x14c07180f181ce) (w 0x21c201fc03f019e 0x81a00ec01d005e 0x21ca017c009007e 0x351201fc00d0176)) (q (w 0x13e46c984f501fe 0x2c243f686390cee 0x2fc6d481c50e56 0xe4269826d052e) (w 0x1afc3fc8cb91a36 0x200c49b87fb125e 0x171c3778961002e 0x1d5406387710ebe)))) (q (q (q (w 0x14e004861d100a 0x242bb825b011d 0x14c06c84d300be 0x2014377802f0eaa) (w 0x2912029c0090c3a 0xdb443583e90202 0x11f4068817906d6 0x1c743b38707035e)) (q (w 0x15dc12d807f0e42 0x1f9c3fd892f084a 0x1bbc68e80171002 0x187440286bf07f2) (w 0x24dc01f886f0012 0x187440286ef1006 0xfc02980f10012 0x200c377893710ee))) (q (q (w 0x24017861d100a 0xfe20b80090156 0x2416582511341 0x2400e803f005e) (w 0x12fc0ec8536803b 0x235c40286ef0eaa 0xbe004861d0ff2 0x19aa00ec01d10f5)) (q (w 0x2f9438d870b0ec6 0x2d54463841908de 0x231c335403f8a2e 0x184136826f0a2e) (w 0x1bfc38381230216 0x1c7436486b10eca 0x344c08f81010e42 0x1afc37783f90316))))) (q (q (q (q (w 0x24dc3fc89ab100a 0x14e004861d1006 0x14c06a8d4b107d 0x1fe447c89ab0196) (w 0x2400b84170c3a 0x12ac620887480a7 0x5c0298567107e 0x2ac069801d0012)) (q (w 0x94a029c009082e 0x14c0334061802a 0xf24232813080a7 0x172449582cb079e) (w 0x1d942b7825b0b62 0x26ac0178009018e 0x20043f387f911f2 0x187440287550492))) (q (q (w 0xbe029801d0012 0x28a033c0a10011 0xb2c15f81f10462 0x96c2e489a5057a) (w 0x18400b80430956 0x1f9c277861700ce 0x242b7861d1002 0xbe00e8053005e)) (q (w 0x3c12b813d1089 0x25342148105021a 0x10d40048b810546 0x29c2021c00d195e) (w 0x14e073860d0222 0x1d7c34880bf0c8d 0x14c37d870114f6 0x198c57d405381ce)))) (q (q (q (w 0x19e00480e7007a 0x16fc0d382f702c1 0x3f404e407f8ade 0x1d5406f84cf195a) (w 0x23e44d588050d7e 0x23e004861b0ff2 0x11468385bd066d 0x42c2eb85ef013b)) (q (w 0x26ac37780030002 0x1c1439087650d62 0x201435f83f90d7a 0x6004861b0ff2) (w 0xf402087950a99 0x9bc2f7826d0d5e 0x1c8435686fb0002 0xfe43fc89ab0dde))) (q (q (w 0x2430d88050d7e 0x2430d88050316 0x1c843b2809c8003 0x2001c6bd0e0a) (w 0x125c44c4041882e 0x2866a6886e813b 0x10602080d5013a 0xf408d803b15f5)) (q (w 0x1fe44d588050dde 0xfe422880031796 0x105c4d588050d7e 0x145c004861b0ff2) (w 0xf606a80a08077 0xec01e80431101 0xee00e802f0082 0x1b34263875d0f49))))))))) (q (q (q (q (q (q (q (q (w 0x179c31c8549074e 0x16fc17b867d0d02 0x186c3fc88f91356 0x1144001403d8012) (w 0x428b80670007 0xf401d80e7014a 0x1afc377802f082e 0x186c3fc89ab100a)) (q (w 0x99a01dc009003a 0xa020c43f0b12 0x26ac40286bf07f2 0x145c004861b0ff2) (w 0x278c1ee82048007 0x2c144e987050ec6 0x223c00180d510ce 0x74c00780370082))) (q (q (w 0x210c21f87cf0b96 0x1fe44d5808f10fe 0xde00485d10c36 0x2401b800710dd) (w 0x75417b830a806f 0x26ac4028755006e 0x2430d87f911f2 0x40338002806f)) (q (w 0xdc06280e7007a 0x1bbc4d5803b0ba2 0x2430d88050ff2 0x14a000c01d005e) (w 0x46408f82690072 0x15ac000400381ce 0x452000c01d0012 0x32b459c85ef00be)))) (q (q (q (w 0x1afc37780df059a 0x186c3fc89ab100a 0x134201bc0090ade 0x34420816d13f6) (w 0x1fc01b88731192 0x186c3fc89ab11f2 0x34201bc0090ade 0x16c4577892b0702)) (q (w 0x20043f3856f04b6 0x29473987210ece 0x39c3778d1d0d7e 0x26ac47c807f006e) (w 0x15bc30d88050ff2 0xa5c35740398012 0x5ec28b8df100ce 0x29473987210072))) (q (q (w 0x1afc377803701ce 0x23e403f87fb119a 0x186c40287f91356 0x2410380090ade) (w 0x600e802f0002 0x4bc450800d1115 0x17e415b80b0806f 0x1fbc19d85a70282)) (q (w 0x8c10e8d0b0a12 0x33c44a983a90d2a 0x1c189843f112e 0x2401b80610ba2) (w 0x159c35b805c8047 0x1d5456b80030316 0x26ac3fd892f0dde 0x201435f83f90ff2))))) (q (q (q (q (w 0x8c07380090c3a 0x1e5c41c40038a82 0x213c68e88a1094a 0x1bbc001801504a6) (w 0x39c30e8017100a 0xbc000802307f6 0x21ec004801d0a82 0x123c31186ba8003)) (q (w 0xe0b6869b087e 0x2e2c007806b010d 0x241008000803b 0x222a011c0090156) (w 0x6c004402f802a 0x31b200dc0010046 0x11d421140238b12 0x1c9c0ec8120806f))) (q (q (w 0x235c25c83eb0c6a 0x201435f804c8073 0x17ea01dc7fb11b2 0x2c11f403d89ae) (w 0x23bc4f181f68017 0x127c21f833b043e 0x21f40b2883e8083 0x21c4006886e8087)) (q (w 0xa4c1878db0809b 0x164446680d5082a 0x213c24f89b71152 0xce2029c0d5087e) (w 0xfac0d0841d0212 0x15202ec36f0986 0x17424280e70c92 0x842cb87650ee2)))) (q (q (q (w 0x2e5c6ed80bd145a 0xb3c319825508b2 0x235c40286bf0eaa 0x1fec46c87f911f2) (w 0x102010c0090c3a 0x10c017404182da 0x1ea02ec009018a 0x1afc02e813701be)) (q (w 0x18743fd88d9100a 0x8601088730012 0x176004856b09b1 0x211c03985891249) (w 0x14c14981650132 0x20143aa87fb01aa 0x18c1424053887e 0xb3c0c083f90076))) (q (q (w 0x26ac40286bf0eaa 0x242b587fb0ff2 0x21cc06f805280bf 0x189402e802f00be) (w 0x2430e80210ad6 0x86000801b059e 0x35400680411579 0x21cc01080e710de)) (q (w 0xc42140538036 0x95402a4003801a 0x293c47c82890a52 0xec3aa86bf0302) (w 0x192440287fb0ff2 0xee00482cf0c3a 0x193430b800310dd 0x5c01d80090ce2)))))) (q (q (q (q (q (w 0x21cc00080530042 0x2401080ab0036 0x2416785c88007 0x72000c0030002) (w 0x32cc1d7400394c2 0x1e3c1928b7309ce 0x10d45b78411092a 0x25dc50a400987de)) (q (w 0xfbc2fd84e709c2 0x10e40054017886a 0x2665780088017 0x1e3a00dc417040d) (w 0x31041c284351966 0x81c00ec00110f6 0x41a884b08043 0x8601088788077))) (q (q (w 0x29cc49682950a65 0x1ce416340538002 0x161c1a881930646 0x17601080558002) (w 0xf1c530825d1059 0xc8c027856d10ca 0x12fc00086430886 0x21cc00288770b0a)) (q (w 0x74438805d00a6 0x21f200ec87b0042 0x7422185850432 0x7e200ec02110f6) (w 0x140c29c402180ea 0x10fc685804e80a7 0x41918589161a 0x17e016803680bb)))) (q (q (q (w 0x5346c884a90b59 0x181400e864d01f2 0x3e44dd40618002 0x54441f40638002) (w 0x162401189e100c2 0x40c9801d0646 0x267a011c8730c3a 0x10d42bb8461173a)) (q (w 0x44388c41070a 0x72030c8730046 0x18401180010166 0x5bc286402390e6) (w 0x2c2c565846109ae 0x19c432683430d36 0x18630e88050eaa 0x8a02ec05d0045))) (q (q (w 0x1d54666402380c6 0x20fc00e861d100a 0x8e43c805d0046 0x8a02bc057001d) (w 0x41e2405580aa 0x16141d0804e80bb 0x18e00080230646 0x180c41f80f918c9)) (q (w 0x13c1e388630aaa 0x193428f83c30646 0x15412d8023003a 0x7601184430002) (w 0x74439844100c5 0x304507401d8046 0x14a011c00115fa 0x64c0f48211042a))))) (q (q (q (q (w 0xacc1d6404f8002 0x14e00a886f10fa 0x3d41bc84e701c1 0x32c429385f50b46) (w 0x27ec17584f70836 0x8202ac0010a0e 0x25c17c80290472 0x5ac5b98a611602)) (q (w 0x27ec4d784ad034a 0x8600080730326 0x1184292805509e5 0x149a014c4ef003a) (w 0x35451a82bd0042 0x20b443d8433041a 0x8c25b84c1180e 0x162401484f519f6))) (q (q (w 0x13bc438869f0326 0x24bc40286ef0eaa 0x24dc69d87fb11b2 0x21bc055861d1006) (w 0x400e801500a6 0x163c57788768043 0x7b420d804b036e 0x118429284f30052)) (q (w 0x459b84ef003a 0x19e400c89668047 0xbd401184f50982 0x15dc12d82bd1612) (w 0x34ec010824913ae 0x1d5449b87e716aa 0x187440288031002 0x1a7c43780ab10e2)))) (q (q (q (w 0x7400a84ef00a6 0x29445d68b428033 0x21e2010ca931a3a 0xb840b840198032) (w 0x1b042f940238002 0x57c169854305ee 0x173c5a58d0901b6 0x18cc25f8609148e)) (q (w 0x27a014c00107ca 0x64c036835d0a7a 0x854178404b8002 0x27c139853906ba) (w 0x64c14e82a10a0a 0x1bc3ac40538002 0x3c29e819b064e 0x10f4283869d085e))) (q (q (w 0x156000858502ea 0x7e2031c00100d1 0x7a402781e5046a 0x40c980230096) (w 0x12e56b88708047 0x1602027c06b0775 0x21419f8b010472 0x13c45d841306f2)) (q (w 0x19e000816b024e 0x19c29e8063001d 0x40b581270006 0xd44011803a8007) (w 0x20b2011c0010b0a 0x1eb43558cfb00e6 0x2c2c02980e51606 0x182c011803b146a))))))) (q (q (q (q (q (q (w 0x12c279808b10fa 0xd4462184bb10e2 0x21bc00288770326 0x400c8585003a) (w 0x3c031882c8047 0x10944a680210a7a 0x1ea43f584b70dde 0x190c56b856d19a6)) (q (w 0x21bc025850710fa 0x21ec0668219003a 0x6400288770b0a 0x86000802304b6) (w 0x944168c2f001d 0x141c01083c707aa 0x74437804b0ada 0x21f4321802304b6))) (q (q (w 0x161443d80cd0432 0x400c800510ee 0x9461780568043 0x70c1e3882d096e) (w 0x149451a8b9304ee 0x86443e86430042 0x21ec02580cd0c1e 0x96c2c2801d10de)) (q (w 0x1443b80230ada 0x5d443840218032 0x13bc43e869d0116 0x1443b801d10de) (w 0x96010864d0032 0x23641858b5303e1 0x1edc3d685b50eaa 0x15b412d8b951726)))) (q (q (q (w 0x52a029c471184e 0x2b43c380d50dde 0x12dc25c800307fe 0xf1c238851f0c96) (w 0xe00083e50792 0x24bc3c680eb0865 0x1edc3d683ab0dde 0x147c02a88710006)) (q (w 0xf24238864d09de 0x14c1ea882d079e 0x1443b80250ce2 0x21bc01180210032) (w 0x2c2c24d4003803a 0x19c4001883f146a 0x843268471004a 0xa6a001c01d10de))) (q (q (w 0x414f40198002 0x8e00082a08043 0x3ca012c00101f1 0x414a40558002) (w 0x19e00080fa80c7 0x9ca034c00104e9 0x4174406b8002 0x1be00084fc80db)) (q (w 0x141a03ac00109fd 0x4041407b8002 0x21600085348107 0x157a043c0010a89) (w 0x42c0408b8002 0x25e000809a811f 0x13b204cc00107e1 0x4077409b8002))))) (q (q (q (q (w 0x27e000853c813b 0xd42046c0010119 0x40c940a18002 0x29600081908147) (w 0x1852056c0010319 0x405940b18002 0x22c0f787388003 0x10ec01d408b8bee)) (q (w 0x90c00940b38c1e 0x2843c5401382da 0xcbc18783528177 0x179c2f485490806) (w 0x284045803a817b 0xee22285890146 0x2272017c02f110d 0x1bc0a3408b815e))) (q (q (w 0x2de425b80bc815f 0x162421c80a30cfa 0x105c05588770b62 0x23e44d587fb125e) (w 0x2c45c86190ff2 0x21cc0598879002a 0x28e00e886f0006 0x23404f80e900e1)) (q (w 0x1c60018873196a 0x153c05382d11b3d 0x10a44d3832f0f2e 0x21ec08282f70d1e) (w 0x18408c80a30202 0x135c038883f146a 0x1bbc4d588f91bea 0x186440287f90eaa)))) (q (q (q (w 0x2c43b88b90b62 0x105c05580150872 0xc43980b310f2 0x21e2038c01d10de) (w 0x21cc43e80ab096a 0x4a051c4170006 0x1a6c0308013958a 0x185c338843910f6)) (q (w 0x1fc4cc850e80c3 0xe041e380610c9a 0x1f9c6fa8aef19a6 0x1fe440089ab11f2) (w 0x16c42b688730c3a 0x6a402b406184b6 0x18443c860f07fa 0x147c12d84d7196a))) (q (q (w 0x16c4038856d0872 0x21cc338800b10ee 0x21ca005c0a30006 0x156443c84bb0076) (w 0xee001801d0016 0x16441387a3062d 0x165c3598d89039e 0x28ac70d8c810ca6)) (q (w 0x65c17b82f50022 0xf94319809504b6 0x16612d819680af 0x165c6c483d71529) (w 0x386c64087670ca6 0xbdc17a80111456 0x18cc04a805700b2 0xf0c644887d0b62)))))) (q (q (q (q (q (w 0x12c1f2851f0d72 0x1443b856d10e6 0x156443c886f10e2 0x96c001801d0016) (w 0x10d41d840038076 0x32bc02a8b81010e 0x54443d40098012 0x2600b8009107e)) (q (w 0x2e02a8067001d 0xc43a800919e5 0x21cc438886f10f2 0x46237855a8013) (w 0x124401f88c718b5 0x24bc40286ef0a2e 0x2d5404187f91356 0x1fec0088803126e))) (q (q (w 0x2ba008c0030c3a 0x72409f8321063e 0x27c05280811d36 0x13c0b5805b001e) (w 0x20fc416887700f6 0x25c419681170022 0x2014377808310ea 0x200c49b87fb125e)) (q (w 0x2443980030c3a 0x2c2004c87110f2 0x21c4008c60f087a 0x27c01040098012) (w 0x5e21484a7021e 0x21cc00180830011 0x21dc27980288013 0x24e200ec64d10de)))) (q (q (q (w 0x12fc12882d1029e 0x13d401c87aa8043 0xa625f8ab116da 0x2fba01cc9511185) (w 0xee3198b4b00be 0x1bd401b802902b1 0xec17a8e1b0e46 0x237c59a8379073e)) (q (w 0x4dc01289d304f2 0x18cc0f1887510ee 0x110c00184bf0072 0x22014c009000a) (w 0x21e200ec005003a 0xe620b8037840e 0x1b44195403b8012 0x236447c8937172e))) (q (q (w 0x1fec3fc88031b5e 0x21d201fccf30ae2 0x12fc01f404f8006 0x13c43c85910c66) (w 0x2f9a01dc03b0012 0x1594064403f80e6 0x20b401f812480ab 0x16c42b28dd10b16)) (q (w 0x12fc0278055065e 0x2401d81cb0886 0xaa40ef8966807f 0xbd441f84bf0042) (w 0x1ea448c83cf05ee 0xc04b84bf04b6 0x12fc2b685b1028a 0x21ec01f800510ee))))) (q (q (q (q (w 0x71a010c03b0012 0x1a7401484430142 0xec01086710c9a 0xa613081e68043) (w 0x84004841700a1 0x21cc01d8021003a 0x7601280408013 0xbdc51a81050dd1)) (q (w 0x135c0748429049e 0x1ec46fa832f008a 0x23342d88517170a 0x1fe447c89ab0ff6) (w 0x15c430d88010fce 0x86004804d0872 0x24010804910ed 0x1a42010c04f10f6))) (q (q (w 0xc2c70d882d0186 0x28d439d86850202 0x2402680e9107e 0x2f643fd892f0eaa) (w 0x21d430d8805084a 0x2d3c43d800304b6 0x8643c80030042 0xb4c01e803310dd)) (q (w 0x1fec41f85b90586 0xb240ad81ab1b5e 0x21d44b88a190c36 0x8400186330012) (w 0x14a4577402190f2 0x1c4c3f384050172 0x23fc37386eb125e 0x1a3c03283e3020a)))) (q (q (q (w 0x11844d3882d0266 0x142441f8a3502de 0x21dc26b80e91586 0x13c0068d0b10de) (w 0x37403b825b0ac6 0x1443d86990176 0xce004843b0c1e 0x5a01dc0110041)) (q (w 0x20fc19782bd02e6 0x299c3a484d703f6 0x164443b85b102ee 0x1401d825b009e) (w 0x8401980090876 0x6e00d802190e2 0x86c0d5801d1615 0x105c00489711432))) (q (q (w 0xc00d864d0042 0x6c05088788037 0xee00d88788067 0xf60048033125a) (w 0xaf43a28a9f172d 0x18b400c81730ac6 0x17e4303809b061e 0x127c012805d082a)) (q (w 0x8ea00cc0090882 0x25543a48a670376 0x1400c8b0b10ee 0xf443d80330076) (w 0xde200cc04f0042 0xd542d5831d08d6 0xce3fb869900c6 0x2424e8b370882)))))))) (q (q (q (q (w 0x24b443c403d8006 0x64004801b007a 0x195c3cd83b8807b 0x54c0df87490152) (w 0x21dc2d885170f72 0x16443198005007f 0x96c01e887b009e 0x6c43c80190042)) (q (w 0x1a6422281c68033 0x6e050800910f6 0x74c1ca809d1379 0xd7c1b38ae91662) (w 0x17d42fc845f1a16 0x5b435c858b0162 0x21d443b8a67065e 0x6c002800909de))) (q (q (w 0x2600180190076 0x244378311107d 0xfa004c0190042 0x2b5c2c8863304b6) (w 0x13c010801910de 0x2601d80050012 0x6e01c80198156 0x8605a8261011d)) (q (w 0x21200dc01b10f1 0x1a4246403992ee 0x2c007840f0966 0xfbc0a48039085e) (w 0x19340068435010e 0x2445988930c26 0x1ec0108aec8017 0x1ad453080091166)))) (q (q (q (w 0x1a845b185e1106e 0x13bc23885650b22 0xbc44988b30c9a 0x13c00d80190016) (w 0xc00485410a3a 0x10ac03780168043 0x196457f8379014a 0x13540b6840b011a)) (q (w 0x22cc010808b0872 0xc1c00480191126 0x150428e800b005e 0xc00480190036) (w 0x127c6e284148017 0x1b440b14017887e 0x16445d78c4d0122 0x1fec46c88cd0112))) (q (q (w 0x200c49b8517118e 0x159c30d87f91356 0x145c01280168043 0x397a00bc02110e6) (w 0xc2401881f11432 0x20fc58589170bb2 0x1d5446688d9002e 0xbc30d88050ff6)) (w 0x193428b85670112 0x24005804f0036 0x5c8790006 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,563016480385065001),(1,229),(2,2040039),(3,139102516093015),(4,127),(5,16643842088),(6,15101255893),(8,16711868456),(9,1153045214162190493),(10,17114497145),(12,991318),(14,15101239453),(17,103366442385556),(18,14295474325),(19,1148541614333001848),(20,70124486727688821234794536),(21,1148554809479798932),(22,224858516987950),(25,626472923923402158253572530361),(26,1148544910317723688),(27,16644751484),(33,123709353345052),(35,70125999554385141145075847),(37,14362312789),(39,100),(41,38085775467803340029165609),(49,12685090965),(52,1466515),(53,1532083),(54,16980091053),(57,9731907624),(58,16980091054),(60,631424684080543680452680196216),(62,563009333559517271),(65,125350835830825),(68,66527433515093),(71,140199410892957),(73,9408979014756534517975),(76,55617155409764653877469276),(80,16711622696),(82,11074052136),(85,8456708182),(86,11611185192),(90,7674624743720103247912),(91,1657384043480211504),(107,67798091969286910460188256379412545582),(118,405366852517576753),(149,140204712845525),(151,17114521721),(168,207266331238429),(171,8560302678874377461800),(187,563006585048473629),(193,1148555360443424943),(216,96218475716648),(233,9799016488),(235,563009333559107613),(237,15385147564608570490916),(242,8560118003803140194344),(244,8560118009300698333224),(248,567488191557648428),(259,14362312825),(267,140204444491995),(278,1531277205459083284),(281,1445785779896647728),(283,9408979025201760682172),(316,986407079945412756),(329,1032507282617245916112880443452),(355,1121531561441165352),(369,140202431127709),(381,17114325164),(417,175938773155984),(440,224306412503116),(474,123709353599123),(705,15638257704),(709,16712015912),(718,1878069770868924493),(719,563005484932898857),(733,9445881522749001294014),(741,123709353599109),(789,1148557009912266936),(811,1612345298024521769),(853,70126183868674899044253736),(908,3320792278522472734724),(938,3547457),(948,1657384043480358929),(950,4095641104608263618604),(967,139103053717710),(1010,33249445004553216239992870),(1011,3481969),(1132,3416445),(1136,563009333223718953),(1140,563009333223563293),(1144,77380587629354832205881492),(1165,1148557009912299708),(1174,1139547610023633080),(1203,3320765255823988736044),(1208,15301812329),(1227,3514709),(1237,3383655),(1257,972894631258988692),(1259,21475328041),(1292,15301845101),(1307,37783433354950489835978772),(1321,126035128867289459990233148),(1328,14631444625),(1343,563009332753801245),(1350,37782916796577930048872468),(1413,16912711741),(1447,136354743525417),(1457,486445940870971409),(1490,272379453477299947438021664809),(1541,1148557009912430780),(1638,175930249388061),(1669,15101280465),(1676,140204444491960),(1689,25233924137),(1693,193520556744781),(1744,1148557009912447198),(1839,208915598770235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x3a00bc00910f9 0x274c2e581d3008e 0x6e01283b504f2 0x298401a80b5011d) (w 0x10fc00d402180e6 0x20b417180208037 0x25c400d88730ed2 0xc2c180151432)) (q (w 0xd0c0ab8a528037 0x21cc21f8a1912e2 0x6c41f8b0b02a2 0x21d443b80370b06) (w 0x20143aa87fb0016 0x4bc30e88010fce 0x5c00a8019000e 0x16743d640078006))) (q (q (w 0x1c43c400b9a76 0x6630582c6800f 0xa200dc0110095 0x2940fc800f0362) (w 0x3e0358069015a 0x7a40d8821103f1 0x3c01186ab03ca 0x284002809900d6)) (q (w 0x28400c8016801f 0x6c00cc86f000e 0x16d4016401b800e 0x3b41b8865b0bbe) (w 0x12f431b87e7102e 0x2a3451b8783132e 0x1cc00780d5045a 0x21c441683e500fa)))) (q (q (q (w 0x1594008858b16c6 0x21d443b8a190016 0x6c00c8471000a 0x21ca007c003000e) (w 0x1c050887d1a32 0x8da003c009001e 0x1a2427582fb00da 0x1a4c31f860b1b42)) (q (w 0x81c00080aa801f 0x24003812f10e6 0x15b400288a28003 0xc0038b4f0ae6) (w 0x600080168023 0x20c446812b113d 0x302a00cc0070006 0xbcc03a830b0466))) (q (q (w 0x96c00885bb0306 0x16bc349860b0c7e 0x23c2007c007001e 0x3c3c7891b00c6) (w 0xdc22186930c56 0x5c00c887b082e 0x397c01680d6801f 0x236414987e70cae)) (q (w 0x1d2c3a687511356 0x1c28b825b0022 0x8c411587e48033 0xc2c15582d303e2) (w 0xde41cf801913ae 0x9413c89d30a2e 0x14221883f10ee 0x286443c81d700fa))))) (q (q (q (q (w 0x96c008808310ea 0x1c004800f0002 0xda000c8730006 0xcc496400d801a) (w 0x10fc006887b093a 0x10a006c0010006 0x34cc4028755199a 0x1c62007c009000e)) (q (w 0x76c3f3801f016e 0x12043a6875114a6 0xb544748ccd08da 0x9c2c880251096) (w 0x4400788b3114a 0x1c000800d04b6 0x213a007c0090006 0x22a44578177003a))) (q (q (w 0x4600180070012 0x1c43a817710ed 0x9400cc83f0006 0x3c00280110056) (w 0x21bc001800d0002 0x2aa006c3fb0003 0x22cc45485750112 0xc00380010012)) (q (w 0x3400a8878801f 0x20c439400d801e 0x3e20b80070006 0x24c43d80790031) (w 0x135421d8617000a 0xc0068017001e 0x1c0018082801f 0x259c3b68ba48023)))) (q (q (w 0x238403e83c90586 0x2864029825b0016 0x11c42cf85170ad2 0xc0048001000e) (w 0x4007804b0022 0x1443b804f10e6 0x4c41f4005801a 0x85c6858a1914fe)) (q (w 0x12c22280170d2e 0x4002800d001e 0x3000e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h27 h28 h32 h44 h56 h58 h59 h64 h79 h91 h100 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2753182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z284,Z4115,Z284,Z284⟩,Z1305,Z2349,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z508 u76 76),(R u32 Z1608 32),Z2470,Z3495⟩,⟨Z901,(R u37 Z1908 37),Z2682,Z3710⟩⟩,⟨⟨⟨Z61,Z3883,Z61,Z61⟩,Z1128,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z372,Z4140,Z372,Z372⟩,(R Z1340 u122 122),Z2369,(R (R Z3316 u96 96) u120 120)⟩,⟨(R (R Z639 u5 5) u15 15),(R u100 Z1751 100),Z2547,Z3524⟩,⟨(R Z934 u81 81),(R u37 Z1959 37),(R Z2778 u53 53),Z3749⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2261,(R u121 Z3137 121)⟩,⟨Z429,(R u32 Z1503 32),Z2390,Z3340⟩,⟨Z709,(R u100 Z1799 100),Z2594,Z3608⟩,⟨Z992,(R u101 Z1998 101),(R Z2832 u53 53),Z3778⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4034 u27 27) u91 91),(R u12 Z152 12),(R u12 Z152 12)⟩,Z1214,Z2329,Z3188⟩,⟨(R u12 Z472 12),Z1532,(R u79 Z2421 79),Z3428⟩,⟨(R u79 Z772 79),(R u100 Z1866 100),Z2646,Z3641⟩,⟨Z1035,(R u100 Z2055 100),(R (R u56 Z2883 56) u64 64),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1084 21),Z2148,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z290,Z4122,Z290,Z290⟩,(R (R Z1314 u28 28) u58 58),Z2353,Z3259⟩,⟨(R u12 Z521 12),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2482,Z3505⟩,⟨(R Z906 u17 17),(R u37 Z1913 37),(R u100 Z2689 100),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z2218,(R Z3100 u122 122)⟩,⟨⟨(R Z379 u16 16),Z4147,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2373,Z3321⟩,⟨(R u79 Z647 79),Z1755,Z2560,Z3557⟩,⟨Z946,(R u37 Z1970 37),Z2799,Z3757⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1187 32),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨(R u65 Z441 65),Z1510,(R Z2406 u15 15),Z3357⟩,⟨Z719,Z1810,(R Z2615 u59 59),Z3613⟩,⟨(R Z1010 u28 28),(R u56 Z2019 56),Z2852,Z3784⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,Z1235,Z2335,(R Z3206 u122 122)⟩,⟨Z478,Z1544,(R u79 Z2427 79),Z3434⟩,⟨(R u79 Z776 79),(R u100 Z1870 100),Z2651,Z3651⟩,⟨Z1041,(R u57 Z2074 57),(R u57 Z2924 57),Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u85 Z1104 85),(R Z2167 u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1322,Z2358,Z3263⟩,⟨(R (R Z562 u76 76) u91 91),Z1729,Z2486,Z3510⟩,⟨Z923,(R u101 Z1936 101),(R u56 Z2764 56),Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z2222,Z3105⟩,⟨⟨Z403,Z4165,Z403,Z403⟩,(R u21 Z1456 21),Z2377,Z3326⟩,⟨(R u79 Z656 79),Z1782,(R Z2567 u58 58),Z3564⟩,⟨Z968,(R u37 Z1974 37),(R u56 Z2811 56),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4018 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1193 32),(R u37 Z2290 37),Z3178⟩,⟨(R u65 Z450 65),(R u32 Z1514 32),(R u79 Z2412 79),Z3380⟩,⟨Z723,(R u100 Z1846 100),Z2630,Z3617⟩,⟨(R Z1015 u28 28),Z2026,(R u56 Z2862 56),Z3791⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4055 u27 27) u91 91),(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1256 u17 17) u27 27),Z2341,Z3211⟩,⟨Z492,(R Z1550 u96 96),Z2437,Z3441⟩,⟨Z818,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2658 56),Z3666⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),(R u57 Z2928 57),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),Z2181,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4133,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1336 u122 122),Z2365,Z3302⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z1734 u33 33) u36 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3517⟩,⟨Z927,(R u101 Z1940 101),(R u56 Z2768 56),Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u100 Z2254 100),(R u57 Z3117 57)⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2383,Z3333⟩,⟨(R Z692 u16 16),(R (R Z1788 u33 33) u36 36),(R Z2589 u122 122),Z3570⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1988 101),(R u56 Z2815 56),Z3773⟩⟩,⟨⟨⟨Z139,Z4026,Z139,Z139⟩,(R u32 Z1199 32),(R u101 Z2310 101),(R Z3183 u58 58)⟩,⟨(R u12 Z462 12),Z1518,Z2416,Z3399⟩,⟨(R u79 Z757 79),(R u100 Z1854 100),Z2642,Z3632⟩,⟨Z1024,(R u100 Z2042 100),(R u56 Z2871 56),Z3816⟩⟩,⟨⟨⟨Z262,(R (R Z4062 u27 27) u91 91),Z262,Z262⟩,(R (R Z1282 u81 81) u91 91),Z2345,Z3231⟩,⟨Z504,(R (R Z1579 u15 15) u27 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3458⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2675,Z3694⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2109 121),(R u121 Z2937 121),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z285,Z4116,Z285,Z285⟩,(R (R Z1310 u28 28) u58 58),Z2350,Z3240⟩,⟨(R Z511 u76 76),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2471,Z3496⟩,⟨Z902,(R u37 Z1910 37),(R u100 Z2683 100),Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3096⟩,⟨⟨(R Z374 u16 16),Z4141,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1435,Z2370,Z3317⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1752 100),Z2548,Z3525⟩,⟨Z936,(R u37 Z1960 37),Z2796,Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u100 Z2263 100),(R u121 Z3138 121)⟩,⟨(R u65 Z434 65),(R u32 Z1504 32),Z2394,Z3341⟩,⟨Z710,(R u100 Z1800 100),Z2606,Z3610⟩,⟨Z995,(R u101 Z2000 101),Z2849,Z3780⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4040,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1220,Z2330,Z3198⟩,⟨(R u12 Z473 12),Z1533,(R u79 Z2424 79),Z3430⟩,⟨(R u79 Z773 79),(R u100 Z1867 100),Z2647,Z3644⟩,⟨Z1038,Z2064,(R (R u56 Z2884 56) u64 64),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3871,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),Z2161,(R u121 Z3026 121)⟩,⟨⟨Z291,Z4123,Z291,Z291⟩,Z1315,Z2354,Z3260⟩,⟨(R (R Z538 u15 15) u27 27),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2483,Z3506⟩,⟨(R Z908 u17 17),(R u101 Z1932 101),(R u100 Z2693 100),Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z2219,(R Z3101 u122 122)⟩,⟨⟨Z400,Z4151,Z400,Z400⟩,(R u21 Z1449 21),Z2374,Z3322⟩,⟨(R u79 Z648 79),Z1758,(R Z2562 u58 58),Z3560⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1971 37),(R (R Z2802 u117 117) u120 120),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1189 56),(R u37 Z2281 37),(R Z3155 u117 117)⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),(R Z2408 u15 15),Z3372⟩,⟨Z720,Z1811,(R Z2616 u59 59),Z3614⟩,⟨(R Z1011 u28 28),Z2020,(R (R Z2853 u117 117) u120 120),Z3786⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4048,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1242 57),Z2336,(R Z3207 u122 122)⟩,⟨Z479,Z1545,(R u79 Z2428 79),Z3436⟩,⟨(R u79 Z805 79),(R u37 Z1873 37),(R u56 Z2652 56),Z3661⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R u57 Z2925 57),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1105 85),(R Z2168 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,Z1325,Z2359,Z3291⟩,⟨(R u12 Z567 12),Z1731,Z2487,Z3512⟩,⟨Z924,(R u101 Z1937 101),(R u56 Z2765 56),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,Z2250,(R u57 Z3106 57)⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,(R u21 Z1458 21),Z2379,Z3327⟩,⟨(R u79 Z657 79),Z1783,Z2579,Z3566⟩,⟨Z969,(R u101 Z1985 101),(R u56 Z2812 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1195 56),(R u37 Z2291 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z455,(R u32 Z1515 32),Z2413,Z3384⟩,⟨(R u79 Z751 79),(R u100 Z1847 100),Z2636,Z3618⟩,⟨Z1017,(R u56 Z2027 56),(R u56 Z2863 56),Z3792⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4056 u27 27) u91 91),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1268 121),Z2342,Z3225⟩,⟨Z495,Z1553,(R (R Z2456 u44 44) u64 64),Z3445⟩,⟨Z883,(R u101 Z1889 101),(R u56 Z2660 56),Z3668⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),Z2188,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1337 u122 122),Z2366,(R (R Z3312 u96 96) u120 120)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z1735 u33 33) u36 36),(R u121 Z2516 121),Z3519⟩,⟨Z929,(R u101 Z1941 101),(R u56 Z2769 56),Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2255,(R u57 Z3118 57)⟩,⟨(R u1 Z417 1),Z1496,Z2385,Z3337⟩,⟨(R Z694 u16 16),(R u100 Z1796 100),(R Z2591 u122 122),Z3598⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1995 101),(R u56 Z2816 56),Z3774⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2316 101),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u12 Z463 12),Z1519,(R u79 Z2417 79),Z3410⟩,⟨(R u79 Z763 79),(R u100 Z1857 100),Z2643,Z3633⟩,⟨Z1029,(R u100 Z2044 100),(R u56 Z2878 56),Z3817⟩⟩,⟨⟨⟨Z264,(R (R Z4063 u27 27) u91 91),Z264,Z264⟩,Z1288,Z2346,(R (R Z3232 u59 59) u64 64)⟩,⟨Z505,(R u79 Z1595 79),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3488⟩,⟨Z898,Z1905,(R u100 Z2676 100),Z3696⟩,⟨Z1076,Z2117,(R u121 Z2938 121),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1082 21),(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z287,Z4117,Z287,Z287⟩,(R (R Z1311 u28 28) u58 58),Z2351,Z3245⟩,⟨Z512,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2475,Z3500⟩,⟨Z903,(R u37 Z1911 37),(R u100 Z2687 100),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2201,Z3097⟩,⟨⟨(R Z375 u16 16),Z4145,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2371,Z3318⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1753 100),Z2551,Z3530⟩,⟨Z942,(R u37 Z1961 37),Z2797,Z3753⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u100 Z2266 100),(R u121 Z3143 121)⟩,⟨(R u65 Z437 65),Z1506,Z2399,Z3351⟩,⟨Z715,(R u100 Z1801 100),Z2610,Z3611⟩,⟨Z1001,Z2009,Z2850,Z3782⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4041,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1230 u96 96) u120 120),Z2332,Z3199⟩,⟨(R u12 Z474 12),Z1536,Z2425,Z3432⟩,⟨(R u79 Z774 79),(R u100 Z1868 100),(R u56 Z2648 56),Z3645⟩,⟨Z1039,(R u57 Z2067 57),(R (R u56 Z2885 56) u64 64),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1102,(R Z2164 u122 122),(R u121 Z3027 121)⟩,⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1316,Z2355,Z3261⟩,⟨(R u79 Z551 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2484,Z3508⟩,⟨Z920,(R u101 Z1933 101),(R Z2695 u120 120),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3902 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),Z2220,(R Z3102 u122 122)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,(R u21 Z1452 21),Z2375,Z3323⟩,⟨Z650,(R Z1763 u97 97),(R Z2563 u58 58),Z3561⟩,⟨(R (R Z960 u17 17) u27 27),(R u37 Z1972 37),(R (R Z2803 u117 117) u120 120),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1190 32),(R u37 Z2284 37),Z3158⟩,⟨(R u65 Z446 65),(R u32 Z1512 32),Z2409,Z3375⟩,⟨Z721,(R Z1817 u97 97),(R Z2618 u59 59),Z3615⟩,⟨(R Z1013 u28 28),(R u56 Z2021 56),(R (R Z2855 u117 117) u120 120),Z3787⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4049,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1245 57),Z2339,(R Z3209 u122 122)⟩,⟨Z484,Z1546,Z2429,Z3437⟩,⟨(R u79 Z807 79),(R u37 Z1875 37),(R u56 Z2654 56),Z3663⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R u57 Z2926 57),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z334 79),Z4131,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1326,Z2361,Z3293⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1732,Z2488,Z3514⟩,⟨Z925,(R u101 Z1938 101),(R u56 Z2766 56),Z3733⟩⟩,⟨⟨⟨Z87,Z3911,Z87,Z87⟩,(R u85 Z1156 85),(R u100 Z2251 100),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,(R u21 Z1461 21),Z2380,Z3328⟩,⟨(R u79 Z660 79),Z1785,Z2586,Z3568⟩,⟨Z972,(R u101 Z1986 101),(R u56 Z2813 56),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1196 32),Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨Z459,(R u32 Z1516 32),Z2414,Z3394⟩,⟨(R u79 Z753 79),(R u100 Z1848 100),Z2639,Z3619⟩,⟨Z1020,(R u56 Z2031 56),(R u56 Z2866 56),Z3810⟩⟩,⟨⟨⟨Z247,(R (R Z4057 u27 27) u91 91),Z247,Z247⟩,(R u121 Z1271 121),Z2343,Z3226⟩,⟨Z502,(R u32 Z1557 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3447⟩,⟨Z894,(R u101 Z1891 101),Z2662,Z3670⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R u121 Z2935 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4138,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1338 u122 122),Z2367,(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u100 Z1749 100),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3521⟩,⟨(R Z930 u81 81),Z1957,Z2770,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u100 Z2257 100),(R Z3129 u53 53)⟩,⟨(R u1 Z420 1),Z1500,Z2387,Z3338⟩,⟨(R Z695 u16 16),(R u100 Z1797 100),(R Z2592 u122 122),Z3602⟩,⟨Z989,(R u101 Z1996 101),Z2823,Z3775⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4031,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u56 Z1201 56),(R u101 Z2317 101),Z3186⟩,⟨(R u12 Z470 12),Z1520,(R u79 Z2418 79),Z3417⟩,⟨(R u79 Z767 79),(R u100 Z1859 100),Z2644,Z3635⟩,⟨Z1030,(R u100 Z2048 100),(R (R u56 Z2880 56) u64 64),Z3820⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4064 u27 27) u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1293,Z2347,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z506 u76 76),(R u79 Z1599 79),Z2464,Z3489⟩,⟨Z899,(R u37 Z1906 37),Z2677,Z3707⟩,⟨(R u21 Z1077 21),Z2135,(R u121 Z2939 121),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3866,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1083 21),(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z288,Z4121,Z288,Z288⟩,(R (R Z1312 u28 28) u58 58),Z2352,Z3258⟩,⟨(R u12 Z516 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2477,Z3501⟩,⟨(R Z904 u17 17),(R u37 Z1912 37),Z2688,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2217,(R Z3099 u122 122)⟩,⟨⟨(R Z378 u16 16),Z4146,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),Z2372,Z3319⟩,⟨(R u79 Z645 79),(R u100 Z1754 100),Z2557,Z3543⟩,⟨Z943,(R u37 Z1969 37),Z2798,Z3756⟩⟩,⟨⟨⟨Z113,Z3953,Z113,Z113⟩,Z1182,Z2276,(R u121 Z3144 121)⟩,⟨(R u65 Z440 65),Z1507,(R Z2404 u15 15),Z3352⟩,⟨Z718,Z1808,Z2613,Z3612⟩,⟨Z1008,Z2011,Z2851,Z3783⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4042,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1232 u96 96) u120 120),Z2333,(R Z3205 u122 122)⟩,⟨(R u12 Z475 12),Z1543,(R u79 Z2426 79),Z3433⟩,⟨(R u79 Z775 79),(R u100 Z1869 100),Z2649,Z3649⟩,⟨Z1040,(R u57 Z2070 57),(R u57 Z2923 57),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3874,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1103 85),(R Z2166 u122 122),(R u121 Z3028 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4125,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1317,Z2356,Z3262⟩,⟨(R u79 Z556 79),Z1712,Z2485,Z3509⟩,⟨Z922,(R u101 Z1934 101),Z2753,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),Z2221,(R Z3104 u122 122)⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R u21 Z1455 21),Z2376,Z3325⟩,⟨Z651,Z1765,(R Z2565 u58 58),Z3563⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1973 37),Z2806,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2287 37),Z3168⟩,⟨(R u65 Z447 65),(R u32 Z1513 32),Z2411,Z3378⟩,⟨Z722,(R u100 Z1845 100),(R Z2619 u59 59),Z3616⟩,⟨(R Z1014 u28 28),(R u56 Z2025 56),(R (R Z2856 u117 117) u120 120),Z3789⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4054 u27 27) u91 91),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1254 57),Z2340,(R Z3210 u122 122)⟩,⟨Z491,(R Z1547 u96 96),Z2435,Z3439⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),Z2656,Z3665⟩,⟨(R u21 Z1050 21),(R u121 Z2093 121),(R u57 Z2927 57),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),Z2170,Z3052⟩,⟨⟨(R u79 Z335 79),Z4132,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1328,Z2362,Z3296⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z1733 u33 33) u36 36),(R u57 Z2490 57),Z3515⟩,⟨Z926,(R u101 Z1939 101),(R u56 Z2767 56),Z3735⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,(R u85 Z1158 85),Z2252,(R u57 Z3112 57)⟩,⟨Z406,(R u85 Z1475 85),Z2382,Z3331⟩,⟨Z671,(R (R Z1787 u33 33) u36 36),(R Z2588 u122 122),Z3569⟩,⟨Z981,(R u101 Z1987 101),(R u56 Z2814 56),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u12 Z460 12),Z1517,(R u79 Z2415 79),Z3395⟩,⟨(R u79 Z756 79),(R u100 Z1850 100),Z2641,Z3620⟩,⟨Z1023,(R Z2033 u36 36),(R u56 Z2869 56),Z3814⟩⟩,⟨⟨⟨Z258,(R (R Z4058 u27 27) u91 91),Z258,Z258⟩,(R u121 Z1280 121),Z2344,Z3227⟩,⟨Z503,(R u32 Z1562 32),(R (R Z2459 u16 16) u64 64),Z3456⟩,⟨Z896,(R u101 Z1895 101),(R u56 Z2665 56),Z3690⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R u121 Z2936 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R Z1339 u122 122),Z2368,(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u100 Z1750 100),Z2541,Z3522⟩,⟨(R Z932 u81 81),Z1958,Z2771,Z3747⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3945 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),(R u100 Z2260 100),(R u121 Z3132 121)⟩,⟨(R u1 Z421 1),(R u32 Z1501 32),Z2388,Z3339⟩,⟨(R Z697 u16 16),(R u100 Z1798 100),(R Z2593 u122 122),Z3604⟩,⟨Z990,(R u101 Z1997 101),Z2824,Z3776⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4033,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u56 (R u32 Z1202 32) 56),Z2325,Z3187⟩,⟨(R u12 Z471 12),Z1525,Z2420,Z3427⟩,⟨(R u79 Z771 79),(R u100 Z1865 100),Z2645,Z3639⟩,⟨Z1033,(R u100 Z2050 100),(R (R u56 Z2881 56) u64 64),Z3823⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4114,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1296,Z2348,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z507 u76 76),(R (R Z1601 u91 91) u96 96),Z2469,Z3491⟩,⟨Z900,(R u37 Z1907 37),(R u100 Z2681 100),Z3708⟩,⟨(R u21 Z1078 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2940 121),Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
