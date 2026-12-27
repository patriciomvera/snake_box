import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s1885730 : Store4 := (node (node (node (node (node (lf 57349) (lf 1695823) (lf 68727732019293) (lf 57349)) (node (lf 990895282853150860) (lf 9076798002144061571222) (lf 3277077) (lf 990895282853150860)) (node (lf 35737416572945) (lf 17114603743) (lf 3162451) (lf 35737416572945)) (node (lf 1581247) (lf 1957999) (lf 126456722931776) (lf 1581247))) (node (node (lf 2582715319200744800263) (lf 8781650092566125265038) (lf 69827243532351) (lf 2582715319200744800263)) (node (lf 29139809902597) (lf 8255152219) (lf 3309863) (lf 29139809902597)) (node (lf 29140413874196) (lf 9445746397716005126304) (lf 3309933) (lf 29140413874196)) (node (lf 9445602264933595545760) (lf 1007667) (lf 139653278580836) (lf 9445602264933595545760))) (node (node (lf 1543675923) (lf 5839167571) (lf 141304359002305) (lf 1543675923)) (node (lf 26940786647049) (lf 139103322218715) (lf 3277107) (lf 26940786647049)) (node (lf 16711688377) (lf 16376496357) (lf 139647641436176) (lf 16711688377)) (node (lf 1468229558850871302) (lf 16980549861) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 14228553877) (lf 50583239688212) (lf 3187075) (lf 14228553877)) (node (lf 4094009381) (lf 53332690001999) (lf 3342661) (lf 4094009381)) (node (lf 35738221977645) (lf 135255904018630) (lf 123156577386536) (lf 35738221977645)) (node (lf 745551) (lf 2039929) (lf 745551) (lf 745551)))) (node (node (node (lf 4630585349) (lf 6375989319) (lf 68727664902236) (lf 4630585349)) (node (lf 6509830161) (lf 136903762043093) (lf 3326231) (lf 6509830161)) (node (lf 11879653521) (lf 140202699579599) (lf 3293533) (lf 11879653521)) (node (lf 1581121) (lf 1648386740299874350) (lf 117661971955796) (lf 1581121))) (node (node (lf 2751537157) (lf 1513254010252525584) (lf 69827176415294) (lf 2751537157)) (node (lf 55528894275589) (lf 9224371956933029675162) (lf 3244331) (lf 55528894275589)) (node (lf 1098981675520925844) (lf 194620404039779) (lf 3244399) (lf 1098981675520925844)) (node (lf 1613893) (lf 67076786634802) (lf 139654620758136) (lf 1613893))) (node (node (lf 3422740499) (lf 5839151123) (lf 141304358772929) (lf 3422740499)) (node (lf 468400752277356552) (lf 123709890928845) (lf 3244349) (lf 468400752277356552)) (node (lf 136901614280873) (lf 1892455) (lf 1736788) (lf 136901614280873)) (node (lf 126458200178887) (lf 16443547829) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 1252047976952643590) (lf 9003002018649834406036) (lf 3260675) (lf 1252047976952643590)) (node (lf 3288719399) (lf 69825364418639) (lf 3342663) (lf 3288719399)) (node (lf 11658630518499585720364) (lf 66527500754985) (lf 139649252048936) (lf 11658630518499585720364)) (node (lf 14631420108) (lf 1153058410315055288) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 2508919334607006007301) (lf 7449731087) (lf 68726725247036) (lf 2508919334607006007301)) (node (lf 1581217) (lf 15101272277) (lf 3227941) (lf 1581217)) (node (lf 3557187603) (lf 53332690051153) (lf 3277151) (lf 3557187603)) (node (lf 35738221944865) (lf 139654017630414) (lf 125359358771296) (lf 35738221944865))) (node (node (lf 11275468937) (lf 15101206735) (lf 9445881521099734106302) (lf 11275468937)) (node (lf 56628003282983) (lf 68725718605909) (lf 3178801) (lf 56628003282983)) (node (lf 16510337208) (lf 55531981545509) (lf 3252619) (lf 16510337208)) (node (lf 1459221259950268420) (lf 2056439) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 5704425491) (lf 14698602707) (lf 17249050849) (lf 5704425491)) (node (lf 101166882300040) (lf 15101305037) (lf 3277119) (lf 101166882300040)) (node (lf 8254890043) (lf 56631493189671) (lf 1884262) (lf 8254890043)) (node (lf 118761216065732) (lf 16712130775) (lf 118761216065732) (lf 118761216065732))) (node (node (lf 2214780937) (lf 1761367) (lf 3350935) (lf 2214780937)) (node (lf 7449468967) (lf 123710025195735) (lf 3260747) (lf 7449468967)) (node (lf 139101174472885) (lf 68726792429613) (lf 126455917625396) (lf 139101174472885)) (node (lf 7315529805) (lf 8389615707) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 1543626759) (lf 16040714439) (lf 9445872513899808129212) (lf 1543626759)) (node (lf 15101075617) (lf 1117015867454570708) (lf 3162407) (lf 15101075617)) (node (lf 33538661834789) (lf 53332622835744) (lf 3309923) (lf 33538661834789)) (node (lf 35738289045536) (lf 140753461969072) (lf 139653010145376) (lf 35738289045536))) (node (node (lf 44533509398541) (lf 15101206673) (lf 9408965512754617893054) (lf 44533509398541)) (node (lf 1384489) (lf 68725718556749) (lf 3326257) (lf 1384489)) (node (lf 12953526453) (lf 486445941139456036) (lf 98965710602256) (lf 12953526453)) (node (lf 125358554316997) (lf 16980582645) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 5704687637) (lf 51132995510293) (lf 17249018049) (lf 5704687637)) (node (lf 163831125229612) (lf 16980353229) (lf 3195205) (lf 163831125229612)) (node (lf 1548349) (lf 468430992672604198) (lf 98967321215016) (lf 1548349)) (node (lf 118761216065672) (lf 2089207) (lf 118761216065672) (lf 118761216065672))) (node (node (lf 2147663880) (lf 47834259308566) (lf 3260685) (lf 2147663880)) (node (lf 26941189333009) (lf 140202833862871) (lf 3211601) (lf 26941189333009)) (node (lf 69823350956091) (lf 16980484325) (lf 116561118134336) (lf 69823350956091)) (node (lf 6241755149) (lf 17114833147) (lf 6241755149) (lf 6241755149))))) (node (node (node (node (lf 155653) (lf 5436465223) (lf 68727732019261) (lf 155653)) (node (lf 999903581619536014) (lf 9076798002144061472918) (lf 3227927) (lf 999903581619536014)) (node (lf 11215841098488869093392) (lf 140202699612375) (lf 3178845) (lf 11215841098488869093392)) (node (lf 17114341567) (lf 69826438291535) (lf 136352327729216) (lf 17114341567))) (node (node (lf 1122313) (lf 1712209) (lf 69826438225983) (lf 1122313)) (node (lf 55528894308389) (lf 6376087635) (lf 3326247) (lf 55528894308389)) (node (lf 32988905898004) (lf 9445746397715736690848) (lf 3342701) (lf 32988905898004)) (node (lf 9445602264933595480224) (lf 811091) (lf 136354877866086) (lf 9445602264933595480224))) (node (node (lf 3422724115) (lf 6107603027) (lf 17249067257) (lf 3422724115)) (node (lf 468400752277372964) (lf 15101305051) (lf 3309875) (lf 468400752277372964)) (node (lf 16711622825) (lf 15839568068) (lf 1376296) (lf 16711622825)) (node (lf 14430101703) (lf 16980549845) (lf 14430101703) (lf 14430101703))) (node (node (lf 1237015) (lf 134705007206597) (lf 3195139) (lf 1237015)) (node (lf 7315234853) (lf 69825498701911) (lf 3211591) (lf 7315234853)) (node (lf 68723839311925) (lf 135255904018630) (lf 125355600674856) (lf 68723839311925)) (node (lf 181425459019852) (lf 1153058410315284696) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 4630618117) (lf 7449731143) (lf 68727664902204) (lf 4630618117)) (node (lf 6510092321) (lf 15101272279) (lf 3162395) (lf 6510092321)) (node (lf 12953460881) (lf 17114587351) (lf 3342685) (lf 12953460881)) (node (lf 35738356260913) (lf 17114718439) (lf 125358553464916) (lf 35738356260913))) (node (node (lf 2751602697) (lf 15101206735) (lf 69826371108926) (lf 2751602697)) (node (lf 10773132750418941878276) (lf 1810525) (lf 3260715) (lf 10773132750418941878276)) (node (lf 134152768102548) (lf 1876069) (lf 3285391) (lf 134152768102548)) (node (lf 55531042086981) (lf 2023669) (lf 139654889193596) (lf 55531042086981))) (node (node (lf 5570224147) (lf 12470404365078758055954) (lf 17249050873) (lf 5570224147)) (node (lf 12349472937) (lf 139103322218709) (lf 3277117) (lf 12349472937)) (node (lf 1116998273120764072) (lf 61029942616135) (lf 1753174) (lf 1116998273120764072)) (node (lf 14027382981) (lf 16443416757) (lf 14027382981) (lf 14027382981))) (node (node (lf 1761431) (lf 9002984002601856041108) (lf 3293443) (lf 1761431)) (node (lf 4228259887) (lf 12913153249393756520526) (lf 3162443) (lf 4228259887)) (node (lf 11658900736126696767532) (lf 66527500738601) (lf 105565196386356) (lf 11658900736126696767532)) (node (lf 1679437) (lf 1153058410180837560) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1543577607) (lf 4058707078566841466894) (lf 9445872513900345131228) (lf 1543577607)) (node (lf 1843361) (lf 136904298930389) (lf 3260709) (lf 1843361)) (node (lf 3959840787) (lf 53332690051105) (lf 3318163) (lf 3959840787)) (node (lf 292768064666468384) (lf 140753462198480) (lf 126458870415456) (lf 292768064666468384))) (node (node (lf 1207006484530044932) (lf 15101206733) (lf 9445881521099733975230) (lf 1207006484530044932)) (node (lf 56627600613383) (lf 53332555767885) (lf 3211569) (lf 56627600613383)) (node (lf 135252682408086) (lf 59930430971973) (lf 3187075) (lf 135252682408086)) (node (lf 14295867589) (lf 2023635) (lf 14295867589) (lf 14295867589))) (node (node (lf 46732801122323) (lf 1744981) (lf 17249050817) (lf 46732801122323)) (node (lf 385069) (lf 16980386013) (lf 3326271) (lf 385069)) (node (lf 4228341811) (lf 61029808136231) (lf 2031736) (lf 4228341811)) (node (lf 972891882010476680) (lf 2040055) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 2214764553) (lf 52232641372183) (lf 3178761) (lf 2214764553)) (node (lf 7449600047) (lf 140202833862875) (lf 3293515) (lf 7449600047)) (node (lf 16980123837) (lf 1639378441399468108) (lf 136351522422836) (lf 16980123837)) (node (lf 6241755205) (lf 8389615675) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 2617434119) (lf 13893165199) (lf 9445872510601273245884) (lf 2617434119)) (node (lf 15100813457) (lf 1794139) (lf 3211559) (lf 15100813457)) (node (lf 33538661720085) (lf 53332488618016) (lf 3178861) (lf 33538661720085)) (node (lf 35738154827808) (lf 140753327751344) (lf 126459138850916) (lf 35738154827808))) (node (node (lf 2951623176328392572936) (lf 1712273) (lf 141304359002361) (lf 2951623176328392572936)) (node (lf 26940786663461) (lf 12839492374438441861196) (lf 3162419) (lf 26940786663461)) (node (lf 12416622761) (lf 468429893160960036) (lf 105562780467216) (lf 12416622761)) (node (lf 1630279) (lf 16712114405) (lf 1630279) (lf 1630279))) (node (node (lf 46732801122309) (lf 50583239802948) (lf 17248821441) (lf 46732801122309)) (node (lf 3288703013) (lf 1826911) (lf 3227973) (lf 3288703013)) (node (lf 35738222026805) (lf 135255904018630) (lf 105564391079976) (lf 35738222026805)) (node (lf 118761216049288) (lf 16577781975) (lf 118761216049288) (lf 118761216049288))) (node (node (lf 2147647496) (lf 51682885550102) (lf 3178773) (lf 2147647496)) (node (lf 35737416605737) (lf 15101321431) (lf 3244369) (lf 35737416605737)) (node (lf 69823350956079) (lf 15906676941) (lf 117660629778496) (lf 69823350956079)) (node (lf 14832738501) (lf 16980599003) (lf 14832738501) (lf 14832738501))))) (node (node (node (node (lf 155655) (lf 6376005711) (lf 68727731888189) (lf 155655)) (node (lf 1318945) (lf 123709622509781) (lf 3277079) (lf 1318945)) (node (lf 11215908654132681342992) (lf 14967070935) (lf 3195229) (lf 11215908654132681342992)) (node (lf 17114341567) (lf 69826438291503) (lf 138551351017536) (lf 17114341567))) (node (node (lf 2751537159) (lf 53331750412305) (lf 69827176546398) (lf 2751537159)) (node (lf 55528088969221) (lf 8255168603) (lf 3162411) (lf 55528088969221)) (node (lf 103366442524820) (lf 9445746396616225063072) (lf 3162479) (lf 103366442524820)) (node (lf 9445602264933327044768) (lf 811059) (lf 138553901154406) (lf 9445602264933327044768))) (node (node (lf 5570207763) (lf 5704933395) (lf 17249067233) (lf 5570207763)) (node (lf 468396903785332744) (lf 14832853205) (lf 3326259) (lf 468396903785332744)) (node (lf 106115288703145) (lf 16376438980) (lf 1474612) (lf 106115288703145)) (node (lf 15503843527) (lf 16980549813) (lf 15503843527) (lf 15503843527))) (node (node (lf 5838659603) (lf 9003002018649834406084) (lf 3227907) (lf 5838659603)) (node (lf 7315365933) (lf 69825498701903) (lf 3227975) (lf 7315365933)) (node (lf 68723839311917) (lf 66527500755045) (lf 126455112319016) (lf 68723839311917)) (node (lf 1695949) (lf 1153058410315284664) (lf 1695949) (lf 1695949)))) (node (node (node (lf 4630683653) (lf 5302181903) (lf 68727664771132) (lf 4630683653)) (node (lf 53330676293649) (lf 136904298930391) (lf 3326235) (lf 53330676293649)) (node (lf 105564995911824) (lf 17114587343) (lf 3162463) (lf 105564995911824)) (node (lf 35738356260897) (lf 16040911055) (lf 138552693194836) (lf 35738356260897))) (node (node (lf 9740061023700435124228) (lf 1712335) (lf 572024230268092478) (lf 9740061023700435124228)) (node (lf 10773348923201055662084) (lf 53332555817045) (lf 3309867) (lf 10773348923201055662084)) (node (lf 134153036538004) (lf 59930162520133) (lf 3309935) (lf 134153036538004)) (node (lf 55531042021381) (lf 2056437) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1220629) (lf 14430150867) (lf 141304224751841) (lf 1220629)) (node (lf 11812544648) (lf 15101305045) (lf 3309885) (lf 11812544648)) (node (lf 4228358203) (lf 61029808365639) (lf 1835104) (lf 4228358203)) (node (lf 14564253833) (lf 17114800375) (lf 14564253833) (lf 14564253833))) (node (node (lf 2214780949) (lf 9003002017000365523092) (lf 3318163) (lf 2214780949)) (node (lf 7449485359) (lf 12913288357932669026382) (lf 3195211) (lf 7449485359)) (node (lf 11658900734477227950124) (lf 1941613) (lf 123157382692916) (lf 11658900734477227950124)) (node (lf 5436448837) (lf 2056315) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 2617319431) (lf 16040730831) (lf 9445872513900345131196) (lf 2617319431)) (node (lf 12953329809) (lf 16711885013) (lf 3309861) (lf 12953329809)) (node (lf 1378133375302656018) (lf 53332622934096) (lf 3342687) (lf 1378133375302656018)) (node (lf 35738289143856) (lf 140753462198448) (lf 136354475212896) (lf 35738289143856))) (node (node (lf 13892722831) (lf 1712333) (lf 9445881521099197104318) (lf 13892722831)) (node (lf 1324083581899038726) (lf 68725987057749) (lf 3260721) (lf 1324083581899038726)) (node (lf 16510288022) (lf 59930162274341) (lf 3219847) (lf 16510288022)) (node (lf 15369609413) (lf 2056403) (lf 15369609413) (lf 15369609413))) (node (node (lf 3556941829) (lf 51132995625029) (lf 141304224555201) (lf 3556941829)) (node (lf 483373) (lf 139103053717709) (lf 3350935) (lf 483373)) (node (lf 3959840795) (lf 495453140528414790) (lf 2064508) (lf 3959840795)) (node (lf 114362498449544) (lf 17114783975) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 2147663892) (lf 51682885648454) (lf 3326217) (lf 2147663892)) (node (lf 1450033) (lf 15101321435) (lf 3342667) (lf 1450033)) (node (lf 16980091061) (lf 1639370194458083372) (lf 138550545711156) (lf 16980091061)) (node (lf 7315497029) (lf 8523833435) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 4764917767) (lf 16040845519) (lf 2089087) (lf 4764917767)) (node (lf 15101075617) (lf 6376104027) (lf 3227943) (lf 15101075617)) (node (lf 32988906012708) (lf 9445746397716005191888) (lf 3195245) (lf 32988906012708)) (node (lf 7121298999747529801888) (lf 1007715) (lf 136354743648356) (lf 7121298999747529801888))) (node (node (lf 97317584773257) (lf 15101206673) (lf 17249067261) (lf 97317584773257)) (node (lf 22542605918217) (lf 12839492372788973043788) (lf 3195187) (lf 22542605918217)) (node (lf 16711622837) (lf 486445941139210276) (lf 126453501706256) (lf 16711622837)) (node (lf 56630687948871) (lf 16712114389) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10182981059645083369476) (lf 50583239802900) (lf 9482770506747171569856) (lf 10182981059645083369476)) (node (lf 4094042157) (lf 53332690034775) (lf 3260741) (lf 4094042157)) (node (lf 68723839311931) (lf 16510730471) (lf 116559507521576) (lf 68723839311931)) (node (lf 647245) (lf 2023655) (lf 647245) (lf 647245))) (node (node (lf 155037179535378) (lf 9076798002144061571270) (lf 3195157) (lf 155037179535378)) (node (lf 26941055115281) (lf 140202833862863) (lf 3260753) (lf 26941055115281)) (node (lf 1432179870104240174) (lf 16980484301) (lf 123158187999296) (lf 1432179870104240174)) (node (lf 15906480325) (lf 17114816731) (lf 15906480325) (lf 15906480325))))) (node (node (node (node (lf 141838207991812) (lf 7449747535) (lf 68726792364093) (lf 141838207991812)) (node (lf 4362346513) (lf 14564384981) (lf 3293463) (lf 4362346513)) (node (lf 12953460905) (lf 17114587355) (lf 3277149) (lf 12953460905)) (node (lf 2089151) (lf 1648378493358686254) (lf 139650862661696) (lf 2089151))) (node (node (lf 1140924421) (lf 53331750395921) (lf 69827176546366) (lf 1140924421)) (node (lf 55528894341157) (lf 4501428942933745877018) (lf 3195179) (lf 55528894341157)) (node (lf 134153036562613) (lf 6913040483) (lf 3211631) (lf 134153036562613)) (node (lf 9445602263833815416992) (lf 679987) (lf 139653412798566) (lf 9445602263833815416992))) (node (node (lf 1812127763) (lf 6107619411) (lf 17249067201) (lf 1812127763)) (node (lf 468400752277372936) (lf 16980353243) (lf 3178813) (lf 468400752277372936)) (node (lf 136902151184565) (lf 134156258156740) (lf 1572928) (lf 136902151184565)) (node (lf 15503909063) (lf 16443547861) (lf 15503909063) (lf 15503909063))) (node (node (lf 5838659591) (lf 8117540287063797563540) (lf 3252619) (lf 5838659591)) (node (lf 3984766962290204639244) (lf 69825364451415) (lf 3293511) (lf 3984766962290204639244)) (node (lf 68723570810925) (lf 57731273498665) (lf 138549740404776) (lf 68723570810925)) (node (lf 1794255) (lf 1121531563521802424) (lf 1794255) (lf 1794255)))) (node (node (node (lf 4630814725) (lf 7449862223) (lf 563017030879117372) (lf 4630814725)) (node (lf 1297089473536073744) (lf 16711885015) (lf 3326241) (lf 1297089473536073744)) (node (lf 3959857203) (lf 1843297) (lf 3211615) (lf 3959857203)) (node (lf 35738356162593) (lf 17114718415) (lf 139652204838996) (lf 35738356162593))) (node (node (lf 11342585993) (lf 14027448465) (lf 9445881521099734106334) (lf 11342585993)) (node (lf 10773348927599370608644) (lf 68725987057755) (lf 3326251) (lf 10773348927599370608644)) (node (lf 12752191638) (lf 59930162520101) (lf 3342703) (lf 12752191638)) (node (lf 1459212463857246212) (lf 2007251) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 3556941843) (lf 14698586323) (lf 141304224751809) (lf 3556941843)) (node (lf 12349415560) (lf 139103322218701) (lf 3211583) (lf 12349415560)) (node (lf 4094124083) (lf 61029808365607) (lf 1867876) (lf 4094124083)) (node (lf 14564335753) (lf 16712130791) (lf 14564335753) (lf 14564335753))) (node (node (lf 1543675913) (lf 9003002018649834291348) (lf 3326211) (lf 1543675913)) (node (lf 4228243495) (lf 12913288357382577635406) (lf 3244363) (lf 4228243495)) (node (lf 12953559221) (lf 68726792429645) (lf 125356405981236) (lf 12953559221)) (node (lf 6241787981) (lf 8523849851) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 4764803079) (lf 14966972615) (lf 9445872513900345000124) (lf 4764803079)) (node (lf 15100813457) (lf 16711950553) (lf 3326245) (lf 15100813457)) (node (lf 1482805) (lf 53332622934048) (lf 3228003) (lf 1482805)) (node (lf 35738289143840) (lf 130857723101360) (lf 138553498501216) (lf 35738289143840))) (node (node (lf 13825605775) (lf 1843409) (lf 9445881518900173848766) (lf 13825605775)) (node (lf 1324114368627269638) (lf 68725987057741) (lf 3309873) (lf 1324114368627269638)) (node (lf 16510337174) (lf 486445941139456068) (lf 1179664) (lf 16510337174)) (node (lf 15369674949) (lf 137455464251602) (lf 15369674949) (lf 15369674949))) (node (node (lf 5704425477) (lf 51132995624981) (lf 17249018081) (lf 5704425477)) (node (lf 483375) (lf 16980353237) (lf 3178821) (lf 483375)) (node (lf 4501284810151336230938) (lf 495453140528414758) (lf 2080894) (lf 4501284810151336230938)) (node (lf 118760544960648) (lf 17114783959) (lf 118760544960648) (lf 118760544960648))) (node (node (lf 1476558856) (lf 51682885648406) (lf 3178765) (lf 1476558856)) (node (lf 35737416622121) (lf 123710025162959) (lf 3178833) (lf 35737416622121)) (node (lf 1564735) (lf 1639378441399271468) (lf 139650057355316) (lf 1564735)) (node (lf 7315628109) (lf 8523833403) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 4765048839) (lf 16040714383) (lf 69827243663455) (lf 4765048839)) (node (lf 55528357437477) (lf 6241869907) (lf 3260711) (lf 55528357437477)) (node (lf 32988906012692) (lf 8302034753247350751392) (lf 3244397) (lf 32988906012692)) (node (lf 9445602264933595545776) (lf 1007699) (lf 138553766936676) (lf 9445602264933595545776))) (node (node (lf 7674638256168252850312) (lf 1728595) (lf 141304359002337) (lf 7674638256168252850312)) (node (lf 26940786663433) (lf 123709890978005) (lf 3227955) (lf 26940786663433)) (node (lf 12953526441) (lf 134156258156740) (lf 138548129792016) (lf 12953526441)) (node (lf 56630687883271) (lf 16712114357) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 14295670933) (lf 46734747664404) (lf 3162371) (lf 14295670933)) (node (lf 7315267629) (lf 69825498701915) (lf 3293509) (lf 7315267629)) (node (lf 68723570860085) (lf 16510673094) (lf 117659019165736) (lf 68723570860085)) (node (lf 745549) (lf 2023639) (lf 745549) (lf 745549))) (node (node (lf 1794203) (lf 8191327264458147414166) (lf 3227925) (lf 1794203)) (node (lf 35737416605713) (lf 15101321423) (lf 3293521) (lf 35737416605713)) (node (lf 1432213954964701230) (lf 138554371768524) (lf 125357211287616) (lf 1432213954964701230)) (node (lf 13758931085) (lf 2072701) (lf 13758931085) (lf 13758931085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da2d6c3ef0851 0xe7c12d45af8482 0xe7c21445b18812 0xf241e581b88b67) (w 0x106c1d684188b6b 0xf5c184827c875b 0xecc1da842e8833 0x10be17a81e88837)) (q (w 0x99a2dbc3a704ed 0x104a133c26f075e 0x16e61e1826f87f2 0xa022ddc24104b9) (w 0xecc14145bd87ae 0xbdc0e1827f84fe 0xece295849e8507 0x9be1dc843b04dd))) (q (q (w 0x127e2cb80990b09 0x15e22dfc32706a9 0x105a2c1c583052a 0xfa22e0c3f90882) (w 0x13b21f4c3eb0756 0x8dc18e43eb8a6a 0x17161fc84168b87 0x4ba2e3c3bd07c5)) (q (w 0xde419f45c9830e 0x71c1ed835e867f 0x17360e3835e8b97 0x10922e7c5c90b0d) (w 0x9922e8c275073e 0xfe420a45d38366 0x171621f85c4882b 0xeb22eac1b304cd)))) (q (q (q (w 0x11b424345d786f2 0x12b428984f288db 0x1742243c0d903c6 0x12ba106c20d0422) (w 0x4ca257c0d908e2 0x61404145d187b2 0x17661d2833a8107 0x176e0ba83c5082d)) (q (w 0x1222241c5310905 0xdf41d6448988e2 0xf741b042d985b2 0x177e0ba81288bbb) (w 0x97a2f0c36d0759 0x114c0d345e38482 0xfd421441a7820e 0x179e167831c8bcb))) (q (q (w 0x3622f4c3a704bd 0xc0419144ad895a 0x17b616985da8bd7 0xe4a2f7c2190721) (w 0xc0404145f183fa 0xf7c09a40838132 0x177e1e285de8be7 0x10322fac0a30245)) (q (w 0x17e60b185f787de 0x10322fdc1b70689 0xb8c13a45fd8742 0x180622583e28bff) (w 0x1192301c44307c5 0x1c25486058a62 0x1c30284ee8c0f 0xdb4205460583c6))))) (q (q (q (q (w 0x182e29884ee8c13 0x11ba306c0a30675 0x14cc275446f88e2 0x11c601981e308ee) (w 0xcda23bc04d04c1 0x30a307c25b0746 0x58c20646118146 0x185604583168c27)) (q (w 0xf8a30bc05904b9 0xe4a30cc3bd0512 0x58c0cd461b86fe 0xc1618282808c3b) (w 0x1a30fc3ef0811 0x972232c46708ca 0x4ca233c121074e 0x22c03d46218302))) (q (q (w 0x189601580788c47 0x1d2313c4af0a5d 0x7d4204462980c6 0x18b602c82608c57) (w 0x1022303c60701b1 0xe8408f462f87da 0x184c0b180590c63 0x12a625480d88c27)) (q (w 0x18ce12e839f0811 0x1ea31ac39d066d 0x13bc0f14637810a 0x96c1cf840c89df) (w 0xc1c03f82a88c73 0xde41a0407f87fa 0x18ee02c81208553 0x10a231ec08b0631)))) (q (q (q (w 0xacc12d463f8742 0x118422f80068c83 0x118602c85ba88bf 0x10c2321c06304f5) (w 0x90413c464587f2 0x19260a0857a8c8f 0x3cc1c381790c4d 0xf9a325c4250852)) (q (w 0xb8c18b464d852a 0x194602a807a8c9f 0x47a304c1630c11 0x14cc24546538bfa) (w 0x157c17185688917 0x195614a83e28abf 0x9341404657877a 0x196e080819a8cb3))) (q (q (w 0xfae0f183eb0a1d 0x4f41f2465d85de 0x164091465f877e 0xf8a331c0a30cc3) (w 0xbec18f4665852e 0x19a60d482668ccf 0x484335c3a50671 0x19361de864c8cdb)) (q (w 0x13e426cc53509b1 0x173e03185ce8cdf 0x19c61c18385090d 0xfa2339c23703b5) (w 0x8cc1924675852e 0xbdc1914677859e 0x60c09846798462 0xa1432c467b87b2)))))) (q (q (q (q (q (w 0x19f60d4833a8cb3 0x9fa237c46f000d 0x8dc1cd427f85f2 0x1a0619383568cff) (w 0xd622dec2f90b79 0x60c2e84683864e 0x88601a82208ba3 0x109a342c181025d)) (q (w 0x182c26d468787de 0x10da305c1b103c6 0xda21ac4350762 0xa2c1414037843e) (w 0xa0e1e88618843f 0x174221bc3d30cbd 0x115c33a46198272 0x17ee1e385fa8cbf))) (q (q (w 0x1a106c2e90419 0x118c003446b88d6 0x1e234800688c7 0x362234c4a501b1) (w 0x12ac06c44a5894e 0x129e25f811481b3 0x452255c4c10229 0x130c08a44bd897a)) (q (w 0x12ee25d8114897f 0x78a08ac4c50229 0x13b40f144c189d6 0x131627881e28987) (w 0x78a275c4f303c5 0x140412541e389ea 0x13b628b83288497 0x1262194c5190651)))) (q (q (q (w 0x14cc28644998a66 0x13ce299852489e3 0x12ea234c53308d1 0x14cc26044bb8a66) (w 0x92e299824a8983 0x141223ec53508f9 0x14d428e44f58a6a 0x118e29a84628a03)) (q (w 0x12f2252c5350949 0x14d426144bd8a6a 0x11fe298847e8987 0x1272248c5310921) (w 0x14c426d449d8a62 0x139629884e489b7 0x13b2253c531094d 0x14ac24944ed8a62))) (q (q (w 0x137629584dc8927 0x12d223cc52b08f1 0x14ac27e44b58a56 0x1e295800689fb) (w 0x131206cc52b01b1 0x144c26f44c58a56 0x139e28984e689bf 0x142227fc51309fd)) (q (w 0x144c23545058a26 0x13ae28984ea88d7 0x125a269c4d509a5 0x1354246449789aa) (w 0x128e26a84a2891b 0x123a23ac4d508e9 0x135425c448f89aa 0x45626a81148973))))) (q (q (q (q (w 0xd1a26ac0a30cd9 0xcf2284c41106da 0x176408e450d8146 0x43c30345138146) (w 0x47c05085178222 0xf741af40a18246 0x37c0fa84868a33 0xc7228ec3390676)) (q (w 0xd72292c2fd0462 0xeb2295c3d90716 0x6a4136453185ae 0x9ae143826a8a67) (w 0x14d612282430c09 0x181a2ecc5e9023d 0x10ca2f4c0b10166 0xb7c2f2466d87f2))) (q (q (w 0x11e023807c8bcb 0x1e03480070909 0x31c02b80510036 0x1882344c07b00f2) (w 0x18861ef813900d6 0x97a345c32d0751 0x214314468d809a 0x1a3e156825a8c53)) (q (w 0x1a4615682df062d 0x1782349c3d70cd9 0x4e409346958556 0x1a6615583168d2f) (w 0x132a34dc04d0259 0x1a7e0b6869d81b2 0xcdc19c80a5035d 0x9a614382688d43)))) (q (q (q (w 0xf1416b86a380be 0x39434f46a5849a 0x1aa60e184188d4f 0x19b22e9c2d50ba5) (w 0x6140d146ab8882 0x5f2357c4410d5b 0x672358c4d307ee 0x4e409946b38272)) (q (w 0x1ade0c086b28d6b 0xa402b81ad0021 0x9541d44011814a 0x1ae615a831a84ab) (w 0x11a435dc4c702d1 0x16920a8c1510d7b 0x1afe0dd81c70b7e 0x54620881510811))) (q (q (w 0x1a8e12683cb0d45 0x17dc20683f10cb9 0x12b40a684268d83 0x6ba361c4eb0cba) (w 0x1b16064833d0052 0x109a363c3f30819 0x10aa364c0eb01da 0x151a365c0eb01da)) (q (w 0x117a366c08b0c42 0xcd403c80c50036 0x96c015805700a2 0x13fc121822904ba) (w 0xddc28d85210982 0xc6c18b81f1040a 0x68a367c0df0d9a 0x1abc2ab46d188a6))))))) (q (q (q (q (q (q (w 0x13403d46af82ea 0x1b5626184f88da7 0xac36bc69b00f5 0x31236cc6d50452) (w 0x1b6e01280790036 0x1b64121869b04b9 0x1b3c30781ab02ea 0xc6c18b8205078a)) (q (w 0x244356469b8d9a 0x1a6c2aa46cd888e 0xddc28084b28d37 0x37c0f886cf820a) (w 0x130428d83768db3 0x1b7e01480c48dbb 0x1a962aa86a50a91 0x1ab2370c0df0db9))) (q (q (w 0xe1c21246ad888e 0x14741ce83270dc7 0x149c08280d501b6 0x12c2372c4c30966) (w 0xcf2373c10508d2 0x1a6c35246e9801a 0x1a9636a82288d37 0x138236ac0df06ed)) (q (w 0x1bae00681af08de 0x172094c1390251 0xa02376c45f08f6 0x19b2377c24d050e) (w 0x1bce21e86f1830e 0x1bba37ac00d00f5 0x120402e46f787ae 0x1a424481e28df3)))) (q (q (q (w 0x129c25444898db6 0xe1c21344a782a6 0x1ace0b786b28df7 0x22c04285470302) (w 0x1bfe0a783a88dfb 0x1a92380c0f50df9 0xdbc16f831b040a 0xe1a381c3ef0812)) (q (w 0x74361832f06b2 0x14403486db0036 0x1c0c015807b00f2 0x12142fb80dd0d92) (w 0xb7c275852d098a 0x8141f7840906de 0x402e46c38636 0x131423d848500d2))) (q (q (w 0x1ec03c80410982 0x81408b87030056 0x10241b782df0636 0xea2242c6c307de) (w 0x1c0e1c386c3864e 0x13fc204836f0451 0x41437384b707e6 0x1042382c205096f)) (q (w 0x1c261b8870781ba 0x5a426584fd0451 0xc6c102870b8d82 0xdbc0d5860e8e1b) (w 0x1c1406b870c8e1f 0x1c16387831b0e12 0x12b4386c4ff0451 0x814360815d0e23))))) (q (q (q (q (w 0x1b1e0ae86c68e27 0x1c1407b87130635 0x1a382c70f0e12 0x90c12d83350db6) (w 0x44028865d02a2 0xe407c807b00f2 0x1c3c382802b0202 0x4618d82050e12)) (q (w 0xc6c1028709096d 0x81408b870a8073 0x12de04a86ac82a3 0x10220a8c1510635) (w 0x1ab61b781ed0c6a 0x1c2401c80d702a1 0xe6380831b0d5a 0xc6c35682050e21))) (q (q (w 0x19bc11441518d8e 0xe407b81508cdf 0xea201cc7010e12 0x1b342c74151865e) (w 0x169c1ed86ee8e0b 0x1bbe38286cd07b7 0x4042bc86f70b0d 0xea4151865c8def)) (q (w 0x5640a786ef064e 0x18c16d83f3081a 0x131c0b486c08ddf 0x1bdc08b86ef08d2) (w 0x40407c807900c6 0x4435680390056 0x1c0418d8205090a 0x1c2407a811705b6)))) (q (q (q (w 0x1bf418b40118d36 0xd62008c0f50022 0x3a43404039803a 0x25435740f981da) (w 0x1ea242c5ab0a82 0xce234dc02900ae 0x6ac29a46af864e 0x17ca377c25d04c2)) (q (w 0x83c1aa45f38272 0x1bd237ec2090def 0x10423746f58052 0x304052807b00f2) (w 0xf140b881288e0b 0xf6e1ed858e8e13 0x10ca01cc01b0071 0xfe40c383d70616))) (q (q (w 0x6ba385c5850b0e 0xc2c2d5471183da 0x1c562e585a68e27 0x1ba238bc327066d) (w 0x1c1436f46e9814a 0x1b7e28d852308be 0x49a2f9c5f30a8d 0x1c1609c83c502e2)) (q (w 0x17ce03c80630be5 0x1c660f081df0451 0xcf238dc0c10be5 0xaf238ec1f303ee) (w 0x1194283871f80a2 0x109a390c4ef098a 0x4141c380d502fa 0x134425c852d0d92)))))) (q (q (q (q (q (w 0x13140f184eb073a 0x1c7437086af0672 0xb9414e83130e36 0xec0fc84708973) (w 0x10405280070032 0x7e438e848883f3 0x3f403c807b0082 0xa7417284b90056)) (q (w 0x92a0fcc3130622 0x95e12b829f008a 0xaf4010805108bd 0x7740f082110416) (w 0x95c1d48327070e 0x4da010c4f300ee 0x54c010821180c6 0x13d4214842502ee))) (q (q (w 0x1b9c25984b107ee 0x30405d80a5020a 0x8636583df01b6 0x4da238c0df0d9d) (w 0x5dc244c3df00d6 0x11c419c839d0852 0x1b2c04480210e3a 0x129c10387028043)) (q (w 0x13cc12b8429084a 0x1ec25883f70082 0x30408286e700f2 0x11c6365811701b6) (w 0x149c15684d90e21 0x109410383870dca 0xce419e839d0dea 0x1b2c36c84710d5e)))) (q (q (q (w 0x9a2238c31903de 0x5d40964269849a 0x17ca367c3c50973 0x7e401084710056) (w 0x13740d740218022 0xcda0fcc2bd0a0e 0x1b82238c6a104b2 0xacc37c45f383ee)) (q (w 0x65c0bc848701b2 0x134020812d02b2 0x304052807900f6 0x3ec07b808b022e) (w 0x1a86172829d078a 0x130c0bc85270df5 0xce4357839d090e 0x17cc35086d98e3a))) (q (q (w 0x3dc008829d05ca 0x148a350c02101f6 0x1be636a86e5895e 0x109237dc2ad00b9) (w 0x81c2388703873a 0x120427086fb090e 0x5e437c80d9095e 0x1040968159032e)) (q (w 0x29403c807b009a 0x3ec07b81170182 0x1c6e045831903de 0x1be42f981790bc9) (w 0x1abc1ce864a8e47 0xce2391c7230672 0x10940bc839d0df2 0x7bc39182070856))))) (q (q (q (q (w 0x1a8418c871b0e47 0x3dc0458011078a 0x11c2350c02101f6 0xfdc2138387064e) (w 0x121c29384db02f2 0x9a2238c4c309de 0x11c4159858d0796 0x1b64060807b009a)) (q (w 0xaac14e82e50be6 0x9a607d80f70116 0x11c60bc83f70851 0x121c19b82070e05) (w 0x1a4412c84710df2 0x1c6c03d83cb0b1a 0xc640f787230182 0x22c00886a104d2))) (q (q (w 0x8601080fb01ee 0x9a621e84530b0d 0x16aa26dc29d0cb9 0x9a61348585088e) (w 0x49232ec6a30af1 0x1c2a350c13902de 0xcda134c2690c42 0xe2c21a46a383ee)) (q (w 0x1c0e2d585a50e26 0x7e22c6c3cb0b19 0x8413441f984b2 0xe2c0e3835a84d3) (w 0x1b3c385c5ab0b4a 0xe2389c3df009a 0x61c3814039864e 0x1bec26147038b56)))) (q (q (q (w 0x11f611484f908fa 0x5dc37dc3df026d 0x65c0bb81368e37 0x1c4a392c1590e47) (w 0x8402080070072 0x30403c807b014a 0x136a389c2690116 0x1b5419e44db8e3a)) (q (w 0x13e426c8501035e 0xc6423e822900a2 0xa403a871d09b6 0x141438f447d80f2) (w 0xcf436a85210dbe 0x2fc23e81e103f2 0x1b6c03c80750052 0xab426141f98e3a))) (q (q (w 0x140436a833d0e22 0x1c7411484f909b2 0x136635780b688fb 0x118c291849b0daa) (w 0x31403d804108de 0x136c23e83188dbf 0x8ee11d81d488fb 0x71e2d38541038e)) (q (w 0x97c26dc1a9087a 0x1b542908505057a 0x1c7c26d833c8e3f 0x136e1ef870b0e3a) (w 0xf1420983f90e29 0x5dc0ac81968e17 0x71c1fc8693082e 0x1c2c1b6833d0352)))))))) (q (q (q (q (q (q (q (w 0x1a0c26d8703078a 0xb6c10480070096 0x105a349c1e10556 0x6a40e383f90e4a) (w 0xf14385836d067a 0x12c1ef84db0e06 0xc641018683000e 0x1bc23e81e10d26)) (q (w 0xaac36f8023017e 0x7e4031871d0db6 0x45c045810101ee 0x146c24c80b6817f) (w 0xcf419d86d5064e 0x2fc01486f5018a 0x4438986db0e3a 0x9a407b808b0042))) (q (q (w 0x95c02580768043 0x102c19783a90496 0x12c43738153029a 0x22418981050b5a) (w 0xfbc36482af056a 0x89437140bf81b6 0xcc082803b0622 0x12042798479096a)) (q (w 0x17400c803908f6 0x1e403d80410dda 0x36c06080a5017e 0xfbc36482b7056a) (w 0x5dc359865c817f 0x3d404283130b5a 0x1a20fcc2b50556 0xc9c05b84a108da)))) (q (q (q (w 0x1bb437a82578676 0x31403c807b0082 0x9a636d83ef0d92 0xb9418c82070849) (w 0xdc406e840a85cb 0x41401582688623 0x7e417284c10962 0xadc15a8117017e)) (q (w 0xfbc18886c9055e 0x174260847a817f 0x29403c807b0082 0x5e40cb41f98182) (w 0x1b64243840704d3 0x2fc04582e503f2 0xabc15b82b5022e 0x2fe1f783110d92))) (q (q (w 0xee01d82250981 0x102a0a8c40102a1 0x6bc0a881f98c6a 0x41406b84bb02d2) (w 0x12d426480330076 0x6412584dd08f2 0x1bb423d848108fe 0x1e403d804100ba)) (q (w 0xabc15b81170e02 0x29406080db056a 0x7e40a981508033 0x6bc234815d032e) (w 0x92c26e82b5056e 0x10402e847b0902 0x22c07b807900f6 0x36c06080a50032))))) (q (q (q (q (w 0x6615a82af022e 0xf6c1eb815d0e45 0x65c203833c8067 0x133c26b817f035e) (w 0xe6a01dc4a508d2 0xc2c18c845d0446 0xffc187803305b6 0xdb436180338312)) (q (w 0xec0ae83f30816 0xadc003804b0092 0x18c04586db056a 0x1bd412b80c4800f) (w 0x1b6c00380030052 0xdb401940078116 0x5741f9806b0816 0xce15a82b70076))) (q (q (w 0xec01983f30d85 0xa437680450086 0x45c003807900ea 0x22c36d82b5056e) (w 0x2fc07a80f701f6 0x1e00880210032 0x1c00cc6210cb9 0x441558021056a)) (q (w 0x12c12e40078a9e 0x37c383401180a2 0xce172817e8043 0xee24384a5099e) (w 0x4da022c38b0871 0x17c096404b87ae 0x12c2c783cb00bb 0xec025c17b00d6)))) (q (q (q (w 0x6640a6817702b2 0xabc202819b02ca 0x136201dc19b056e 0x27c07280c30db6) (w 0x133c26884a50766 0x66c0a6869e817f 0x128c27041058332 0x1b6c35786c5016e)) (q (w 0x27c07280c30e3a 0x322082c19b020a 0xc62125c0a50052 0xc6212bc29d0e32) (w 0xaf40ee81ef05de 0x13c427e850504ae 0x5b426384cb099a 0x5ec07780c70056))) (q (q (w 0x6640a6811701a6 0x45c01d81050336 0x126c01984c28077 0xce41ce86db016e) (w 0x27c07280c30d5e 0xad40a680bf0d3e 0xce08b82ad0566 0x2fe29f86bf0475)) (q (w 0x4161fc843d082d 0x71c05f823b878a 0x144122825f0352 0x8c012802b08be) (w 0x5b43448681098e 0x34c079817b01de 0x56415581170066 0x92c0cd8199029a)))))) (q (q (q (q (q (w 0xce003803b056a 0x163200cc2ab0031 0xcc00c403b878a 0x15541e286968033) (w 0x13435040bf82de 0xcc05f8546838f 0x14da00cc019056a 0x22c32e40338216)) (q (w 0x95e02f826c817f 0x641558621017d 0xc2e0458546817f 0x68c188c1770851) (w 0xfb4019816f090a 0x170404284530bb6 0xf14044816f0aaa 0x2fc15a830b0aaa))) (q (q (w 0x6615580190626 0x8a4028846509f5 0xce012802b0dde 0x2fe36b81590d81) (w 0x81434d870f0066 0x7b40f8860e8767 0x66c0ba858487b7 0x1a6c01986d702b2)) (q (w 0xc5c10283b307b6 0xcd420443b38636 0x14d4277825b054a 0x31c008801b08ca) (w 0x1a6c01980790192 0x27c34f4011840a 0x324063814d01de 0x1614019819b0332)))) (q (q (q (w 0xc5c1ed82050022 0x461e2869b0636 0x1292019c10b0a81 0x5640b281770096) (w 0x151c0cd81990d8e 0x1ab411484f9000e 0x6418d8317040a 0x120c034404b8056)) (q (w 0x66436380ef0952 0x1ec02080c70036 0xf2c05f401b80f2 0x32404f801b0af2) (w 0xc6c3568317040a 0x6e00c80070096 0x12e38881ed0cdd 0x30c19e80ef0d4d))) (q (q (w 0x5ec34f4069829a 0x13c427e871905de 0x27c0b684c70996 0x12c0a6820500d2) (w 0x6640ac86d70056 0x81412581170336 0x151c01d831b062e 0x6e00d8019000e)) (q (w 0x6a01dc3f7084d 0x441d9401b8c42 0x6c00c8007022e 0x61c24440078c42) (w 0x188418580068023 0x7c42d840078a9e 0x14bc1c3401983da 0x12e1b5854e8037))))) (q (q (q (q (w 0x1a034c1650c0d 0xfc420640078096 0x2fe0ae82688097 0x9a607b80fb0959) (w 0x662177c05f0971 0x1c2a5430b82f6 0x5bc02f8128800f 0x6040cf43b38796)) (q (w 0x1e0038552833f 0xaf221cc4d102fd 0x121a22ec4c10a06 0x90c12d446d88e2) (w 0x8460bb821088f3 0xe1a23dc3270675 0x2540d1447d8a5a 0x1a641d640958216))) (q (q (w 0x1206102831688ff 0x7161c681c506c1 0xa0a121c2430d1d 0xad418b43618886) (w 0x10ee21d84148907 0x49a113c2270635 0x4f4003448582de 0xa3c1e883bf07ce)) (q (w 0xfbc2124007800e 0x12c61c7861a8933 0xb561be82d50b71 0x10da003c0070a95) (w 0xf3430144b58896 0x1366199825a8993 0xc6226dc0f90331 0x137c29044dd8dfa)))) (q (q (q (w 0x39400683750362 0xccc23c44df84ba 0xdbc0d585b08667 0x1206240831a89e3) (w 0xd52279c0230199 0x137626e82070406 0x98207fc0ff0335 0xd7227cc1ad00ae)) (q (w 0x58c20544fb879a 0x150622c83e88a0b 0xc8a2bcc29507d1 0x7222c6c2ff0456) (w 0xde42094217842e 0x114c2ad43798782 0x117c26b81b08b63 0x183e1e783e48c07))) (q (q (w 0x170231ac44307c9 0x84a32ec17305ae 0xa3c1f3420d841a 0x1886310855e8427) (w 0x860b280210335 0x19be14582370645 0xa8e14e82a304b9 0x19ba344c05904bd)) (q (w 0x19be22d809d05f6 0xc72347c3ef0751 0xc82349c2370516 0x1a7e2288697847a) (w 0x10d2022c3d50089 0xeb217ec38f05fa 0xeac20b46a782e6 0x116c19046ad82e6))))))) (q (q (q (q (q (q (w 0x1afe0a281248d67 0x1b061c7830d0869 0x10d2361c3cf07c5 0xe041aa46c5871e) (w 0x1b66155831e8daf 0x180236dc09d0641 0xf8a300c3b907a2 0x1b7e1e8828d08ae)) (q (w 0x9aa27dc38b09f5 0xf0c2e946e3849a 0xc7a2e9c24d050e 0x5bc35f42338466) (w 0x1b9e11b83208d7f 0x1972376c2ff063d 0xad4309465d8786 0x175e0ba85d68deb))) (q (q (w 0xc1237ec22d0731 0x944140430584a2 0xb2c1e1826484a3 0x1bce1ec86f28503) (w 0x4da380c3c90255 0x1c1e1ec8703830e 0x65a385c13b0e01 0x8c4258471382c6)) (q (w 0x4c2118c44503ca 0x8640e444b187ba 0xf541ad421983a2 0x7dc14e81e286b7) (w 0xd6e1c5835a8e2b 0x2d2149c2930b8d 0x171e1aa835901e2 0xc62110c22f0441)))) (q (q (q (w 0x17c095422f80e2 0x14c02d846e8257 0x18e615a86388e3f 0x103228bc517023d) (w 0x80c0e0472382ce 0x1c9e03581348e4b 0xe1c11484ff0a59 0xc5c0f7842505ca)) (q (w 0x1ca6171808b0632 0x1912395c28b03b5 0x1092322c38b07aa 0x16ea396c3ef05c6) (w 0xdd4205472f856a 0x1bf61c786fc8e63 0x1cce1e9814307cd 0x19a22f0c1590bc1))) (q (q (w 0xfd41d44669809a 0xaf60f782bc8e6b 0xc9230ac2e30c29 0x26439bc2370522) (w 0x80c1cf85fe8e73 0x22c0cd473b85ca 0xe6c10a83908e7b 0x5cc16c4215872a)) (q (w 0x10ee1dc843a872b 0xe52322c43d0c89 0x1114292439588a6 0x1a0e1b286828a4b) (w 0x12da01cc3650071 0xf3c1ae44b78216 0x1d061b286ae8e7f 0x49a278c2b909e1))))) (q (q (q (q (w 0xeec1544743878a 0x1c3e15c870e8e8b 0x621edc1ef07b5 0xacc0f140198572) (w 0xc9c3064747855a 0x175e16985d68c1b 0x18323a4c05f0d9d 0x111434b474b86ca)) (q (w 0xf4c0a183e48e9b 0xfec16385da8e9f 0x1bc61ec86f08bb7 0x1d4611b82910639) (w 0x1ec03c80410dd5 0x1d5603282768ea7 0xa44166809d0649 0x18123abc45b046e))) (q (q (w 0x16bc13a8065037a 0x130c28782ec8eb3 0x78c158825a8eb7 0x96a3aec46f0c06) (w 0x1a23afc2b90c56 0x97412d840d001a 0x1d8606d80ae80d3 0xcec19b80e306ed)) (q (w 0xa023b2c3a30ec7 0x4fc33d4281850a 0x1d9e02c84d4850b 0x109207fc08701fd) (w 0x7023b4c3f505ce 0xba4243476b89d2 0x10fc378476d85ce 0xc640f783168edf)))) (q (q (q (w 0x1d3e225874e83df 0xaf4283c4c50a0d 0x1dc61c88396857b 0x183419c81f506ed) (w 0x11ca3b9c0a3064e 0x1252239c02d08be 0x1d3a3bac0ad08d6 0xba4215474f8772)) (q (w 0x10e606c84388eef 0x13ba3bcc13b024d 0xe1a3bdc2e105ba 0xf7409a40ed81da) (w 0xd761ee835c8efb 0x1dfe27784e50381 0x6a3b5c46f0ed5 0x6ec321401b895e))) (q (q (w 0x6621b1c363026e 0x93414046438116 0x1e0615586148503 0xce233ec67d04d9) (w 0x66a3c1c0e101ca 0xac4204478581c2 0xf4c326478787e2 0x1e261f7840a8c9b)) (q (w 0x96a3c5c0a30239 0x1642ec478d8482 0x1e46087811c8f1f 0x18ec0908055035d) (w 0x1e4e24a80aa835f 0x9a23cac2b108f1 0x3ec064479788d6 0x9cc2e34799813e)))))) (q (q (q (q (q (w 0x1da3cdc3270072 0xcea3cec06500a2 0x1a0a052c0a5035a 0x1e86059879f837e) (w 0x199a3d1c2e903c5 0x8e418f46678516 0x1e9e07780c68f4b 0x1ea62d7806d0b75)) (q (w 0x1eae032806708dd 0x1eb61f9815f0815 0x1c4a3d7c1a90bc5 0x5e425647138116) (w 0x9043af47b182f6 0x1ece10581e28ebf 0xd5a113c2b7044d 0x74a3dac0ef01e6))) (q (q (w 0x19c03b41d38446 0x7c0634223804a 0x1ee60e087b7802e 0x78c27187ab04f2) (w 0xc043b747bb8986 0x16bc10482788edf 0x53407084ac8f7b 0x31c064846b01de)) (q (w 0x1bc03381990336 0x1e1405747bf80da 0x1e1606380c300e6 0x1eac23781bf04f1) (w 0x6c414e84788f83 0x191a3e1c4e103c6 0x2cc0df80c70026 0x54c0a781948167)))) (q (q (q (w 0x1c5419b47c5897e 0xa9427781ab04b6 0x1efc2d782790412 0xea402880570482) (w 0x1f0423584650f8a 0x2cc02880570482 0x100c3a040b3864e 0x1f140b680ab0752)) (q (w 0x5343c18495099a 0xe40cc819b08d6 0xa9a055c32700da 0x1a8c12d415582aa) (w 0x12ac1d442a78356 0x1a0c10583888807 0x1b543a080bb0d02 0x1a8e07c85230a5e))) (q (q (w 0x12b40f182e708e1 0x1d0405d86810706 0x11ac29186a30daa 0x1e8407b80fb0f82) (w 0xa9c02880570dab 0x1a0238ac241064e 0x13bc3ac80bb041e 0x1b1c12c82b10676)) (q (w 0x3dc07d8241095a 0x15c232846b064e 0xa9c38a87c780a2 0x1c5612083270f42) (w 0x13bc0cb806d0f79 0x5741d482b102a6 0x119425683f30d8e 0x14402b824108d6))))) (q (q (q (q (w 0xaec15083a88f7b 0x1f04235850b0f8a 0x141e28382ba8f93 0x16bc13c82a30412) (w 0x7cc08b87c900ca 0x90412f81ad04ba 0x1bda3e4c7a1064e 0x1f040f18759037a)) (q (w 0xdc43a046f78482 0x1f2e05880bd090e 0x1a04061809f0ce1 0xfbc1d481130f96) (w 0x9e4104875b064e 0x1bdc032879d0b5e 0x1e8419382410562 0x9740f987c90f97))) (q (q (w 0x1f26120825f035a 0xb643e6c2ff03d1 0x11440ba85db0dce 0x82c24c45db8126) (w 0x1f4617482750f9f 0xac43dd87070b4e 0xaac12085db0b4a 0xb6043802c8bb7)) (q (w 0xa8c10486e10e81 0x1e742d782790182 0x9740f986d500ca 0x1f4e120825f035a) (w 0x147420081130751 0x9e406082090e82 0x1bdc032879d0b5e 0xc9c3d087d30562)))) (q (q (q (w 0x97c0d6825d03e6 0x176a060c0f70482 0x97c0d6825d03e6 0x44e3e485930482) (w 0x19403384710f2d 0xb6c18085af0b4e 0xfc10d81c88a3b 0xba4214421b83aa)) (q (w 0x1ec3d5818f03c6 0xfbc10d802300ee 0x1d342d285a70562 0x8dc04b851d0d3e) (w 0x404060853d0b26 0xaac138811301ea 0x6b412e81f30352 0xaea089c24104be))) (q (q (w 0x9d43d582a30a16 0x97412f81f304f2 0x8dc14c421b8482 0x86a0eac1d703aa) (w 0x94c1f081d50376 0x90412f81a904e2 0x1ee40f082ba8a3b 0x1eac274850b0436)) (q (w 0x7cc28e802300ee 0xd24120825d04be 0x3bc20281948a3b 0x126c3e280b70752) (w 0x19c198846308d6 0x1e7403b80c70192 0x30a29ec1ad0482 0xea419884ad01de))))))))) (q (q (q (q (q (q (q (q (w 0x1f140a6840502ca 0x1c423581990336 0x7540dd827900ca 0x147429e8023004a) (w 0x974138825307c2 0x90412f81ad0352 0x702061c1170692 0x142c077c2bb03c2)) (q (w 0x1dc03387ab09d2 0x9c40dd81d50046 0x94c1f0821b080b 0x6b412e81f30352) (w 0x14761a4824104be 0xfcc06283350815 0x11ac24d84ad016e 0x1ec033819108c6))) (q (q (w 0x3ec0d6879d00ee 0x54c1d4453d81ee 0x102c0cb832d0bb7 0x11ac25683f302ba) (w 0x6ec13c806500e2 0x14f4011802503aa 0x9c412983e10a3a 0x90412f81ad0352)) (q (w 0x30c07b80fb0692 0xc9c39440c38226 0x34c3c1817f073a 0x190c0cd814d02da) (w 0x1c9413a41138116 0x3043bd831902db 0x97415a81f30226 0x13a4232807b0056)))) (q (q (q (w 0x133423184cf0f56 0x1d4033806508d6 0x90412f81ad0116 0x147610484c08227) (w 0x140c15d87cb0f75 0x6b412e81f30a3a 0xa8c089824104be 0x3043bf453d8412)) (q (w 0x97c12e81f30a7a 0x9410482a30482 0x16bc060c27900ee 0x45c08980c300c6) (w 0x1d32061c5430482 0x2cc061453d8602 0x1a7e0618715022e 0x1eac23787b704f1))) (q (q (w 0x9e410487b88e2b 0x13a43df82410b5e 0x14402b82410e2a 0x1d3636785a48e53) (w 0xc040c384450869 0x19121c5c5ab0716 0x1b3c1c54797830e 0x1e5c2c9438b8e9a)) (q (w 0xe2e1c585970b32 0x1d3602684a908e2 0xba43dbc0ed0075 0xe2a3ddc4a90f62) (w 0x14bc3a687bb009a 0x15c237846508d6 0x1d3607b80fb00a2 0x14a629487b70951))))) (q (q (q (q (w 0x3b4153839d084d 0x130a3dbc52f03c6 0x55c29383a5054e 0x1f401d83f7070e) (w 0x1f63db848d095e 0x63c0c8838b05ce 0x16bc13c80790412 0x9043a68067004a)) (q (w 0x3dc07d8051009a 0x574205438b8e52 0x12a4062839d065e 0x118c24d80b70f7a) (w 0x15c037806708ca 0xcbe07b80fb00a2 0x1d6a025c2b10095 0x63c0c8804b00fa))) (q (q (w 0x8243b5802500f2 0x1c3c19785af04f2 0x14402b82410716 0x1a7c39480f701f6) (w 0x1f1c36a407d8186 0xc9c3d080b3054e 0x2ce02880570482 0xc5c10182ad09dd)) (q (w 0x90418c827503de 0x1d1c1ed831a865f 0x119419782e10ef6 0xe2e04580670f56) (w 0x1e417080250ed5 0x9041c585af04f2 0x45c03e80b30116 0x1f6061805100ae)))) (q (q (q (w 0x150a059c3710815 0x8243b5407d80fa 0x1a12061c05100ae 0xf6e2c283718272) (w 0x10b409381390b0d 0x1a8a216c0c706a6 0x5d42e2842d0c7e 0x1c142be442d878a)) (q (w 0x151a216c3db085a 0x12360ba87430272 0x1ada2e2c4290b0d 0x161429f816f0216) (w 0x10b4015848d093e 0xac41d484bf02a6 0x97415582ad0542 0x194031807d022e))) (q (q (w 0xc9c15382750b5e 0x55425f410b8482 0x13436741558742 0xfc40aa83a8885b) (w 0x42c21683db0562 0xa9c3d5846b0dee 0x45c1208327014a 0x19c032806300fa)) (q (w 0x8ec2c3410b8b5e 0x169c1ee86b482ab 0x5540c085c10477 0x1e9a0aac175078a) (w 0xfdc0be80710d96 0x109421580718632 0xaac03182bb02aa 0x1dbc2c3415587fe)))))) (q (q (q (q (q (w 0x54c25f43db8afa 0xf740c086b4891b 0x7cc03e8154893f 0x133c3d5850b04ba) (w 0x82c10181e108c6 0x19c12f81ad0ed6 0x9d408585af00ca 0x186411d41558482)) (q (w 0x10d411c80368477 0xc0422480830642 0x127c2c240378132 0x60411d40838b4a) (w 0x20c190c4990a8e 0x6b43b5820b02aa 0x90413a807d04be 0x16bc033806500c6))) (q (q (w 0x3a405b41558216 0x55224fc0c50192 0x82c190442d885a 0x15c21680830ed6) (w 0x194033810b02aa 0x9042d7827500c6 0x8e4359408380fa 0x78c247808e8217)) (q (w 0x1d401582090626 0x1bdc032879d04f2 0x20c03e825d0546 0xc9c15380a50f42) (w 0x4a41ed41558482 0x1612190c3c502ea 0xac06443db8096 0xc8435083da885b)))) (q (q (q (w 0xb9c1d484bf029e 0x1bdc23582dd054a 0xa9c0aa804d00a2 0x90419387a1014a) (w 0x556041807d022e 0xaec10d851d0a05 0x97412f81f30546 0x1eac3a3421b8482)) (q (w 0xc4c17080750643 0x1da1edc24104ba 0x14763d5846f004a 0x138c13c80050381) (w 0x78c26187ab0a3a 0x604031823a800b 0x90410482e904f2 0x7cc0d68547000a))) (q (q (w 0x90412e825f0546 0x9e400f80c4800b 0x127a00fc067004a 0x118c13c849b00de) (w 0x15c120801f0186 0x12ec35d40c380a2 0xcc420783a9029e 0xa74152825b066a)) (q (w 0xcd430f82ec8477 0x544205440f84b2 0xe1c01d848d029a 0x27c1f786c9095a) (w 0x149c207825b05da 0x130c27587150a22 0x1c3c02b81e3098a 0x144061809f0476))))) (q (q (q (q (w 0x5461208117000a 0x9e42c380630e05 0x9040a8820905d2 0x1120a8c58107ba) (w 0x96c0c383350c5e 0x54417182b50b0e 0x9042c086cf0b0a 0x14061804d05b6)) (q (w 0x116041815500fa 0x104420483f302d1 0x13435080448187 0x1f40418155000a) (w 0xb4c37340058a86 0xaea022c09d08aa 0x1da4283407d8a06 0x1ac4215408387fe))) (q (q (w 0x161c0418747084a 0x31405883530e0e 0x6f43018009001e 0x9d4033806500c6) (w 0x90412e825f03e6 0x19430140838b5e 0x7cc0aac06702a3 0x6ec28c85808477)) (q (w 0x20c207c24104ea 0x20c24c85848107 0x3141a987070b0e 0x103c3018009001e) (w 0x16bc033806500c6 0x97412f81f304ea 0x11442eb40838482 0x103e38385a10b32)))) (q (q (q (w 0x22c1a9818f0856 0x3c34d80c50192 0x12a2271c6030012 0x324074849d01f6) (w 0x2400780c5093e 0x127603384710476 0x128427a84e701dd 0x1a6c24f808b0936)) (q (w 0x138c11d8009001e 0x18c120827507fe 0x3be0f9806700ca 0x146c271c3f30e61) (w 0xac426084870a7f 0x175e38385aa8b83 0x3ec0c7842b0b82 0x3240c880b106a6))) (q (q (w 0x24007869b018a 0x18660f981bd0c06 0xaec317c3f30815 0xdd40e084a503c2) (w 0x3ec27a850109ce 0x644074849b0942 0x31424f80c90116 0x8ec004800f0d36)) (q (w 0x7cc04180ef0c32 0x90413a825d04be 0x16bc033806500c6 0x3be38385868107) (w 0xae412d81f50c3e 0x90413a81bd0eba 0x31c06980b689eb 0x2de24f8761015e))))))) (q (q (q (q (q (q (w 0x18c36784f50b09 0x11ac24a80b70b5e 0x13d608b84630936 0x11ac23882690f7d) (w 0x64a30cc06500ce 0x35406980e102fe 0x1032069c761015e 0x1ef40ae83f30572)) (q (w 0x3ec134840f0bae 0x31406480b106a2 0x13d4197861901a6 0x126c2678495016e) (w 0x1bc231846b08ca 0x20c026805700da 0x1940318005022e 0x90413a85af00ce))) (q (q (w 0x16bc03183708107 0xba426040838106 0xffc15d8503081e 0xd3c1d440b18626) (w 0x5fe0a7803b01a7 0x3f42e0876d029a 0xfbc0f1848f011e 0x1614383858705d2)) (q (w 0x2c407483130482 0x13042e0807c8327 0x11a4023815680fb 0x102c1ba851b0916) (w 0xd542eb83a5073a 0x63c03e820f05d2 0x2c40c9819101f6 0x3a4189827300c6)))) (q (q (q (w 0x2400780c9018a 0x88c0f981510d36 0x974002825f0546 0x175a023c0830482) (w 0xdd4252862f081e 0xba4077819101f6 0x127c24d85010986 0x1a6c1898063008e)) (q (w 0x3c06480c501d2 0x9740f981510012 0x1404182a30446 0x1a1a023c24104be) (w 0x1f40a6814f01a6 0xbb407e83ef090e 0x123c288849f011e 0x9040f184c50946))) (q (q (w 0x32406280e90626 0x18c1b88046811f 0x824014860a808f 0x7cc023827900ee) (w 0x90412e825f0546 0x138a023c083000a 0x1efc13480fb02ba 0x1f0c15d82e901de)) (q (w 0x119423780630ef6 0x11ac22f85030a42 0xa74033805700a2 0xfdc0bf81968163) (w 0x1d8413480c502f2 0x34e17685470f7e 0xa7405881dd0566 0x904287806d0106))))) (q (q (q (q (w 0x126c2358495016e 0x15c037805108c6 0x45c0028067008e 0x143c03680d28163) (w 0x126c2358495016e 0x45c033806f08c6 0x7740ef81ed0636 0x904058825b02aa)) (q (w 0x14402b8083000a 0x134350804700da 0x1d8400f40b1808e 0x2de24b871508de) (w 0x3141fb8353084d 0x12543b08269031e 0x384210819481a7 0x1f141a880af0752))) (q (q (w 0x125406980c70192 0x2be104846b0ed6 0x1d840c784910a51 0x7c3dc80db01ee) (w 0x82403c80af037e 0x2be05b84e904f2 0xec0cb834d0dfd 0x3ec13487b107ee)) (q (w 0x10841a883a88077 0xec0cc87850f8a 0x1cc235876b092a 0x151c01dc0af004a) (w 0x14405b851505da 0x82408b800500ae 0xa7412080b104f2 0x8243a380470106)))) (q (q (q (w 0x2c405b808304f2 0x14023805700a2 0x1f0a057c241022e 0xea063c2ed03be) (w 0x15c02882790412 0x9e410480c70482 0x15c02880b70a2a 0x2c404185470482)) (q (w 0xee08b8005008e 0x5a407080dd0191 0x1d843dc40c787e6 0x117c24981bf003e) (w 0x2dc27484c70996 0xc6c0f681b081a7 0x138401d85470116 0x11c02b8051016e))) (q (q (w 0x2bc12d8117000a 0x1142cf403b8482 0xf2409440458b22 0x1160b78045015f) (w 0x2dc16d81e30572 0x82414e8241022e 0x144026824104f2 0x187c02240e180ae)) (q (w 0x6c40ef81f505da 0x138413c820905b6 0x96c08b80b70a2a 0x14402680e10482) (w 0x1c242cf404580ae 0x31a057c16f015e 0xc6c204841100e6 0x34c0f681f5015e)))))) (q (q (q (q (q (w 0x138413c804d0362 0x96c0c48117016e 0x2dc01d80450e8e 0x14405882790412) (w 0x904041804700ae 0x180a002c005022e 0x142a1403b83e6 0x1160048602800b)) (q (w 0x1dc10480090c15 0x2403d404784f2 0x9741ed831300e7 0x11a041c24104be) (w 0x97c0f985af0546 0x5aa057c24104ba 0x28c091810f0f06 0xd4c30840b18ad6))) (q (q (w 0x9a425f8769018f 0x5843b940d388e2 0x15da070c0a30246 0x34c07080fd8b92) (w 0x1dac19383a90162 0x133415d81e10542 0x101c09140b188d6 0x3863b380a301a7)) (q (w 0x15dc22283010dcd 0x78c049820b0932 0x2c415880e10ada 0x7cc155806700c6) (w 0x148c285825d04be 0x19412082750a3a 0x97c2d7823b0b5e 0x15da058c24104ba)))) (q (q (q (w 0x4a62ba856d0ede 0x3740abc69d02d5 0x5a631d8123021e 0xd4c215416b8ad6) (w 0x6440918129093a 0x16bc0b58275031e 0x3a4120825f04ba 0xe840bb85c482d7)) (q (w 0x15ac31d812f0b92 0x15b429e8538825f 0x6442d681230aee 0x5ac0978087031e) (w 0x1a6c06280c9010a 0x2c40d68009001e 0x90412e825f0556 0x3f2058c5af00c6))) (q (q (w 0x16402b856b0c32 0x16bc031814b0162 0x1b9a058c3e1000a 0xaec14d83950f9a) (w 0x15d422a80990556 0x16bc3d5850b0ada 0x90412f825d03e6 0x48c0728376825f)) (q (w 0x148c09787670146 0x97c0f985af0f56 0x16bc11d824104ba 0x4be120825d04be) (w 0x82c01b84990aed 0x15b40f1818102d7 0xac40f982ab01c2 0x97c0f9812f0c06))))) (q (q (q (q (w 0x19c032806304ba 0x90413a85af0f56 0x5fe01b8576825f 0xaac158816b03c5) (w 0x64e02c854482d7 0x5cc0d1412f825e 0x15b42ba818108aa 0x6240b481dd810a)) (q (w 0xd4c24f416981ea 0x5ac2bb84a30932 0x9d42b68181006e 0xaac2d780630482) (w 0x82c2434037818a 0x6f4243416b8932 0x4dc1ee83d90b4e 0x43c0b3816b0302))) (q (q (w 0xac401b863b0246 0x31406480e902d2 0x97412f81f3001e 0x4bc02b80290d36) (w 0x9d403180670162 0xde00282410b5e 0x2c61118151008d 0x1eac0f182e901f9)) (q (w 0x3842b580c100c6 0x97412f81f30546 0xdc0a5821b0482 0x2c2060c3e1000a) (w 0x97412f81f30546 0x1e8c09440b18482 0x1a5c29c40fd8f56 0x1dc03a802b010a)))) (q (q (q (w 0x15b42ba845501fa 0x7cc15582a305b6 0x3f6120825d04be 0x1e0c28e852306ed) (w 0xcb431d81230222 0x7cc07e87670146 0x2c4120825d04be 0x4a6174817e81fb)) (q (w 0x18c3d581e30302 0xac0858538825f 0x15b404e812f00ee 0x2c406080fd01c2) (w 0x97c15182ab03e6 0xb6c002824104ba 0x11ac25f409d806e 0x3061ec81368163))) (q (q (w 0xba41f7875f03c5 0x140c940e185ce 0xba403e409d813a 0x172407d81910aee) (w 0x23a03ec14b0ad6 0x6240ee81810252 0xa8c000856d00fa 0x7cc15580370d36)) (q (w 0x1dc03181ad04ba 0x31406480e901ea 0x90402b825f001e 0x27401483e1000a) (w 0x126c1aa849e80fb 0x3a424384a5041e 0x43c06e80c50192 0x1f431d8123074a)))))))) (q (q (q (q (q (q (q (w 0x7cc00782730192 0x97412f82a300ee 0x27400080570052 0x1dda01bc241006e) (w 0x15da038c42500e2 0x15ac0c080710c8a 0x44c2b887250416 0x1d642748747099e)) (q (w 0x1943d584630476 0x97c2d7827500ce 0xad42ba82b3055a 0x1b42038c24104ba) (w 0x15ac07a818102e6 0x3c042808b0192 0x15d403880290d36 0x90412e825f056a))) (q (q (w 0x1194036832e80e3 0x194033807100ae 0x6ac32040718b5e 0x80c117849e80fb) (w 0x118c3a3849b0eb2 0x1940d680a30f56 0x97c13a85af00ce 0x16412e82b3055a)) (q (w 0x3a40ab408f8482 0x314064810f01ba 0x554007863b0246 0x23c022807b0116) (w 0x97412f82b3056a 0x194033807100b2 0x15d2038c2410b5e 0xcd40c086ab0186)))) (q (q (q (w 0xc4c045825b0ad6 0x15c406d807907aa 0x1f0438a8025003e 0x78c23284c70f56) (w 0xb6c120877b0982 0xb8c2bb82dd05c2 0x1c4041805100ae 0xc6a03ec24100fa)) (q (w 0x1104378408f8116 0x22425b8538813b 0x15d4208831b02b2 0x7d4047856b013a) (w 0x78c3a3825b03da 0x15c028807d016e 0xb6c12085770106 0x1c416e82e305c2))) (q (q (w 0x20a03ec037000a 0x1c403e80b780b2 0x48a002c005006e 0x1eca01bc161014e) (w 0x1ec4214842b0542 0x6b401b87ab08d6 0x19c03281f300b2 0x1f6002854280e3)) (q (w 0x1dc03a80170059 0xb623a87ab04f2 0x86a061c0630b91 0x70408883270d1e) (w 0x9e403b801708de 0x78c27787ab09ca 0xa8c12e81f305d2 0x90402c825f035a))))) (q (q (q (q (w 0x2ce0b280b280ef 0x742062c4450dcd 0xd341d440dd846e 0x78415087690382) (w 0xfb4188813281d3 0x82c28340fd8762 0x42e214842b07ea 0x1094246820b09d5)) (q (w 0x10a2089c3a10c7e 0xc62094c3f7029a 0xf0419f412f8406 0x5460c185468267) (w 0x55615c82b109dd 0x97a0abc15f0f21 0x7a201dc25d0076 0xd6c2c0415f860e))) (q (q (w 0x24c37341698b0e 0x5fe232851e82d7 0x16620c8c6f10b31 0x10fc2be41c188aa) (w 0x7042c341dd8882 0xb9c3d141c183ba 0xf640c1843283bb 0x155c29585508307)) (q (w 0x187c08a868a8437 0x8be200868a8447 0x120d0c16f0341 0x1f040f140058172) (w 0x97412d80510356 0x5a211dc24109f2 0x1eac13c81bb050a 0x96c11d81ab03c6)))) (q (q (q (w 0xb74170824109f2 0x71c397416980fa 0x5a60b485ab0b0e 0x1d6c104820f0b7d) (w 0x71e120825b0356 0x51422481850341 0x18c2a680ef0126 0x6160c384b081df)) (q (w 0x1d6c10480ef04f1 0x3be120825b0356 0x2c425080d70169 0x16fc1ab81bf08d6) (w 0x1e7c05840b5864e 0x2d41c480d701e2 0x97402187c10a5e 0x1412083a909f2))) (q (q (w 0x61205ac117064e 0xa9405a85510276 0x1f42ab80ef03c2 0xa1403e40b582d2) (w 0x3be30b856a81af 0x35c078c6170aed 0x2d612080b501de 0x97403e804d0d7d)) (q (w 0x90412e81930482 0x5a6380854e81af 0x1c2a0c2c1590a11 0x3bc002855b009a) (w 0x2d406b857f0482 0x27405ac24104ba 0x177a04ec55705b6 0x90407780d7809a)))))) (q (q (q (q (q (w 0x142ad80830276 0x15f2041c24101de 0x3bc04181c10bda 0x2742c383f90482) (w 0xdb41a14083816a 0x2b619a80ac813b 0x1e4237801704f1 0x90404580510f56)) (q (w 0xb7417081e3016b 0x3be120825b001a 0x23a0d0c3a10239 0x90412d80ef03da) (w 0x3be041808f8b76 0x12b20e0c13b00f9 0x169a0f0c15b02c2 0x13840d881c70b92))) (q (q (w 0x9e403187ab0efa 0x34077875b0412 0x7042dd824104b6 0x3bc0d5816881df) (w 0x90412d85bb009a 0x56409240ef8382 0x16ec02681c1081a 0x15b2077c0ef054a)) (q (w 0x64c2dd41ab80b2 0x61c09840ef81de 0x3bc2d5813187b2 0x185c2ba41878382) (w 0x3be12080ef030e 0x9040e080d704b9 0xb6c0b540d781de 0x61e0d582d3087e)))) (q (q (q (w 0x61a0c9c0590add 0x35c12e80f1011e 0x20e07782410106 0x4c2047c0570169) (w 0x24c06240b58382 0x1d6a062c2ab05b6 0x35e14e82b50572 0xb6c15a86f30ae9)) (q (w 0x15b2077c0b50106 0x2d404180ef018a 0x9e40318706816b 0x20c12080d70412) (w 0x2d605b80b481af 0x165c16d843d0321 0x20c06280d7016a 0x2d61e487788107))) (q (q (w 0x97a041c0830aad 0xc5a05bc50703e6 0x4fc2b540c58f52 0x35e03e81310382) (w 0x23c3d5807304bd 0x80c3a3408f8482 0x22c077c08f0632 0x31406b85af04ea)) (q (w 0x173a062c0830482 0x20c2d780630ba2 0xc6401181d281af 0x22429d40f180f6) (w 0x75c011802f00f6 0x9d40d481bb027e 0x90406b805904be 0x9c414c807d0106))))) (q (q (q (q (w 0x314187825307c2 0x22c077861681af 0x31406b85af04ea 0x16ba062c0830482) (w 0x5aa041c0830186 0x30e15584450602 0x20e04181c10a89 0x153206bc00f0075)) (q (w 0x30c12e40c5818a 0x20c06280590482 0x3c0b087748107 0x20e04185568187) (w 0x22c18b808f0e8d 0x1eac10181e2811f 0x15c18c869103de 0x1542062c2e300da))) (q (q (w 0x1eac07040ef8a32 0x5bc08386b68263 0x15142a3809100fa 0xea41a6832882d7) (w 0x4a43178153045e 0xb20a9c3ef084a 0x141208259035a 0x14402b846e805b)) (q (w 0xb60168046830f 0x90407082e70b76 0x64604183ef0ebe 0x96430586c70445) (w 0xb9c0c8805100ae 0x1d7c12080e105d2 0x6ae04183ef02d6 0x15c0e3c7c101dd)))) (q (q (q (w 0x74e0dd824100a2 0x3840e981ab04bd 0x6ae041824104f2 0x1df40e9c5df0b49) (w 0x14412081c683af 0x88e2ef859e838f 0x78c153832701dd 0x9041118057038e)) (q (w 0x6ec04182e905ce 0x78a077c70b0382 0x97c2dd81f3005a 0x90404182e905ce) (w 0x71e06d819a805b 0x6ac01680ef00f9 0xb60b5824104f2 0x4c2077c1f30a0d))) (q (q (w 0x6ae016808300ae 0x97c09881ad02d1 0xb404182410356 0x53c25e41318382) (w 0x108c20f83a9032e 0x1e6c2df83270936 0x904036822303a6 0x1940e08273000a)) (q (w 0x5a405b85ba82d3 0x704385877d0262 0x5ac120802d00c6 0xba417382e300fa) (w 0x64412f402d8106 0x6b42a740b78482 0x56404e840a8263 0x2dc3d58131016a))))))) (q (q (q (q (q (w 0x7cc0f181a907de 0x97c17482e70b76 0x141c0418241009a 0xb9c2dd81f305c6) (w 0x904026825f05d2 0x1f40b5802d0106 0x2760798386805b 0xac40f180570f55)) (q (w 0x97c12d83ef0ebe 0x82c04185af0482 0x20c12082750932 0x3a42f98336816f) (w 0x13a40de80ab064e 0x61c0e980b10446 0x14385877d00ae 0x9d400e806308e2))) (q (q (w 0x97c020804d04b6 0x1f40e085af0482 0x5ac01680b70106 0x10412c80688157) (w 0xea4024811280d3 0x16ec158877f069a 0x1d7c0bd820b00d2 0x11c41f785ad0932)) (q (w 0x16bc1208275003a 0x8ea034c08302d6 0x88c0de83270e6a 0x18c120870b03ae) (w 0x9d412c81c1009a 0x2c404185af0482 0x11c403e8041001a 0x16bc1208275003a)))) (q (q (q (w 0x2ac034808302d6 0x1df42a840b7805a 0x146c1b980e68227 0xd341d484bb094e) (w 0x6340c783f50ed2 0x1ec085850702f6 0x3c0058113037a 0x11c41208009035a)) (q (w 0x3a415d400b83e6 0x11bc05884e90a16 0x90413a801d08e2 0x904005827481cf) (w 0x16ec0f980e700c6 0xb42d78069016e 0x704055808302d6 0x2e01685af00ca))) (q (q (w 0x1a6120838b0075 0x19403480090c45 0x7405580b70016 0xb42d7824104ea) (w 0x6ec28c400b82d6 0x2e0058544805b 0x9d4047808b025d 0x90434440698482)) (q (w 0x38c08e408f8016 0x2de3d886868157 0x39e21380ed0329 0x2a074c6c90329) (w 0x11c04182e300ee 0xfbc3af824100c6 0x11e041825905ce 0x48c071800f0159))))) (q (w 0x44a056c1630816 0x9cc0d783a50b8e 0x6c40578001001e 0x128c171804700ee) (w 0xba43af84c109ae 0xfbc070825905ce 0x14041800b011e 0x11e120800b0c2e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,1026920227353051177),(5,544992735355641908),(8,2089175),(12,68725181653069),(13,4095636594410358423596),(15,3837314625581896466439),(16,563000535318634528),(22,1892423),(25,1144020420103487504),(27,454899300049461268),(28,544992186538844167),(29,30226281806164425760096260),(34,3689691126247949672454),(35,55615199933284105316917333),(37,68725584339004),(46,134154714316981),(52,3579091736499086434327),(56,172880225806060309890126654625873379368983),(57,37935298805765),(62,756671264831758421),(63,140202498285778),(65,567520080482197589),(71,544992735355641924),(74,1153027620231151761),(78,1648378493358686271),(80,18135842856281025699545094),(82,3837377684775725506565),(85,490925348289396781),(86,722994766375841375799902273556),(87,450407797197291540),(88,2140056527769685770244),(89,563017030409134125),(90,125906699329705),(91,14905541237436853002284),(95,572025876515348512),(96,17114316950),(97,2028411815737883735100150828384262),(98,38386973832974677540266005),(99,274854124593148583168899940393),(105,4612176961917619044372),(107,247613700556319662654749818886),(108,220455974060076),(110,123709555261636),(112,15053115190025522962517),(115,906210496653136089734894305340),(116,4686022469615054454831),(119,4575224926977527496773),(120,65289300052602024003633172),(124,468430992873758767),(126,1130504671607119966),(127,35738154803217),(130,1148557009576755388),(133,314474250221092894978391728190),(137,12349259878),(138,1842004136921817106),(148,69825297096763),(149,134154714284213),(153,16980418756),(168,17114325056),(169,67128589962671338353355842272172171323),(170,1783494178157273166),(171,68723436593188),(175,140202699505868),(182,98531217857769513719308294),(191,200662080077828),(193,1153061709118423233),(194,9003042540049753153628),(195,224855832305670),(201,1026919677798555669),(207,1153027620096901296),(208,67623992074276),(211,9334921799391558049952),(226,16510673103),(227,292766964148117536),(234,9150548947441716592776),(238,1837538473331581004),(240,1819489987679658030),(241,224306412503116),(247,53332622811168),(252,4612172464368527114300),(262,38387453479846891496267846),(264,16509296663),(265,1121531563521794232),(266,1153061158423150768),(267,126458804224199),(268,8818579613909079687364),(269,1032294),(271,123709488226454),(272,1071978770998018193),(275,563003284902903825),(280,1148556458747240655),(281,8302034753247350726816),(289,53332421550148),(293,468429889805295621),(296,9076798003793396162710),(298,4501446957881608413234),(299,9003002017000365523125),(307,990910679573102740),(308,1819489987478298665),(309,9002979499002228670612),(311,1148557009912430812),(319,9408852906269715513494),(320,1139534415213011140),(321,140754200223957),(322,17114341545),(329,1153058410315129045),(340,16980541669),(350,37480131907821365780660300),(362,1153061709319676109),(364,140754468577468),(370,572024229395554336),(375,139104597221557),(382,1153061707440578750),(386,1108005919353659542),(389,571992890025566240),(400,29319882611912369523318788),(409,4021863141561068118101),(430,1949927),(432,140204444410069),(433,9076870067982758035543),(444,1153060609606852828),(470,1153060608667254972),(473,14295769269),(500,140754200232120),(501,192970331111500),(513,120897083408414749952999442),(514,2765580996633547393457523366125921245591666692),(522,9445881522748867313852),(524,9408812373322977894598),(525,1153061708313116883),(534,468400752277356561),(535,123710025089228),(538,1153061708313116862),(539,17181909173),(540,567488191557648428),(541,1148557009912430780),(558,4575211414528975290444),(560,50583374045237),(561,216055242866692),(562,218254266122244),(563,414377898519330836),(564,213858904293420),(565,222652312633348),(566,314465183056012789434441646124),(567,224851335888900),(568,69825297129531),(569,1475820599486753849348),(571,81919790981188),(572,50583642480708),(573,468430992873914404),(574,1819515279198765102),(575,77380587570790436877090848),(576,53332488609824),(577,563003286044188704),(578,134153372106933),(579,3320765255823988736044),(580,1761470),(582,1819488887564034066),(584,3252517),(587,3350821),(588,69827377872990),(594,216057927548972),(595,2324523968508660645906),(596,217707194990636),(597,1801471740275482642),(598,222105241501740),(599,224854020571180),(602,16980582581),(604,139104596959380),(607,1819486138784964626),(608,213861052039244),(609,216060075294796),(610,220458121805900),(612,140204444647640),(617,3350847),(618,3984965149811403989012),(620,4021863141561068068946),(621,31435871794158843363450912),(622,3837386691975785865248),(623,269901155104287026273338302525),(627,3318087),(629,222657145061452),(630,218259904036963),(631,217709342736460),(632,68726255427661),(633,11812544521),(636,55531511914501),(637,17114800359),(638,3285329),(639,3318097),(642,563017030878896181),(646,3984965149812410720297),(649,3837377668281373466665),(651,18135842856281024290144260),(658,1148541614803321039),(661,2089191),(664,1153060608667197628),(665,9003002017000365129797),(666,3136320334185749331972),(670,1148541614802862225),(671,117270416639039205540323372),(672,136903694753976),(687,9371909852130196578344),(700,140754200207544),(705,977386680309416000),(710,1153045214162182304),(726,69827377741886),(727,51682885672982),(728,1157564203729944616),(729,69825297276990),(730,134703866224821),(731,51682885394454),(732,9445881522748330311893),(733,50583374045204),(734,9408852906269715611798),(735,495453140528439366),(737,1153045214564942040),(741,1892567),(742,16510673111),(745,139102651064525),(746,990910679573176468),(748,382843355748802580),(749,549493036112404539),(750,15973802182),(752,1153060607592603709),(753,47834460618772),(754,69825498669118),(755,77380587521269540660576461),(756,31131979875570177766735876),(757,9445881507353825247392),(759,139654017630407),(760,1153052360450875589),(762,454896551270359060),(763,69827377725500),(764,572025878327337013),(765,1876181),(766,68725651243059),(767,572010484829143110),(768,139104932790487),(769,3689691126247949647876),(770,3320765255821304053764),(771,2140029502323630850052),(772,1067421839351357493),(773,3689754181594427990020),(774,3837386693623106936873),(775,1153058410180960440),(776,3837377660034230853670),(777,563000536660975669),(778,572010485164728385),(779,50583239802933),(781,9445868003702574022860),(782,562985691106377760),(783,69827377856604),(784,76773910803985302521897000),(786,22542136033297),(787,201764276387884),(788,10805764116),(789,563017029805252677),(790,50583239688245),(792,67623992074260),(793,563009333223923732),(794,1148554810687914168),(795,10804690952),(796,563003285440069692),(797,46732801359908),(798,53332622835777),(799,69825297104947),(801,53330676531248),(802,140204712976574),(803,47834460635158),(804,1121513967375269952),(805,38387896237737305700835372),(806,16711852216),(807,572010485164728352),(808,29139205685253),(809,563000534983155732),(810,1153058410315284693),(811,140754200477909),(812,9076811516241478590614),(813,292766963879641105),(814,140204712829121),(815,16711950520),(816,46733271146532),(817,454910295635566633),(818,1153058410315284705),(819,1013430876867526816),(820,990910679572062229),(821,486445941139071012),(822,9445881522749001416894),(823,15101255873),(824,38387490413869084560539692),(825,123709555245192),(826,140754200305848),(827,9445872500154570481824),(828,9445746394417134690464),(829,17114341560),(830,4949452701291341344343972727504932),(831,140753327890608),(832,495453140528439334),(833,544992186539229222),(835,69827377872958),(838,81919321194564),(841,1153045214564942039),(842,1153060605445120093),(844,121502545199136),(850,405368501919383568),(851,1153060608667254977),(852,1148536666665402575),(854,9445872513900546326721),(855,486445941273698340),(860,563003285440167968),(862,2361457992901419450412),(864,140754602811582),(865,1153058410180960472),(866,1153061707239252158),(867,68725651284027),(868,69827176046639),(870,140200686092464),(873,9999482888),(875,1076417492459208774),(876,8302034751047790231645),(877,9445746397716005126337),(878,4575283472122610548780),(879,136905574064343),(880,4575283472122610548785),(881,1098996520874180756),(882,200664764760108),(883,1153045214564941984),(884,3984965149810598518789),(885,3099395315889445421062),(886,8302025743848535875744),(887,30528771529027799841030148),(888,140754603188446),(889,17114833118),(890,563003285440045109),(892,37480722140567033904218156),(893,14429962390),(894,140754602811568),(901,125906229469332),(902,1824002384541089808),(903,563007134804648013),(904,1459212464192790532),(905,563003284097843253),(907,486445941273698372),(908,184724061036560),(909,14429634623),(910,468429892825489444),(911,1842018980395655174),(912,307037240588845604124800106500),(913,563017029805056045),(914,1468229559052197894),(915,16510542008),(917,1013428127618597000),(918,572025879535558743),(919,563003285574426644),(921,136905573990569),(923,1153045214430666912),(924,1153045214430666945),(925,4685909891720273322016),(926,53330676514864),(927,16712057063),(928,544994935452770340),(930,16980582629),(931,1837521980522930254),(932,16980287669),(933,4464575992129231691817),(935,16980582569),(936,1153045214564942037),(937,3099395315890183536646),(938,51682885648403),(939,15101239489),(940,2089320949107548762807283214237700),(943,563017029469773901),(945,110016824845891428028088388),(946,110016824845891427021455428),(948,69826371084375),(950,38386900045993434027507756),(952,9372008965414309183664),(953,901257829137551587253078556713),(957,1783478785128718412),(958,15503655062),(959,3763541157889266212870),(960,995365343147515969),(963,68726725238869),(964,69827377856572),(965,454896551270432809),(966,50583374045252),(967,46733808074805),(969,14905203422929881440260),(970,68725584339012),(971,17114833127),(972,3837377666631099293704),(976,4464575992130506661895),(978,8302034753247350358161),(981,224855966539780),(982,68726724976693),(983,108307734503444),(984,1819524072808636460),(986,468430992672546863),(994,14905261974123822055442),(999,572025878461669447),(1000,572025877991931983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1885730,get4 s1885730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1885730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c00280ad0a8d 0x20c1f780e1092e 0x164023813f011e 0xb8c07740478016) (w 0x23c04182e905ce 0x9040058617008e 0x11940aa404780fa 0x97c12d805300b6)) (q (w 0x54c056817c80ef 0x130c2758491099e 0x1d7c12c82b102aa 0x82c03b80f307de) (w 0x90413a801d0932 0x14c02d860680ef 0x17dc12e87230252 0x126400e80f300ee))) (q (q (w 0xfbc2d685af04ea 0x2c04180050482 0x6340914005808e 0x11401d807b001e) (w 0x964120807100ca 0x7cc085801d03e6 0x2c041830f008b 0x11c2d7824104ea)) (q (w 0x3f4356813480a7 0x151c09f855508aa 0x16bc155808300c6 0x23c002804700a6) (w 0x9d4034804480a7 0x14ea022c5af0482 0x3c40ea8089005e 0x6a41f0827104a6)))) (q (q (q (w 0x16e12082750376 0x43c31f87b502f9 0x1d64007863b074a 0x44c0de874709a6) (w 0x1534156801d00c6 0x1142d7824104ea 0x7cc0298083000a 0x4fc0058047011e)) (q (w 0x9c414c825900b6 0x1142a6825307c2 0x14029800b011e 0x2c2308083008e) (w 0x31413a400580fa 0x1af2005c2410b5e 0x193a022c0f301ca 0xaac2dd4047856a))) (q (q (w 0x16e1e6863480a7 0x1a61bd81b50685 0x1a32038c17b01d1 0xe042ee40778352) (w 0x20e198825e80fb 0xc52047c6e506e9 0x50c33a40ad82da 0x33e0e680ce818b)) (q (w 0x1f2070c1070195 0x3c12f407d8376 0x182a007c1210076 0x974001803b8566) (w 0xfa007c00f04be 0x401d4035806a 0x47c061863a8003 0x6b4190403b80b2))))) (q (q (q (q (w 0xfe120825f04ba 0x48a013c0270ca1 0x1432061c5d901ae 0x144a06bc3ad06da) (w 0x87433640e982b2 0x1892076c3f90862 0x5041f240ef8112 0x151c1e9844f0772)) (q (w 0x14e02c805281e3 0x3f609185e109a9 0x13a2085c38d0731 0x90412e80ad0e3e) (w 0x15841b58590815b 0x4be1e082a88227 0x150c098c36b0a9e 0x97434a84d4826b))) (q (q (w 0x3c6078855282a7 0x67a098c1310009 0x32a0b4c107027e 0x150c065c107027e) (w 0x178c039860282d7 0x4c40b4854280e7 0x151c229817301e2 0x42e116810a81e3)) (q (w 0xfec39f838d03d1 0x1a6420b413186fa 0x11fc078808b0262 0x153407882e30116) (w 0x5a62a983cf0cca 0x4c420b80530a89 0x15dc155861680a7 0x904029843b075a)))) (q (q (q (w 0x1512029c1690aa6 0x2a098c1590cc6 0x4c42a7400b85c6 0x1ec40cc405380a6) (w 0x97c0d6846b04d2 0x5840ad806700ca 0x164331808b00ea 0x16742ca85a90482)) (q (w 0x112c228843d0ae6 0x154a029c0f100a6 0x54a029c0530772 0x169c02c813186ce) (w 0x7a20b4c2410b42 0xb1c16c86f1061a 0x112c1dc83f9082e 0x14c225816902db))) (q (q (w 0x5a40b6857682d3 0x5b63c080f082d3 0x1640f48201007d 0x3c402c808b00ea) (w 0x63e1b386ae807f 0xdf41fd803f0a9d 0xee40b683ad082e 0x4c42c9403f8896)) (q (w 0x16422582410b22 0xee41f1803f052e 0x54a01fc3d30896 0x14c01f413180b2) (w 0x153a01fc54502d2 0xfc0ac80590bea 0x54e0ac85f4807f 0x4c201fc03f0a89)))))) (q (q (q (q (q (w 0x1842098c3670482 0x1942f4846b04d2 0x1d40b0815b00ce 0xcec0d6808b0cc6) (w 0x56e1b383270146 0x3c20b4c2ad0db9 0x11442ca805902b6 0x56c0a9813082b7)) (q (w 0x15cc2ce80530b46 0xfc2b98059007e 0xf8a01fc5530e8a 0xfc2a1405387a6) (w 0x10940bc8670807f 0x24c19241318852 0x56e1e7866482a7 0x1ea0b6c2250631))) (q (q (w 0x97a0bcc02b010e 0x6007825d0002 0x1df2007c02500f1 0xd9c30641918276) (w 0x67e04b853c8333 0x1be20d5c3bb0cc9 0xd9c3b941af81be 0x5d402f81248363)) (q (w 0xee4226815a824b 0x1d3c25a803e82b7 0x634318403f8aa6 0xc64212842b00b2) (w 0xb8c2ff82030416 0xab43bf41758482 0x9dc00e80ad0566 0xb8c2ff81750482)))) (q (q (q (w 0x16400040ad8482 0xd2c3b484250742 0x90417185ff02ea 0x8ac3764001800a) (w 0xfc09a800482eb 0x7062958556826b 0x7362a783650aa1 0x75601f81d3800a)) (q (w 0x75e2b783650ae1 0x7720eac1c103a9 0x101432382750f56 0x9740d481f3035a) (w 0x90412980590bc6 0xd2405681dd87c2 0x17fc0dd835e8403 0x9042b6820b87ba))) (q (q (w 0x8041058590843b 0x7541ff8241043a 0x772100c03f01e2 0xfc18783ff0692) (w 0x153c10081d50a8a 0xd9405685928403 0x754002820103ae 0x1642056c03f01e2)) (q (w 0x75c056859b0002 0x3c40ea80050402 0xd940ee4001807e 0x8040eb81d507fe) (w 0x4187803f000a 0x1b9c16d863e815b 0xec0618085031a 0xaac033806500e6))))) (q (q (q (q (w 0x178c12e80af03e6 0x2e412080ad0326 0x1410081d7026a 0x114401f80f103aa) (w 0xd2c13a40018002 0x609780008077 0x18c016c02d0c8d 0x73409a80010322)) (q (w 0x6097803f000a 0x3f201fc44b0ca9 0x2a428b40738146 0x9d201bc0370246) (w 0x139c2758725053e 0xa7c0338276815b 0x1a9a057c4eb015a 0x3dc18540c385ae))) (q (q (w 0x3de1b584d481e3 0x153207ec0010a91 0xe041b141358116 0xe7c2d9842502ee) (w 0x6361ee82e30416 0x48a0c8c0090675 0xd20c9c161038e 0x24c39b402f805e)) (q (w 0x15242a680358596 0x65a0e3c18d0002 0x11442a641d58116 0x3a0e3c18d038e) (w 0x1e5c2ab400f80ce 0x19ac3c541d7838e 0x16441b680a303bb 0x14ca100c3790826)))) (q (q (q (w 0xf0c0398513009a 0x144c33481228417 0x444375421d8146 0x4bc0e641118246) (w 0x8ae32e85468447 0x8b611f83a30cf9 0x1974117c7490aed 0x7a412783b68477)) (q (w 0x82c1da820084e7 0x6a428642018786 0xeb41da836d04da 0x1341008159082e) (w 0x63a100c3c300e6 0x4443c5420b86da 0x1d242b6426d82b2 0xdb4136841484f3))) (q (q (w 0x1e843a5874103ea 0x1562136c0010146 0x30c2c342998e92 0xa7e0eb85a68187) (w 0x158408982d70401 0x8ee11d85868547 0xc5c37582ab01ad 0x160206bc00103de)) (q (w 0xdb40ee42a58cba 0xf0c20b85b902b2 0x19120eec3f90146 0xf0c13682a502a2) (w 0x35c37580e882a3 0x8b413b801f0082 0xc5c1558073009a 0xdac1e1800103de))))))) (q (q (q (q (q (q (w 0xcc0d140418146 0x2140b980890302 0xce0a885870082 0x1bc414f820b0185) (w 0xce051803305b6 0xcc11d865d0ad5 0x8ac11d40338a86 0x9da019c033022e)) (q (w 0x1cc026822d00da 0xb5c051836b0786 0x1512036c2e30082 0xcc2a1806d0e92) (w 0xa8c2c840338a9e 0xce01982790066 0x1d2c0c781f509dd 0x13c2d3801f08ca))) (q (q (w 0x1340eb822d00aa 0xb7416b81dd00e6 0xdac05183c305c2 0x106045804080db) (w 0x1b6019854300da 0x1a041c0815f0869 0x1b042a8818f0176 0x65c0cd81770c8a)) (q (w 0x5642dc836d06d6 0xb541fc83c3082e 0x150c11782d70116 0x150a036c03300da) (w 0x1e62020c2e30082 0x1ce25380b10052 0x2c404f81910f31 0xc9c1d48049094e)))) (q (q (q (w 0x743a4818d0ae2 0x17942ff827702f6 0x1cec15e824707ea 0xffc18c831703de) (w 0xdac17184710002 0x1b404580410532 0x9e2019c54f0066 0x164408985610402)) (q (w 0x4ca019c2d70066 0xce0198041836e 0x1c32024c1270a89 0xc640f787b10e76) (w 0x66c07d8101032e 0x16c4019406d85c6 0x9c38c409f861e 0x78427f846b004f))) (q (q (w 0x1942f2817b0116 0x1562058c24704ee 0xc640ac80b100ba 0x9dc2ff801d0116) (w 0x1d4c38b40b1848e 0xdc0e3806f0aca 0x1562037c08b0002 0x66c0d7806f05de)) (q (w 0x5ec23883c30162 0x9dc2ff801d0bca 0xc6439d82bd048e 0x27c30a808b03de) (w 0x157c1ff80010ad2 0x9c41878033087a 0x2b423e406f8ac6 0x5ec00e806f06ca))))) (q (q (q (q (w 0x17943b485ff04ee 0xc6439d82bd048e 0x157c045861503de 0x9c41ff843d0ad2) (w 0x158c18780330002 0x1c7422e406f813e 0xcc2298546813f 0x44428940b1861e)) (q (w 0x1eaa05dc0a30f16 0x9439040c38052 0x35e3d5807500f2 0x1a92074c0290ca1) (w 0x117418b83150112 0x40639d831881f7 0x7840c580c70159 0xc5c0bd836b00da))) (q (q (w 0x35c0f1406d8632 0xc6c0778228815b 0x78c05684f70f56 0xffc07d40ad8982) (w 0x240bf40c78002 0x169c0cc81b10ea6 0xffc05d816103ae 0xbbc2bb40d78002)) (q (w 0x35e1e180d701df 0xea419380af08f9 0x1da4078806d00e6 0x19406b84710bca) (w 0x741b583170542 0x18f4123827504ee 0xc3c019843d018e 0x2c4045806f0162)))) (q (q (q (w 0x19c03280d680db 0xc6439d820304f6 0x10f4037836b0162 0x22c036830f0066) (w 0x22c0f7406d8162 0x1ba2036c0b100da 0xa4125807b0dc2 0x3ba014c36b015a)) (q (w 0xcf2039c3c30146 0x27c18d81f103da 0xb74045802900e6 0x10f403682e305c2) (w 0xc3c019800107fe 0xa6037836b0162 0x153a019c2e30201 0xe041cb40298052))) (q (q (w 0x1be04e842480db 0x9d413b801d0efd 0xa60208028803b 0x1ce02a804f08dd) (w 0x11ca04ec13b0249 0x1d403c824900aa 0x27e13d81bf04ee 0x1d412380550e41)) (q (w 0x2b60f7831704ee 0x134423184fd004d 0xea4087817d099e 0x3cc1a6806700ca) (w 0x17943b4827704ea 0x40415e82470542 0xc6418b81ef0aae 0x151411583ff0002)))))) (q (q (q (q (q (w 0x9c0eb8550804f 0x5dc0768272804f 0xb54082815903aa 0xf641fc83c3087a) (w 0x89400b80ac8163 0xc6404f807904f6 0xc5c15580b0813f 0x2a40c840ad804e)) (q (w 0x1c443b140b18ca2 0x2c423784e10a46 0x1042a740c7864e 0x27c0328067018e) (w 0xc640f780290172 0x1062a283ff0002 0x17943b4817b070d 0xcc057852d057a))) (q (q (w 0x7bc02080ad0b4e 0xffc0138319062e 0x1bca013c1d70002 0x155a020c02705b6) (w 0x274020802705c6 0x5cc0d340278052 0xa42a38085027e 0x4bc0e680270116)) (q (w 0x93c03f402783ae 0x9e013854c8053 0x9e01384510069 0xd603381bf04f5) (w 0x1e92020c2490ea9 0x23432d40658136 0x26e22d86da80ff 0x196204ec3af04f9)))) (q (q (q (w 0xafc18f409f80d6 0xb042e140ad85ea 0x31e1798182815f 0x152c06bc02701f9) (w 0x3be145867881db 0x272057c2f1015d 0x18a410f409d8756 0xb1401440ef81de)) (q (w 0x126403e82748053 0x5940ae876c80fb 0x8436384a881f7 0x1ec00986ee81fb) (w 0x14d2080c4f900ea 0x98412e80130012 0xd62004c07500f6 0xe403c8015002e))) (q (q (w 0xe8430483428027 0x152a00ac163023e 0xb0c0f440178b96 0x9341e183b68073) (w 0xe61688038820b 0xbaa082c3f90209 0xf5c082411187d6 0xc0c18481e8820b)) (q (w 0x49616882328227 0x1a61a480690399 0x15140b883c50091 0x17602e85448093) (w 0x13402c84b90a89 0x5441e2854482a3 0x58c02e415180b2 0x4940f4405d82b2))))) (q (q (q (q (w 0x7a20afc09302ea 0x4da0b8c2c9057e 0x4de1ef806b0302 0x11aa0b9c2390ccd) (w 0x95a0bdc05100ae 0x118a0c1c3cb0556 0x1ed426d418b809e 0x17f43c5418f864e)) (q (w 0xc9c1b384dc8323 0x39406f819a834f 0x6c6148831e835f 0xd120dbc2f104a1) (w 0x51407041bf8776 0x51616681b081c3 0xc6a0d8c28f0c01 0xfa00cc2b50032))) (q (q (w 0xf7c04f403f87a6 0x226044807a813f 0x182a0e3c41b0831 0x1bc214400d801a) (w 0x1024022849880df 0xfbc2d685f7029a 0x3e40098606808b 0x1540c540f9864e)) (q (w 0x4a40798626829b 0xb9c3b485ad00de 0x4bc2aa412987de 0x1a1c10886468317) (w 0x15241af818b0376 0xd741c0821b0a96 0x172c2fd83dd0692 0x3ac0f8848683bb)))) (q (q (q (w 0x1b1c0cd81970822 0x1aa40b840218042 0x8dc222824d063a 0x15120f0c28705f2) (w 0x1c4c02e81ed8796 0x7842a681ef83aa 0x17aa0f0c1050aaa 0x151c0bb8197010a)) (q (w 0x58c0f64201888a 0xa44100805d80ba 0x15540f7854d046e 0x5dc0f0854b01ae) (w 0x70c0e341e18a8e 0xa2c18e8039071e 0x71e222823705f2 0xf2409680770689))) (q (q (w 0x8060028241039a 0xf242a781cd01f1 0x1340288057025a 0x1ae400c82050012) (w 0x190c04582b50906 0x8042a581c70a9a 0x5740b181650a8a 0x10740e0855102b2)) (q (w 0x67c37e80388013 0x21c2a68537088a 0x6540cb80f50116 0x15242a381770012) (w 0x442a5400983c2 0x152400485550002 0x614096400983c2 0x16412c85450792)))))))) (q (q (q (q (q (q (q (w 0x1262008c1a9009a 0x4aa00cc5ad01e6 0xbec04f40518796 0x17e02f8544813f) (w 0x5ca063c3fd018d 0xd940094097812e 0x1643d780148027 0x3e6000855481e7)) (q (w 0x3612d800d04b9 0xb9c00682ab0135 0x178a095c24105b6 0xe00180430c16) (w 0x10e246814f01cd 0x149c1d480030956 0x131426184eb09da 0x137c23c40e789de))) (q (q (w 0x77c158804b0f0e 0xda42ad404b8482 0x10c08a414f8b02 0x16041d480f30006) (w 0x13ac09584ed0a4e 0x740f184ef0986 0x169c1f7875f0fa2 0x77419582370482)) (q (w 0x3ec29f40438536 0x2dc1c284c10ce2 0x1dc1a140b789d6 0x4243b840778e16) (w 0xdb42a180770a72 0x2dc0b280ff0f12 0x141b4832b01e6 0x9043e883ef0ebe)))) (q (q (q (w 0x5641b6878881f7 0x151a03bc0b500ee 0x77411b812b01f6 0x1d7c3e8804303ce) (w 0x904195829b07de 0xee01d8498816b 0x10c1208005016a 0x10e00085550aae)) (q (w 0xff417980090865 0x10c22283d9018e 0x2d616d809a8087 0x1542017c109005d) (w 0x2436240c783ba 0x150c034828503d2 0x10c2ab830106d2 0x155a021c005018e))) (q (q (w 0x14e2021c043088a 0x2dc017816501fe 0x8dc079809301f6 0x1d7c3e8841d03ba) (w 0x1dc195804b07de 0x90407c80430076 0x15c2017c547000a 0x1dc017858101e6)) (q (w 0x3e402181dd0482 0x12c07980e6805f 0x1f441f7875f0656 0xda42a140698482) (w 0x14017814f00d2 0xbe07c804303ba 0xbc095803b0039 0xfbc025875f0fa2))))) (q (q (q (q (w 0x8dc12080050086 0x74c017c0f90656 0x1e1c199804a8077 0x187a021c0050562) (w 0x36006804b89b2 0x1a62cf836b0acd 0x2d203bc5f10c35 0x42c2aa807d0072)) (q (w 0x8dc1208001020e 0x12a03ec45b0076 0xb6c095809b0556 0xfbc3e8875f003a) (w 0x1403e80690086 0xbc11b82410002 0x12fa025c03b0692 0xfbc3c4850502ba))) (q (q (w 0x38c33087c480d3 0x1a4203837501be 0x13b428d83a90006 0x15fc0aa84c109d6) (w 0x1f441f7875f001a 0xe00282410086 0x1eac0c381ad0bc5 0x13c40f1802d00ce)) (q (w 0xec12080430fa2 0x167a006c0010aaa 0x4025800d0006 0x70401d8349005e) (w 0xefc10940038076 0x1032006c3d10292 0xce2016c3f1053a 0x8243e7402f81b6)))) (q (q (q (w 0x81c10284988077 0x12e09e83e68087 0x1ea034c3650e2d 0x132203ec0750186) (w 0xb8c00c409b877a 0x2d622287508033 0x99a05bc4570189 0xad43c640c38da6)) (q (w 0x31e0d78788818b 0xc6a073c45b0e71 0x7cc31540218042 0x3ee22885e681e7) (w 0x7617187d10039 0x15141df81470909 0xad427c86ee81ff 0x439785548213))) (q (q (w 0x15242a5800180b2 0x11642bc8541051e 0x153207fc0ff0282 0x3fc0a0810b8cbe) (w 0x45616485d481ff 0x5b2080c4810201 0x39a095c1e30ef6 0x16423341478592)) (q (w 0x1524001854a829f 0xa4422d858c82ab 0x2660aa81e90132 0x55404c82bf01cd) (w 0x39e0db81e88133 0x45204cc66f0131 0x51c0aa41158522 0x5f204cc0990cde)))))) (q (q (q (q (q (w 0x38c0914147899e 0x1cba0b6c1670f12 0x564093400b8016 0x1884003840d0792) (w 0xb8c1f7841d0272 0x3842a2412781c2 0x49c0c4804481c3 0xecc2a440458a8a)) (q (w 0x155402282b50a8a 0x155a022c0990a9a 0x151409c80450cf6 0x1162a281390092) (w 0x60406b84890a95 0x35e25281468093 0x12ba093c3a10a09 0x49c08f413982ca))) (q (q (w 0x8741558190824f 0x1e0038544828f 0x15220a9c2ab02a5 0x184a0b2c54500b2) (w 0x28c2ae815382a6 0x15140b181650246 0xf3c1498547046e 0x115c14b815b0aaa)) (q (w 0x162c0a9857e82cb 0xf3c14981dd02ca 0x56c2aa82370a8a 0x115c21b8457052e) (w 0x42c0a181410a9a 0xfa4067835e8217 0x1622067c3cf0286 0x15ea0a9c58f0e5a)))) (q (q (q (w 0x56e37a80590e5e 0x10dc2a280ff02a6 0x42c39f838109f6 0x54e1dc83bd0aaa) (w 0x54e0a983cf0b99 0xa3c2aa81d70a95 0x16220b2c1530d86 0xf3c32486f50cae)) (q (w 0x5940a9860f0216 0x1b0c14784370a8a 0x9c40ad417382a6 0x55c172801a82b7) (w 0x3c4051872d0166 0x6e2a283ef0116 0x160c00d86570b15 0x7741e7834907c2))) (q (q (w 0x5040b2817302b6 0x15140a986c30c1e 0x157200dc10b086e 0x56c06783cf0cae) (w 0x183c0a0816502e6 0x42c21b854502a6 0x13ec2c3401b8036 0xf3c32b858e819f)) (q (w 0x59421b85450dea 0x183c0a0801b019e 0x6e27d810b02a6 0x5a067c6f5000d) (w 0x110c2ab810b031a 0xefc025401b8036 0x93414482648097 0x83c088410b877a))))) (q (q (q (q (w 0x59c055840a8283 0x5260a485448157 0x151208cc11904a9 0x60c2a2415382de) (w 0xe8c041863a82b7 0x1ec2041c059074a 0x1b42df40c7818e 0x194a036c1bb0396)) (q (w 0xa5404d416582c6 0x59e15783168137 0x66c28280db0341 0x151206dc161035e) (w 0x4b42a2413d827a 0x18608b8060825b 0x15120b0c5b50a89 0xf242a2416f877e))) (q (q (w 0x4ee09d854482e7 0x151208bc1170295 0x1442a2414b886e 0x36006854480a3) (w 0x16b2025c04b0a89 0x5061f784270282 0x19fa09cc15d0271 0x1b7a0aec45b020e)) (q (w 0x1b5c20d418382de 0xbe413f85bd0376 0xba0c2c4450516 0x24c36c402f81be) (w 0x67e0fb8374832b 0x4c20d0c2e5090d 0x9406441118222 0x1eb4051819e8193)))) (q (q (q (w 0xe6206ac0d502ae 0x14da098c323007a 0x58c09340898112 0x1f40078072824f) (w 0x196148806480e7 0xbf203ec0c7032d 0x2fc0d040c7888a 0x66c15b82af01be)) (q (w 0x17dc282808b00e2 0x59a0cfc3ef02c6 0x34c0a741a185be 0x11dc09640d380b2) (w 0x115c1e981aa829f 0x15c0bd87928357 0x5ee203826080af 0x10c1c182e90419))) (q (q (w 0x6b615a86328087 0x1f409c86c90615 0x89c0d084eb03c6 0x150a03ec3ef011a) (w 0x41c2a1408d81a2 0x31606280f881a3 0x55209cc3910725 0x6be1ef815580a2)) (q (w 0x5560d7872702a9 0x4d20d7c3df0e4d 0x197c2a9415582aa 0x1a209ac155026a) (w 0x7a2079c36f01e6 0x87c1458125060a 0x2141ef806b05f6 0x4542178144824b))))))) (q (q (q (q (q (q (w 0x154c001854900be 0xbfc0324115827a 0x8f42a482cd022a 0x154c2a585370006) (w 0x4d409e8085024a 0x196045854d010e 0x15240a886370ced 0x7a2043c4510ba6)) (q (w 0x1a08ac2f105ee 0xec2ab41258332 0x2f40e381e30d06 0x1c3c03a8079030e) (w 0x1544193801306d2 0x9c400b809f0a92 0x5dc0a08556817b 0x2f403186fb030a))) (q (q (w 0x11ec3a5870f00ca 0x1e541b4830f064e 0x5c2a385510a86 0x6a404f854904e2) (w 0xa2c10f80e6817b 0x2f42a781b500d6 0x940bf406b87be 0x21c1228765014a)) (q (w 0x6e412f832703d6 0x155409781510a9e 0x6a42a1836900d6 0x27c2a485510516) (w 0x4e2012c271002e 0x79422880fb05f2 0x19c401d85be80d7 0x155c1f780bf0222)))) (q (q (q (w 0x1a4c18f8445010a 0x1ac2aa879505f6 0x151c23d833701c6 0xa2c18781a902ba) (w 0x7ac2a78327046e 0x15440dc81fd03f6 0x5c0e6809f0a92 0x1d2c022403b84e2)) (q (w 0x6a401d8543004a 0x153c13880170aa2 0xc7417c8390804b 0x154c22b81b100ee) (w 0x6e40f281fb004a 0xa2c04f8271002e 0x17bc04e4025846e 0x187c1b683410726))) (q (q (w 0xd0201dc31d0556 0x187c309836d02c2 0xec22d8547032a 0x155408a81c70aae) (w 0x1524012812f036a 0x5c04f828b046e 0x2642a9402584e2 0x5d40f4403b81fe)) (q (w 0xaac0498291015a 0x151c02e82370bee 0x154a035c1b30076 0x5c426480c70012) (w 0x26148803b04c6 0x2d429282f303d1 0x2614881b30012 0x9c1e180530aa5))))) (q (q (q (q (w 0x155c035855508a2 0x942a582910012 0xc0d585528013 0x942a580090a92) (w 0x43401e81d88077 0x2dc1cd81c9064a 0x7940fd81fd01fe 0xec0dc8237052e)) (q (w 0xc2a9801b08ae 0x942a580090a92 0x155437a814a8013 0x15341c9839104de) (w 0x3fc2a3801b0012 0x33c0068542804b 0x1bd418b82e30a96 0x110c2aa8557056a))) (q (q (w 0x151c04580250896 0x1524004854d01fe 0x7f40fd81e5046a 0x15c084400d8372) (w 0x22c26e80130dba 0x38c19380e10a8e 0x137436e40258a86 0x98404082b5010a)) (q (w 0x1e3c030805902b2 0x1c5c0718125004a 0x734193824308f6 0x153c0d480170aa2) (w 0x6e40ff81fb03d6 0x242a6800d0aa6 0x6a4062400d8a92 0x342a480090a9a)))) (q (q (q (w 0x66c0ac8530801b 0x3d408385470116 0x3410a80090a9a 0x6a42a8806906da) (w 0x11c423440258a9e 0xddc36e851b05be 0x7c40fb831a8077 0x22c0c784dd0076)) (q (w 0xc9c01284530a8e 0x1544034847b01c6 0x155c2a785550352 0x4942a180090a9a) (w 0x4142a781a90aa2 0x242a6854b001a 0x88a012c0170aaa 0x962aa8025002e))) (q (q (w 0x59a01dc0170399 0x12cc261802d805a 0x63c02e819b0206 0x44c13e403d8116) (w 0x1f4036855707ae 0x13740cd803d01ea 0x32c2a3808b00ba 0xdb41b781b3050e)) (q (w 0x49438b80e30a86 0x5c2a8832708f6 0x15340d480250076 0x152c126854f0012) (w 0xa243994025801a 0x4942a1403d877a 0x242a681a9007a 0x3400d85510a9e)))))) (q (q (q (q (q (w 0x962a580250aa6 0x70400e87d10251 0x1544072836f0746 0x1d2c289850d0676) (w 0x54c096401d8146 0x155400e816100be 0x6a407f8553004e 0x94004854d0a9e)) (q (w 0x11b200ec00d0366 0xfbc17182e50342 0xc341c78220807b 0xa42a881e900da) (w 0x14dc01e85570382 0x3d406f80eb06de 0x1cf40fc807f032e 0x9c2aa837f00ba))) (q (q (w 0x6cc012854f0352 0x242a6808b001a 0x12a00ec01d0a8e 0xa542a883d30332) (w 0x6a400e85530036 0x5ac00ec00d0a9e 0x12e03180c08053 0x155c02584f300f1)) (q (w 0x37c075836f007a 0x1cf40fc817701ea 0x151c045805d03de 0x6a401385550052) (w 0x242a6800d0a9e 0x9e00e8543004a 0xa62a182950e65 0x154c00683bd003a)))) (q (q (q (w 0x26c2a9401d804e 0x9e2ab81c1039a 0xef42a883670051 0x3400e854f0036) (w 0x154c0c681cc8053 0x9400e80270052 0x36004854d001a 0x76130805902e5)) (q (w 0xad431c8159029d 0x32012c2b50c5a 0x7401240278316 0x6a42a48027056a) (w 0x17ec00680090a9a 0x45c0d74009801a 0xa042a680070362 0x24099854304e2))) (q (q (w 0x3b401f8552801b 0x25a006c00d0786 0x3bc05781e9059e 0x5e429b84510516) (w 0x7d40b4401d8a8e 0x4040d380f70326 0x15340458007024a 0x6c42a88553003a)) (q (w 0x3e40a8854b002e 0x153c2a1800d0a92 0x151c2aa80090266 0x3d438d8642801b) (w 0x1ec0318023019a 0x1b8a00ec08b00ea 0x1340a885490786 0x70c04381e8804f))))) (q (q (q (q (w 0x19cc05781d10046 0x1534228828b046e 0x15540048027003a 0x154a00ec00d0a8e) (w 0x3400e80ed0e9e 0x3fc2a9400d8aaa 0x15540068049003b 0x9e02f8548801b)) (q (w 0x1c2014c04701f1 0x8f4098403d87de 0x10e0de8042807f 0x4a005c00b01f1) (w 0x50c2a14013864e 0x12609f8542808f 0x150a025c13b0a85 0x2e401840538292))) (q (q (w 0x15e05c81168063 0xd1202fc1730689 0x17ec2a74061878e 0x151a035c36b00d3) (w 0x34c3a0406d8bf2 0x58c2a380ff0aa6 0x16400680a30246 0x1d609b854680e3)) (q (w 0x1d40c48057035d 0x24038854f037e 0x15c00b855080af 0x116c349401784e2) (w 0x45415580150a8e 0xdb431982b50a9a 0xd0c1bd800d00b2 0x9c401d40158012)))) (q (q (q (w 0xcd40bd878e8077 0x1e2202bc05901a6 0x155c1f7861f0232 0xcdc0d6854d038e) (w 0xec04180570672 0x542a78059001a 0x1bd407f8546802b 0x11c1f44057801a)) (q (w 0x15c2a68457051a 0x5600a8553002e 0xa0c2ab845900d9 0x42c155800d06c2) (w 0x5e00a85490012 0x48c1d284070671 0xadc30240578242 0x2c401b8021009e))) (q (q (w 0x1544193801309ba 0x754075802d0382 0x1842a7803b0336 0x1d40458163033e) (w 0x542a4800d0012 0x153200bc0170aa6 0x542a48017013e 0xdc01a864a802b)) (q (w 0xf43e8876d011e 0x24c39b84450aae 0x10040fb83a7021e 0x49c08f812301c6) (w 0xb34133804d02ca 0x243ab854702c6 0x5e00a854b001a 0xd606880490349))))))))) (q (q (q (q (q (q (w 0xee09180a30302 0x22200bc291002d 0x25406885370056 0x24432981590346) (w 0x10b2015c00d0302 0x3d4068853700d6 0x56408d81a3012a 0x153401581810122)) (q (w 0xf1c1a3402b802e 0x153c0c88034807b 0xac208836d007a 0x3400480910302) (w 0x24405180348057 0xf603484470302 0x5641b580d10d99 0x111c006803b00ae))) (q (q (w 0x111c01a403b8122 0xe9c00f40358122 0x1baa00fc11d0176 0x1b3419e80f50192) (w 0x1ac00f8159080e 0x153c01d804f006a 0xadc0c0803d0bf6 0x3412984470056)) (q (w 0x5c2a680150a96 0x19c2db80aa803f 0x5f4267814d094a 0xb8c2d6801907de) (w 0xac0b680d68057 0xb8c2d6801902ae 0x15342a3801f0aae 0x3400a854b002e)))) (q (q (q (w 0x145c03385b68057 0x73c0464035823e 0xd40268267072e 0x17dc3c482ab06da) (w 0x2a4024819d02b2 0x344030854f014e 0x1cb41c080190012 0xb8c04885ad02ee)) (q (w 0x542a5801f0aae 0x6600b854d001a 0x6405180610a9d 0x742a380090056) (w 0x11c32640198a8e 0xd9c14a8146803b 0x154400e81bf0a9e 0x640b180090036))) (q (q (w 0x35407e401d801a 0x13c235846504d2 0x3c07485230142 0x4aa007c16300e6) (w 0x12cc07e8103056e 0x13c0a6846508de 0x58c016803700aa 0x7e38980eb0116)) (q (w 0x153c00f80130435 0x36c075800f00c2 0x154c0cf861d0e26 0x3400c808b003a) (w 0x152c00b854d0012 0x11c32f400f802a 0x3fc2a386f50a9a 0x4e0078549001a))))) (q (q (q (q (w 0x152c00180010a99 0x60078549002a 0x74400bc217007d 0x8dc14b81db0432) (w 0x5e42a6853708ae 0x4c07f85470dea 0x16400085530036 0x3400a800f0a92)) (q (w 0x5c01840018012 0x14c0ed821903a2 0x2432f8237052e 0x9c422b801b0002) (w 0x16c0148556801f 0x22c000816f027a 0x3c2a680ff0a8e 0x152409e8050801f))) (q (q (w 0x3e0008553001e 0x40b780530425 0x154c007854b07a2 0x5bc00483448027) (w 0x153200ac0010aa6 0x4c00a80070306 0x42a9800f0a96 0xe417d815e801f)) (q (w 0xf7c14581b7043e 0x1caa009c07900c6 0x4c0118009046e 0x4c00080648027) (w 0x9aa009c66f0a8e 0x9340f68009004e 0x6b200ac0010a92 0x941a3836d0022)))) (q (q (q (w 0x6bc025800702e6 0x3413880010012 0x1e00a80130a9a 0x46000800900bd) (w 0xd942a8800b0381 0xc2a680110a9e 0x1c2a5800f000a 0x1602580508007)) (q (w 0x1524007800100d6 0x4002400b8006 0x372002c0030a92 0x4e11881c90522) (w 0x10e411f83f30bb5 0x66c010802f02b6 0x69c02e81ef005a 0x1940c780130a9a))) (q (q (w 0xffc00480450a8e 0x2c00185490002 0x140078007001a 0x155c0e08551064e) (w 0x104201400b8a9e 0x3cc275876d048e 0x12b41f783270086 0x5c4061401381b2)) (q (w 0x2414886730046 0x1ba001c0030a92 0xc2a682e30066 0x4c2a883dd038a) (w 0x2fc05984af0a5e 0x1142a3806501e2 0x3c003854b0002 0x2c00683ef000a)))))) (w 0x110a9e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h116 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u14 := (R u78 Z671 78)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885730 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1958,Z3166,(R u1 Z3 1)⟩,⟨(R u78 Z723 78),Z2219,Z3417,(R u78 Z723 78)⟩,⟨Z1199,(R u79 Z2418 79),Z3697,Z1199⟩,⟨(R u91 (R u79 Z1585 79) 91),Z2806,Z4072,(R u91 (R u79 Z1585 79) 91)⟩⟩,⟨⟨(R Z113 u131 131),Z2009,Z3227,(R Z113 u131 131)⟩,⟨Z897,(R u37 Z2284 37),Z3505,Z897⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2485,Z3816,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1655,(R u57 Z2925 57),Z4147,Z1655⟩⟩,⟨⟨(R u1 Z408 1),(R u57 Z2067 57),Z3294,(R u1 Z408 1)⟩,⟨Z1001,Z2358,Z3559,Z1001⟩,⟨(R u91 Z1427 91),(R (R (R Z2589 u82 82) u113 113) u116 116),Z3917,(R u91 Z1427 91)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z2977 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318,(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u21 Z1081 21),Z2387,Z3641,(R u21 Z1081 21)⟩,⟨Z1511,(R (R Z2645 u83 83) u116 116),Z4025,Z1511⟩,⟨(R u37 Z1879 37),Z3052,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1969 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z39 1)⟩,⟨(R u12 Z795 12),Z2252,Z3430,(R u12 Z795 12)⟩,⟨(R u120 Z1227 120),Z2425,Z3747,(R u120 Z1227 120)⟩,⟨Z1606,(R (R Z2830 u53 53) u56 56),Z4114,Z1606⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z2034 u36 36) u56 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u12 Z155 12)⟩,⟨Z903,Z2325,Z3521,Z903⟩,⟨(R Z1337 u89 89),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3821,(R Z1337 u89 89)⟩,⟨Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4166,Z1712⟩⟩,⟨⟨(R u1 Z420 1),(R u57 Z2080 57),Z3300,(R u1 Z420 1)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2366,Z3601,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1435,Z2594,(R u81 Z3996 81),Z1435⟩,⟨(R (R Z1817 u67 67) u97 97),(R u121 Z2981 121),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2166,Z3323,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1130 21),Z2399,Z3651,(R u21 Z1130 21)⟩,⟨(R Z1521 u14 14),Z2656,Z4033,(R Z1521 u14 14)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3103 u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u37 Z1974 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z61 u130 130)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z2260 100),Z3491,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u57 Z1245 57),Z2437,Z3754,(R u57 Z1245 57)⟩,⟨Z1620,(R (R Z2858 u87 87) u117 117),Z4133,Z1620⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R u120 Z2045 120),Z3259,(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨Z943,Z2335,Z3545,Z943⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2551,Z3854,(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩,⟨(R (R Z1735 u33 33) u36 36),(R u121 Z2935 121),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u12 Z463 12),(R u121 Z2102 121),(R u120 Z3304 120),(R u12 Z463 12)⟩,⟨(R (R Z1041 u82 82) u116 116),(R u78 Z2370 78),Z3610,(R (R Z1041 u82 82) u116 116)⟩,⟨(R u21 Z1456 21),Z2610,(R u81 Z4004 81),(R u21 Z1456 21)⟩,⟨(R (R u100 Z1865 100) u116 116),(R u121 Z3028 121),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨(R u12 Z570 12),Z2170,Z3328,(R u12 Z570 12)⟩,⟨(R u21 Z1142 21),Z2409,Z3666,(R u21 Z1142 21)⟩,⟨Z1539,Z2771,Z4043,Z1539⟩,⟨(R u37 Z1908 37),(R u57 Z3111 57),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u101 Z1996 101),Z3208,(R u1 Z99 1)⟩,⟨(R u79 Z813 79),(R Z2272 u76 76),Z3498,(R u79 Z813 79)⟩,⟨Z1293,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773,Z1293⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R Z2910 u116 116) 120),Z4140,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z369,(R u100 Z2055 100),Z3263,Z369⟩,⟨Z989,Z2346,Z3551,Z989⟩,⟨(R u91 Z1421 91),(R (R Z2563 u58 58) u178 178),Z3901,(R u91 Z1421 91)⟩,⟨(R (R Z1763 u66 66) u97 97),(R u121 Z2973 121),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u12 Z475 12),Z2135,(R u120 Z3308 120),(R u12 Z475 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2375 78),Z3633,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1500,(R (R Z2618 u59 59) u179 179),Z4017,Z1500⟩,⟨(R (R u100 Z1869 100) u116 116),(R u121 (R u91 Z3038 91) 121),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3376,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1188,Z2414,Z3690,Z1188⟩,⟨Z1557,(R u120 Z2790 120),Z4068,Z1557⟩,⟨(R u37 Z1914 37),(R u121 Z3132 121),(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 Z1959 37),Z3167,(R u1 Z5 1)⟩,⟨(R u79 Z775 79),Z2221,Z3425,(R u79 Z775 79)⟩,⟨(R Z1205 u56 56),Z2420,Z3742,(R Z1205 u56 56)⟩,⟨(R u91 Z1586 91),Z2823,Z4076,(R u91 Z1586 91)⟩⟩,⟨⟨Z141,Z2011,Z3231,Z141⟩,⟨Z898,(R u37 Z2287 37),Z3506,Z898⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2486,Z3817,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1656,(R u57 Z2926 57),Z4151,Z1656⟩⟩,⟨⟨(R u1 Z414 1),(R u57 Z2070 57),(R u120 Z3295 120),(R u1 Z414 1)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u78 Z2359 78),Z3560,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u91 Z1429 91),(R (R (R Z2590 u82 82) u113 113) u116 116),(R u81 Z3982 81),(R u91 Z1429 91)⟩,⟨(R u100 Z1796 100),(R u121 Z2978 121),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z512,Z2160,Z3319,Z512⟩,⟨(R u21 Z1083 21),Z2388,Z3644,(R u21 Z1083 21)⟩,⟨Z1513,(R (R Z2646 u83 83) u113 113),Z4026,Z1513⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3099 u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z1970 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z42 1)⟩,⟨(R u12 Z796 12),(R u100 Z2254 100),Z3441,(R u12 Z796 12)⟩,⟨(R u120 Z1228 120),(R u79 Z2427 79),Z3749,(R u120 Z1228 120)⟩,⟨Z1608,(R u120 Z2837 120),Z4116,Z1608⟩⟩,⟨⟨(R u12 Z158 12),(R u100 Z2042 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u12 Z158 12)⟩,⟨(R Z904 u17 17),Z2329,Z3522,(R Z904 u17 17)⟩,⟨(R (R Z1338 u82 82) u89 89),Z2541,Z3823,(R (R Z1338 u82 82) u89 89)⟩,⟨Z1729,(R u121 Z2930 121),Z4167,Z1729⟩⟩,⟨⟨(R u1 Z421 1),(R Z2086 u33 33),(R u120 Z3301 120),(R u1 Z421 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z2367,Z3602,(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z1446 u76 76),Z2600,(R u81 Z3998 81),(R Z1446 u76 76)⟩,⟨(R u100 Z1845 100),(R u121 Z2982 121),(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z2167,Z3325,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u21 Z1131 21),(R Z2404 u15 15),Z3661,(R u21 Z1131 21)⟩,⟨(R Z1524 u14 14),Z2662,Z4035,(R Z1524 u14 14)⟩,⟨Z1905,(R Z3104 u116 116),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1983 u167 167),Z3205,(R u1 Z90 1)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2261,Z3493,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u57 Z1254 57),Z2439,Z3756,(R u57 Z1254 57)⟩,⟨(R (R Z1627 u28 28) u160 160),(R u120 (R Z2906 u116 116) 120),Z4134,(R (R Z1627 u28 28) u160 160)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u100 Z2048 100),Z3260,(R (R Z272 u5 5) u14 14)⟩,⟨Z946,Z2340,Z3546,Z946⟩,⟨(R u91 (R Z1390 u89 89) 91),Z2553,Z3866,(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u100 Z1749 100),(R u121 Z2937 121),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨Z469,Z2117,(R u120 Z3305 120),Z469⟩,⟨(R u21 Z1044 21),(R u78 Z2371 78),Z3612,(R u21 Z1044 21)⟩,⟨(R u21 Z1458 21),Z2613,(R u81 Z4012 81),(R u21 Z1458 21)⟩,⟨(R u100 Z1866 100),(R u121 (R u91 Z3029 91) 121),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u12 Z576 12),Z2188,Z3351,(R u12 Z576 12)⟩,⟨(R u21 Z1144 21),Z2411,Z3668,(R u21 Z1144 21)⟩,⟨(R u78 Z1542 78),(R (R Z2774 u53 53) u56 56),Z4047,(R u78 Z1542 78)⟩,⟨(R u37 Z1910 37),(R u57 Z3112 57),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1997 101),Z3210,(R u1 Z102 1)⟩,⟨(R u78 Z818 78),Z2276,Z3500,(R u78 Z818 78)⟩,⟨Z1305,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810,Z1305⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 (R Z2911 u116 116) 120),Z4141,(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R Z375 u136 136),(R u120 (R u100 Z2056 100) 120),Z3291,(R Z375 u136 136)⟩,⟨Z990,(R Z2353 u14 14),Z3553,Z990⟩,⟨(R u91 Z1422 91),(R (R Z2565 u58 58) u178 178),Z3903,(R u91 Z1422 91)⟩,⟨Z1765,(R u121 Z2974 121),Z1765,Z1765⟩⟩,⟨⟨Z479,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3310 120),Z479⟩,⟨(R u21 Z1077 21),Z2382,Z3635,(R u21 Z1077 21)⟩,⟨Z1501,(R (R Z2641 u113 113) u116 116),Z4019,Z1501⟩,⟨(R (R u100 Z1870 100) u116 116),(R u121 Z3039 121),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1193,(R u79 Z2415 79),Z3691,Z1193⟩,⟨Z1562,(R u120 Z2791 120),Z4069,Z1562⟩,⟨(R u101 Z1936 101),(R u121 Z3137 121),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1960 37),Z3168,(R u1 Z9 1)⟩,⟨Z777,Z2250,Z3427,Z777⟩,⟨(R Z1206 u56 56),(R u79 Z2421 79),Z3743,(R Z1206 u56 56)⟩,⟨(R u79 Z1589 79),Z2824,Z4077,(R u79 Z1589 79)⟩⟩,⟨⟨(R u12 Z149 12),Z2020,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u12 Z149 12)⟩,⟨Z899,(R u37 Z2290 37),Z3517,Z899⟩,⟨(R (R Z1335 u82 82) u89 89),Z2487,Z3818,(R (R Z1335 u82 82) u89 89)⟩,⟨Z1657,(R u57 Z2927 57),Z4152,Z1657⟩⟩,⟨⟨(R u1 Z415 1),(R u57 Z2074 57),(R u120 Z3298 120),(R u1 Z415 1)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u78 Z2362 78),Z3561,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1431,(R (R (R Z2591 u82 82) u113 113) u116 116),(R u81 Z3984 81),Z1431⟩,⟨(R u100 Z1797 100),(R u121 Z2979 121),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u12 Z516 12),Z2164,Z3321,(R u12 Z516 12)⟩,⟨(R u21 Z1085 21),Z2390,Z3645,(R u21 Z1085 21)⟩,⟨Z1515,Z2649,Z4027,Z1515⟩,⟨(R u101 Z1889 101),(R Z3100 u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1971 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z44 1)⟩,⟨Z797,Z2255,Z3449,Z797⟩,⟨(R (R Z1229 u86 86) u87 87),(R u79 Z2428 79),Z3750,(R (R Z1229 u86 86) u87 87)⟩,⟨Z1609,(R u120 Z2838 120),Z4122,Z1609⟩⟩,⟨⟨(R Z164 u36 36),(R u120 (R u100 Z2043 100) 120),(R (R Z3237 u59 59) u191 191),(R Z164 u36 36)⟩,⟨(R Z906 u17 17),Z2330,Z3524,(R Z906 u17 17)⟩,⟨(R (R Z1339 u82 82) u89 89),Z2547,Z3824,(R (R Z1339 u82 82) u89 89)⟩,⟨Z1732,(R u121 Z2931 121),Z1732,Z1732⟩⟩,⟨⟨Z459,(R u121 Z2093 121),Z3302,Z459⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u78 Z2368 78),Z3603,(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u21 Z1449 21),Z2606,(R u81 Z4000 81),(R u21 Z1449 21)⟩,⟨(R u100 Z1853 100),(R u121 Z3026 121),(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩,⟨⟨(R u12 Z566 12),Z2168,Z3326,(R u12 Z566 12)⟩,⟨(R u21 Z1133 21),(R Z2406 u15 15),Z3663,(R u21 Z1133 21)⟩,⟨(R Z1525 u14 14),Z2753,Z4041,(R Z1525 u14 14)⟩,⟨(R u37 Z1906 37),Z3105,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 Z1987 101),Z3206,(R u1 Z91 1)⟩,⟨(R u79 Z811 79),(R u100 Z2263 100),Z3495,(R u79 Z811 79)⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757,(R (R Z1256 u17 17) u27 27)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R Z2907 u116 116) 120),Z4138,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z335 79),(R u120 (R u100 Z2049 100) 120),Z3261,(R u79 Z335 79)⟩,⟨(R (R Z957 u17 17) u27 27),Z2341,Z3548,(R (R Z957 u17 17) u27 27)⟩,⟨(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2560,Z3868,(R u91 (R (R Z1391 u83 83) u89 89) 91)⟩,⟨(R u100 Z1750 100),(R u121 Z2940 121),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u12 Z473 12),Z2122,Z3306,(R u12 Z473 12)⟩,⟨(R u21 Z1046 21),Z2372,Z3613,(R u21 Z1046 21)⟩,⟨(R u21 Z1464 21),(R (R Z2615 u59 59) u179 179),(R u81 Z4014 81),(R u21 Z1464 21)⟩,⟨(R (R u100 Z1867 100) u116 116),(R u121 Z3036 121),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1182,(R u79 Z2412 79),Z3670,Z1182⟩,⟨(R u78 Z1545 78),(R (R Z2776 u53 53) u56 56),Z4048,(R u78 Z1545 78)⟩,⟨(R u37 Z1911 37),(R u57 Z3117 57),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z1998 101),Z3211,(R u1 Z103 1)⟩,⟨(R u78 Z819 78),(R u37 Z2278 37),Z3501,(R u78 Z819 78)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2482,Z3811,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1653,(R u57 Z2923 57),Z4145,Z1653⟩⟩,⟨⟨Z396,(R u120 Z2057 120),(R u120 Z3292 120),Z396⟩,⟨Z992,(R Z2354 u14 14),Z3555,Z992⟩,⟨(R u91 Z1424 91),(R (R Z2567 u58 58) u178 178),Z3911,(R u91 Z1424 91)⟩,⟨Z1782,(R u121 Z2975 121),Z1782,Z1782⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3313,(R Z484 u14 14)⟩,⟨(R u21 Z1078 21),Z2383,Z3637,(R u21 Z1078 21)⟩,⟨Z1504,(R (R (R Z2642 u83 83) u113 113) u116 116),Z4023,Z1504⟩,⟨(R u37 Z1873 37),(R u121 (R u91 Z3040 91) 121),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2217,Z3413,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1194,Z2416,Z3692,Z1194⟩,⟨(R (R Z1574 u15 15) u27 27),(R u120 Z2793 120),Z4070,(R (R Z1574 u15 15) u27 27)⟩,⟨(R u101 Z1937 101),(R u121 Z3143 121),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1961 37),Z3178,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z794 12),(R u100 Z2251 100),Z3428,(R u12 Z794 12)⟩,⟨(R u120 Z1226 120),(R u79 Z2424 79),Z3746,(R u120 Z1226 120)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z2829 u53 53) u56 56),Z4078,(R u91 (R u79 Z1598 79) 91)⟩⟩,⟨⟨(R u12 Z152 12),Z2026,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u12 Z152 12)⟩,⟨Z901,(R Z2299 u173 173),Z3519,Z901⟩,⟨(R (R Z1336 u82 82) u89 89),(R u57 Z2490 57),Z3820,(R (R Z1336 u82 82) u89 89)⟩,⟨Z1658,(R u57 Z2928 57),Z4153,Z1658⟩⟩,⟨⟨(R u1 Z417 1),(R u57 Z2076 57),(R u120 Z3299 120),(R u1 Z417 1)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u78 Z2365 78),Z3598,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1433,(R (R Z2592 u82 82) u113 113),(R u81 Z3988 81),Z1433⟩,⟨(R u100 Z1799 100),(R u121 Z2980 121),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u12 Z521 12),Z2165,Z3322,(R u12 Z521 12)⟩,⟨(R Z1102 u150 150),Z2394,Z3649,(R Z1102 u150 150)⟩,⟨Z1518,Z2651,Z4032,Z1518⟩,⟨(R u101 Z1895 101),(R Z3102 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1972 37),(R (R Z3183 u58 58) u190 190),(R u1 Z45 1)⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z2257 100),Z3475,(R (R Z801 u14 14) u15 15)⟩,⟨(R u57 Z1242 57),Z2435,Z3752,(R u57 Z1242 57)⟩,⟨Z1614,(R u120 Z2840 120),Z4123,Z1614⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z2044 100),Z3258,(R u100 Z186 100)⟩,⟨(R Z908 u17 17),Z2332,Z3525,(R Z908 u17 17)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2548,Z3825,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u121 Z2933 121),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨(R u12 Z462 12),(R u121 Z2096 121),Z3303,(R u12 Z462 12)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z2369,Z3608,(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u21 Z1452 21),Z2607,(R u81 Z4002 81),(R u21 Z1452 21)⟩,⟨(R u100 Z1862 100),(R u121 Z3027 121),(R u100 Z1862 100),(R u100 Z1862 100)⟩⟩,⟨⟨(R u12 Z567 12),Z2169,Z3327,(R u12 Z567 12)⟩,⟨(R u21 Z1140 21),(R Z2408 u15 15),Z3665,(R u21 Z1140 21)⟩,⟨(R u78 Z1538 78),Z2770,Z4042,(R u78 Z1538 78)⟩,⟨(R u37 Z1907 37),(R u57 Z3106 57),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u101 Z1995 101),Z3207,(R u1 Z92 1)⟩,⟨(R u79 Z812 79),(R u100 Z2266 100),Z3496,(R u79 Z812 79)⟩,⟨Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769,Z1288⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 (R Z2908 u116 116) 120),Z4139,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u120 (R u100 Z2054 100) 120),Z3262,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R (R Z962 u17 17) u27 27),Z2343,Z3550,(R (R Z962 u17 17) u27 27)⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),(R (R Z2562 u58 58) u178 178),(R u81 Z3899 81),(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨(R u100 Z1752 100),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u12 Z474 12),Z2124,(R u120 Z3307 120),(R u12 Z474 12)⟩,⟨(R u21 Z1050 21),(R u78 Z2374 78),Z3632,(R u21 Z1050 21)⟩,⟨(R Z1470 u157 157),(R (R Z2616 u59 59) u179 179),(R u81 Z4016 81),(R Z1470 u157 157)⟩,⟨(R (R u100 Z1868 100) u116 116),(R u121 Z3037 121),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3372,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1187,Z2413,Z3689,Z1187⟩,⟨Z1553,(R (R Z2777 u53 53) u56 56),Z4049,Z1553⟩,⟨(R u37 Z1913 37),(R u57 Z3118 57),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u101 Z2000 101),Z3225,(R u1 Z104 1)⟩,⟨Z896,(R u37 Z2281 37),Z3503,Z896⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2483,Z3813,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1654,(R u57 Z2924 57),Z4146,Z1654⟩⟩,⟨⟨Z404,Z2064,Z3293,Z404⟩,⟨Z995,Z2356,Z3557,Z995⟩,⟨(R u91 Z1425 91),(R (R Z2588 u113 113) u116 116),Z3916,(R u91 Z1425 91)⟩,⟨Z1785,(R u121 Z2976 121),Z1785,Z1785⟩⟩,⟨⟨(R u78 Z504 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317,(R u78 Z504 78)⟩,⟨(R u21 Z1080 21),Z2385,Z3639,(R u21 Z1080 21)⟩,⟨Z1507,(R (R (R Z2644 u83 83) u113 113) u116 116),Z4024,Z1507⟩,⟨(R u37 Z1875 37),(R u121 (R u91 Z3041 91) 121),(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z2218,Z3415,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1196,(R u79 Z2417 79),Z3694,Z1196⟩,⟨(R (R Z1579 u15 15) u27 27),(R (R Z2804 u86 86) u117 117),Z4071,(R (R Z1579 u15 15) u27 27)⟩,⟨(R u101 Z1938 101),Z3158,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
