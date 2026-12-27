import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 1035923583015338118) (lf 12027664488512300269574) (lf 131407277777063)) (node (node (lf 900799099506311300) (lf 14228414548) (lf 900799099506311300) (lf 900799099506311300)) (lf 11745419407) (lf 1679501) (lf 17248919785)) (node (node (lf 12147990677) (lf 14362001475) (lf 12147990677) (lf 12147990677)) (lf 1499317) (lf 14564368581) (lf 17114816731)) (node (node (lf 999903581619568790) (lf 16644923512) (lf 999903581619568790) (lf 999903581619568790)) (lf 140200686117039) (lf 16980222109) (lf 3293463))) (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 483375) (lf 44535120453641) (lf 128108608659657)) (node (node (lf 13892722831) (lf 17046683683) (lf 13892722831) (lf 13892722831)) (lf 12953460911) (lf 13893165199) (lf 67076786634802)) (node (node (lf 1499287) (lf 17046683715) (lf 1499287) (lf 1499287)) (lf 12685107355) (lf 123709622509781) (lf 572024230268092478)) (node (lf 15100813469) (lf 35738289143840) (lf 140202833862875) (lf 3162411))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 8560262142083443753096) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 139650057355316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 114912858284177) (lf 9224480056518695862450)) (node (node (lf 1777801) (lf 14227955796) (lf 1777801) (lf 1777801)) (lf 106115557187741) (lf 136904298930377) (lf 17249067201)) (node (lf 417827) (lf 1630403) (lf 1843297) (lf 3326271))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 1794243) (lf 1648378493627121710)) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (lf 12148056213) (lf 6107603027) (lf 17114783959)) (node (node (lf 2213753419977885646860) (lf 15772418144) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 9298023808194401632412) (lf 14698569883) (lf 3318163)) (node (lf 125906229502117) (lf 125908377215173) (lf 55531981545509) (lf 3293515)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (lf 3288653833) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 7449747535) (lf 1153052362330144976)) (node (node (lf 14295670933) (lf 15301640259) (lf 14295670933) (lf 14295670933)) (lf 1581237) (lf 52232641372183) (lf 17249050875)) (node (node (lf 1318945) (lf 17047576702) (lf 1318945) (lf 1318945)) (lf 17114325179) (lf 1135026967093543068) (lf 3178785))) (node (node (node (lf 2483101701) (lf 9664225296) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 468418346611163144) (lf 16712016101)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 8781650092566125265038) (lf 2007251)) (node (node (lf 14429905047) (lf 123158724870216) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 123709622509769) (lf 9445881521099734106302)) (node (lf 12953329809) (lf 12953575601) (lf 15101321431) (lf 3309867))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 745551) (lf 15906676941)) (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 123709085556937) (lf 16712114357)) (node (node (lf 1270064576834265106) (lf 139652204838996) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100906021021) (lf 9150593986187843240136) (lf 141304224555201)) (node (lf 1466531) (lf 46734412161093) (lf 53332622835744) (lf 3293509))) (node (node (node (lf 1140924423) (lf 12080930868) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 5436448837) (lf 17114718415)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 14430150867) (lf 16577650871)) (node (node (lf 10537361549) (lf 15436906596) (lf 10537361549) (lf 10537361549)) (lf 35738356211759) (lf 16980336853) (lf 3211529)) (node (lf 1026919682631049378) (lf 117111747289221) (lf 486445941139210276) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 26390829498376) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 112711552868493) (lf 1884323) (lf 112711552868493) (lf 112711552868493)) (lf 3288719377) (lf 6375989263) (lf 1153052362061512880)) (node (node (lf 47832446984211) (lf 876611) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 51682885550102) (lf 16980549869)) (node (lf 53330676293649) (lf 17114325167) (lf 53332690001999) (lf 3195173))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 110514274869385) (lf 1925227)) (node (node (lf 2951695242168969052168) (lf 117659824472116) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3691421747) (lf 53331750395977) (lf 2023635)) (node (node (lf 14429642887) (lf 15772221512) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 14564384969) (lf 9408965512754617893054)) (node (lf 12953329821) (lf 17248559265) (lf 140202699612375) (lf 3244337))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 12013707411) (lf 125356540198966) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 123709085556881) (lf 16443547861)) (node (node (lf 120407060603027) (lf 14362173526) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 8255135771) (lf 9482770506747171569856)) (node (lf 6778363941) (lf 55530236715013) (lf 17248821457) (lf 3227975))) (node (node (node (lf 9740205138888510980100) (lf 12886237248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243471) (lf 14027432133) (lf 140203773452463)) (node (node (lf 10182981059645083369476) (lf 15772155968) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 30239925518358) (lf 14430134419) (lf 2056315)) (node (node (lf 6936696433977169445004) (lf 16913301604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216672815) (lf 16980386005) (lf 3211535)) (node (lf 3691372583) (lf 7822338331541218279556) (lf 9003074085041039229124) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3309947) (lf 1204359) (lf 1204359)) (lf 57177826164744) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 16040730831) (lf 1007667)) (node (node (lf 1237139) (lf 16643981379) (lf 1237139) (lf 1237139)) (lf 8254906427) (lf 9076798002144061571222) (lf 69827243532351)) (node (lf 1297089473536073744) (lf 35738356260897) (lf 69825364418639) (lf 3211559))) (node (node (node (lf 11074117765) (lf 9664552976) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 7969930299079227113608) (lf 1007723)) (node (node (lf 114910844559501) (lf 12080472116) (lf 114910844559501) (lf 114910844559501)) (lf 3691405331) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 1237129) (lf 117661971955796) (lf 1237129) (lf 1237129)) (lf 33538661785629) (lf 15101272277) (lf 141304359002305)) (node (lf 15101075617) (lf 581699) (lf 14967038159) (lf 3244349))) (node (node (node (lf 13355786375) (lf 125354795368476) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 32988905898004) (lf 14027399313) (lf 16712130791)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 2056411) (lf 3227907)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 13060772240729089523746) (lf 3162443))) (node (node (node (lf 9731907717) (lf 1597603) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 1679557) (lf 17248936173)) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (lf 12819292327) (lf 5704925252) (lf 13946306040904549089338)) (node (node (lf 14966841499) (lf 16644882552) (lf 14966841499) (lf 14966841499)) (lf 140200686117051) (lf 16980385949) (lf 3277077)) (node (lf 127005875364007) (lf 1630279) (lf 9003074083391570215076) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 3288653861) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 1695823) (lf 15906709681)) (node (node (lf 14295474325) (lf 14362894422) (lf 14295474325) (lf 14295474325)) (lf 1581239) (lf 14295802005) (lf 17114816699)) (node (node (lf 999903581619568782) (lf 2064491) (lf 999903581619568782) (lf 999903581619568782)) (lf 17114341567) (lf 1135030266031145164) (lf 3326231))) (node (node (node (lf 873787397950718084) (lf 98965710602256) (lf 873787397950718084) (lf 873787397950718084)) (lf 876591) (lf 44535120437257) (lf 16712016103)) (node (node (lf 11745222791) (lf 17046986878) (lf 11745222791) (lf 11745222791)) (lf 11879702673) (lf 16040845519) (lf 2023669)) (node (node (lf 1761431) (lf 17047249022) (lf 1761431) (lf 1761431)) (lf 12819325107) (lf 119311441764553) (lf 69826371108926)) (node (lf 1319057) (lf 35738289045536) (lf 15101321435) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 10469269532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 647245) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 15101206735) (lf 16980582645)) (node (node (lf 972865490509791368) (lf 15772319828) (lf 972865490509791368) (lf 972865490509791368)) (lf 139101174472891) (lf 15101272265) (lf 17249050873)) (node (lf 811043) (lf 1728707) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 13356032135) (lf 16912711708) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1925339) (lf 17114718439)) (node (node (lf 46732801122323) (lf 109964048269376) (lf 46732801122323) (lf 46732801122323)) (lf 9002857884217955877012) (lf 5704933395) (lf 17114783927)) (node (node (lf 144131132739452940) (lf 136354475212896) (lf 144131132739452940) (lf 144131132739452940)) (lf 1564735) (lf 15101288661) (lf 3326211)) (node (lf 125905692565637) (lf 117111478853765) (lf 486445941139456068) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 7046832167) (lf 118210990497927) (lf 8781695141208057757862)) (node (node (lf 112709673787525) (lf 15301640227) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715618958) (lf 6375989319) (lf 1153052362330144944)) (node (node (lf 117110136283269) (lf 15302418532) (lf 117110136283269) (lf 117110136283269)) (lf 2039989) (lf 51682885648454) (lf 17249050869)) (node (node (lf 35736342732817) (lf 16913465464) (lf 35736342732817) (lf 35736342732817)) (lf 12819292335) (lf 1826911) (lf 3211553))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 468418346611146760) (lf 15638241481)) (node (node (lf 2951623176328392572936) (lf 13087703092) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12953460881) (lf 1712209) (lf 2007219)) (node (node (lf 12282159251) (lf 125357748158536) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 136904298930391) (lf 9445881521099733975230)) (node (lf 15100813457) (lf 17248559295) (lf 140202833862863) (lf 3326251))) (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (lf 4094009357) (lf 876623) (lf 15906676909)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 14027432137) (lf 16980549861)) (node (node (lf 10537361555) (lf 123159664394326) (lf 10537361555) (lf 10537361555)) (lf 106115557138605) (lf 1794139) (lf 17249018081)) (node (lf 1859747) (lf 55530505183301) (lf 6510215200) (lf 3342661))) (node (node (node (lf 4899020807) (lf 12214255651) (lf 4899020807) (lf 4899020807)) (lf 4228243495) (lf 7315529805) (lf 17114718383)) (node (node (lf 46732801122309) (lf 125357211287616) (lf 46732801122309) (lf 46732801122309)) (lf 34638307581975) (lf 14698586323) (lf 2039929)) (node (node (lf 12684861595) (lf 15301697636) (lf 12684861595) (lf 12684861595)) (lf 69823350956087) (lf 14698586269) (lf 3178765)) (node (lf 1026915284114751620) (lf 125907840311429) (lf 130307766132963) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3195259) (lf 1204357) (lf 1204357)) (lf 57177826181156) (lf 127008023044231) (lf 1908841)) (node (node (lf 112711552966797) (lf 1925155) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 4058707078566841466894) (lf 1153051262549885104)) (node (node (lf 47832446984199) (lf 1925187) (lf 47832446984199) (lf 47832446984199)) (lf 4094124083) (lf 122610110881991) (lf 16980484285)) (node (lf 1297071879269613584) (lf 9371810785588751548590) (lf 69825498701911) (lf 3227941))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 119311039013063) (lf 893035)) (node (node (lf 79724190736521) (lf 123157382692916) (lf 79724190736521) (lf 79724190736521)) (lf 3959857203) (lf 53331750395921) (lf 2023603)) (node (node (lf 14429905047) (lf 136352864600136) (lf 14429905047) (lf 14429905047)) (lf 35738221977645) (lf 16711885015) (lf 141304359002361)) (node (lf 15100813469) (lf 9445602264933595480224) (lf 14967070935) (lf 3227955))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 1695949) (lf 139104127590605)) (node (node (lf 10403111059) (lf 15436529718) (lf 10403111059) (lf 10403111059)) (lf 32988906012708) (lf 14027432081) (lf 16443547829)) (node (node (lf 12550627475) (lf 15772336214) (lf 12550627475) (lf 12550627475)) (lf 139101174472861) (lf 549490837693284378) (lf 3162371)) (node (lf 3557072901) (lf 55531042086981) (lf 15101206689) (lf 3260743))) (node (node (node (lf 9731907719) (lf 548899) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 1712333) (lf 131407143362735)) (node (node (lf 10537312403) (lf 136352327729216) (lf 10537312403) (lf 10537312403)) (lf 34088551759894) (lf 14698569875) (lf 8523833435)) (node (node (lf 14966841505) (lf 139653278580836) (lf 14966841505) (lf 14966841505)) (lf 11732417495893935570990) (lf 15101239453) (lf 3244303)) (node (lf 3154436103) (lf 8412634141899923931268) (lf 9003074085041039229092) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3342715) (lf 1335431) (lf 1335431)) (lf 385069) (lf 1646665) (lf 8121032777)) (node (node (lf 1216014783430647814) (lf 16644333688) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4362477585) (lf 14027448463) (lf 811091)) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (lf 8254873627) (lf 9076770979996205891734) (lf 69827176546398)) (node (lf 1319069) (lf 35738356162593) (lf 12913288357932669026382) (lf 3227943))) (node (node (node (lf 13221601413) (lf 15771762704) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 8560226109437932765320) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 1777815) (lf 123159530176596) (lf 1777815) (lf 1777815)) (lf 11658630518499585654812) (lf 136903762026697) (lf 17249067257)) (node (lf 1335331) (lf 680003) (lf 17114587351) (lf 3277117))) (node (node (node (lf 11208351879) (lf 15436316700) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1695939) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 16912924726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170917) (lf 15101206673) (lf 16712130775)) (node (node (lf 18143888236565) (lf 125359358771296) (lf 18143888236565) (lf 18143888236565)) (lf 139100905906333) (lf 1794203) (lf 3252619)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 15504023779) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 13422362659) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 15906480325) (lf 16040960177)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 16577454263) (lf 5704925204) (lf 17114833147)) (node (node (lf 12819030159) (lf 2064614) (lf 12819030159) (lf 12819030159)) (lf 12953575607) (lf 16980287693) (lf 3293461)) (node (lf 127005875298439) (lf 47834058006599) (lf 9003074085041038983332) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (lf 2617548809) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 9887797121270329483268) (lf 14362632278) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 5436465223) (lf 17248886993)) (node (node (lf 12147925125) (lf 15033172035) (lf 12147925125) (lf 12147925125)) (lf 16711688375) (lf 9002984002601856041108) (lf 16846119099)) (node (node (lf 999903581619536014) (lf 2064619) (lf 999903581619536014) (lf 999903581619536014)) (lf 12819325111) (lf 1008926177527169180) (lf 3244315))) (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (lf 483363) (lf 468418346611163204) (lf 15638257865)) (node (node (lf 13892706439) (lf 100067638165556) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 14966972559) (lf 2056437)) (node (node (lf 12282159239) (lf 116561655005256) (lf 12282159239) (lf 12282159239)) (lf 12819325083) (lf 136903762043093) (lf 572024230268092478)) (node (lf 1581217) (lf 35738154827808) (lf 123710025162959) (lf 3244331))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 630851) (lf 1639370194860736556)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 123709085573265) (lf 16712114405)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 16711950553) (lf 17249050849)) (node (lf 1351843) (lf 1859779) (lf 6510329936) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 139648446742556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 29139004465157) (lf 116561118134336) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 6107619411) (lf 16577781975)) (node (node (lf 270233571774644236) (lf 16913268832) (lf 270233571774644236) (lf 270233571774644236)) (lf 35738356244535) (lf 16980386011) (lf 3350935)) (node (lf 125906229436549) (lf 125907571875973) (lf 486445941139456036) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 3288637449) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 7449731143) (lf 1071986469257216176)) (node (node (lf 7822230220957683957892) (lf 1884227) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 2040001) (lf 51682885648406) (lf 17249050861)) (node (node (lf 53328528777233) (lf 139654620758136) (lf 53328528777233) (lf 53328528777233)) (lf 140200551833775) (lf 53332690034775) (lf 3244321))) (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 114912455614661) (lf 16712016073)) (node (node (lf 2951695233922430500872) (lf 109963242962996) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 864788446912544912) (lf 53331750412361) (lf 2056439)) (node (node (lf 14429642899) (lf 15436677192) (lf 14429642899) (lf 14429642899)) (lf 35738222026805) (lf 15101272279) (lf 9445881521099197104318)) (node (lf 15101075617) (lf 12953559217) (lf 15101321423) (lf 3178801))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 745539) (lf 16980484301)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 114912724066449) (lf 16980549845)) (node (node (lf 12550643867) (lf 125358687682646) (lf 12550643867) (lf 12550643867)) (lf 139101174472885) (lf 6376087635) (lf 17249018049)) (node (lf 1351717) (lf 55531042054213) (lf 15101321425) (lf 3162439))) (node (node (node (lf 4899020805) (lf 12215148598) (lf 4899020805) (lf 4899020805)) (lf 3154436111) (lf 7315497029) (lf 16040714415)) (node (node (lf 10182836931262867980292) (lf 15436611648) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34088551858214) (lf 14295916691) (lf 17249018089)) (node (node (lf 10537312397) (lf 15772450916) (lf 10537312397) (lf 10537312397)) (lf 69823350956079) (lf 16980336797) (lf 3244301)) (node (lf 1026919682161262724) (lf 125908377182341) (lf 128108474425541) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 57177155076104) (lf 7896134315035445444742) (lf 66527500738633)) (node (node (lf 918828891648401540) (lf 1335403) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477613) (lf 14027448519) (lf 1007715)) (node (node (lf 1252030384766599174) (lf 1597547) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 8254890043) (lf 9076798002144061571270) (lf 9445872513900345131196)) (node (lf 1297089471455658000) (lf 1581121) (lf 69825498701903) (lf 3309861))) (node (node (node (lf 13221568645) (lf 125353990062096) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 119311039013061) (lf 909419)) (node (node (lf 114908697059465) (lf 125356405981236) (lf 114908697059465) (lf 114908697059465)) (lf 3557187603) (lf 53331750363153) (lf 2056419)) (node (node (lf 118209782145159) (lf 16913072200) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977629) (lf 123709622493385) (lf 17249067261)) (node (lf 12953329809) (lf 1597507) (lf 17114587355) (lf 3309875))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 1679555) (lf 139104127590573)) (node (node (lf 12013723795) (lf 12214689846) (lf 12013723795) (lf 12013723795)) (lf 32988906012692) (lf 15101206729) (lf 16443416757)) (node (node (lf 14698111123) (lf 136353804124246) (lf 14698111123) (lf 14698111123)) (lf 103915996946589) (lf 1827035) (lf 3187075)) (node (lf 6778429477) (lf 55531042021381) (lf 9445746397715736690848) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 1597475) (lf 110510650499207) (lf 110510650499207)) (lf 4058562945784431820814) (lf 15906513101) (lf 140203773255855)) (node (node (lf 12147925139) (lf 16913006656) (lf 12147925139) (lf 12147925139)) (lf 12819292339) (lf 1744981) (lf 8523833403)) (node (node (lf 12819062927) (lf 1884267) (lf 12819062927) (lf 12819062927)) (lf 11732696719620923932718) (lf 16980385997) (lf 3178773)) (node (lf 3691307015) (lf 8412670170696942895236) (lf 8707908163813707907236) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 368675) (lf 44535120453701) (lf 15638257893)) (node (node (lf 9731956871) (lf 2064419) (lf 9731956871) (lf 9731956871)) (lf 11215908654132681342992) (lf 14966972615) (lf 811059)) (node (node (lf 14429642899) (lf 2064451) (lf 14429642899) (lf 14429642899)) (lf 4501284810151336230938) (lf 9076798002144061472918) (lf 69827176546366)) (node (lf 10805813393) (lf 35738221944865) (lf 12913288357382577635406) (lf 3309863))) (node (node (node (lf 11074183301) (lf 136349106503696) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 8560262138234951729288) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 136351522422836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405043) (lf 123709085573321) (lf 1859763)) (node (node (lf 1777813) (lf 125358553464916) (lf 1777813) (lf 1777813)) (lf 11658617006051033448476) (lf 14564368585) (lf 141304358969569)) (node (lf 303139) (lf 811075) (lf 17114587343) (lf 3211583))) (node (node (node (lf 13355835527) (lf 10469859356) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 1794255) (lf 1648386740300103758)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 12685058213) (lf 1728595) (lf 16712130743)) (node (node (lf 33537319477275) (lf 15436873824) (lf 33537319477275) (lf 33537319477275)) (lf 7084401006900703232156) (lf 16846151899) (lf 3260675)) (node (lf 88255274414894044026257412) (lf 125907840344261) (lf 8634112179769926238370) (lf 3244363))) (node (node (node (lf 13490004101) (lf 13423108168) (lf 13490004101) (lf 13490004101)) (lf 16040468655) (lf 13758931085) (lf 17248936169)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 105015642742935) (lf 46734747664404) (lf 16980599003)) (node (node (lf 855771900466610318) (lf 17047535742) (lf 855771900466610318) (lf 855771900466610318)) (lf 140200686117047) (lf 14295867549) (lf 3211543)) (node (lf 819750800901554310) (lf 47833655336967) (lf 135805726957799) (lf 3195245))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 7046750245) (lf 113812943986823) (lf 9076870068535266394310)) (node (node (lf 9887797121271134789636) (lf 15033172003) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 6376005711) (lf 17248886961)) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (lf 2039991) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 999903581216882830) (lf 17046683755) (lf 999903581216882830) (lf 999903581216882830)) (lf 140200551866551) (lf 1135030266031079580) (lf 3277083))) (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 468414498119122952) (lf 136904835915977)) (node (node (lf 13892968591) (lf 105565196386356) (lf 13892968591) (lf 13892968591)) (lf 12953460909) (lf 16040714383) (lf 2007267)) (node (node (lf 14429642887) (lf 117661166649416) (lf 14429642887) (lf 14429642887)) (lf 12550824091) (lf 14564384981) (lf 9445881521099734106334)) (node (lf 1843361) (lf 12953575613) (lf 140202833862871) (lf 3260715))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (lf 3020201997) (lf 745549) (lf 16980484325)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14027448465) (lf 16712114389)) (node (node (lf 1270064574820999186) (lf 16913170516) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139100906021045) (lf 16711885001) (lf 17249050817)) (node (lf 1368227) (lf 1613893) (lf 6510329888) (lf 3227973))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1679437) (lf 16040911023)) (node (node (lf 46731190509573) (lf 117660629778496) (lf 46731190509573) (lf 46731190509573)) (lf 34638307680279) (lf 5839151123) (lf 16577781943)) (node (node (lf 10537361557) (lf 139653010145376) (lf 10537361557) (lf 10537361557)) (lf 69823350956091) (lf 15101288605) (lf 3178761)) (node (lf 810742502000967812) (lf 125908377247941) (lf 468429893160960036) (lf 3211601)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162491) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7046832165) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 112710479126669) (lf 1884195) (lf 112710479126669) (lf 112710479126669)) (lf 4362477615) (lf 5302181903) (lf 1153052362329948336)) (node (node (lf 1237015) (lf 1884355) (lf 1237015) (lf 1237015)) (lf 136352328237236) (lf 47834259308566) (lf 17249050813)) (node (node (lf 53330676293661) (lf 17047715966) (lf 53330676293661) (lf 53330676293661)) (lf 17114325175) (lf 69825498701915) (lf 3178789))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 119310502125765) (lf 1117020816129425608)) (node (node (lf 2951695242168969052172) (lf 116560312827956) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1466419) (lf 53331750412305) (lf 2023651)) (node (node (lf 118209782145171) (lf 13422649416) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026781) (lf 136903762043081) (lf 9445881518900173848766)) (node (lf 10805813393) (lf 17248559281) (lf 17114603743) (lf 3211569))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 3984766962290204639244) (lf 876635) (lf 16980484269)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 15101206733) (lf 16980549813)) (node (node (lf 14698127515) (lf 15436791894) (lf 14698127515) (lf 14698127515)) (lf 106115557073053) (lf 8255168603) (lf 17248821441)) (node (lf 3557138469) (lf 46734143692805) (lf 15101272273) (lf 3211591))) (node (node (node (lf 4899086345) (lf 12885426211) (lf 4899086345) (lf 4899086345)) (lf 7449468967) (lf 5167947789) (lf 140203773452495)) (node (node (lf 10182981046450943836164) (lf 12885778496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34088551858198) (lf 14698602707) (lf 9445854497302812360920)) (node (node (lf 12684861581) (lf 136354743648356) (lf 12684861581) (lf 12684861581)) (lf 69823216705591) (lf 15101239501) (lf 3293453)) (node (lf 1368103) (lf 8412670172896167502018) (lf 128108474179749) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3277179) (lf 1597573) (lf 1597573)) (lf 57177826181128) (lf 8486430125394151096454) (lf 8121032805)) (node (node (lf 918828892453707908) (lf 1925283) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702993) (lf 14966989007) (lf 1007699)) (node (node (lf 1252047976952643590) (lf 1925315) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4228341811) (lf 8191327264458147414166) (lf 2089087)) (node (lf 1297089473536073756) (lf 35738356260913) (lf 69825364451415) (lf 3326245))) (node (node (node (lf 10000375941) (lf 15436218384) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 8560262142083443769540) (lf 876643)) (node (node (lf 114908697043081) (lf 15436513332) (lf 114908697043081) (lf 114908697043081)) (lf 3959873587) (lf 12396644407632502292552) (lf 2056403)) (node (node (lf 1319063) (lf 139651399532616) (lf 1319063) (lf 1319063)) (lf 35738221912093) (lf 136904298930389) (lf 141304359002337)) (node (lf 15100813457) (lf 565315) (lf 140202699579599) (lf 3178813))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1794253) (lf 130307497500845)) (node (node (lf 12013756563) (lf 15772074038) (lf 12013756563) (lf 12013756563)) (lf 29140413874196) (lf 123709085524113) (lf 17114800375)) (node (node (lf 981886983818403986) (lf 16913186902) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 1794259) (lf 3195139)) (node (lf 6778298373) (lf 97926090784102505085681668) (lf 1859683) (lf 3342663))) (node (node (node (lf 13490004103) (lf 1335363) (lf 13490004103) (lf 13490004103)) (lf 11879702695) (lf 14027432077) (lf 9372022478413690945710)) (node (node (lf 14295408787) (lf 139650862661696) (lf 14295408787) (lf 14295408787)) (lf 12282388647) (lf 46734814781461) (lf 8255135803)) (node (node (lf 14966546575) (lf 1925350) (lf 14966546575) (lf 14966546575)) (lf 12953575611) (lf 15101173917) (lf 3227925)) (node (lf 10846928735012479320070) (lf 8412670172895966150788) (lf 9003056068993060733092) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 9663963152) (lf 1335443) (lf 1335443)) (lf 483373) (lf 40136939708425) (lf 136904835916005)) (node (node (lf 11745239183) (lf 2064547) (lf 11745239183) (lf 11745239183)) (lf 106114751783057) (lf 16040714439) (lf 679987)) (node (node (lf 1237127) (lf 2064579) (lf 1237127) (lf 1237127)) (lf 12819341499) (lf 9076798001593970114710) (lf 69827176415294)) (node (lf 12953329821) (lf 35738289143856) (lf 123710025195735) (lf 3326247))) (node (node (node (lf 13221666949) (lf 16912613392) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 8560262142083443769480) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 16912908340) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 14027448521) (lf 1728691)) (node (node (lf 1777825) (lf 15436775508) (lf 1777825) (lf 1777825)) (lf 106115557187765) (lf 16711885013) (lf 17249067233)) (node (lf 319523) (lf 1614019) (lf 9371954918371161194702) (lf 3309887))) (node (node (node (lf 11208417415) (lf 15771861020) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 1925327) (lf 1648386740300103726)) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (lf 12685058197) (lf 5839167571) (lf 17114783975)) (node (node (lf 33537319477269) (lf 15033262176) (lf 33537319477269) (lf 33537319477269)) (lf 9298023808194401697964) (lf 14967070875) (lf 3293443)) (node (lf 99517413499013) (lf 112713432342661) (lf 1876069) (lf 3260747))) (node (node (node (lf 13490069641) (lf 14227767331) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 1941709) (lf 17248936145)) (node (node (lf 10537312389) (lf 14228676692) (lf 10537312389) (lf 10537312389)) (lf 9076653868811560468630) (lf 5704810516) (lf 16980598971)) (node (node (lf 999887088542466190) (lf 16643981419) (lf 999887088542466190) (lf 999887088542466190)) (lf 12953575599) (lf 16980287645) (lf 3277079)) (node (lf 1035927981531652258) (lf 12027628456416746422278) (lf 131407277777095) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218237cc6390df1 0x137c28649918afe 0x3fc08081e69327 0x96412d8170932b) (w 0xde41c08238932f 0xe0634b871e86f3 0x16b40c280610951 0x14524ccc27904fa)) (q (w 0x17ea4cdc6e10b6e 0xbb22fac5f50d4e 0x1e94113837103e2 0x17ee00787590eb6) (w 0x267635986bd0c11 0x267e35886b70e4d 0x11924d0c69905dd 0x14324d1c5ad0b46))) (q (q (w 0xac417749a58d3e 0x26a626f84fa934f 0x48c4d5c6e10a31 0x52c07c8170935b) (w 0x46408f8022935f 0x145c358851c9363 0x14762d284030a2f 0x26ce08583e30a09)) (q (w 0x26d645f86471169 0x26de4a386471279 0x26e61bb837f0471 0x22f4456853b115d) (w 0x14fc2a389249377 0x24cc29e8944937b 0x151449449bd937a 0x150c49949bf8a8e)))) (q (q (q (w 0x142a4dfc9bf12c6 0x20543ed49c189be 0x271636386ee9387 0x24ea4e3c3910471) (w 0x24924e4c9290a7a 0x27264e485430a72 0x272e49485311295 0x272c2968543124d)) (q (w 0x273634d85e69397 0xf844e7c6470be1 0x238c29e88e493a3 0x154418d814893a7) (w 0xc6e204851a8293 0x1c6a2a8c5a90a31 0x150c47449d58d2e 0x1bec38a49d791c6))) (q (q (w 0x276e205851693b3 0x276a4eec36b0e3d 0x1df408a49df8b4e 0x278e0cd817c93c3) (w 0x2796423810910a5 0xbb23bec77d022d 0x5fa136c27104da 0xac416b49e78336)) (q (w 0x1b2436188be93d3 0x1d863b087808d93 0x1e0635586b90e29 0x27ae36186cd1289) (w 0x27b646081091291 0x11443d487f10fc1 0x19ac11c49ef844e 0x27ce205802293e3))))) (q (q (q (q (w 0x1eaa4fac66b0d15 0x179a3d5c2270eca 0x16ec4d649f78d3a 0x27e60cd8142935b) (w 0x27940808103115d 0x10f4238843e93cb 0x1e0e3b2878293f7 0x94411c49fd822a)) (q (w 0x226c48d802293ff 0x28062c985c89237 0x229a1c3c3870471 0x27ca501c8b30372) (w 0x6c447449f38782 0x137c27e4a058366 0x28262cf89da940f 0x1c7a505c5a90a2d))) (q (q (w 0x191c3444a0d8de6 0x2846323868a941f 0x89a509c69f09f9 0x16bc2ea47a98f52) (w 0xe042864a15834e 0x221448189b0942f 0xcd416a49b18246 0xb6250dc2b11433)) (q (w 0xac416a4a1d83aa 0x28862ac86c0943f 0x612511c07f0285 0x1adc3984a258246) (w 0x28a618588ae944f 0xbb2515c36b0745 0x157c2df4a2d86d6 0x6140be849d145f)))) (q (q (q (w 0x28ce1f085f69463 0xb5251ac4cb0881 0x164c2854a378d3e 0x28ee3a186ee9473) (w 0x198422889c31005 0x28fe0e68212947b 0x2772520c73b0ddd 0x164c5168a438d32)) (q (w 0x291e19a83a4948b 0x1c9a524c1910b91 0x20343ac4a4b8df6 0x293e00787a5149b) (w 0x29461a383570471 0x11440078a4d0fb9 0x294e15882d2949b 0x13e252ac80d0fb9))) (q (q (w 0x137c51c4a57879a 0x296e0c885ca94b3 0xbb252ec6530be1 0xd6c11c4a5f8562) (w 0xc941c943498692 0x1d8a530c18502fe 0xb0406d47638eca 0x298e06e84fe8ecb)) (q (w 0x299627c869b0bc5 0x17c2533c2c30d81 0x84a534c4f9078e 0xdac52f4a6b83aa) (w 0x29be37e86c094db 0xeca538c0e909f5 0x1a641764a73833e 0x75430c85e694eb)))))) (q (q (q (q (q (w 0x29e62dd872694ef 0x29ee47583cd11c5 0x1a2c24a865108c9 0x1a2253ec3c10d22) (w 0x1ca212bc69104ae 0x14943774a7f871e 0x9dc0fe4a818d8e 0x2a1638182389507)) (q (w 0xb4a543c4950d21 0x2a2e1d98a898656 0x852546c5b30a31 0x12ac2e54a8f8c32) (w 0x1d6c3ac800e9523 0x1d6e34f84fa8eb3 0x13fa549c6c50be1 0x1d6c16b4a95879a))) (q (q (w 0x1a4423a86588eb7 0xf342134a978d16 0x22b41e688b49533 0x2a763d5880a9537) (w 0x2a7e46883cd1191 0x89a550c28d0745 0x12d42e54a4f949e 0x1e963d282269547)) (q (w 0x8e23eec7dd08a1 0xd1411c433f867e 0x1ccc4b94aa586aa 0x1d0c4c74aa792e2) (w 0x1bfc5334aa98e76 0x95c13b823903fa 0x17ca533c1c70d22 0x1d0c3484aab8c8e)))) (q (q (q (w 0xb2606b82c8955b 0x1c7a557c2af05c5 0x1d4c0074ab18d32 0x7544b847538eaa) (w 0x14423aac6c50d92 0xe3c3984ab3821e 0x2a1255bc58b156b 0x16d43984a858c82)) (q (w 0xf1c27c4ab98e02 0x2af60a784649577 0x1ca255fc2c30651 0x71c5414ac18df6) (w 0x2b0e29d84149507 0x9cc33083671539 0xbc254ec71b0e3e 0x7545474ac58562))) (q (q (w 0x2b1e2c98510951f 0x26aa564c5930b8d 0xaa40604acb8b16 0x292625a8a48959b) (w 0x36a567c10f0309 0x3ee07d8ad18296 0x2b0a569c3890e61 0x1b1c1e086ef1502)) (q (w 0xc2c3a188be9503 0x10545418a869587 0x1bbc2998547060e 0x18c1e086d91586) (w 0x2b0e36486050c06 0x2f256ac0e91351 0x1d0c4a34ad780f2 0x2b6e2998a3a95b3))))) (q (q (q (q (w 0x2ab256ec6030db2 0x180c0e381fd04ee 0x105424a83070c0a 0x2ab603183c115ba) (w 0x180c36c85471475 0x29b447a4aad955a 0x2b7646d81ef0e9a 0x2aa256fc14b02f9)) (q (w 0xc1c5568ac315ba 0x9fc24e8184955b 0x4ec0fe84150502 0x1bbc2998547027e) (w 0xf0436c81c7155a 0x2ab6183860300c6 0x2a0c0fe8229152d 0x18143018063038e))) (q (q (w 0x1b0c3628985060e 0x1b0c56e4a97955a 0x2a5c56183071552 0x43c1784a97955a) (w 0x2b0e07482d4955b 0xe9256ec4e90a31 0x270c3f64ae18536 0x2b5a2cec59d08a2)) (q (w 0x1c0c56949c38112 0x2b8e14080a895a7 0x171a572c10f0a1d 0xd2c19f4ae7831e) (w 0xd2e29f89c4867f 0x6140c084a11579 0x14124d1c3c11346 0x1a742f24abd89d2)))) (q (q (q (w 0x11d43454ae985ae 0x6240624aeb8d22 0x2bbe053818295db 0x1832578c09f0185) (w 0x2bce36c861f0bb6 0x1a4a57ac5a50a29 0xcfa300c68f0c02 0x8e219fc34d130a)) (q (w 0x1caa1a0c341069e 0xf1c2fc4af78b5e 0x2bee2ad815695f3 0x175257ec4c30ba9) (w 0x16942ea4aff8b52 0x5341944b018986 0x2c161e384389607 0x7f2583c61b1259))) (q (q (w 0xbf613f82fd00be 0x27fa584c6470e29 0x16430649ff84f2 0x2c3608485049617) (w 0x1842587c6b50e51 0x198c3934b118cc6 0x2c5637286109627 0x2c5e36a84e91619)) (q (w 0x18223b1c763001d 0x169c28b4b198dbe 0x1874372860c9637 0x1bc2154b1d8bb6) (w 0x2c8604e80c2963f 0x26aa1c3c38d070d 0x191c2fc438d8b4e 0x2c8e05084a89357))))))) (q (q (q (q (q (q (w 0x10fa592ca850e51 0x8e2593c4d50c4a 0x10a594c3510686 0x176c3034b2b878e) (w 0x2cbe32d8610965b 0x2c9a598c0350a09 0x19ac5424b27881a 0x1f1a599c72f0e56)) (q (w 0x29561ec845114aa 0x198c56989c71665 0x1ad42fc4b358dbe 0x8e41c4872a966f) (w 0x1ab43974b39950a 0xf344b8472d8e5a 0x96c0f5472f926a 0x16c5714b3b8072))) (q (q (w 0xbf60e382fc95c7 0x7fa59dc1c51675 0x190438341ff838e 0x19de31e86768e0f) (w 0x105a20cc3c10831 0xf142ee44178782 0x10561e084148bbb 0xfda1f7c3bf07dd)) (q (w 0xefc1f843f7877e 0xfce1df83f287e3 0x14721fac3bf07e9 0x71c0fe451d8a52) (w 0x8060e3820083fb 0x7aa32cc63b0cb1 0x7140f341eb838a 0x7b60e281ec83cf)))) (q (q (q (w 0x1d520f4c1c503d1 0xc9c16447558d86 0xc9e2938b168593 0x19124ffc1c513fd) (w 0x6fc0fb46458c66 0xaee0e082ba83ef 0xf6a4cac1c51329 0xedc1ec43db876e)) (q (w 0x10061dc840087b3 0xf5a1ffc3b907fd 0x18d432e43d7876e 0x197e31a865e8cbb) (w 0x1762330c6350cc1 0x6f40ee45d98c6e 0x277e29489de83bb 0x270a519c6d11465))) (q (q (w 0x1b5458649c3835e 0x29f61168a7c961b 0x26620d0c1a11345 0x6f42fd427b84f6) (w 0x1d7e3af800e8bf7 0x3a3abc757001d 0x1e84113400f8eba 0x1e863d182268ebb)) (q (w 0xaea113c7a7044d 0x1ed415d47a38f66 0x1e9e3ec84508577 0x11423d9c7db08a1) (w 0x1f8422847b58fbe 0x11463f184508fb3 0x17623edc7f90bb1 0x1fdc2ec47df8fea))))) (q (q (q (q (w 0x1f8640b86f88bb3 0x1be23f1c81b0df1 0x206437c47f59026 0x1be640786f88fef) (w 0x1d723e6c8110f99 0x20443d3475d9022 0x1be640886f88f4f 0x1ff23c8c8150f21)) (q (w 0x20543ab47f9902a 0x1e8640a87a08eaf 0x1f7a3d9c8150f65 0x20543fa47df902a) (w 0x1dde40687768feb 0x1e6a3c9c80d0f25 0x20343e3479b901a 0x1f4640687d08f8f))) (q (q (w 0x1f4a3d1c80d0f45 0x201c00747d3900e 0x89e4038226801f 0x1dba3dac8070f69) (w 0x1fc43bd476f8fe2 0x1f263f887c88ef7 0x1fa23eac7f10fa9 0x1fc43af47e98fe2)) (q (w 0x1f663f887d88ebf 0x1e5a3e0c7c30f81 0x1f0c3cf47978f86 0x1f0e48b80228f3f) (w 0x8a22dc45b0045 0xefc01143c38786 0x1fc643a8022877f 0x8a3fec9150045)))) (q (q (q (w 0xf0401143b5876a 0xf161e280228783 0x8a22ac4550045 0x242c011446188c2) (w 0x203647d8022900f 0x8a407c8ff0045 0x247c011481191c2 0x205649180229027)) (q (w 0x8a40bc9030045 0x243c0114819918e 0x21d648380229037 0x8a455c8ab0045) (w 0x213c011482b9056 0x8601084648047 0x1192427c87908c9 0x742324017802e))) (q (q (w 0x119644b884e803b 0x17723e1c8970f85 0x72416445dd8396 0x1fc60dd87f08593) (w 0xed23fec8950ff9 0x72c1e243b590ee 0x1f6e0e187da878b 0x1f7a2ecc1c30bb1)) (q (w 0x223440347df8386 0x203643e880c900f 0x2042407c881101d 0x227c409481190e2) (w 0x205645188149027 0x206240bc885102d 0x224440d481990da 0x213e44488749037)))))) (q (q (q (q (q (w 0x20aa43ac8691155 0x211401148219042 0x20ae0ea8ae88047 0x75443cc9f705a5) (w 0x231e03b8b269157 0x24aa470c33510c5 0x293a47dc61b0c2e 0x74c47fc2b50566)) (q (w 0x1102481c2d905aa 0x1354483c62b07c2 0x74010891a9217 0x1102487c981002e) (w 0x245631584d507ca 0x245e32484cf0d11 0x27ba48fc0e909f9 0x179c319824308da))) (q (q (w 0xff43ac49238bca 0x2666286851109ce 0x268e4b983cd126d 0x1bc4308865b0e39) (w 0xa1405d4a4f8d6a 0x13845264ae984f2 0x284c16a4a4d89c6 0x2c5e37d872a9427)) (q (w 0xa7e152829f0471 0x2c0a152c58f1419 0x6f41094a0d857e 0x4b406d4b27837e) (w 0x52c1608b3d89e2 0x6a441a40f981f2 0x2d062048610967f 0x171a5a1c2b905dd)))) (q (q (q (w 0x16ec58b4b458b1e 0x2c5a5a4c6e1168f 0xe0c46e4b4b8dc2 0x284060437b86f6) (w 0xcf411387ba969b 0x16ec1c18b4a867b 0x15a44874b4f8e72 0x243a5a8c9d908fe)) (q (w 0x14645a9c5b90b66 0x148c2bd86e90266 0x844084b5589d2 0xbc25abc017003a) (w 0x7440a4b5983ea 0x3125adc989002e 0x2c5a5aec08900f6 0x1d45904b5f8e72))) (q (q (w 0x2d861c183b29643 0x6f40e185e51115 0x276e09889da96c7 0x1a825b2c09d1025) (w 0x16e428b4b67856e 0x26ce36a89b296d3 0x2dae09681311235 0x2db613382690e39)) (q (w 0x2dbe1dd83b709f1 0x146a5b8c73913b1 0x19125b9c6e90266 0x11ac5bac7a70ff6) (w 0x2dd25bbc6330486 0x29d45b64b758c66 0x2d8253ac26704ca 0x1d743d64b618e82))))) (q (q (q (q (w 0x1e9c3f24b79853a 0xdbc17647e58972 0x2df610182ec96f7 0x2dfe37284090a29) (w 0x2dea5c0c2430c89 0x1d8c3e54b7b856e 0xf5e1db802d07ae 0x2e0e27485230a31)) (q (w 0x198c5c2c7351495 0x2e261c78b16970f 0x7345574b8b8e6a 0x2e3631b85e4955f) (w 0x1c725c7c7351695 0x2e4e37a8b918cc2 0x2e56133826505e5 0x8525cbc26705d9))) (q (q (w 0x25ea5ccc1bf037a 0xb8a5cdc72d0cc6 0xf4c5264b9d869a 0x2e7e5b784fb09fe) (w 0xe3c37085bb0e55 0x23d447b88c30df6 0x2e8e2dd898e9743 0x1a425d2c31906e9)) (q (w 0x29441714ba78cc6 0x1d1c4614ba98d9e 0x1d1c46f4bab91b6 0x4cc17f4bad923a) (w 0x26e25d8c6e9175f 0x1eac4004bb38c9e 0x1c6a5c0c6331702 0x1c7a5dac6390c6a)))) (q (q (q (w 0x2ee61b38bb78dea 0x2eee39a874711ed 0x2eec47a8741131d 0x2ef6331872c9777) (w 0x2efe31284d90d19 0x18945e0c4090c0d 0x175c2f24bc38cc6 0x2f1e19583a0978b)) (q (w 0x2d1e3708735168d 0x2e325e4c4890e35 0x12b42144b8d8c66 0x2f3602083be9797) (w 0x201a5e7c02b0429 0x2f4600b8021003a 0xc6a5e9c6630e61 0xcfa5eac4e90a46))) (q (q (w 0x183a19fc34d113e 0x1c7a5ebc6e10cc6 0x7145e64bd986c6 0x2d5e4788b56979b) (w 0x2f6e234846b14c9 0x19825eec2ab1049 0xaa43474bdf900a 0x2f8e155884097c3)) (q (w 0x18ce31986370bc5 0x161a5f2c6f50e39 0x292a5f3c50508f2 0x193c4ec4be98cd2) (w 0x2fb6367835717d7 0x2f825f7c4790085 0x5a40604bf18cb6 0x16e4263817f17e7)))))))) (q (q (q (q (q (q (q (w 0x2fd6098809d003a 0x131c332840f0951 0xc725fbc5b90142 0x15fc41f4bf9828e) (w 0x7bc17f4bfb903a 0x2ffe01083c097fb 0x67c59982a70765 0x1982600c7410706)) (q (w 0x193c1304c039016 0x2c844034261811a 0x201a590c4d916ba 0x6745904b5d802e) (w 0xecc5d986929643 0xa3c14a87a89767 0x301e1b683a2980b 0x302633381f90c11))) (q (q (w 0x205a605c73517d9 0x254c0108017003a 0x147c35d8606981b 0x303e31284090cc6) (w 0xe8a608c4b10b95 0x1ad43984c1386d2 0x303c30382fd182b 0x1024372866317ae)) (q (w 0x102c09a851a85fb 0xe1c3954bd78dd2 0x305e37d873517da 0x27ba60cc32f0741) (w 0x138427c4c1b9772 0x1c8637a8720983b 0x160460fc56d121d 0x2dac5a985169843)))) (q (q (q (w 0x290e52182ee96a7 0x308e3a083791665 0xa9c15083791649 0x20243304b258e82) (w 0xbf631282fc984b 0x309e15581a90765 0xaac26c81a91765 0x198c57541a98e8e)) (q (w 0x198c5928bb38c4a 0x13a45bf4c298e82 0x102421f4b7f8a46 0x132c4874c2b8c4a) (w 0x11e41f94c2d897e 0x2f2618c505185f 0x2842638587033a 0x1bfc38a4c3388ba))) (q (q (w 0x292c1438b38986b 0x1c525a5cbed1696 0x8e45288bed8c9e 0x30e61e38426986f) (w 0x745e64c3b8a0a 0x11e400b83f2987b 0x1ad43044c3f8a0a 0x188c39d86630e4e)) (q (w 0x1c9c35a86069883 0x188c6208663152e 0xe445994c418e76 0x16542c787d89887) (w 0x304e1478c12988b 0x2d6a623c4ad0b91 0x2d725adc9890042 0x24825aec96d003a))))) (q (q (q (q (w 0x16e45ab4c498b76 0x1ccc4ec4c4b8b66 0x313e24f8730989b 0x314615382a10471) (w 0x18f432087271311 0x100c2058bfe98a7 0x315627489b297ff 0x145262bc4090a2d)) (q (w 0x290a62cc4030b72 0x29bc2324a4386d6 0x316e1e283c10392 0x1834303828303f9) (w 0x6fc0e08a2c98bb 0x177631f85dc98bf 0x318621f8035086d 0x10e2631c47f1899))) (q (q (w 0xf7e03d83df099a 0x145a383c5590e0d 0xf0a632c40b026a 0xe443944c6789e2) (w 0x1b5c5204c698cd6 0x31ae16082e29483 0x10fa636c50305c5 0x122c2e44c6f87f2)) (q (w 0x206a638c4ad084a 0x30c062809d0112 0x23f2639c19d01f2 0x16ec3984c7596de) (w 0xedc21288f898ef 0xbc0604c798772 0x1b845e14c7b8186 0x181c54b86089787)))) (q (q (q (w 0x105a63ec6d7152f 0x25a2ffc5ff093e 0xbe06080c3005e 0x175263fc0970189) (w 0x2a2640c5ad097a 0xa160c0817f050a 0xdc240816d012d 0x320e05e80c304aa)) (q (w 0x2b02642c6c70a09 0x162c2854c878dc6 0x1b7c3318b249913 0x322e02c8416964b) (w 0x154629681230aa1 0x17d2585c0571615 0x2cbc3914c8d8c92 0x323e0948518965f))) (q (q (w 0x18c14186050401 0x324e39c8ac09923 0x105a64ac0770785 0x276a64bc519093a) (w 0x1f141ec4c998b16 0x2a40c24c9b8ea6 0x192c0f085f2993b 0x32862ed85f2993f)) (q (w 0x328e30f85db1525 0x7f404f82770175 0x329e274851a994b 0x1b6430f85db152d) (w 0x32ae1e685e69953 0x171a09ac135194d 0x13542ea4cad8b1a 0x13ea294c529195f)))))) (q (q (q (q (q (w 0x704176454d8a9a 0x176c3604cb1837e 0x32d606783b49967 0x248265bc6231219) (w 0x164c5734cb99472 0x32f651c89049977 0x32d265fc66b0e59 0x28e44804cb5820e)) (q (w 0x330e1f088f89983 0xd9411e82270fc1 0xb4c1d2836906d6 0x21cc19a818f0742) (w 0x3316158844d1222 0x191c48486150bc5 0x331e1de83b70c86 0x2f4a48ac07d1229))) (q (q (w 0x24844868bd38dbe 0xeec1dc8ae49993 0x20c19b816095cb 0x1f843ba822701e2) (w 0xb9c3508cc50df2 0x21cc1dd83b90a1e 0xef400680051222 0xda40a28083889a)) (q (w 0x20a0b0c36506d6 0x20e1b2836b06d2 0x19bc173c4050c0d 0x584426444d8dbe) (w 0x58647e891d0afe 0x1be6489857b0041 0x1be41da857b002d 0x20a40d181850142)))) (q (q (q (w 0x2b941b1891302c2 0x21340c788fd123a 0x58647e891d0afe 0x1be60c7857f1099) (w 0xeec1dc8c8902c1 0x27042c58cc882c3 0x24840b0891d0df6 0x5861dc836306d6)) (q (w 0x58a3f0c6170bcd 0x1dbc3bd808501e2 0x24444398c050536 0xcbc222800d000a) (w 0x8fc2bf884d066a 0x13d40a283a10746 0x2b9636f8b128ef7 0x2c4e1dd83b91471))) (q (q (w 0x5843bdc77b18e9 0x156c46f8c750df2 0x24720b0c91d118a 0xc545b3477b8ef6) (w 0x26b25b3c3bd0776 0x2ea644c4e90a4e 0x149c63a4cc98546 0xed407f80790286)) (q (w 0x64442688290296 0x332e0918189031e 0x24846248b8f1239 0x332c3bd836306d6) (w 0x1dee48088df120a 0xef41dd82b10d41 0x24140b0877a9893 0x1b945e04161918a))))) (q (q (q (q (w 0xeec1dc850e8ef7 0x332e30d84269783 0x33361db83b900ce 0x333e33485ab0e59) (w 0x334601080170769 0x2472669c73f1429 0x5860b08cd58ae2 0xac466bc0e91431)) (q (w 0x5860b08c7499b3 0x61266dccd91151 0x2c2266ec5d50936 0x333447c4b098d96) (w 0xed40d2814300fa 0xedc1dc8cca999b 0x337e372851a9997 0x15ec0108bff16d1))) (q (q (w 0x19c66588f9123a 0x3386009891310ee 0xef41db81d50fc1 0x23e40378cca8fc3) (w 0x2424368850507c2 0x50c0da88290fc2 0x34c27488a919c2 0x1b4428283ed076a)) (q (w 0x31d42748309196a 0x338e3f0890899c3 0x156c18488a919c2 0x9740f34ce182c2) (w 0x14146658cc299cb 0x33340a180d900ce 0x242408786d1034a 0xeec1dc87e10a1e)))) (q (q (q (w 0x240418488a9196a 0x32d60b08c7519c2 0x1d0439686631219 0x28e42c589210706) (w 0x149c48289010a16 0xee463a8cb50a72 0x18420b0c1610776 0x143c4804cb58cde)) (q (w 0x332e0a5884c9987 0x141218dc6e50635 0x16bc3964ccd87c2 0x19a42de872c99c3) (w 0x33a61a8871499cf 0xef41dd86f10d41 0x318c2de801699d7 0x8ac11883211672))) (q (q (w 0x1b0c489887702ae 0xe82631c7330dae 0x2f3417188a9066a 0x3302676c3b5020e) (w 0xdac6768c8509d2 0x318c0c783211242 0x14fc2bf884d02ae 0xee42b88905020e)) (q (w 0x318e1da86c30776 0x247e1db83bb123d 0x247c660c30b1151 0x1bec634491f909a) (w 0x33be1b5839e99db 0x246446f8c6318e9 0x318e462855b02c2 0x2464631830b0591))))))) (q (q (q (q (q (q (w 0x58448c830d02c2 0x318e26285d48593 0x33c628c849d0a35 0x33ce36d85250a31) (w 0x244c010853319e1 0x33d636d80d301b2 0x33d667a857b18e9 0x11fc4828c4d1971)) (q (w 0x1b0c1dd83b90aea 0x33e60d18a2299ef 0x1c9c2f5866f0bb9 0x1ccc62686c10dde) (w 0x28e42c589210dae 0x1b0c1dd83b90b8e 0x17ac0c78cca8bd7 0x336a2f5c0d701b2))) (q (q (w 0x15c442688fd0616 0x17ae2f589050af2 0x17ac0a5853f0b09 0x15144898cf70042) (w 0x240467b80210bd6 0x244c18688df19ea 0x33066248cc08bd7 0x3302665c57b11f9)) (q (w 0x1bba2f5c5eb0de2 0x2c4c4824cc18db2 0x2b0c47e4cdb8ae2 0x22a4158832b19b6) (w 0x189c2ee4cdb8616 0x15ec28285ed07e6 0x2b0c47e853f0696 0x1b5c39986fb0d82)))) (q (q (q (w 0x22a41588cdb1242 0x1b0c0a5884d0616 0x35c06c80cf0026 0x247c66540d78656) (w 0x146c24e80210296 0x240436d85330a32 0x34c06c891301ae 0xdac1d040d78bd6)) (q (w 0x231406b82c88bd7 0x35e0b089190ab6 0x24720b0c4790a09 0xa6c1d140d781ae) (w 0x17b65e089008593 0x247e36c86230ddd 0x145a561c61f1981 0x336e0988ccb8822))) (q (q (w 0x28ea67ac74b1209 0x2b6a51dc6c30db6 0x32dc36d891d0d86 0x33de2c083f095b7) (w 0x145c24b84ef0039 0x14bc21f89fb0a36 0x33ee02b805f0db6 0x1b6c295874b0ddd)) (q (w 0x33fe32b81e699fb 0x23f2620c6d91881 0x29041dc86c71382 0x2404620858b196e) (w 0x2c4c67a4cb795b6 0x1b0c48e4cf59242 0x32dc67a86230dde 0x32de36c8adb1202))))) (q (q (q (q (w 0x23f448083b914b1 0x33d42a2890499eb 0x33d429b8cbc99eb 0x32f648083bb0772) (w 0x29da63ec66318f9 0x32a267ac3bd076e 0x33d44848d018cc6 0xc2c454854711f2)) (q (w 0x32dc56d8cbd1242 0x32de1f085f095b7 0xb5256dcadb1219 0xc944e34cbd81ba) (w 0x2f40c280c304aa 0x19c41481a3013a 0x31e421384ab096a 0xedc48988770772))) (q (q (w 0x162c12ac61b11f2 0xee45e0850b021e 0xee465c88f90776 0x1cd448e49c78776) (w 0x20e04183a29973 0x33d65898cb91241 0x171a666c6d11999 0x7264cc5231932)) (q (w 0x12d40424d038b72 0x326447c85cb02c6 0x1de43b7833501e2 0x2d9c11f82270f52) (w 0x21cc1d183a114ea 0x111400680051222 0x213447e836b028a 0x24045b788fd0afe)))) (q (q (q (w 0x21342bf8c74800b 0xe543a88005031e 0x340a006c9210b82 0x102c2bd85170abe) (w 0x3c61d88142810b 0x212006c00d1759 0x32e40064085824e 0x231456d80d719ea)) (q (w 0x58e20589fa801b 0x331c38a832115f5 0x1b342bf808511f2 0x22a462486f1123a) (w 0x6448985270612 0x1be4002408598ea 0x2482002c507123a 0x21446f80051912))) (q (q (w 0x2b6c48c80d718ea 0x23e2002c00d118a 0x3608f807704aa 0x156c2bd80a50039) (w 0x247446f8383030a 0x213415882d5066a 0x37408481031152 0x21608f89130286)) (q (w 0x2134414829b0105 0x6940cd81a311be 0x23f40a280850312 0x162c51c8921001a) (w 0x361dd83b90a16 0x23f4006853d138d 0x35c002890116de 0x164628adb1232)))))) (q (q (q (q (q (w 0x10f2006c4ab0b89 0x15c44824083881a 0x286a002cc75000a 0x49c2f6408581ba) (w 0xc2408640d7821e 0xf7421c41458286 0x169c29442558992 0x16002891c8763)) (q (w 0x36a222c61d1219 0x47407a82c109e2 0x1474504801c8bdb 0x1dbe37f8c508df3) (w 0x30d23bcc01d19a1 0x335463a48738c8e 0x1de648987789223 0x336a4e3c2790d1d))) (q (q (w 0x95437c4a098b4a 0x95603b81270816 0x50a37cc0dd0285 0x13b46664afb821e) (w 0x125c24c872c96cf 0x126c05a828496df 0x2d60bf814300a6 0xbba61ac1b90ba9)) (q (w 0x3dc1da4c9986d6 0x33461b181809973 0x183267ac4f10635 0x102436d8c5d19f6) (w 0x340e2ed8cfb8c4e 0x3416269808f0189 0x341e37d83591611 0x33b2684c7770f71)))) (q (q (q (w 0x1cd45a54ced8e6a 0xf842ed85f09697 0x11140e685f49a17 0x141445480dd13d2) (w 0x13a429388c5064e 0xa84336868a9a1b 0x237c5d68b091652 0xac46248ceb198a)) (q (w 0x2444482891310ee 0x237a624c8c50c8e 0x145c184858b15ce 0x22a42f6845b01ae) (w 0x241400288771892 0x63c52340d79222 0x17b41468bad1152 0x12541da868d0d12))) (q (q (w 0x111406b8411093e 0x143238d0d07da 0x21343668911120a 0x15a43bc85270afe) (w 0x63c51540d78af6 0xa3439a8bad1242 0x23e4663868d0d12 0x2314201849f092a)) (q (w 0x2b6c48c8911120a 0x20a45fb890c8823 0x106c30a8c79096a 0x2b6c48c8911120a) (w 0x31842f683b4918b 0x10fc03b87e11152 0x104446288f9097e 0x1656d8919000a))))) (q (q (q (q (w 0x23e21dac6251219 0x242400283b5118a 0x15a43bc852701ae 0x162bf884d0af6) (w 0xa3415583a511bd 0x1c5434788290656 0x19a425584b50b86 0x23e463c87350df6)) (q (w 0x142c1da86431242 0x111448485e31472 0xedc1dd83b90c26 0x35e4888905077a) (w 0xed639a86690d11 0x28e421289210956 0xee430a8cc70823 0x244448283b70776))) (q (q (w 0x1042222cadb1232 0x24141db83bb0772 0x111448486471222 0x35c56d89190c36) (w 0xcc65c8ccc8823 0x10dc22086bb080e 0x14f41f085f10bea 0x1116202843e880f)) (q (w 0x20a656d86171231 0x12fc3668647080d 0x190c1da8920880f 0x242441485e31472) (w 0x104447c84bf080e 0xedc1dd83b901ae 0x1b344888905077a 0xed60c783a081af)))) (q (q (q (w 0x101e0508c8319f1 0x1de400280d71201 0x1648e857b0ad2 0x23f206bcb6f0d1d) (w 0xedc1dd800509f2 0x10460fe8608800b 0xbfa414c4ef1519 0x13bc28c48c586c6)) (q (w 0x28ae0c485c69223 0x17c2546c6bb0be1 0x1aa435d85f719ca 0x2d9e07b8b6695b7) (w 0xee408781291985 0xd8c1cf4c498776 0x247436589ce98c3 0x246263cc61d0bb6))) (q (q (w 0x1ba417f4cb9860e 0x331618088a89987 0x2ad246fc30311bd 0x31e44864cc78dc6) (w 0x22a43f0891898f3 0x24240028301060e 0x1ba456e4c7998f2 0x2e2e3718b8a95bb)) (q (w 0x142c51c858b1242 0x240400283bb0772 0x33ae29c8527120a 0xd8c398866f1219) (w 0xcd42e383a10b16 0x15fc3bc884d031e 0x1b8c37d857b0ad2 0x247466a8905000a))))))))) (q (q (q (q (q (q (q (q (w 0x1de41f38ce2909b 0x13a428c85b30b72 0x248451c89010dd2 0x141dd83b9109a) (w 0x33ac66a890518f2 0x237c0028cc5123a 0x31240028cb9000a 0x16ac5f44779800a)) (q (w 0x1de63bc8c74909b 0x36a46fc79b03ed 0xc641d0415182a2 0x1b8c1c782fe921b) (w 0x31260a9832897d3 0xbc203dc07b0871 0x844074c75934a 0x31e64a1801d002e))) (q (q (w 0x2a94506c3891419 0xaa41518239150a 0x14642098c669973 0x1062633c6e50a2e) (w 0x10dc220849f00b2 0xfc28183f6998b 0x335636f86068a07 0x182430586e50829)) (q (w 0x2f563728bd499c7 0x33ae33186df0c1d 0x34361b7837113dd 0x79a4e2c5371389) (w 0x13045914d0f8082 0x38c07587629647 0x13b407e87649a23 0x345619281569a27)))) (q (q (q (w 0x7268bc73715ed 0x321a68cc4bd0992 0x23fc16a4c87870e 0x27e608f89f891ff) (w 0x145a68dcd1502fd 0x17e268ec1290a5a 0xd4c38a4d1f8cae 0x2d62690c6a70d6a)) (q (w 0x1ea43af8b598226 0xbc4028850e9a47 0x12141ff4d258226 0xdac2c98a169a4f) (w 0x34a639d88a0942f 0x264a695ca2d1141 0x28b44354d2d8b26 0x21bc0e081bf060e))) (q (q (w 0x2c323a6cd290e9a 0x14c443d4d298a7e 0x31562918c549a5f 0x34c60e181bd1955) (w 0x1c432287f90ed1 0x2d8c2f38d3108da 0x6f400480031116 0x2d8a3b4c21d0386)) (q (w 0x14f44d947f98c86 0x2d8e2048b1c9367 0x186c30b887b1116 0x13c453780209a67) (w 0x17cc2f88bcd07ba 0x181c332889d0c8e 0x224c699840903f6 0x185c44585db0dce))))) (q (q (q (q (w 0x29be30d887b111e 0x30a699c4df09f1 0x227269ac4db036e 0x27542864d378e8e) (w 0x34ee2ed8bc29a73 0x276269ec409111d 0x317c4354d3f8c9a 0x1b9462e4c5f8602)) (q (w 0x350e0338b989a83 0x5c00e80210fe1 0x351e36f8af69a8b 0x352627485231999) (w 0x352e33186df1581 0xd8c4508d4d911e 0xc244378cb1145a 0xc0443581c1037e))) (q (q (w 0x17240c8881e9a9f 0x22826a8c4ab09b2 0x1d1c6a74c5f98be 0x21bc39a8c5e9aa7) (w 0x1cb262fcd4f1aa6 0x1adc28f4d4f8b16 0x16e46a24d538e62 0x22726aac8930b66)) (q (w 0x1b7c3954c5f98be 0x3566251801c9aaf 0x10526adc41d0b89 0xa345934d5d893e) (w 0x35862ed8a689abf 0x222c44786cb0c8e 0x34c26b1c6130c2e 0xcd41694d658c2a)))) (q (q (q (w 0x13ec07488429acf 0x227462f88670af2 0x1f3c1ff4d6989be 0x164c245858d0fea) (w 0x894004850f1326 0x27f43f14d6b89be 0x2c00485930b1a 0xa6c3b44009844a)) (q (w 0x184c3158b99164e 0x142c6a883f90876 0x152420d8d6b0012 0x137c27a85070286) (w 0x1fc40f4009910e 0x84430d829b10f6 0x2aec0048067042a 0xb94181886f0242))) (q (q (w 0x6f40e186a1037e 0x70444c8d6909be 0x358c6af83b28013 0xc3c65883630e8e) (w 0xcac44e800910d6 0x317c43381bd05a6 0x260e0889909be 0x219c0de81c105ad)) (q (w 0x2406e81c398be 0x137c53888430336 0x222a004cc5f10ce 0x22108c6171612) (w 0x352c4504769861a 0x6fc6588a6d06c6 0x21bc4478c5f10ce 0x21aa3b4c89d0ed2)))))) (q (q (q (q (q (w 0x1d0c0048769060e 0x210a004c89d0012 0x21aa3b4c3350afe 0x6fc36e86d71a56) (w 0xd2c186886f0382 0x22743a1800910fe 0x50c0d2886e8dbb 0x43c033839701ba)) (q (w 0x2e6459382d705a6 0x7040df8cb105e2 0x184c62f8867037a 0x14fc36e830710d6) (w 0x2a2a36ec00910fe 0x219c0de81c1034a 0xb4a4fec36318be 0xa344fe886f072e))) (q (q (w 0x317c43381bd0382 0x219a4feccb1164e 0xb4c545cc5f0ed2 0x2443f889d037a) (w 0x2aee0e08c5f10ce 0x842593c66b1651 0xb4c19583b30ede 0x6f444981bb13fa)) (q (w 0x32c41b18c5f10ce 0x70455d886f034a 0x6ee36e8899113a 0x21bc53687351141) (w 0x22740df81bb1a6e 0x21ba0ddcc5f10ce 0x2443f83031516 0x34240774009913a)))) (q (q (q (w 0x87400580030676 0x241694003844a 0x317c43381bd0382 0x1a82004c1bb10d6) (w 0x12ac2e4400b8de6 0x8463118c7c8377 0x34c210ec6c31139 0x222c43d82258c32)) (q (w 0x14cc37786290c5a 0x87400488830db6 0x1da444e421d8e9a 0x219c0de81c105a6) (w 0x87610e887f18be 0x87610e830d10dd 0x21ac0e081bf1559 0x21ec18d888e8dbb))) (q (q (w 0x355428c474d8c2a 0x1b7600488830dba 0x50c03386171731 0x220c094821d1132) (w 0x34f443d47698012 0x1d3400488831a62 0x160436e81290a36 0x1aa435180091106)) (q (w 0x3a442186cb1116 0x70410e889905ae 0x219c366887f037a 0x224c6a246dd98be) (w 0xf9403e843c8e9b 0x27f608e8cf48edf 0x145c4fd84ef1ab1 0x1fc40938b0b0636))))) (q (q (q (q (w 0x1024303876f13fa 0x220c44986e50bb6 0xbc4435476f8012 0x7040df810f0252) (w 0x19da3f8c0091106 0x2a2e34586930932 0x186c445876f10f5 0x1dbe10e88990c2e)) (q (w 0x2ab60d28d430285 0x1dbc55680dd05ad 0x317c43381bd0382 0x1ae45374aad911e) (w 0x19c4458b09042a 0x220c0df81430ed2 0x70c06e86dd0012 0x22640de82d30656))) (q (q (w 0x70462f8867043a 0xcd4421819b0ed3 0x219c0de81c105a6 0x21bc658886b18be) (w 0x2a2438a4a6f955a 0x317c43381bd0382 0x11cc5334a898c9a 0x146c17f80631922)) (q (w 0x2a2435a86b70d72 0xdac4358d550dd2 0x220c4498d4d1142 0x29bc1b186dd0012) (w 0x210a449caad10de 0x70c3b480e90336 0x13a443f8c5f10ce 0xdac43586e90a32)))) (q (q (q (w 0x21bc1b18b8f1142 0x220c4498a6f155a 0xfc23b4c7f10012 0x17c42c088938082) (w 0x299e36588a18be6 0xa341cb8a7310dd 0x299a537c3630656 0xb4c1958b090d6a)) (q (w 0x191c0e180e91086 0x21fc43d8d651116 0x7043b485270a62 0x22640048883037a) (w 0x1da662f8867043a 0x1c52533c5310635 0xcac35b8b090ff2 0x1fc416986dd0a32))) (q (q (w 0x2444181bd0382 0x1da43098c5f10ce 0x1b74372888e8dbb 0x2c2236ec0091106) (w 0x187444747f986a6 0x21ec3b482251116 0x220c293887f0a62 0x1752112c6dd0012)) (q (w 0x355236ec1b709b6 0x219c19a88430b02 0x894004888318be 0x210c537821290f7) (w 0x1da430981bf01d2 0x219c0de82d305ae 0x171a3b4c1c118be 0x32c43b4800302be))))))) (q (q (q (q (q (q (w 0x21ec437830310d6 0xb4c16b82250b16 0x317c43381bd113a 0x16a444340038382) (w 0x220c44e82250006 0x19c21540038012 0x284047874c844b 0x12ac06180c50ada)) (q (w 0xa341ce881f0b96 0x5045cc821300de 0x3a44218887027e 0x7040de82d3037e) (w 0x219c3a3886f0386 0x21fc001852d18be 0x186c00488830a4e 0x34bc44e821d1132))) (q (q (w 0x223a004c0091106 0x70e00486130ede 0xa6c42181af103d 0x3c40a1886f066a) (w 0x6fc10980090fe2 0x3745cc806705a6 0x219c0e0800305ae 0xe0e181bd18be)) (q (w 0x1f6a004c3bd0bb1 0xef43ef40f1877a 0x6fe23c8502837b 0x33ca0e0c6c31899) (w 0x1cd46a541c389d2 0xef629e8b66843b 0x242a281c53113f9 0x150c46345358a6a)))) (q (q (q (w 0x1d3636c8a968bb3 0x4d23b4c6cb10e5 0x150c48a41358dd2 0x1f6e39a8d068edf) (w 0x9523efc6e1181d 0x1b345a842558a62 0x207e3718c168fe3 0x293a421c6df1851)) (q (w 0x1b3c61b48678d5a 0x21be2298c3290d7 0x183a439c19d17e9 0x210a305c60b0d5e) (w 0x1b845a5460f88b2 0x21ee30b89689087 0x13e243fc1d513d1 0x12c4256806b149a))) (q (q (w 0xc0758425084e 0x221e0108c3c9107 0xb5a445c0f10d41 0x137c52b488f83b6) (w 0x22760018c9a9133 0x1a4a463c7371495 0x2ce2485c64f0552 0x15e4425491599da)) (q (w 0x224e23c889293fb 0x1b8c5c44a4f8be6 0xc4418982ec94df 0x1042f783f28627) (w 0x1ce46ab45ef82c2 0x25b45e84a898df6 0x1bec37186c0952f 0x15942ba8a96955b))))) (q (q (q (q (w 0x1b72426c84d1577 0x236a5a5c5a70a5a 0x2d9e45f8b518602 0x2e26093811d1029) (w 0x2e6600c80110219 0x2f463d987ed0b35 0x2fd637084ef0a3d 0x6140c3819b02ad)) (q (w 0x44415c82f0981f 0x1d4c3ba80ec982f 0x121c2144c298006 0x772619c3fb1382) (w 0x6342e54c37847a 0x31363388730987b 0x179c2f182490c89 0x844104c5f8d36))) (q (q (w 0x31f641d801d002e 0x30a2399c7331495 0x147a648c1110226 0x2bda64dc6e10b4e) (w 0xe445774cb18706 0xbb4026811695df 0x16428b411785de 0xf8c03d4cf380aa)) (q (w 0x1bcc2cb871a80f7 0x341e0d5817e99eb 0xffa684c9a10e39 0x16644f74d2b8fae) (w 0x5a697c0030b2e 0x29ba698c4d1098a 0xc54e4d378e6e 0x240e0018902953b)))) (q (q (q (w 0x1d4a491c0031245 0xc00747538006 0x1d5e0018756801f 0x1d8a526c0031499) (w 0xc3ac47638006 0x1d7e001875e8eb3 0x1eaa3d4c0030f51 0xc3d247ab8006)) (q (w 0x1d76001875c8f4b 0x89a3d0c0030f41 0xc4cc42278006 0x2e7e0018b9e9333) (w 0x27ba60dc0031835 0xc60249ef8006 0x2de60018b78980b 0xf5a19ec0030679))) (q (q (w 0xc5c043d78006 0x34360018d0c9703 0x344247fc00311fd 0xc6914d118006) (w 0x14fc29389548007 0x34f629989389a47 0x20126a1c62b1465 0x12341fe86610eb2)) (q (w 0xa644f74d459472 0x348c69e42998fca 0x7544a64d3d8dd6 0x24d425a883e9a97) (w 0x1a3425380be9a9b 0x1a326a8c64f04b6 0x1d9a6aac25d04a2 0x1b5c39947678ea6)))))) (q (q (q (q (q (w 0x355e2c987228e67 0x8400b801d109d 0x132c3444d5992c2 0x1d8c2284d5f8c9a) (w 0xe941b28c049ac7 0x4bc28c4d658742 0x1a4a6b4c4f10dd2 0x1bf42c24d6b8c8e)) (q (w 0x75416b4d6d8e2a 0x2c9e5938c929adf 0x36606c856102ad 0x15860938cf30285) (w 0x145a56ec12915b9 0x142a6b8cc67082e 0x3c26b9c59907f6 0x27826bac3fd1a22))) (q (q (w 0x76416949e18eae 0x288e2988a229aef 0x1f726bcc0c91851 0x19826bdc5910b1a) (w 0x1b84629426984d2 0x358a6bec01716b6 0x1af41944d7f8792 0x29da6c1c6b51b03)) (q (w 0x18426c2c2d70d3a 0x13543444d8783fa 0x1c526c4c63b0c7a 0x362e31d86410d96) (w 0x18ec3688621196d 0x1b3438a4d8d8c7e 0x10526c7c63b0c82 0x17d44b64d9180b2)))) (q (q (q (w 0x84c0e681d51b27 0x182430381ef085e 0x10be31f863b0c7a 0x18226cac0dd13d1) (w 0x36664b68d978c3a 0x181a6cdc1d50431 0x18fc31e860900c6 0x1f743e883fe9b3b)) (q (w 0x190436787149b3f 0x363c4c24da18c76 0x36960898d629b47 0x295c4b68d8b1309) (w 0x10ac0e68af89b17 0x2be631f863b0432 0x22ea6d3c30311ad 0xa3410981d50612))) (q (q (w 0x36ae36f87289b53 0x300a695c7631a55 0xfe45594c038f56 0x15fc42f4ab385fe) (w 0xfc1f84dad930a 0x36c60ea88ba9b5f 0x2614119833f1b41 0x2a5c0378d9a867f)) (q (w 0x184c312861d1262 0x36ce231845f08b2 0x18244b686a30be5 0x8640f781cd03aa) (w 0x186c0378db5842e 0xaac63e863b051a 0x18fc4bb830d1302 0x18f422c845f08c6))))) (q (q (q (q (w 0x18ec31e8db49b6f 0x343c2f84db58c7e 0x18ec1168db98be6 0xebc3444dbb8c7e) (w 0x36f631d863d085a 0x35642828a591285 0xebc3448d890866 0x8144f480dd1b7a)) (q (w 0x116422f84630c76 0x36dc498877b12a6 0xfe44bb863d0c7e 0x26246dd8a971b52) (w 0x1ac437386df11ae 0xb2c304860b0d46 0x117c231863f1b6a 0xa344bb863d08b2))) (q (q (w 0x367418181fc875f 0x25b42f986a30867 0x7bc10981cd03aa 0x18ec119828d075e) (w 0x18221d7c63f12ee 0x25b46dd86a30866 0xb2c11983af0c2e 0x18fc4bb830d1302)) (q (w 0x38c4a143af8c7a 0xaac6d98c7c8867 0x118c22f8459051a 0x14321d7c3af12ee) (w 0x1b7c6494c7d8222 0x18402e8c0e9927 0x16c6074d898032 0x22ea6d4c01900be)))) (q (q (q (w 0x25b21d7c309075e 0x18f43a64db5879a 0x1b544a14db78c7e 0x190426e84df0d82) (w 0x1d144c24dbd8c7e 0x18ec26d86891b7f 0x8b41d782ad0c7a 0x1745304dc18466)) (q (w 0xf346c94dc380c2 0x22ea6c9c63b078e 0x13f40718dc58602 0x12b42288a4d0ec6) (w 0x364c21284b1183a 0x1b40e685271286 0x186c10b821300d6 0x244c31884091262))) (q (q (w 0x14f44a14dc787f2 0x117c4a9841514b2 0x26246e38dc987f2 0x26046e08961051a) (w 0x36740fe81ef1b6e 0x18f431f86090466 0x10542898ab49b8f 0x144e22f863d0c82)) (q (w 0x2ad631e8641156d 0xaf645d82bd1b79 0x36344b68617085e 0x254c28584df1286) (w 0x2ad431e863f0ef6 0x36740fe8dc70a26 0xa3431f863d0c12 0xfe41198db71302)))))))) (q (q (q (q (q (q (q (w 0x16fc6c48dc8885f 0x1b9c37289890726 0x117c11b842f0dbe 0x25841d7823308c6) (w 0x6740ab442f9b82 0x16c0c28187830e 0x7f42df801900be 0x335437386e50726)) (q (w 0x8dc31e86070c16 0x370431f846308be 0xebc119822d055a 0x1740c38dc28a27) (w 0xe4c231801900c2 0xf020c3c233046e 0x33e4067c03f019e 0x1104563810f0302))) (q (q (w 0x338c26c81a300fe 0x29142df81ef030e 0x117c44b863d0a0e 0x37044b0863f08c6) (w 0xfe4478822d055a 0x235c4c48513085e 0xebc11982370726 0x1b942098410830f)) (q (w 0x8cc31e818712a6 0x36ba0c3c5130c7e 0x25b46dd85f50da2 0x50c18088bb03aa) (w 0x19c0e681290346 0x24c430d82170426 0xa3431d84590812 0x8b41568db71302)))) (q (q (q (w 0x144c21783af0466 0x61c373860903de 0x602208c63d0c7e 0x110467c80cf05f2) (w 0x225c03f81210346 0xebc11682ad09b2 0x10442df84150466 0x61c37386091b3a)) (q (w 0x18fc231845f0c7a 0x33e289842f1b82 0x185c10981d50579 0x137c4a18d8d12da) (w 0x141c55a84150a16 0xfe46db898108be 0x1b7c30481ef1b3a 0xf020c3c63d0c7e))) (q (q (w 0x6bc0a180ff01e6 0xd8c10e8984857b 0xaf442f818f0746 0x186c10b80670252) (w 0x61c4a984091262 0x18246ce81ef03fa 0x144c21780cf0dbe 0x36dc4c08dc112c2)) (q (w 0xa3431f88970c7a 0xebc11682ad11e2 0x36844c240cf8466 0x291c19588bb030f) (w 0xebc478828d074a 0x25842d486dc8823 0x1a1c1568411031e 0x23c4119822d019e))))) (q (q (q (q (w 0x366c45d4411875e 0xaf4033842f8602 0x225c094841110be 0x25b430982ad051a) (w 0xebc119822d0c3a 0x2612208c413019e 0x13e2289c85f06b2 0x1b425884ad149a)) (q (w 0xf34213842500d6 0x14b44b085271286 0x244c31883f90822 0x25b431289310c26) (w 0x3712208c0cf0c3a 0xa34522c21303aa 0x104430881ef12da 0x1874373863f0c7a))) (q (q (w 0x25b2208c0cf0c26 0xcac6d1442f885e 0xad44f0850e956f 0x22ec55b82d30d3e) (w 0x36c417289130602 0x1b444c89430602 0xfe420a8045085e 0x25b4498828d08be)) (q (w 0x7bc522442f92a6 0x1b9c208842f0c22 0x184c146863f0c7a 0x18744b686250d0e) (w 0xd8c6d54411819e 0x1a7c51682ed1312 0x1b9430881ef14ae 0x18f4320889912a6)))) (q (q (q (w 0x189449886870c7e 0x25b420888d711e2 0x10be1d780cf0c3a 0x24c430e8a5712d9) (w 0x2622522c0cf0c4a 0x8144b08a2d1696 0x1a6c52685e7095a 0xf3448986310d3e)) (q (w 0x254c522806d00d6 0x109c2128bdb1132 0xab41e6842f07f2 0x189449886870c26) (w 0x25b420888d711e2 0xebc11680cf0c3a 0x2adc169442f8466 0x36aa522c2b103aa))) (q (q (w 0x1904677898918c2 0x23c4343828d0c7a 0xebc067841111ae 0xebc1958186875f) (w 0x10bc4a18a451176 0x18744b6841111ae 0xbb2067c0cf0d0e 0xebe0f781879562)) (q (w 0x1cc2208c10110bd 0xd8c1b589890dbe 0x36b2217c63d0c82 0x137c5344a45866a) (w 0xdac63b8988956f 0x2b1e31e864106c6 0x2b1c1b586e11311 0xcb419987aa958f)))))) (q (q (q (q (q (w 0x338e03f843e98c3 0x367627486e90aa1 0x1df2671c53119c5 0x33c4bb477d8eae) (w 0x368e39f8688819f 0x2612038c76700e1 0x63c20847678e6a 0x36b607987c28823)) (q (w 0x264c27d810f0df1 0x48c28b46f989be 0x146c64581429b5f 0x36c607189e09917) (w 0x8040ff80630269 0x36de25a8a5a83ff 0x36ea6dec063082d 0x1d344bb4dc18d96))) (q (q (w 0xb4a6e1c63f0c7a 0x164c2e24dc583aa 0x321408185869b8f 0x75c1e885e69b93) (w 0x370c31189769b97 0x373602e84169b87 0x8626e7c3cd09f9 0x3ea6e8c1d1052a)) (q (w 0x3ee27682c50256 0x374e0eb83d50bcd 0x37563d281f50eb1 0x29fa503c3c7140d) (w 0x2624371863d0c82 0x1bd41598bf894ff 0x18c43da89ef0f0e 0x1b8c55a47b59226)))) (q (q (q (w 0x5fa55ac5931312 0x1b2c2fc4bf982d2 0x1ea26ebc63f0c76 0x6126ecc36d06ce) (w 0x62c1d04ddb95c6 0x368426d832b1076 0x18ec31e87450d1e 0x37762bc885f019e)) (q (w 0xcfe4c28749067d 0xc0446b836b1bb9 0xcfe19f88f1130a 0x85c08980290eb1) (w 0x9bc1798c170426 0x1ecc401866104d2 0xa648986310fba 0x36d630e8db5084d))) (q (q (w 0x375c19a8a1d12d9 0x3fc01e803f10be 0x1b2c57c4a1d81ba 0xa6c6d9806f0c5e) (w 0x136c41d89311b86 0x1a2c34784ab09aa 0x33c31d863d0e8a 0x261419f88bb11e2)) (q (w 0x73c6ec4db392c2 0xa6c037839f0432 0x377e14d839e9bbb 0x378619f8a1f1175) (w 0x1c5435186a90aa1 0x26a44a98de10656 0x235c2bc885f01d2 0x1d242b889430606))))) (q (q (q (q (w 0xcfc45d863b0c82 0x378603989f8867f 0x25846d9833f1309 0x1c9c36f8976867f) (w 0x1cfc31e86410b5e 0xcfe4b0833f1312 0x1a2a6d9c73f0e4d 0x33c31d863d1b7e)) (q (w 0xcfe19f861312c2 0x13642e481911075 0x1f0a4b0c33f0956 0x20ec012809d0296) (w 0x1d5c530818110be 0x200c0c4818f0322 0x28e424686610b8e 0x61c1c0872303e2))) (q (q (w 0xdac08781130222 0xc0446b83931486 0x244c11b8233072a 0x118c22f85c10b7e) (w 0xcfc4c485930a0e 0x36fc18488f09b7f 0x1a3431289769b7f 0x33c31d863d12c2)) (q (w 0x22aa6f1c33f0b26 0x36ec4b681e91656 0x3142a486850d9a 0x287403c80890286) (w 0x20ec0a5809d0f86 0x63c0c8839910be 0x17046e180cf045a 0x6042e388bb067e)))) (q (q (q (w 0x17042df8363030a 0x164c283846308be 0x26246df8de3067e 0x75420f85e68b7f) (w 0x18740f7896d151e 0x25dc37386070c22 0x1c7c51c869507f2 0x164c31f863d0702)) (q (w 0xf344554b2b867e 0x16fc006868e9b77 0x18f46f189311656 0x26242c980cf0c76) (w 0x4846df88bb067e 0xa6c52345bf930a 0x68c42f883b1657 0xc3a6f1c1890336))) (q (q (w 0x22ec6e18de30b7e 0x10ca2dfc3951b7e 0x73c4b680031b1a 0x287c169802b03aa) (w 0x25dc15889130c62 0x1e9408889989b1b 0xac0e789310006 0x18c450f82d31b1a)) (q (w 0xac419f85931226 0x26126c6c37106de 0x379e1d98de58e8e 0x33c1b18d8d0656) (w 0x6946df88bb1312 0x17126c6c5bf11e2 0x189449880290962 0x25dc1fc848d0c16))))))) (q (q (q (q (q (q (w 0x1c8c15281ef1472 0x235c6c68a5f0702 0x26242c9863d0606 0x23c46df88bb067e) (w 0x1d9c53f40298b7e 0x172a2dfc0290e2e 0x12ac1ac885f031e 0x18f439a868f1b42)) (q (w 0x22ec01480cf0c76 0x14f467c4a7f867e 0x18ec31e8bbe9b1b 0x29fc4c24bbf819e) (w 0x29fe45d830911e2 0x1d626a7c3631a9d 0xb2c1874da18226 0x16fc6e18a7f1b7f))) (q (q (w 0x1d046d589768b7f 0xa431e86410706 0xe7c1018a5e8053 0xa601485be94ff) (w 0x2ff22dfc0f90f85 0x2ff61698213055e 0x18f43458dc10ea1 0x17046e180cf0c76)) (q (w 0x149c2194de9867e 0x19c03581430eb2 0x171a219c0dd1226 0x18744bb4deb8736) (w 0x7544b68de91bdb 0x37c618088bb1bdf 0x4a46f88deb17f9 0xd8c01489530dd2)))) (q (q (q (w 0x23c418088bb067e 0x1ba431e864118ee 0x37ae1b1802912a6 0x18746f485bb17a5) (w 0x190463b4de98c82 0x37a44bb4c778c7a 0x2ac416981d512da 0x254c3748c771312)) (q (w 0xc0445d8deb0052 0x2ac46f782d29bd3 0x22ec6f4838f1312 0x9a26f4cdeb0602) (w 0x184440583f91796 0x1c8c0f782090f56 0x31dc4c481871772 0x18fc318863d0dca))) (q (q (w 0xcfc0148953158e 0x2f2e4bb828f052a 0x1b842dd876718a5 0x24c45e583930e2e) (w 0x20ec1cf81231446 0xe840c481910822 0x2b1c19f82370466 0x37a446b802912a6)) (q (w 0x80c169476791e2 0xac41cf8a5f1797 0x2b1c3b388bb18a7 0x37a446b802912a6) (w 0x3c3bf476791e2 0xc0c3b3477f822e 0x1f0c56f885e9bd3 0x1dc03e818d0152))))) (q (q (q (q (w 0x14c451181431076 0x62419f845f0466 0xdbc1b887a095bf 0x31dc0c989890f16) (w 0x64e07483630c62 0x17e41fc80671871 0x149c368851b0286 0x18ec0c9894309d2)) (q (w 0x2b7c49881890c7e 0xa44a9836301ba 0x30e637289768327 0xa44a988bb0326) (w 0x64c25a85c48327 0x254c19f8adf1262 0x64e06e83630052 0x18ec31e8de50d1d))) (q (q (w 0x64c2e484ab019e 0x25b41848395067e 0xb4c0e681d5039e 0x22ec1588a1f0246) (w 0x1d9c6f488d70612 0x36d20c9c02912a6 0x1b94308860907f2 0x18fc31e81ef12ee)) (q (w 0x1d9a63bc02912a6 0x28ac19f4db58612 0x7543728d989457 0x297c16981ef12ee) (w 0x254c31f863d0562 0x64c3b38da70052 0x171a0c9cdb51176 0x2d02208c33f0822)))) (q (q (q (w 0x18f40f789770dca 0x171c19f47678c7e 0x644511883a9683 0x171c511c33f0312) (w 0x22ec208833f1b33 0x22400680c49b4f 0x63c42f80f90f86 0xe8c41d84130312)) (q (w 0x82403786e50c22 0x7bc63b897700ce 0xcfc067863f0c7a 0x254c18088d7158e) (w 0x1b43be400d8052 0x2d041ce821700d6 0x3417982ed0572 0x235c56381931226))) (q (q (w 0xa44a988bb0602 0xd403985be801b 0x6440a1885f1076 0xc9c2e38189031e) (w 0x24c400689430a4e 0xcfc01489531b4e 0x254c09188bb0822 0x137427d400d8052)) (q (w 0x16fe53389768823 0x1df60ea83cd1b09 0x24c41f88dd712da 0x28744ca84110b7e) (w 0x250c22c822d01ba 0xa46cc89528b7f 0x1a6c27c4995867e 0x370250ec3cd14ee)))))) (q (q (q (q (q (w 0x28744b64b419bda 0x250c4c282cb1682 0x2d060068193148a 0xa44a985bf1329) (w 0x291419a885f130a 0x2d04498800d0326 0x23c401489530246 0x16fe1628ad0801b)) (q (w 0xc24006499589e2 0x2d06181800c948b 0x1edc4c483710eb9 0x18c44c2833b0e72) (w 0xd8c1d98159072a 0x28ac0c9832b019e 0x11642c24d85801a 0x366619f85c108c6))) (q (q (w 0x1d9c52f83131b09 0x36640e7802912a6 0x13d415880dd05ae 0x36160c98a451176) (w 0x36141f88dd71309 0x366407f81cd08b2 0x37416b81d512da 0x291445d84f50562)) (q (w 0xd8c56f85c69b0b 0xa44a9876714be 0xcfc5a088d71b0a 0x379a3b3ca451176) (w 0x64c19580cf06c6 0x1712515c00d1456 0x27a41fc88830846 0x25dc10286e50c22)))) (q (q (q (w 0x28ac52f81ef18ee 0x18c431e87671262 0xa44a989130c7e 0x22ec19f8b4111ae) (w 0x1d1c6c74767948a 0x340c9832b130a 0x254c09187671286 0x10244bb400d8052)) (q (w 0xa44a985310a2e 0x16120c9c00d0b16 0x170423184590202 0x254a3b3c33f09ea) (w 0x375a441c02901f2 0x2a5427f896d078e 0xbbc176804d1af2 0x22ec48982af05b6))) (q (q (w 0x295c1e689cc85b7 0x7340f2896d139b 0x56401282db05c6 0x116445d86cf0b0a) (w 0xcfc2e0846309ea 0x147c209897685b7 0x342c5802912a6 0x30a46bc8b429457)) (q (w 0x137420884f9079e 0x11642c281591226 0xcfc2e0846309ea 0x2b7e20f84f8948b) (w 0x1145228c391455 0x161444182db0f86 0x13d42e0846308b2 0x1d9c19f81931262))))) (q (q (q (q (w 0x22ec0148953158e 0x22ec18088d7130a 0x63c28942db91e2 0x22ec19f832b0742) (w 0xb6c0148953158e 0x23c445d830111ae 0x2a407f8cf885b7 0x8cc29889db0f86)) (q (w 0x162c014895308be 0x10cc5094513801a 0x1e941e386cb15f2 0x7540e7804312da) (w 0xe641cd8bfd039a 0x3142c184ab0b96 0x9403c80ff0112 0x116411987c30152))) (q (q (w 0x33c318846308be 0xdb41b384f50b82 0x6040a585131262 0x1cc44c48de3030a) (w 0x254c374858b06c6 0x3431e86410052 0x1afc28f40a9867e 0x8dc6d48d891986)) (q (w 0x254c374858b08c6 0x2a4119c00d0052 0x20ea054c8f106c6 0x3fc15e8a230592) (w 0x319428b87c300fa 0x254c44b85311ad2 0x10ce006858b0052 0x105a289c0ff1b59)))) (q (w 0x147c17f868b0c06 0x18f435486ab0e16 0x162c067863b08be 0xa44a986e9001a) (w 0xecf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17614035677211269650723988750433665028),(2,1491011),(4,27112800355),(5,572011034853392434),(6,15771435102),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(20,15771435095),(23,515044718053547161499015979150),(56,21763099804354644795244548),(61,65289853509024612403519621),(65,70126220906298579530875015),(66,671072082297528349),(84,4766841681147377336258719272919093),(90,67103352923392055109140628),(103,1925297),(107,77380661366800326631866544),(108,116010960257179),(120,27381235811),(124,118209647976595),(125,117110270566547),(139,10256777048639016419346),(154,7969961830873688367239),(162,4381525419301992269962623283429508),(164,155039394127890),(168,66196437058138960729112723),(176,9002984002601856114836),(177,70125667499474967975755911),(195,572008833883758630),(201,129206106374248),(208,70730462401132714161053846),(212,626468390599044454747500462225),(221,114905475432480),(222,26374602851),(223,15302434965),(224,1148557009912430780),(225,1121518367436087446),(238,10773348927599370608644),(243,98967590576260),(244,125356406571173),(245,125355869642884),(246,125356406513796),(251,1324087980348203014),(254,100067236438150),(255,8486475169637701370023),(256,126455515504774),(264,140204444541154),(270,140204712976574),(274,617050328923709508),(275,1806001728584532012),(281,8670825499188071030888),(298,8634107674520226177159),(299,1153052362061512877),(304,76471494859125663271723153),(308,201218077605937),(310,30239925592079),(317,68009752131199995640807559),(322,67102983767830900373586054),(332,144294679032498808326202026140991415001134),(335,8633945523490613641361),(338,69825498669118),(349,14905230450026009223186),(350,534850247008262334054359171206),(356,35738288914449),(365,8670834488242296496180),(371,74357719601440902302261449),(382,1148544913472413897),(393,33539064520742),(397,8523368657784919367830),(403,118211795779765),(414,32038784983802034472189980),(415,1925216),(416,8633945525139679756445),(420,9335106447525364908189),(421,1153058410315186389),(444,9408893426020367302818),(445,106115690905654),(448,69825297276990),(451,9408893424920318804130),(454,9408852906269715611798),(471,752170963067977783),(472,9445881507353758081184),(474,436884902144081949),(478,125908377215123),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(491,25390246441303524251942918),(492,11953940561512800755716),(493,11953940565911115702276),(495,7969916788280344584325),(503,1026937276964864197),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(511,1468216364308684806),(512,1468220762757849094),(515,534852968751761597485359964296),(520,14160666644),(522,963883583378350214),(523,1035941177416278150),(524,1035945575865442438),(535,8671010168207565119543),(537,581892573738779842908162367550),(546,70126220906302428560302216),(550,9408884439714182586569),(552,15053020595190753755202),(554,923326993851793540),(557,932334193106534532),(560,986377388634980484),(562,119860593524899),(641,127008023060627),(649,129203153576070),(651,999917878962077846),(654,1013428127551529110),(660,9445746397715669524640),(666,1031448024021803144),(678,52232909922324),(680,135255031472338),(688,8191327264454791561351),(718,311992929939422362203222278210),(735,7748456756011550802067),(748,127008694149255),(750,15436906723),(757,571992890830938144),(758,118209647952019),(759,4949484888639168088682494141178004),(762,1062977070777794724),(765,172881056005563541084852520398541734068228),(767,1076488417469587590),(768,9445795942258902958247),(773,1071984270166769830),(775,9408879921819226218658),(793,58830852235332),(802,200118431744044),(812,1135037413527748780),(814,201219084509262),(815,201219084509230),(816,201218077605934),(827,1144045712428351662),(868,16712114228),(878,1153045214564909201),(892,7969714090556005212245),(899,139654890217658),(912,572017632124321851),(918,1153061708313116862),(919,1135032463845400645),(921,1148557009912447198),(934,1121527164670107874),(937,1751936540138848260),(938,16712114213),(939,1769950938648330244),(940,1787965337157812228),(941,46732801245204),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(945,1842008532686258180),(946,7748447747163028619411),(947,5132056291374893909366847562629224),(948,1153060608197230779),(951,125909182521477),(955,3252501),(956,67),(957,8781695141208057897161),(958,454910296507981844),(959,212945636320753039272520499204),(960,1153060608666992819),(961,3350807),(968,3219749),(969,3252517),(971,3350821),(973,3252519),(975,3350823),(976,1769972931565568044),(977,14646976032994075500562),(978,1783483730447679532),(979,14352044320389790793794),(980,1819512527466643500),(981,1842030525603495980),(985,14499618272979467206722),(986,2620510439225141224584901227227488582950420498),(992,3350847),(993,129202415255684),(995,3252549),(996,3318085),(998,3187015),(1000,3252551),(1001,3285319),(1002,3318087),(1004,14942340130748496445506),(1005,1148557008569802909),(1006,14610298737421724516418),(1007,9408879931166014644374),(1008,66527232024629),(1009,1837537925454839866),(1010,262470492148165809933201719312),(1012,3318097),(1016,633902378470284644474674446456),(1018,1769983931044282426),(1019,1819523526945357882),(1020,9445872513899338145949),(1022,80273342496875),(1027,1026900988382969956),(1030,900800198816596040),(1031,954843394345042004),(1032,864771401797632064),(1033,138548264091780),(1034,1143994578694602878),(1035,963850593599782998),(1036,819735405523927094),(1037,126453636186244),(1039,77078356106898277798420642),(1040,657604719426961424),(1044,1108005919353659542),(1045,486445941139087380),(1057,77078356106898279945904290),(1062,77380661434359820010135652),(1063,1008886589873487968),(1075,9261305965378909757502),(1077,633901773896631307477961785506),(1079,9298167933275330412680),(1081,579421832775745748729462923399),(1082,810728206269186100),(1084,3837377668281373466660),(1085,126459139006569),(1087,55529028624404),(1091,8634058124478226407589),(1093,1837535724888014898),(1095,454892702778163205),(1097,116561655931045),(1100,55531176370249),(1102,247610980104290664207699984388),(1104,5132053815798227560794701598097565),(1109,468429891147628597),(1122,9076622340864584368191),(1123,9408979023553500029150),(1135,1787958741967364102),(1136,1134992872366907445),(1149,125357748330601),(1151,2150098844208105591415719610859524),(1153,262463237818372264577114210310),(1155,8449581680390435315848),(1157,9445872504002324045969),(1158,553978492321488928),(1159,1117012568181407864),(1160,9076798003793396162710),(1162,633902378470275648821365407906),(1163,9445804950009323200717),(1165,1116972980930379896),(1167,1153058410180960472),(1169,17282012711237326575327518455906025508),(1200,1058460824886820929),(1224,1139547059461750812),(1225,51682885672982),(1226,7932924196748646318227),(1227,6383316631413488566420),(1228,119989355976491107170304004),(1229,9408812373322977894598),(1230,1071984270166614182),(1231,1153061708313116883),(1232,67624126308374),(1233,9371972920119111884869),(1234,51682885394454),(1235,34088551882774),(1236,5839167508),(1237,9335151505515361108132),(1238,140202229817554),(1239,6936791011218812985484),(1240,10134519894),(1241,959382182841196677),(1242,130304208306228),(1243,130306355789908),(1244,1053948428495978658),(1245,8006697641899207491636),(1246,119305065365576),(1247,119305065463880),(1248,51682885673030),(1249,936835043887792261),(1250,9445854497302006997205),(1251,9445804952206936891567),(1252,119303454752840),(1253,119303454769224),(1254,468429892288585764),(1255,9335151507164830122180),(1256,76473561146694288361038025),(1257,977386677893398592),(1258,69826371108947),(1259,977386678698704960),(1260,9445881522748867313852),(1261,999917878962102407),(1262,572024229194113079),(1263,9408852905719019782279),(1264,2435213424755130548228),(1265,855770251199168654),(1266,81919253839900),(1267,999885439275024526),(1268,30240126828564),(1269,139104663568468),(1270,1143996227424780340),(1271,262470492037476332793191841836),(1272,9408915966558156980386),(1273,7933005284632488460420),(1274,9445881513402212679855),(1275,468429891147554852),(1276,972863841108033671),(1277,8560262140434176327816),(1278,1139534413668286492),(1279,1053947328648847525),(1280,572010484829126688),(1281,810736450055700532),(1282,88521222914112),(1283,108307734503444),(1284,1013428677844263047),(1285,1013428677844189334),(1286,9408965480865357799581),(1287,9445872507302470000848),(1288,9445872507302470000816),(1290,1153061707440652496),(1291,4685909891719199383574),(1292,292763116192899092),(1293,292764215905853460),(1294,55531042054197),(1295,32989040254996),(1296,9076897086833690296498),(1298,999917327528231054),(1299,9408947493956988068030),(1300,136903425425460),(1302,571992890495352870),(1303,9371954918370892693659),(1304,628941247698974383220416757902),(1305,8560320698775009566884),(1306,8560262140434176311432),(1307,45633759518740),(1308,572010484829143110),(1309,1139547610493419735),(1310,33551602609416438540681262),(1311,90716689006630),(1312,1148554810553598168),(1313,572008834085085206),(1315,292763116058705949),(1316,436900845800923153),(1317,9445881522749001547998),(1318,262468981064678267941168398340),(1319,604186074354943536047022735557),(1320,9335106447525834768546),(1321,32989040255012),(1322,2150183033198643116711202311913476),(1323,55531042127945),(1324,572010484829167686),(1325,53331683188753),(1326,76473561146694288360972484),(1327,34088551882790),(1328,628940642424331266672850813070),(1329,9999917124),(1330,486445941139349572),(1331,1040449725517078678),(1332,73753182904656193364074578),(1333,468429890140897318),(1334,571992890495377446),(1335,1153061709319749815),(1336,46734747541533),(1337,9445602264933595480221),(1338,69822679752751),(1339,454917443333685301),(1340,9445881521099734106327),(1341,8412616123095850721344),(1342,77380034150470326601253037),(1343,2398355985748178935845),(1344,633900564823228747904940826758),(1345,100067437764742),(1346,1148555905367113890),(1347,9445804950007846592688),(1348,9408979015306088816830),(1349,77380624464302782478155950),(1350,9003074085041039106244),(1351,454903698095915016),(1352,14026547232),(1353,9187541525778134745284),(1354,55531042054164),(1355,1026940575633997924),(1356,3837377677628094857224),(1357,8412616116498780954676),(1358,38387896255751704210317356),(1359,8412616117598292582454),(1360,97311141642272),(1361,53331213156369),(1362,8633927506343123763357),(1363,1157562008733728868),(1364,17249017982),(1365,9335151507164830122148),(1366,77078356151936474907336882),(1367,9002857884215941685285),(1368,69825297104947),(1369,609126650398519927660924878935),(1370,1058446524256346199),(1371,73753182904656193364090965),(1372,1148553160883396798),(1373,1139536065151484004),(1374,9002984003701568995476),(1375,9224227824150620070042),(1376,9445881522749001547966),(1377,9445854496202428293336),(1378,30240126844950),(1380,69825498636320),(1381,9408812373322977427551),(1382,7674624745369370738828),(1383,999903581619470359),(1384,7748434238013413949587),(1385,1148553160883421371),(1386,47834460495901),(1387,7674566190327676371077),(1388,141303956013140),(1389,8560320690527531335812),(1390,999917878962200759),(1391,382851053202759689),(1392,35738154696721),(1393,113260906021007),(1394,1153061709118496990),(1395,53332622712861),(1396,7047444454062500708488),(1397,1153052362061488304),(1398,7674638247921580048417),(1399,9408839390520346411162),(1400,7674638264415596716168),(1401,1121523316177813670),(1402,74357239914028594649227462),(1403,9445881521099733999806),(1405,972865490375475223),(1406,9445746397715736682656),(1407,9445746394417134698656),(1408,9445746394417134690464),(1409,9224227824150620029085),(1410,7969930299079226622021),(1411,126457259958377),(1412,1153060609606852796),(1413,9076843046387410083975),(1414,972894631594852533),(1415,9445881518900173889726),(1416,9408947490108965699750),(1417,69825498636355),(1418,8781690634858913120422),(1419,9445881522749001416894),(1420,9408911461862038323366),(1421,9408852906269715513494),(1422,1040457422433992870),(1423,468418346611146769),(1424,68916188101871350077071460),(1425,8781650092015966797969),(1426,9408893446911222489250),(1427,631425893670486598187381924002),(1428,9335106449725394895010),(1429,292763114984939537),(1430,9076870068535266418886),(1431,609136323133309965396133789758),(1432,73752444949314401467441285),(1433,77380661402821425928437922),(1434,77380661348783180349800610),(1435,9261364533069014925476),(1436,633902378211967181993612247202),(1437,15302172813),(1438,968371786755506323),(1439,1026926828717899792),(1441,34088551628819),(1442,69825498669088),(1443,140204712845502),(1444,1153061709319692478),(1445,1153061707440644241),(1446,7674777876553801015436),(1447,140204712845505),(1448,16912916534),(1449,74961370777932934717407352),(1450,76473708644076886601162872),(1451,981897982156210240),(1452,47832447205383),(1453,1144034165945630846),(1454,8412697195593711370340),(1455,9408979023552426025150),(1456,1148524020469465248),(1457,1040457422434017446),(1458,1134987380178149508),(1459,16911876148),(1460,972895730905170070),(1461,1117010915222388856),(1462,69827176046639),(1463,1153061706366836926),(1464,9408979022453853921468),(1465,972895731106496695),(1466,4021795574921199894572),(1467,4021795576570601553969),(1468,32038895664264827462058000),(1469,69822948237350),(1470,279253416822579237),(1471,1040453574143418569),(1472,4021732513529488326700),(1473,9076798001594171465878),(1474,1148557009711120606),(1475,1148557009711063262),(1476,1144032512986611838),(1477,140204712902839),(1478,58830852235300),(1479,1148557008100319422),(1480,13503588686183512129582),(1481,13503588661993182552110),(1482,30239858483222),(1483,247725470584791078),(1484,954862087519248519),(1485,1153061709252640958),(1486,76473560971027511392895124),(1487,32040260844939413081341956),(1488,9445701345220747591734),(1489,138553432137854),(1490,11732696752056584101934),(1491,9445881511203122577584),(1492,626468388717372965990725599380),(1493,141299458506806),(1494,17247526976),(1495,9076766462650871070886),(1496,968378385771675814),(1497,9445881510651621875888),(1498,8523702366),(1499,69825297104955),(1500,69825297129531),(1501,17248010304),(1502,1153061707843354814),(1503,129208120058001),(1504,5839020054),(1505,1148544913740849353),(1506,1022376496021151780),(1507,103908211408928),(1508,572024229194244175),(1509,270245118056210471),(1510,108312969494662),(1511,468395253376811013),(1512,311992929976338370547801489474),(1513,1148555359436914878),(1514,1040449725718405270),(1515,7969961829224622252167),(1516,105011884277854),(1517,468429892288651341),(1518,869294795519344656),(1519,217710752022574),(1520,9445804952206936744081),(1521,1144020420103487504),(1522,69826370846779),(1523,5111771402567281864138860839272596),(1524,1148518522240155798),(1525,9445881522748866920621),(1526,9445872513900344737965),(1527,7563903741933061734533),(1528,9445795929612170174575),(1529,62870636594536925292011662),(1530,9408839397120100843670),(1531,127008023109777),(1532,8191075030989150470285),(1533,117107652263952),(1535,579421832775745762476176982148),(1536,77078097798422107753037981),(1537,4095654608808867905580),(1538,1819512527936503857),(1539,571992890025566240),(1540,9076843046387410460847),(1541,140204712566957),(1542,981902380337037398),(1543,67103426624814250410000526),(1544,53331481927712),(1545,35737819275296),(1546,9408947493957323702462),(1547,47832447107091),(1548,292768064599228445),(1549,21103644601263457654040081686669410348),(1550,6107603012),(1551,9335169507268010156152),(1552,1139547058992291960),(1553,77078097852481246535712930),(1554,222108798533678),(1555,1153027620231151761),(1556,19949194611137382822494212),(1557,8523368657784785150088),(1558,1117012568382709880),(1559,125357748953220),(1560,604183655912936430039030988932),(1561,3837314627233714348040),(1562,9445746397715736690881),(1563,10773348927599706152964),(1564,16577814743),(1565,4949442797771027061301771655233544),(1566,53331682893841),(1567,40546200519853740955700543665076764820),(1568,140204444541150),(1569,77380661402821424921804962),(1570,122408425186410819356295234),(1571,436900846203641888),(1572,9224227824150620029075),(1573,1004420928095387712),(1574,77078245480481981489201327),(1575,77078245480477032680317118),(1576,1053948428160475298),(1577,292768064666525749),(1578,968391031363379333),(1579,8523395679932774949014),(1580,9076770979996205965513),(1581,42041825443638678169279933591151755396),(1582,74357498236005667501949062),(1583,13429698115552707969092),(1584,15089914069593136472110),(1585,77379554490087314904318097),(1586,8191327264457543311495),(1587,69823657410009289765077124),(1588,1153061709118619823),(1589,9002857884217016221843),(1590,73752334196780272759226532),(1591,8560262142083443261511),(1592,3837359659931050475552),(1593,569517405508739995735025655944),(1594,423386197419933718),(1595,8670438135738879238152),(1596,981901280825409620),(1597,7674638256168252850309),(1598,423386199232012307),(1599,4219246330294658346999938901147780),(1600,9445746394416597770400),(1601,7674566192526900969608),(1602,9187451443338951557268),(1603,633902378470239620021729198242),(1604,17114521813),(1605,40878426359450087458638502489129926804),(1606,1044961021390258340),(1607,9076798002144061571255),(1608,215421516141055859897210675204),(1609,9408979019154983493822),(1610,7785431311700773118084),(1611,4990042280206309504225034221305990),(1612,571992890495352854),(1613,9408852905719624155286),(1614,549707644132965457773498335366),(1615,9003056068993060610221),(1616,9003074085041173471396),(1617,1121526065091354820),(1618,55012286725641910808019078),(1619,9076770979996407218326),(1620,136905171460325),(1621,3837377684775725768740),(1622,53332421566496),(1623,9445746397715736633504),(1624,9445881521099733999809),(1625,75566940623003906559590578),(1626,77078097838972647616594086),(1627,73753182904656193365123273),(1628,77077654891907956163715217),(1629,572010484829003805),(1630,81917643235378),(1631,1153061707239112879),(1632,9445854496202495418584),(1633,7932955736241568268438),(1634,591805464962424588981524570308),(1635,1148555359906676919),(1636,6457081081462845964424),(1637,8191327264457945694343),(1638,8449581680390569533588),(1639,1153061707440578750),(1640,999887088542466111),(1641,140202833805520),(1642,9408911461862038323398),(1643,382841706011574301),(1644,382841706145816605),(1645,999917878962151559),(1646,633893310382795283698187239574),(1647,8523368657784919343254),(1648,1153061708313141438),(1649,8560257638483816398993),(1650,130304208838788),(1651,140754602811582),(1652,77380587633871627314798765),(1653,1148545463832068262),(1654,140204713099439),(1655,571992890830938160),(1656,9076770979996205965462),(1657,999917878961578119),(1658,69826371084375),(1659,9335007374382420172932),(1660,972888030498160785),(1661,75264266387692935362191542),(1662,1121530463204942039),(1663,8744788127965018103940),(1664,140204444541157),(1665,75264266387694584629633206),(1666,7563957791726800871560),(1667,8302034716959037333646),(1668,572017629976780822),(1669,73753182904657293078077641),(1670,2576128490155799620174094440783916),(1671,108313976340645),(1672,15089819494550180372486),(1673,959366236768223379),(1674,981889732597473426),(1675,9408979025753060155582),(1676,8634089656273023344775),(1677,549711270947254737214635131022),(1678,1013431976379072695),(1679,73752924623204367514050724),(1680,9445872506202622533789),(1681,119311306784854),(1682,391858251249369095),(1683,1468218013576126470),(1684,1121513419298078901),(1685,23576710133423741717233668),(1686,572010484829167638),(1687,2576128491667288936085707345477676),(1688,8634089656273022886021),(1689,5839167556),(1690,1013406682913554568),(1691,1148557008301703351),(1692,572017632124526614),(1693,1148544913942175945),(1694,136903760986196),(1695,9445881522748867059900),(1696,70126220951342272520568966),(1697,1031448573777617060),(1698,21103746020738209601300213889958559748),(1699,9445881521098727366846),(1700,1031442526463664276),(1701,1026938368556441637),(1702,1135017066924613713),(1703,1153061708312076351),(1704,5132024096773881398442093855252616),(1705,631423777755100336306609701014),(1706,1071984268623061157),(1707,572017632325853246),(1708,1008926177124515936),(1709,436900845800972357),(1710,1076477972109123718),(1711,9445872507302469804233),(1712,73753182904657293077028946),(1713,262470492037476332790507159556),(1714,14905446628855973863456),(1715,292763116192956445),(1716,999917878961954963),(1717,9445872504003733618864),(1718,5192923329947888899567644306800796),(1719,55528894382100),(1720,4503229787095005882048728666259588),(1721,572004986935435337),(1722,2028486098790218399601680219283477),(1723,454896551270432813),(1724,19949194611138482535448580),(1725,119687567288493311217205314),(1726,633892403540852115988185915518),(1727,17614096571487847391846150224063021060),(1728,9224394458436411547802),(1729,1022421581635739802),(1731,609138438938087850119729102982),(1733,9445791415011520430153),(1734,959377231616049297),(1736,963883583378350217),(1737,8671014639922697543749),(1738,81917307691044),(1739,9076870067985376362662),(1740,15772319900),(1741,468429890140897288),(1742,123709488275639),(1743,262470492037476336092599304198),(1744,119989097627488584571437060),(1745,9408911464061128679632),(1746,17614096576439607659654618920056406020),(1749,9445881521099197178046),(1751,122060287959238),(1752,210469755947025351500909035524),(1753,9408965512754617917662),(1755,53331213426705),(1756,73753182904656193364852908),(1757,3837377677628094775349),(1758,1035941177416278183),(1759,136352328237109),(1760,1139539913912131764),(1761,2040043),(1762,55529364168754),(1763,69825498636368),(1764,5111783781967674717941609830908100),(1765,468429893161000965),(1766,1035941177416278159),(1767,454910297112125460),(1768,468429890946179080),(1769,468429893161099269),(1770,2150098843603716468584701136879620),(1771,1139539913710534820),(1772,14905541226988472623148),(1773,67102983902946036691419280),(1774,8194407948685624809218029566468113),(1775,35738289143825),(1776,972863841108107399),(1778,17248903361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37040f483ef0085 0x5d43b387150d0a 0x1e405d80c502e2 0x1164320822d0112) (w 0x1f0c0cd80cf0c76 0xa44a98513132a 0x19060c882c887df 0x118c22c83ef0b05)) (q (w 0x362a1f7c33f0b82 0xf246c98a4d0d0a 0xfe4214842500da 0x26242ca82f900ca) (w 0x79c061838f0956 0x44022809d0466 0x18c411683ef00e6 0x13d400680cf1226))) (q (q (w 0x66c21989310596 0xb6c05486411076 0x1ed2119c33f11e2 0x13e427d83c901c6) (w 0x147c2c7859509ba 0x31434284171afa 0x26543e1808900f2 0x118c22f84590a26)) (q (w 0xcfc006858b019e 0x56401489530dd2 0x375a1f7c19b1262 0xfbc00881e707e2) (w 0x36ec4b68dc10c3a 0xd7c1cf8295051e 0x190441d82330656 0x8b405484331262)))) (q (q (q (w 0x23c427a8459046e 0x2a616d82cb067e 0x8b666b869f14e1 0x8b442f80a9061d) (w 0x370c47882db0596 0x160a119c3090153 0x170423184590e8e 0x13d406783b3067e)) (q (w 0x1dfa11bc0a90362 0x1b410282d701c6 0x297c49881f518ee 0xa448983630326) (w 0xd4c4c241938562 0x8cc45d8193046e 0x3664054830311ae 0x30e428c40a989ea))) (q (q (w 0x2a44a184e90a4e 0x3401489530b16 0x2a602e817e801b 0x320c9c6cb0be5) (w 0x3601489530246 0x162c55a842f11ad 0x64414d83a312c2 0x2efc3bd883b12a6)) (q (w 0x186c4bb89310d1a 0x33c31f863b0c7a 0x370c4c0800d0c26 0x3ac3ac4029867e) (w 0x18f46f2868a8467 0x3430980cf0c76 0x33e0e689e8801b 0x36014800d11e1))))) (q (q (q (q (w 0xffc0258051042d 0xe9419b8dd88053 0x142c0278d78846f 0xb6e3bc84df1326) (w 0xe7a19fc5af1a6d 0x2c5a1afc3a302be 0x227427c43ef8e6e 0x11441ec8c1c885f)) (q (w 0xf4c27c44338f96 0x25cc371884c88b3 0x117e468895b12e2 0x118e33186df1495) (w 0x1cb2289cd270a15 0xe3c10e46318e7e 0x16641348be48c77 0x1c7231ec7a51bb2))) (q (q (w 0x2f6c2e5463f8d2a 0x1dee22c84508ecf 0xcfc47b47b58ec6 0xaea3e1c8e91186) (w 0x9940fb42bb862e 0x85218bc2150432 0xe0c544483b80a2 0x217e2bc8966909b)) (q (w 0x234442487db11b9 0x85c10d81f69107 0x225e18b8c3703ba 0x1c7245dc4690b95) (w 0x1fdc35048d786d6 0x1e643ca889691e3 0x34aa489c7570ebe 0x7d4498c4510792)))) (q (q (q (w 0xdac68482f30c6a 0x143c2458bc10b2e 0x217c432494389be 0x1f6c422485f931e) (w 0x85a4a9c00d103e 0xe8a4b0c215186e 0xcfc4604237846e 0x25b645288bf1166)) (q (w 0x7544bbc33505b1 0xcec11387ba9303 0x21d23ddc23f044f 0x93432249858042) (w 0xd3c599424d85b2 0x744c2434f9802 0x76416c4985802e 0x31ac40841d98666))) (q (q (w 0x1f5461249899676 0xc04461499587fe 0x288e0e882129427 0x2b02515c301119d) (w 0x291636f86710722 0x2936464833f126d 0x10da544c30111b9 0x150c55ac62509aa)) (q (w 0x2be61808848958f 0x10da5a0c625086d 0x204a5dfc43b0282 0x18ac3494bc180ee) (w 0x1d8408a4bfd8c8e 0x1d8650988a6822b 0x358a600c1dd0425 0x33e2612c3cf07f6)))))) (q (q (q (q (q (w 0xc0c4524c398a86 0x1e9263bc30918d7 0x288c3d248df91be 0x1a5410185e49447) (w 0xe7415b831d05da 0x1a8269bcc050736 0x17843d4839f062a 0x8640f882eb05d2)) (q (w 0x37443228d37042e 0x284e1848a128c8b 0x2f3a0fdc1fb0c19 0x39c4f04bcf804e) (w 0x9c01582189a6f 0x35f408a8c049afb 0x4564f0804f0192 0x233c6c2c5791091))) (q (q (w 0x1de469b8b510602 0x137c285804f0192 0x18dc3504d899326 0x1e6418b4d8b8c72) (w 0x142c02789e09b1f 0x1be26ccc7791b27 0x13e4033841f13ae 0x1c9237cc4df0a16)) (q (w 0x11246d3c6f30cc2 0xdac602835e9b53 0x34aa6d6cbb51772 0x1d7c3ca896114ae) (w 0xbac6d489309b6b 0x2d5c2418db503e2 0x69c2ba85650df2 0x36646d688ef11d2)))) (q (q (q (w 0x3243af87631016 0x1de427c802d1af2 0x264c26f850b009e 0x364a37cc2cb1352) (w 0x24c63bc899309be 0x1be44988dad11e9 0x13e4016875f1af2 0x1de416589a90192)) (q (w 0x264c26f850b009e 0xa4614887a48df3 0xb04176815719a1 0x73417182af057e) (w 0xc2437c41578426 0x7c41758da88df3 0xf341e48961184a 0x1d7c3ca87631016))) (q (q (w 0x264c26f850b009e 0x73c19982d89263 0x364e0758db099a3 0x1de408a4d998ef2) (w 0x4565dc80c9009e 0x4546d4c2e5061d 0x1bac4d488b9114e 0x264c26f850b0df2)) (q (w 0x12343798450822b 0x27826d6c7230e3e 0x35d40054db18ef2 0x137c1e683c9184a) (w 0x1bac6d44db581c6 0x26a46cc86f91b53 0x137c285804f022a 0xf3448941159326))))) (q (q (q (q (w 0x12343304913805a 0xdbc37a87251b83 0x15944c247258442 0x2a6c2a185751902) (w 0xe5450187490bbe 0x22da4c2c00d1166 0x370e2fc8a038bb6 0x150c26a862b086d)) (q (w 0x142c20f89309baf 0x110c695493189be 0x24c46f2c3d91bc7 0xb43b187cb130a) (w 0x137c285804f0ef2 0x31ac4c980c91172 0x13e437c81151352 0x934415498589be))) (q (q (w 0xc0c46a424d83aa 0x379e18188d098d7 0x50c1818543153d 0x19c18b4de98372) (w 0x75427c85df1bd2 0x375c4284de989be 0x36d46f5cde70af2 0x13e407483f9078e)) (q (w 0x1e646358de9059e 0x37407180eb0eae 0x43c26f850b009e 0x107c18b4c6b9326) (w 0xfe41e38deb1bdb 0x1d5c3cc8de901d2 0x13c06e80e301d6 0x264c08784df0a16)))) (q (q (q (w 0x26a426f8c6b09f2 0x2bc0384c6b8ef2 0x8fc12580af8432 0xdbc390424b8ef2) (w 0x1234247824b0676 0x1d643dc8d271a56 0xb4c52b87218ef2 0x37926f4c2b103aa)) (q (w 0x3ac68887cb1b6a 0xac46c5877901c6 0x73c2fd47cb89be 0x1f2c27c4db58562) (w 0x1e3463581971bd2 0x38c68887590fae 0x1de44d480e901d6 0x264c26f850b009e))) (q (q (w 0x1f2e4c28115072a 0x233a635c6550bf1 0x106c2a44de58606 0x86403381430e42) (w 0x36d4169833b047e 0x37941588725032e 0x202c502878d0f72 0x344442b87590fae)) (q (w 0x37407480eb01c6 0x26143e5895f1352 0x13d43758115072a 0x13c08787790a0e) (w 0x1f2e4c984df0a16 0x1be63e586f9117d 0x26a24c2c30311b5 0x142c02787791b26))))))) (q (q (q (q (q (q (w 0x1926c9c99309be 0x2b7c3904de9813a 0x65c19d823f0432 0x36d41698115072a) (w 0x202c3c687b90e4a 0x3ac68887590fae 0xac408889a901d2 0x1f2c37c89831b26)) (q (w 0x137c4c9850b009e 0x1de469b41158ef2 0xb427c46f98192 0x13c37c82db0e43) (w 0x1be64c984df0a16 0x24c424284690971 0x1fac27c85c5031a 0x1de46bc87630b8e))) (q (q (w 0x137c285804f176a 0x1c8437c89930192 0x45608a84df1352 0x12e637a83110e3d) (w 0xbac19d823f0425 0x7c46e046f986d6 0xb4c37c8a5f0e46 0x202c3dc87251b6a)) (q (w 0x26a40758d110eb2 0x29c46c982b10222 0x13c5da8779022a 0x4564c984df0a16) (w 0x187433185db19a9 0x256c19f89728df3 0xc0c47a472591a2 0x26aa498c8db0f97)))) (q (q (q (w 0x1f6400449ab8d96 0x23726e0c3fb1a6f 0x1f644784deb8606 0xbfa478c3fb1b82) (w 0xd4c4614def8dc6 0x37ac47b4df19092 0xdf443883869be7 0xa5c1484df5801a)) (q (w 0x256c2bc88588523 0x176c1a4885a852f 0x191c58485f90396 0x21426fbc00d0d96) (w 0x17d26fcc9290af2 0x23a26fdc6470c56 0xc0c47549fd93fa 0x1c410a4dfd91a2))) (q (q (w 0x1d643d2829104ca 0x107c48942658ef2 0x1d8663b87609227 0x238c47689d71569) (w 0x2b1c45b4ab591d2 0x2b1e1e388b31536 0xa72166c2cd0749 0x31de25b80ab8156)) (q (w 0x1de426f891309f1 0x38060648db09bff 0x137c701c50b009e 0x30e44114e059326) (w 0xa6c6c488b3115a 0x3746ff8e051afa 0x13c4d480c9021e 0x364c4c984df0a16))))) (q (q (q (q (w 0x36246c987609b13 0x84c0f887a49b13 0x7c413682749b27 0x1bdc0018c0506d2) (w 0x13e435083c9184a 0xfec32e89a91aea 0x202c3af84df1b16 0x73c0ea82b10ec6)) (q (w 0x9d6221842e84db 0x23d2217c3150fc5 0x1976474884b0af2 0x37fe36587130bf1) (w 0x381607581d313d1 0x9b6088811304da 0xccc1968c051b25 0x9b46c9c2b105a6))) (q (q (w 0x1d6426f82b11b16 0x4440898e050ebe 0x381e1028a5e84db 0x7c452f8267042d) (w 0xf2422886f70006 0x137c0e784f9083e 0x862704c3fb0562 0xcec27c823f083e)) (q (w 0x137c70482d3062a 0x35d435080e90562 0x1ee426f82b11b16 0x1d8c26f826d14ae) (w 0x44c4d48e050eb2 0x21c63b426d8222 0x8fc189826498ef 0x1de413a8d2a9c13)))) (q (q (q (w 0x1de40574e0b89be 0x2bc10480aa815f 0xcec11083130157 0xf4c247824b010e) (w 0x13e46958d27032e 0x382c0ea82d31b26 0x1d7c26f82b11b16 0x1e343b687630fae)) (q (w 0x1de43ac87b90f62 0x38144d4826d01d2 0x9b608981110ef2 0x22344b485af1669) (w 0x2942247c00d12e6 0x37fc35781cb19da 0x1b2c58486471b86 0x2b7c10c476d801a))) (q (q (w 0x1ee618488ee8f63 0x378c44e4adf9172 0x24d461c883e9b87 0xc643504c39821e) (w 0x22ca705c2ed1bc7 0x383e4748e0d8612 0x2ad655a8309158d 0x1a840cc814902c9)) (q (w 0x2b417582e9073e 0x13e420f841d12c2 0x914123821b0136 0x1e143b987b103ba) (w 0x1d7c3ca87590f1a 0x1bdc61242478ef2 0xba46c586a1180a 0x13e420f83c912c2)))))) (q (q (q (q (q (w 0x1d7c00482470f2a 0x26a416d83fb0ef2 0x44c285811504da 0x137c6c489930222) (w 0x1dce0cc8164883b 0x1e94148823f0482 0xba435081490dee 0xf24612896103e2)) (q (w 0x107456f84f9083e 0xb6c1fd8009048e 0x137c285826d1352 0x1d643c68785022a) (w 0x1de4088875f0f2a 0x9066c489930226 0x44426f8dc30a15 0x13e44c981130ef2))) (q (q (w 0x9066c4824109be 0x34aa123c7791b85 0x1de408881131132 0x36244c984df0a16) (w 0xd94511441d8482 0x1bde1af82eb06d2 0xf1c20e844b156a 0x22642ef875907f2)) (q (w 0x9b44d482db0482 0x44c26f850b022a 0x1de46c489930222 0x191220ec4df09f2) (w 0xd9419783a102b6 0x1d7c14d8c0500e2 0x2ad43bc87631002 0xf1c1e98d2b0896)))) (q (q (q (w 0x90444c85df07f2 0x45413689a905b6 0x44408984df0a16 0x10743bc8d891326) (w 0x26a439084df09f2 0x37ec471411589be 0x2c241a988508483 0x16f45ae426d9bf6)) (q (w 0xca40c082c70ada 0xd4c1d98c51029a 0x223442c88eb0df6 0x171216dc00d12e6) (w 0x356c123441d88d2 0x13e4285802d009e 0x45426f89930192 0xe0c10e42479352))) (q (q (w 0x21c45d488f48897 0x22da322c00d114e 0x349c2e247218896 0x1de402787630fae) (w 0x142c52b84f907aa 0x45412389a90192 0x234208ac99309be 0x16c10042479716)) (q (w 0x19ac3318def0f0b 0x1b8c395872d0d72 0x257c2bc885c8f63 0xf241fe8c249003) (w 0x292c18f89f09447 0x71412c86af1666 0x1b2c3158dfb0be2 0x3437d8b090c8e))))) (q (q (q (q (w 0x1a3c3358df693e3 0x10a414681cd0956 0x1340238217042a 0x1bec3bc850913c2) (w 0xb3c6f64ab58c8e 0x153c3ab86a10f32 0x143c5118d7507fa 0x137c4f88df9156a)) (q (w 0x38c075858b0ef2 0xa5c0748801078e 0x2322167c0e90e6a 0x1be44ba479994de) (w 0x2ad428783f91446 0x137c39a89f10f32 0x1e661e3858b0ef2 0x2ad60c284a70e61))) (q (q (w 0xb3c2c68799048d 0x3a42c584df09f2 0x32ba167c0e301d6 0x1ec40c24ac78a86) (w 0x6cc3d8c121071e 0x3a4431858b0e7e 0x204c03c8d4c8367 0x50c03380530852)) (q (w 0x13d420d8a230a92 0x14e4b289830a0e 0x28404e80171025 0x11a42e58191107e) (w 0x3740298a5508ce 0x13e400689651306 0x6040c2814f0296 0x1634090838f0336)))) (q (q (q (w 0x218c0d989650b22 0x137c37582cf11b6 0x3ac074858b0ef2 0x14e08a89a901c6) (w 0x17d4167c61d12f9 0x1340238215039a 0x288c6bd850f0eb2 0x16344c384df0792)) (q (w 0x176c4be4adf878e 0x2b7c49b862b0be2 0x13e44b98779078e 0x1b2c323857912ce) (w 0x14c4c7897310ca 0x26a407480eb01c6 0x20ea029c11509be 0x118c469483b8096))) (q (q (w 0x118e2c5873514de 0x143c56fc0470429 0x335430483f903de 0x198c5e986250d6a) (w 0x1cbc6bd875912f6 0x177c2c584df07a6 0xe3c27c8965171a 0x118c46d86e30366)) (q (w 0x38c07581d509be 0x2cce3bc81151352 0x20ec287804d15bd 0x16442c687b51077) (w 0x263c432857912ce 0x3a407580e31666 0x14c0ea8b8d1352 0x14e08a877909be)))))))) (q (q (q (q (q (q (q (w 0x10a41688ddd0975 0x1f9c511806b1076 0x1f643d98a551a22 0x38c07584df08a2) (w 0xe8414d81948fcf 0x73c1688dd9073e 0x1d145638df895bf 0x12fc5df4b33834e)) (q (w 0x143c1fc856d1ab2 0x37ec0e6883b13c2 0x256c42b89290c56 0x119c1e487791666) (w 0x1f9c599c3c709be 0x38c07580e90ef2 0x3a42c5880109f2 0x164c2cb859909f6))) (q (q (w 0x2d7626f8053022a 0x1dc17a8ad11025 0x1dbc0a181a115b6 0x24d431585431bae) (w 0xf1c3f384670792 0x25c44c180dd0596 0x25940d380e910c6 0x236c09084f9001a)) (q (w 0x1de426f84fb16ba 0x4542cc85970b26 0x38c3da42f580a6 0x26a45c6883b01d6) (w 0x165c2cc82f503aa 0x4543bc84df00a6 0x27643718df080a7 0x37ac3658647162e)))) (q (q (q (w 0x162c3e1872506f6 0x6cc4b242f581d2 0x2eec17a898f11b6 0x91c3cc84f88367) (w 0x1ec2123c58b09be 0x23d446d88630362 0x6cc2c6824705eb 0x3a407580e31be6)) (q (w 0x6ce2c58bbb1352 0x91e3a2874711d1 0x17e42ed8d2110b5 0x1144688883b039a) (w 0x27f440086cb0c8e 0x3a43bc84df052e 0x91c27c8b33078e 0x38c07580e909be))) (q (q (w 0x165c2cc84fb1262 0x162c26f81b30b26 0x37cc23182f48367 0x13ec074858b1776) (w 0x91e26f811500a6 0x91c2cb85990ef5 0x2e3441d84fb1a22 0x137c02981b303aa)) (q (w 0x2d7a029c1150ef2 0x259a0d9c6e306fa 0x1cdc47442478e92 0x91c47b42f58e72) (w 0x29bc461424785ea 0x73c19c82d885eb 0xd94703842888c7 0x1f8c245848704ea))))) (q (q (q (q (w 0x2b7c2a787f30b36 0x362c6c980f10d42 0x1d643af8d1101d2 0x26a407187530f12) (w 0x1de426f82b11a4a 0x24350477b9c0a 0x1e6626f82b10a9e 0x3c435083190fc5)) (q (w 0x1a823d8c2b114be 0x81407882d3085e 0x121c13a84290f62 0x1fcc158859b0916) (w 0x38c3af8d110f32 0x1bd418e427589be 0x73c16885fb06de 0x26c125431d8562))) (q (q (w 0x1a8418a833b0436 0x11a418e82d301e2 0x16640a384510792 0x362c0cb82750b2e) (w 0x344407484df0562 0x1e1c3a987b70f12 0x38c3ab8771001e 0x1c6444541478ef2)) (q (w 0x51c27c427585de 0x381408a89a90ef6 0x14c26f82b11a4a 0xbac101839e828f) (w 0xb441ff850f0f62 0x164c3eb875f1b26 0x164427c83c90b1a 0x1d646c58d7b1a22)))) (q (q (q (w 0x349470289a901c6 0x23aa18ec4df0562 0xe0c16d42418482 0x9041368973167e) (w 0x198c6d5426d821e 0x23d44bd838305b7 0x2b45dd826d131e 0x297c0e682050406)) (q (w 0xc5418c809b05a6 0x1a8437887e30442 0x34ac28782b101e2 0xf24234846f063a) (w 0x35ec23384f9078e 0x51c2c885930b1a 0x34443ab87590ee2 0x1de44d480e901c6))) (q (q (w 0x34946c58e05022a 0x51e02984df0562 0x21c057820918ed 0x1eb43b584b70496) (w 0x2572101c7790ea6 0x1b7c136c85b0af2 0x80a18cc6fb0e56 0x1dc40ea81f10136)) (q (w 0x65c1e683d30eae 0x80e3bc87530f12 0xc760ea8e0914d5 0xf3418e87eb0405) (w 0x80e26f82b11b16 0x124412580870155 0xc740f88203090e 0x362c1e683d3032e)))))) (q (q (q (q (q (w 0x3a40ea84df0562 0x1eb43c4876b1a22 0x13e43bc80e30ea6 0x11646bd408789be) (w 0x1d7c3ac8d93010e 0x7544f482d301c6 0x38146c58d25028e 0x1de426f80530562)) (q (w 0x198c6cb4053822a 0x109a043c6df0bb6 0x225a055c3fd00d6 0x213a0a3c50f083e) (w 0x1d144b34197824a 0x1d1445942038e6a 0xa6c0c582368497 0xc763a28a2a846f))) (q (q (w 0x25841ec87c90f29 0x143c023804d0852 0x11e000848b090e 0x1ac4b0804d0a1d) (w 0x1f6452a879507fa 0x51a19dc001008e 0x51e06487950f3a 0x217c4418953052d)) (q (w 0x207c4f8887c885f 0x117e39a800d08be 0x117c46889f11191 0x244c287445f8e6a) (w 0xb43bc84df13c2 0x1abc0e589148923 0x124441d81cd1bfe 0x1cd422f8c0b1612)))) (q (q (q (w 0x1c941e384df0df6 0x2d9c4b6842f01c2 0x13e44b68a89001a 0x1242217c58b09be) (w 0xf2419d87d9028e 0x51e3bc84df005a 0x92c56388ad09f2 0x69c45c858b09be)) (q (w 0x10bc2cc85971166 0x1de40a38a5488bf 0x2b1c4644491805a 0x23544678147034e) (w 0x16642cb858b0602 0x12de3a288ce828f 0x10bc699831d028d 0x14c08a8b6708be))) (q (q (w 0x2e2c45241479352 0xc762c9858b1182 0x11a42e5818f1105 0x164418088d50922) (w 0x137c27c858d0b26 0x2d9c18e8a13063a 0x14c08a89a9028e 0x32c436f88b6828f)) (q (w 0x1a8218ec7490df6 0x18742f8442f8e32 0x25f42ed864708bf 0x4445a1449192e6) (w 0x10be15c842f0e4b 0x22d44608087116d 0xb45118d2a8ed7 0x1e2618488f68ef7))))) (q (q (q (q (w 0x25ea3ccc30911d1 0x1eb60f7879d810e 0x7d43d8c04b12c1 0x7d43d8850e8f6b) (w 0x1e463c887570226 0x51a32ac65503cd 0xffa3d8c3951b52 0x1e5c3e287b50f9a)) (q (w 0x111c227843307b2 0x123c0e6876c87b3 0x30143d482190476 0x1a844b082b703e2) (w 0x1d4c3af80f10f1e 0xb41e387790ec6 0x351a219c7370df6 0x384392885b06c6))) (q (q (w 0x1bec39b85790866 0x10ce20f84df07fa 0x1cd43b6cc0b1669 0x1244219888912ba) (w 0x1b3c2c5877907b2 0x153c227802d078e 0x31a459c4433801a 0x123c2fc86af0396)) (q (w 0x774171823b0e26 0xba46028213039a 0x3c435082af056e 0xf1c36780dd0e6e) (w 0x1d4c3c7875f0ec6 0x1bec01687790192 0x28fc2fc4491801a 0xadc1748653180a)))) (q (q (q (w 0x257435085850bb6 0x13d4248895b01e2 0xf1c36781150b16 0x32440ac875f0ec6) (w 0x143c08980c900a6 0x1246016877909be 0x84c0ab81cd1bfd 0x1a8415b82e9180a)) (q (w 0x69c4be80f10bb6 0x564248897312ce 0x44c64887630ebe 0x10cc287810f0192) (w 0x137c227854b0a9e 0x14c08a858b0ef2 0xb41e386cf01ba 0x10ce1e483fe82af))) (q (q (w 0x32c2878d8b17a2 0x1e443e980070222 0x55c2cd87ed0fde 0x14c08a877909be) (w 0x1db440d4157805a 0x7400b802108ca 0x3439b85750aca 0x20cc0d181428923)) (q (w 0x12445ad47138a92 0x1bc38985750aca 0x227420d8c3300ce 0x11c287810f0192) (w 0x55c24184430916 0x141c27a86eb005a 0x3742c5877909be 0x45402981471352))))))) (q (q (q (q (q (q (w 0x55e26f84f90f62 0x250c17981f50ec5 0x1c72248c36b0e4a 0xa54134863d0c72) (w 0x1d643af835f051e 0x200c24881131922 0x1de426f802d0f22 0x13e41b587250b32)) (q (w 0x21a134c9a909be 0x1e3c4b0863d83de 0xf641fe841f0ea6 0x137c3c887ed0b36) (w 0x305a3b6c971131e 0x263c4b8876d0c7a 0x18742fb463d92f6 0x301410981cd0edb))) (q (q (w 0x176c35082b705d2 0x1b4c4c1897b01e2 0x153c3cbc8bf12e2 0x1d8c3af87ed0b36) (w 0x143c06481130f22 0x55c3bc84df0c7a 0x26a401683c704d2 0x18f608a8053028e)) (q (w 0x198c3cb86f10e4d 0x1d8c3af86df0e7e 0x11c28780c912f6 0xb431e84430916) (w 0x162c3bc84df078e 0x55c4c789651352 0x454029814704d2 0x23b20abc4df09f2)))) (q (q (q (w 0x123c04382698612 0x91c3b587890f32 0x7bc0f887a50476 0x1e3c3508961056e) (w 0x1d8c3ac875301e2 0x153c1ec83fd083e 0x1e443f6859b089e 0x23021ecc77909be)) (q (w 0xd8c18c444f8f12 0x162c1ec80e10e4a 0xc662278247005a 0x231a1ecc721114d) (w 0x9a4247c6df0cc6 0x19c037871307b2 0x1a8420d82e912c2 0x166c223854f113a))) (q (q (w 0x1d4c3f680f10f1e 0x32408987910ec6 0x13d418c850f021e 0x162c3bc84df0a0e) (w 0x9a606e844f005a 0x2d5a18cc31d114d 0xc642b285750612 0x30cc033806f0e26)) (q (w 0x43c064889d0836 0x110c24580470a1e 0x13d422782690906 0x3743bc84df0a0e) (w 0x176c22f4047805a 0x22dc4da86cb04d3 0x341bc4319916a 0x8e60068238863b))))) (q (q (q (q (w 0xd221bcc00d1371 0x345524349801a 0xd06006834087b3 0x2cd20d0c00d0341) (w 0x344ff4447801a 0xe1e0068386889f 0x294222fc00d1651 0x3459c454f801a)) (q (w 0x5e00680168b37 0x7214fc00d053d 0x34010401d801a 0x6a600681a88043) (w 0x210a31ec00d103d 0x344354713801a 0x1dae00688728e43 0x308a3c4c00d187d))) (q (q (w 0x346284797801a 0x1ec60068b248f33 0x9523dbc00d17fd 0x3467d4255801a) (w 0x1f160068c868f87 0x32e23e4c00d1a05 0x3468c47cd801a 0x1f9e0068d308fa7)) (q (w 0x2c9a3f5c00d110d 0x8f45bc400d801a 0xadc3c98b950522 0x349441d87b50052) (w 0x1e443e7877b1446 0x1f623dac02d09be 0x10bc00487d50866 0xc643dc87b5000e)))) (q (q (q (w 0x165c1e3877909be 0x26a402385090b32 0x11c27c40098dd6 0x26a40ab86eb09be) (w 0x11e08a8053028e 0x1c41048b7b0521 0x1dca104c7790eb2 0x5241328291047e)) (q (w 0x258417486a10dea 0x1e1c3ac8c370412 0x1de43a9878f001e 0x2bc0af824e8413) (w 0x7c4102809b0f52 0x1a8437a871905da 0x902057c7790ebe 0xba410981cd173a))) (q (q (w 0x662120c6cf055e 0x91404d8165015a 0x86410b85fb03e2 0x1a8405786f50292) (w 0x11b423782090482 0x1ee422884690792 0x1e1c3b183c701ba 0x1de401680c9001e)) (q (w 0x1dc43c580f10632 0x44c64887910ec6 0xb4004850f0192 0x1de426f8d33078e) (w 0x55c02981471352 0x45402385990b2e 0x11e15b8e0a8013 0x1f8c14882410d41)))))) (q (q (q (q (q (w 0x1d8c4b08071008e 0x1de43a9878f0eb2 0x1c414e8218808f 0xc540ee8165031a) (w 0x1a843f18149043e 0x1d8c02381f105d2 0x1d4c3c7800f0f0e 0x143c1e4846f0ef2)) (q (w 0x1d8c3bd80f108a2 0x16342c985911852 0xf1c06e81150012 0x51c01687910f5e) (w 0x3e26f877900a6 0x3c08987b50a1d 0x51c3bc805309be 0x454004858d0b22))) (q (q (w 0x213445b400f8f72 0x1a82023c8a71182 0x1f5c0de87c1174a 0x378c47840718f9e) (w 0x1c41ff83c91b82 0x1c942878d8b03e2 0x1c08880cb182e 0x14c26f8047001e)) (q (w 0x16440a3858b0ef2 0x454004858d0b26 0x137c27d84df09f2 0x63c45d8450801f) (w 0xb43bc8c290ec6 0x172c1cd802880e3 0x143c17984690792 0x1c408981f50676)))) (q (q (q (w 0x14c26f87910f9e 0x16342c881470ef2 0xb4004800f022a 0x6f43fa86a08137) (w 0xffc1e488f0815b 0x143c1b280ad0f9e 0x1c08880cb0e4a 0x51c3bc84df0136)) (q (w 0x242c685930b22 0x2e1a007c00f022a 0x26e4c389750dbe 0x26c26f800f09f1) (w 0x4542c580090b26 0x23d2004c4df09f6 0x2b645f800f8612 0x143a057c11b032d))) (q (q (w 0x464409414987fe 0x65e029876082cb 0x2b600480530159 0x367a0ccca2b1165) (w 0x45426f833b1446 0x21d20dec77900a6 0x7d40384209802e 0x1ea2120c72505e6)) (q (w 0xcec038424f86d2 0x13ec27c846901c2 0x14c26f818f0b96 0x16342c889830ef2) (w 0x240568157022a 0x6f406588f080e3 0xd94287859314aa 0x1c40168c910482))))) (q (q (q (q (w 0x13ec27c89830ef2 0x4542c6859109be 0x51c029800902ae 0x198c66a40cb815a) (w 0x32c1e489350c42 0x143c4bd83f90bb6 0x13ec27c802d1922 0x51c3bc805309be)) (q (w 0x55c2c9898f12e2 0x1c40048115015a 0x1c63d689708013 0xc5a056c77917a1) (w 0x3b400080270056 0x522065c7770f36 0x1ea20a3c0070222 0xbcc0e8802904ce))) (q (q (w 0x7d441d850f056e 0x51c3ac81131a4a 0x16346bd87d90fa2 0x11c45f40298b22) (w 0x165c32e80478612 0x384287848b1b3e 0x1de426f80070222 0x32045ab41478b16)) (q (w 0x91c2b28575034e 0x23d453d88e913ae 0xa42ef858b008e 0x13e41e9877907aa) (w 0x65c00484df14ae 0x34ba023c11500a6 0xadc17981d106e2 0x44c69281f51076)))) (q (q (q (w 0x165c2cc87dd0eb2 0xf4c0148147008e 0x13ec52b84f907aa 0x14c08a84df032e) (w 0x143a023c0090ef2 0x51e3bc8e011b3e 0x5263fb832f1219 0x1a843d182bb1831)) (q (w 0x3b42f0818f0292 0x1ddc0a380071076 0xf541e98d7b0fb2 0x137c27d8a5709f2) (w 0x1644004877900a6 0x11c08a858d0b26 0xf541e98028828f 0x45426f8a5709f2))) (q (q (w 0xa60a380090ef2 0x20620a3c05316cd 0x1f4c0a4c0170042 0x150c0d38a151902) (w 0x1cdc2b285750602 0x14c0cc8a4d1512 0x2426f8a570052 0xa4029896d028e)) (q (w 0x135c25b85d4828f 0x150c6c28237104a 0x1f642c588c9034e 0x165c27c83d30b32) (w 0x295c0a38b670ef2 0xa400484df008e 0x28ac180811500a6 0x31c06541578052))))))))) (q (q (q (q (q (q (q (q (w 0x1dc03e823710ea 0x150c67c81431046 0x22944568121034e 0x1f743ec81571166) (w 0xf4c0a385970b32 0x13ec52b84f901ba 0x1de4029811509be 0x32e01480470012)) (q (w 0x13e41e980290159 0x454245800909be 0x51e0108812815b 0x132425e87d3002e) (w 0x2b42a58cd302af 0x295c49a8543131e 0xa44b2800909be 0x1d6414d86f6815b))) (q (q (w 0x4440898c911872 0x3741ea80ad0a1e 0x137c27d8a5709f2 0x11c004877900a6) (w 0x2b601489650196 0x257439a8c0b088d 0x222405681150b16 0xa44b380531166)) (q (w 0x8400e881a8053 0x1d145634197802e 0x24b20dec937034e 0x69c39b848f158e) (w 0x4542c581bd0b16 0xa40048a57015a 0x3694248402989be 0x243bc83d507a6)))) (q (q (q (w 0x1c9408a85990b2e 0x32c023802906d6 0x26a004c4df09f2 0x244c181150b16) (w 0xc0446b88d48053 0xa431a86390f72 0x2602980091172 0x3492014c3f90a1d)) (q (w 0x121c21240478562 0x11c68840538916 0x8400e8208808f 0x2b61c88cbe8137) (w 0x612065c3910471 0x45608f80a51a36 0x10a023c4df008d 0x740a341bd8112))) (q (q (w 0xccc3d44147802e 0xff42874209865a 0x1b7c1c88c4c846f 0x8de08982368483) (w 0x91e0cd81a710ad 0x9960cd81a31039 0xa462c0856d1ab1 0x213a14ec8570cd2)) (q (w 0x8e215dc0f301fe 0xe1411c42e9829a 0x1aac58143158716 0xcee2b68b56862f) (w 0x1a4c1e9c27d0a9d 0x19342658d5f0e2a 0x16f45ab43ff8d9e 0x74011442f8b6a))))) (q (q (q (q (w 0x37d2219c0170042 0x16f46ac444784ae 0xccc6bb446d8b6a 0x123e2bb801c88df) (w 0x35fa0a4c01d0291 0x8f41d24491879e 0x12f61398660896f 0x13ea005c0f10015)) (q (w 0x366427d40f181ba 0x12443b1800a8993 0xeca005c3cf079a 0x199c30444d78f32) (w 0x8e45428a0c8bc3 0x19762d6890e8bf7 0x243a37bc66d0d1d 0x34b44c647378b6a))) (q (q (w 0x18c62d786308ec3 0x201a3b8c2790309 0x196c30447738232 0x15dc01047778e3a) (w 0x18405447878ace 0x1b5c39e86ee8153 0x166e621859a8f1f 0x231a3c8cced0691)) (q (w 0x17d23cdc66f0dbe 0x1cda3d1c64907ba 0x15542c247378b7a 0x15d404d47af88fe) (w 0xac464c47b58aca 0x5923e0c8d90f73 0x196c3054165823e 0x1f4e0f782f08fa3)))) (q (q (q (w 0xbfa289c5130b89 0x150465747d58716 0x1f8e35382108a83 0x23ca3e8c3f90fa1) (w 0x28406147ed8e8e 0x3a42bc88608fdf 0x15942ba890e8fe7 0x1fde24c890e8feb)) (q (w 0x15d46408565121d 0x1842400c933137e 0x357c39b481f882a 0x210e37d8ae50cc6) (w 0x2002127c365049d 0xbfa400c963034e 0x178411c484d95c6 0xc5417f86bd0586))) (q (q (w 0x91411342c38dce 0x204242fc3110bc3 0x1752435c119023e 0x3a443248738a8a) (w 0xcee2c0833a910f 0x13e2445c1d31b69 0xa4303400b8016 0x189c2a386ee912f)) (q (w 0x2264471489d8db2 0x22ee36188ed113a 0x19cc25184a714c1 0x1bbc09d813f0676) (w 0x22ec475861f1952 0x23b436c82e50e2e 0x26a4074884b0d86 0x12d458f4673861a)))))) (q (q (q (q (q (w 0x188c31489689177 0xc3418388c291e3 0x16f452546738ce6 0x212c19d86d70cd2) (w 0x128c58b490d81d2 0x26a2489c6fb0e52 0x19cc18688f7121a 0x243644c88b48ce7)) (q (w 0xc3448ac30b114d 0x357462e46738ce6 0x19ce3a186729287 0x240a1dbc3b70921) (w 0x1994305449188c6 0x254e1fb843a9207 0x8e24b0c64f0639 0x7e4161496d9606))) (q (q (w 0x8743278386936b 0x275e12c81e69373 0x278610e896113b1 0x1e644f8c6650d21) (w 0x1bf437f890f185a 0x5346c049fd9136 0x101433287990c0e 0x15b41bc890f0766)) (q (w 0x16044fe87150c9e 0x29c443083530362 0xc2445e889b09be 0x27fe00489330012) (w 0x243c2eb86650c0d 0x109c1fc856d0bce 0x1524087814300ce 0x141c27a85c11a5a)))) (q (q (q (w 0x3741e6841b03aa 0x27844c685810362 0x373c074886106a6 0x226c18488bd09be) (w 0x15e44b145e78012 0x3a443085e7141b 0x22f426f89ff1b9e 0x1d822f3c0090612)) (q (w 0x1d8626f88970cc6 0x243c61686650d11 0x1c462b68711112f 0x1c424ffcb030f31) (w 0x29c4388c8610b02 0x284e18488bd09be 0x2c2c62e83f9084d 0x1524087814300ce))) (q (q (w 0x141c27a85c10ec2 0x6c406e83cd0606 0x24cc6e780e910c2 0x2418488bd09be) (w 0x373c0748861141a 0x179c3538a131266 0x2418488bd09be 0x2452b89328bcf)) (q (w 0x179c312876189be 0x1dc4a945e78ce6 0x181c62e84990022 0x15b42c0890f080a) (w 0x242f3897892a7 0x33a22f3c7470ce6 0x17cc1ee8d0f13fa 0x176c36586470be2))))) (q (q (q (q (w 0x25bc4998a0d8c42 0x244bc83090bce 0x18744504a238ce6 0x21842ed86cb0c8e) (w 0x288c20d89a901d2 0xc2445e897909ea 0x19cc00485e712de 0x11e41f845e78e8e)) (q (w 0x187452785f09447 0x28fe2ed86cb0c8e 0x19941bc89ff0d21 0x24cc312864f185a) (w 0x243c1a989791136 0x29c443085810ada 0x1d824ffc67309be 0xd4c38a89ff0836))) (q (q (w 0x1a8c26f8a7110c2 0x22f42f386b30d5a 0x1d8633980090612 0x1ab456a87f910c1) (w 0x25bc18488bd0bce 0x179e33980090ec2 0x179a3b0c1130a19 0x110c6d645e78e8e)) (q (w 0x1fe60758d111a56 0x27fc35986bd12a5 0x27f41a984f50e2a 0x283453888610b02) (w 0x24cc26f83030596 0x25e4509867312f2 0x179c30986731266 0x17c432a85f692a7)))) (q (q (q (w 0x254e3a389528cab 0x1a2a32ac6cb0ca9 0x1ec4331821d12c2 0x27f651f896e92c3) (w 0x19cc27a841b0c32 0x19cc4bc85e712a6 0x27fe03b891a92a7 0x28361f281e50bed)) (q (w 0x22f2509c05f0c19 0x254e33989530612 0x1f5a511c1e51445 0x137c27d85131a22) (w 0x164c51c8993009e 0x185c14b4a4d89be 0x1a4a14bc4df14e2 0x1e641ee87eb097e))) (q (q (w 0x1bf62f985f10dfa 0x176c3238b090ed2 0xa5e30982970d96 0x15d42b28c8108c9) (w 0x69414b88890a86 0x1fae51f88fa852f 0x1fac3bc8a4d052d 0xa5e27a85e712a6)) (q (w 0x117c42c86671421 0xd4c30988450c2e 0x294630b895a9423 0xa5c1d68a711421) (w 0xa5e2f3895309be 0x185c44686cb1555 0xeb630981c50396 0x2c243b486b50df9))))))) (q (q (q (q (q (q (w 0x216a37ec6470d96 0x21ec37e835314e2 0xa5c49688910c26 0xa5e4a985e709be) (w 0x2584508c61712e5 0x184c3f583ad0dfa 0x1a2c32389728fd7 0x258422f86670c2e)) (q (w 0xd0c30983ad0f32 0x19c63388c9294ab 0x1fae27a8a550fd5 0xd0c22f879913e9) (w 0x184c43d86471612 0x1fac4be86fb1122 0xa5e4a985e7052e 0xc243f5c6171169))) (q (q (w 0x1dee246877a93eb 0x17cc2f88a231159 0x1b2c2ed86470dfa 0x184c27a83ad13ea) (w 0x27d614b89530bce 0x191c3cc86670d15 0xd3443487eb08be 0x179c30989f50686)) (q (w 0x22da4fac29712a6 0xa5e14b89f50612 0x17c23d7c7af13b1 0x186c14b49f59446) (w 0xa5e3a389530bce 0x191c6b684730d25 0x3a450f45e78d96 0x2c2435a8a6892a7)))) (q (q (q (w 0x2afa511c6cb0c8e 0x258252ac14d0dfe 0xc7433849618c4a 0x25b2338c45f06a2) (w 0x25b637382ff03f2 0x2ff237ec62b0df9 0x744064aa589aa 0x3372555c021002e)) (q (w 0x199c22f4abf8b5a 0x1da43cc4ad18d16 0x240e202890295ab 0x2b6e2b2857516ad) (w 0x27c252ec3dd14b9 0x185c00449f1897e 0x2b7e14b867311e6 0x184c26f8d6111d9))) (q (q (w 0x1b2c33988f30012 0xa5c56f88eb0c8e 0x19ce1e38d32852f 0x225a55bc5db156d) (w 0x199460f48978ada 0x2844e14adf8b02 0xab403f843b07ee 0x1a44481840504ee)) (q (w 0x2b7c2b68c2d121e 0x16041ca84f50c9e 0x32ec4308581112e 0xfde44e8801052e) (w 0xfdc44e88431319 0x198c3328b5a87ef 0x270e1c48238912f 0x70410e8a450c9e))))) (q (q (q (q (w 0x13ec3fc8a388383 0x137c2c9876106d6 0x24dc3fccd2d0222 0x26fc18388c90382) (w 0x21f447c88ad1982 0xa5c1fb8933125e 0x188c312893287ef 0x1a2a47cc3f710fb)) (q (w 0x26d24dfc64f04a6 0x21841a4835b0242 0x26d644d82971976 0x236256fc2a315e1) (w 0x20044dac9b514a6 0x22f40ea8843131a 0x2bc6195887d113a 0x23e4578889d12dd))) (q (q (w 0xc1c52988c891f3 0x24ac0ea83f70656 0x21f447c8933115a 0x8e437f896c87ef) (w 0xc5416181f905ee 0x32ec430889b0242 0x1d144b18735131a 0x171a161c743052e)) (q (w 0xaa441e82f78322 0x308425f86650d1a 0x32ec43085930c9e 0xb0c43e8933052e) (w 0x1d144b18735131a 0x27fa161c74310fa 0xb0c18748f980fa 0xfdc3a18297072a)))) (q (q (q (w 0xb0c19589b48587 0x25bc4b1898d03aa 0x1d0c3a28735117a 0x210a161c87d07ee) (w 0x199417343f78e6a 0xa5c65d871085cf 0x24cc40086c3131a 0x1a2a388c87d0d86)) (q (w 0x1c2c388484384ee 0xb0c361893307ee 0x151c49642c390fa 0x1b0c4be8a4107ef) (w 0x1c2c316892c8e17 0x1fe4469470b8586 0x1c4614b800512ea 0x1c4427d80e904d9))) (q (q (w 0x1c2c16184df060e 0x1f12136c2c3116e 0x1c2e1a4835b0cd6 0x210a388c66d0d11) (w 0x32043da47f98506 0x1cdc5374843834e 0x1fce3f989a890fb 0x9b6161826d12f1)) (q (w 0x10d4161c2510d25 0x176c6518db90be6 0x328c6608a4f0c52 0x17ca21ac6290bb6) (w 0x1abc5848db904b2 0x1d0c32386cb0d5a 0x31a41a4496d8c52 0x191c36586fb13b2)))))) (q (q (q (q (q (w 0x191c21a83f692eb 0x1d0c4b686ef09ea 0xfde13686290d96 0x30b46dc82c30be5) (w 0x1b2c38a856d0d6a 0xbfa161c62b0c8e 0x1abc35e83150242 0xd6c1a48db90ff2)) (q (w 0x17ca3fcc8610586 0x1fe24dacdb904a2 0x191c36589a901d2 0x24cc31588bd1136) (w 0x243a3fcc26d07ee 0x16042b68c2d0e22 0x226c32382c30692 0x336443042c38c56))) (q (q (w 0xa5c3fc88d90586 0xfdc45e893304da 0x8e418a83288587 0xa8c15481690d7a) (w 0x1fc06180bd136a 0x6240c8883d0142 0x1c242c085c7121e 0x1d144b1862b1136)) (q (w 0x1b2c323856d185a 0x1a340a78c2c8653 0x9dc140828313c6 0x1af418a812105fe) (w 0xd6c1a48db90d5e 0x226c32386cb0652 0x32ec43085930c56 0x258c14b8735131a)))) (q (q (q (w 0x9dc34643298e8a 0x1c460f787d08e13 0x24cc1618329061d 0xa5c1ca826d07ee) (w 0x22340e0897284db 0x70626f8a570e86 0x25a2065c3890195 0x21620e0c1c11132)) (q (w 0xb0e44689730f22 0xb0a194c6191b75 0xcac19489730dae 0x7060e089a901d2) (w 0x15b454b84830015 0x164c158876112d6 0x32ec42c858109be 0x234414b8d2d0222))) (q (q (w 0x24340e080051132 0x9b2005c26d060e 0x33044b441c19132 0x7044ad854511e2) (w 0x2e00587430d86 0x2c2435a8a4f1525 0x18a432387430d86 0x20dc04f8cc88383)) (q (w 0x25f42c985c70322 0x216c1a4816f12ea 0xa5c26f889114e2 0x18a43778141027e) (w 0x106c0e087430d86 0x15144ae41c189ea 0x1bbc32384350382 0x1d0c4b686c30c52))))) (q (q (q (q (w 0xc540c241c189ea 0x10d40e088b68587 0x9b427a800b0c8e 0x179a005c7430d86) (w 0x26d412c804119ee 0x176c6dc85f10be6 0x70632386cb0c3a 0x25e2194c1210285)) (q (w 0x106c44c896f0382 0x706136800b09ea 0x13d430e85db1141 0x25e432386cb0836) (w 0x1cd44c68cbb10c2 0x25bc14b89630382 0x1fcc005826d1132 0x3282005c00b117a))) (q (q (w 0x130405e41c18c3a 0xfde3af820884db 0xb4a21ac46d14dd 0x16d40cb446d9116) (w 0x1e4615989ee8bcf 0x1f523e8c31f06b9 0xfc432a47d583f2 0x50c01e85f68fe7)) (q (w 0x1f523fcc07d07ca 0x1ac10b47d58dce 0x23c6039891a9143 0x29c0518289103d) (w 0x24362d88bf48147 0x1e8a4bac52715b9 0x189448147a38c56 0x27fe3628ac29207)))) (q (q (q (w 0x2d2a527c5bd15dd 0x1d2c2a04ac38e7e 0x28363698a0c8a83 0x3022552c7451549) (w 0x18941734add8dce 0x1c4e2dd871285cf 0x30a2121c2431701 0x1de46bc4aef8ef2)) (q (w 0x2c7e1dc8d2a95e3 0x1c2a2fdc3d90bf5 0xcfc21a470b8e6a 0x2c9630b8212886b) (w 0x28a08ac0190229 0xaa46a840a38502 0xd3e1c1834e964f 0x210a594c36f17c9))) (q (q (w 0x2ed454e48438a86 0x45622e8114953b 0xd3a593c4c7164d 0xc2c005434f8e82) (w 0x2cd61c487209667 0xe4637d888d0722 0x181a59cc1a71901 0x1ae417f4b3f892a)) (q (w 0x168c32e4b438d5a 0x2d2e65d88608cbb 0xab24e7c62b139d 0x10144f882571646) (w 0x2c8e03b843e855b 0x18742ed89f50381 0x8724fac6470d9e 0x1cd437d8a45166a)))))))) (q (q (q (q (q (q (w 0x2d76022891a948b 0x1a225afc14f0301 0x2a0c4f843d387a6 0x17645b3c6251206) (w 0x445b3801696f7 0x2e1e0c785ea9703 0x56457883d509f1 0x26a400582cb09be)) (q (w 0x25bc2c989930226 0xc0446c82971696 0x2ccc4b1898d0016 0x191c3158ab687ab) (w 0x17c25a5c6cf12f2 0x25e430e85db19ee 0x1b3c27a86471696 0x32ec578802510c2))) (q (q (w 0x264c4d481130596 0xa5c180859311b2 0x258c4c6800b07aa 0x29144bc43d59666) (w 0x2ccc1ea800b1136 0x9e42aa872c87ab 0x18ac1ff868b0b0a 0x153c33587db0c8e)) (q (w 0xffe39a86fb1612 0x9b23edc0790285 0x3a4424426d8142 0x214407488ac9697) (w 0x221e44388c0972b 0x2e7645b80e910b5 0x2e9645a80e910b1 0x2004599889912dd)))) (q (q (q (w 0x226659983d50b82 0x2bf23b8c77114c1 0x69c2ba87f50cba 0xf543a288988cbb) (w 0x2c4fa89789133 0x200420d889909ea 0x1d1459983d50b82 0x1d0c48f400b87aa)) (q (w 0x302c1c3821c87ab 0x182435387149003 0xe1c17c864f137e 0x1bec39a821d0cc6) (w 0x2e9427d42f98dce 0x137c5268a510af2 0x243f5861b0ef2 0xbe450886170016))) (q (q (w 0x21ec1d686130602 0x291217cc00b0012 0xc3c004887b075a 0xa5c1ca86eb05f2) (w 0x1c4439148998016 0x26fe2c98a39030e 0x29443a28b7b1575 0x137c468836b137e)) (q (w 0x2447d887b0c26 0x284430b800b052e 0x2c00482f91132 0x191c3658ab685f3) (w 0x2c004861305f2 0x10b423883f09133 0x137c5ce84fa885b 0x1bec39a8b090e16))))) (q (q (q (q (w 0x2444c82f9075a 0x3312385c3010016 0x15e43448b9d140e 0x25743a284d50a86) (w 0x184c28388b7149a 0x24583841b0ef2 0x13c26449f58016 0x25f2264ca391326)) (q (w 0x191c180870b13ea 0x1a22385c89905f2 0x2c2426a854f0cd6 0x191c37d873507fe) (w 0x13e43bd89a887ff 0xdac08882a50e46 0x28e40278bb511a6 0x137c14b85930a1a))) (q (q (w 0xf4c511477b8ef2 0x25743a284d5154a 0xc3c1ff897d0ef6 0x191c44c8b070e16) (w 0x1bac26f84f505f2 0xeb414b83950c26 0x36e2005c00b0012 0x9662ed81c104b2)) (q (w 0x196c17f83630e45 0x43c306860b0d7a 0x1b9c51c850d07f2 0x198c58c42978b26) (w 0xbe60e381cb1146 0x7401080170789 0xffe29d86ee87a7 0x2a02385c98112dd)))) (q (q (q (w 0x203c481860d0e86 0x6c0e381cb1136 0x1dee312801f002a 0x76416c81db11fd) (w 0x22662bf885083b3 0x2a4a47fc04903ed 0xffe1f083ff0e1a 0x203a4d4c6670d21)) (q (w 0x5400d88450afe 0x162c2e349f5803e 0x36c2508c6fb15ca 0xa3c6034a239076) (w 0x2a0639a8966949b 0x2c7a415c6171055 0xad44d2850f0916 0x2840c24ab78d3e))) (q (q (w 0x31e258cc5ad1577 0x28ca58fc5650aea 0x30a599c5db0c42 0x2dee0508185092e) (w 0x2e762b4857b121d 0x5225d2c2790471 0x10ca5d4c5690af6 0x15fc219c5690af6)) (q (w 0x182c4ce8ab2977f 0xe0438d83630cb6 0x1b9c2c982970d2e 0x15c42bc8852852f) (w 0xdb41cc81d8933b 0xcbc19b87a89567 0x1394379855297a3 0xce43d445538b2e)))))) (q (q (q (q (q (w 0xf444fb47a98662 0x34e20edc1db111e 0xe0c48947118e22 0x2fd62628c7893ef) (w 0x12de19984b705b1 0x125c14582e90305 0x19c44f042e98932 0x164c1c089be93c3)) (q (w 0xbc40288510937f 0x1bc43bb4bfd8226 0x8623bbc6ad0d6a 0x841df4bff8536) (w 0xfb41f38465003a 0xee41dd850a980f 0x26642468bde8773 0x363a4ccc5111a72))) (q (q (w 0x9cc1c04bdf8eae 0x26664cc8d390a1a 0xf52604c1cf0005 0x301229bc6c30a6e) (w 0x307e1d283a106ce 0xb9400282b11811 0x308e2bd809a9813 0x1cd457285b50b7a)) (q (w 0x15a46114c258df6 0x139470189989847 0xd7a4ccc7790b2e 0x1dd407783351796) (w 0xdac15887790ea6 0x1dd40774bcb94da 0x31f2077c7790ea6 0x139c286475389ce)))) (q (q (q (w 0x297a614c0ef1c02 0x213a1b8c37103e2 0x2f2619c0f7020e 0x9ac3d54c37813a) (w 0x305c392875304ea 0x21fc44584e70222 0x27a450f82450562 0x358a122c2b116b2)) (q (w 0xf2c4cc8d731076 0xb6434f82b5005a 0x1de40ea8dc51156 0x36c455b42758c36) (w 0x1a7c15a802d1076 0x3714455827505b2 0x256c52884e783aa 0x2cfc346499992be))) (q (q (w 0x176c323861d136a 0x356419a86651332 0x15fc2b4857b10ae 0x266637382e50d9a) (w 0x26664cc830311d1 0x2f2a55bc57f10ad 0xac450f82d30056 0x37c072875e967f)) (q (w 0xcc43d482451797 0x2d644af857f10ae 0x70260bc3710562 0x37140e6895b0c8e) (w 0x233c1588c1705a6 0x258c36687791332 0x305e2b889671333 0x305e60b85711165))))) (q (q (w 0x1b3460b853f07a9 0x30e619a899c982f 0x185c2734c3f8016 0x10455283f089cf) (w 0x7042f889b50aea 0x24f436585db0c3a 0xb9461f84e7136e 0x2514457893b1282)) (w 0x30fe0058c171292 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614035677211269650723988750433665028),(2,1491011),(4,66527433515093),(5,16979255381),(6,77078356160925530878091426),(7,16912916544),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(20,109407246106646),(23,515044718053547161499015979150),(35,123615875171906914477318165),(41,468426593351049284),(56,140204644794407),(61,65289853509024612403519621),(65,70126220906298579530875015),(66,671072082297528349),(67,140203236565158),(77,981897982156111924),(81,74357461319992925010387087),(84,999908529421893767),(85,468422194901843975),(86,140754602934447),(87,1008906931979452512),(90,67103352923392055109140628),(101,140200551743650),(103,90713400713236),(107,77380661366800326631866544),(108,116010960257179),(119,3099179116718851145732),(120,9999917138),(124,118209647976595),(125,117110270566547),(138,999912927468421255),(139,10256777048639016419346),(154,7969961830873688367239),(162,4381525419301992269962623283429508),(163,138553096519884),(164,981897982156128310),(168,66196437058138960729112723),(171,1135030815786934473),(176,9002984002601856114836),(177,70125667499474967975755911),(178,16912670852),(195,572008833883758630),(201,9335115478367811158180),(203,126458468614348),(204,123151745204276),(208,8301953676907440742550),(212,76473118285205137123459217),(217,1148557008100139191),(221,114905475432480),(222,59243416400319521383055493),(223,15302434965),(224,1099008066954502308),(225,1121518367436087446),(236,2150185501824687082370019671310342),(237,3837377671029682503685),(238,10773348927599370608644),(243,98967590576260),(244,125356406571173),(245,125355869642884),(246,125356406513796),(251,1324087980348203014),(253,74357498236005667501957255),(254,100067236438150),(255,8486475169637701370023),(256,126455515504774),(257,141304223744096),(260,14905446628856040955950),(264,140204444541154),(270,140204712976574),(274,617050328923709508),(275,32038895677780574146494492),(278,46733606690845),(281,119989023840511190087385094),(283,391858252457369607),(284,102266259734690),(288,1148555359436914863),(289,490934144717955118),(290,314468809722737115787904327700),(291,10805313564),(293,1157564204535513140),(294,13429698115552238018580),(295,14905446628856175190060),(298,1031448024156020871),(299,1153052362061512877),(300,73753182904657293077881012),(304,76471494859125663271723153),(306,10804756496),(308,1099008066954502340),(310,7637857358011517993096),(314,2576165633193530059811692743147573),(317,68009752131199995640807559),(322,67102983767830900373586054),(328,1139533864852758624),(331,70126220757660545743331415),(332,144294679032498808326202026140991415001134),(334,9408979019704268750876),(335,869296994543485073),(338,69825498669118),(342,42540123653076978916273149025287930030),(349,1008892638194090080),(350,534850247008262334054359171206),(353,67102135271651103980306574),(356,35738288914449),(358,2398315448403260342293),(359,139653614968958),(365,1153061709118496958),(371,1108012517094449353),(372,34730280319139297086324912641604296846),(378,77380661434346623453364278),(379,53332622712849),(380,127558852305022),(382,1148544913472413897),(393,33539064520742),(394,105015642783906),(395,9224475523229704216733),(396,1139518469944672308),(397,8523368657784919367830),(398,1148524020670759074),(403,118211795779765),(404,972878135564599432),(413,1139523968308584512),(414,32038784983802034472189980),(415,140204712927415),(416,869298643609600157),(420,1139514621251829917),(421,1153058410315186389),(423,9408947485158948487325),(431,292768063861006357),(440,69822679785519),(444,106115691282594),(445,106115690905654),(448,69825297276990),(451,1148522920622260386),(454,9408852906269715611798),(456,77380661434349921922097252),(470,139099160649833),(471,752170963067977783),(472,9445881507353758081184),(474,436884902144081949),(475,262470492295739760873408970758),(476,6308945987),(478,125908377215123),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(489,124809201172684),(490,1139547611298848984),(491,25390246441303524251942918),(492,851279847053607069),(493,11953940565911115702276),(495,7969916788280344584325),(503,9408979023552627589310),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,2150098845719558045365482201071620),(511,5132066198221377699004241644527817),(512,1468220762757849094),(515,534852968751761597485359964296),(520,14160666644),(522,963883583378350214),(523,1035941177416278150),(524,1035945575865442438),(526,53332622811205),(534,954878033323925636),(535,1148540514217754688),(537,1139527817538797596),(538,9445881522746182525024),(546,70126220906302428560302216),(547,633902377916810261919564226624),(549,140204712976577),(550,9408884439714182586569),(551,105015844151461),(552,15053020595190753755202),(554,923326993851793540),(556,55531042127949),(557,932334193106534532),(559,1139516821281816738),(560,986377388634980484),(561,29140078272532),(562,119860593524899),(566,21103644531929747772447330885118869510),(567,454899300049502253),(583,1013429776751501447),(584,262463237818372264576107577350),(603,292763115857379348),(604,69825297096763),(606,201218077605951),(612,314466089897991990341588664373),(619,77378373754336014845100192),(627,314473343895694587378484559925),(641,127008023060627),(649,98531033390328776623718406),(651,999917878962077846),(654,1013428127551529110),(660,9445746397715669524640),(666,1031448024021803144),(667,1139547610426384597),(672,1121520017173192864),(678,52232909922324),(679,1139514621721690274),(680,135255031472338),(681,69825095983130),(688,8191327264454791561351),(717,9445881518899099697314),(718,311992929939422362203222278210),(735,7748456756011550802067),(748,127008694149255),(750,15436906723),(752,32038895677780574146437148),(755,1148544363783635148),(757,571992890830938144),(758,118209647952019),(759,4949484888639168088682494141178004),(762,1062977070777794724),(765,9408654724793481052317),(767,1076488417469587590),(768,9445795942258902958247),(773,1071984270166769830),(775,9408879921819226218658),(792,140203706294462),(793,58830852235332),(797,140204712976567),(798,9408979010355669147810),(799,69826371149886),(800,53330676531217),(802,58035007166108946034851892),(810,76473118411324069168709764),(812,1135037413527748780),(814,9445872512799558271096),(815,201219084509230),(816,201218077605934),(824,9408979015304142626978),(825,13221158997),(827,1144045712428351662),(868,16712114228),(878,1153045214564909201),(891,9445795929614452129967),(892,140203236565190),(894,77380587539272392754299042),(899,139654890217658),(900,8781713156155114905767),(901,74961813071872313356689428),(904,574473998380395573308752715798),(905,1148557007630278818),(912,77380587633839737786450082),(914,47832917008403),(918,1153061708313116862),(919,1135032463845400645),(921,1148557009912447198),(923,1148554259388268664),(934,1121527164670107874),(937,51682885427219),(938,16712114213),(939,1769950938648330244),(940,1787965337157812228),(941,46732801245204),(942,1751958533056086060),(943,1823994134176776196),(944,423386199232012295),(945,1842008532686258180),(946,7748447747163028619411),(947,3837377684225969987616),(948,1153060608197230779),(949,65894390187780076672786567),(950,9003051565393433362596),(951,125909182521477),(952,628940642424331268322118254734),(953,1026903737162039396),(955,9261310487120478986302),(956,67),(957,76473634929151586180464724),(958,454910296507981844),(959,212945636320753039272520499204),(960,1153060608666992819),(961,3350807),(962,126455515504783),(963,123708883837075),(964,4949472509843348838667799039115412),(967,9408961008055076266200),(968,2150158270771006118239079124811820),(969,3252517),(971,9408947485158948569250),(972,106115355779234),(973,9408979015306290381007),(974,140204645851302),(975,3350823),(976,1769972931565568044),(977,125907840344228),(978,1783483730447679532),(979,14352044320389790793794),(980,14905446626656480772125),(981,1842030525603495980),(982,140204645851175),(983,5192928284428424283132886750036124),(984,1148544911525945506),(985,14499618272979467206722),(986,1139534414608760884),(987,65894390187793823386845316),(988,571992890495377430),(989,32038895677780574347837468),(992,74960116002972966844801046),(993,9187519004480523280566),(994,77380661434355418943291554),(995,3252549),(996,9187519006129790722230),(997,16912932928),(998,9408654726442077364369),(1000,7084410015749225414812),(1001,91812912316438),(1002,1040432131183337622),(1004,14942340130748496445506),(1005,7969714098256210960517),(1006,14610298737421724516418),(1007,9408879931166014644374),(1008,66527232024629),(1009,140204444655847),(1010,262470492148165809933201719312),(1011,1013429776952729733),(1012,3318097),(1013,1026919679208005684),(1014,1157564209099112512),(1015,7674777876553801015432),(1016,633902378470284644474674446456),(1017,5132024103121443089840329350086788),(1018,1139547060267761784),(1019,9150661540731674001528),(1020,4949482416688578074037550645952645),(1022,80273342496875),(1024,9408979015303471472802),(1027,1026900988382969956),(1030,900800198816596040),(1031,954843394345042004),(1032,864771401797632064),(1033,138548264091780),(1034,1143994578694602878),(1035,963850593599782998),(1036,819735405523927094),(1037,126453636186244),(1039,4990062091780815740251610734182534),(1040,657604719426961424),(1044,1108005919353659542),(1045,544994935318159380),(1053,468422195505561607),(1057,9445872500153563643956),(1062,609128766018704253260907282575),(1063,1008886589873487968),(1071,32038895686789422668619804),(1075,9261305965378909757502),(1077,105563250786368),(1079,9298167933275330412680),(1081,9445854485756463677600),(1082,810728206269186100),(1084,3837377668281373466660),(1085,126459139006569),(1086,77380661434360917910806648),(1087,55529028624404),(1089,76471273520688934074892316),(1091,9371756723147742289941),(1093,2576128482901506738140630264987654),(1095,454892702778163205),(1097,116561655931045),(1099,1076487319165960318),(1100,1139527817135456284),(1102,1153058410180960457),(1104,468414496642482183),(1109,468429891147628597),(1117,468427692459982865),(1122,9076622340864584368191),(1123,9408979023553500029150),(1131,572024230267854903),(1135,32038674285319895036256262),(1136,1134992872366907445),(1144,9150242665829321703544),(1148,1117003218305491064),(1149,125357748330601),(1151,1324087980348203017),(1153,127007486189734),(1155,8449581680390435315848),(1157,9445872504002324045969),(1158,1148538315932745878),(1159,1117012568181407864),(1160,9076798003793396162710),(1161,9445881522749001294014),(1162,136902083084340),(1163,9445804950009323200717),(1165,1116972980930379896),(1167,1153058410180960472),(1169,17282012711237326575327518455906025508),(1176,16911958070),(1185,4990064567963310287404148496711814),(1193,382838957366747165),(1200,77380661434351571860725922),(1206,1139547611500159156),(1210,122060220833975),(1211,292763115253374996),(1216,454899300049330196),(1218,16913014838),(1220,40546078736255367981918653396590559296),(1224,1139547059461750812),(1225,51682885672982),(1226,4095528504721639063558),(1227,6383316631413488566420),(1228,42041865976275675949715836595490971701),(1229,9408812373322977894598),(1230,139103321096220),(1231,1153061708313116883),(1232,67624126308374),(1233,9371972920119111884869),(1234,51682885394454),(1235,34088551882774),(1236,9445777927860393476271),(1237,1139536614974324900),(1238,140202229817554),(1239,6936791011218812985484),(1240,10134519894),(1241,959382182841196677),(1242,73753182904656193364852913),(1243,130306355789908),(1244,9408979018605227597986),(1245,8006697641899207491636),(1246,119305065365576),(1247,70126220505421030774784055),(1248,51682885673030),(1249,1148522920018280610),(1250,9445854497302006997205),(1251,9445804952206936891567),(1252,119303454752840),(1253,119303454769224),(1254,468429892288585764),(1255,9335151505515361149124),(1256,76473561146694288361038025),(1257,977386677893398592),(1258,69826371108947),(1259,103915929772164),(1260,9445881522748867313852),(1261,999917878962102407),(1262,572024229194113079),(1263,9408852905719019782279),(1264,77380661434358720699572386),(1265,855770251199168654),(1266,81919253839900),(1267,999885439275024526),(1268,30240126828564),(1269,139104663568468),(1270,1143996227424780340),(1271,262470492037476332793191841836),(1272,9445777927860326572208),(1273,7933005284632488460420),(1274,139099160346652),(1275,9445881522749001294017),(1276,972863841108033671),(1277,8560262140434176327816),(1278,76473708716133930815651940),(1279,1153058409308528856),(1280,572010484829126688),(1281,125909316567092),(1282,88521222914112),(1283,108307734503444),(1284,1013428677844263047),(1285,1013428677844189334),(1286,8560320698774204096645),(1287,9445872507302470000848),(1288,9445881522747993759776),(1289,74357498236005667501695111),(1290,1153061707440652496),(1291,4685909891719199383574),(1292,292763116192899092),(1293,292764215905853460),(1294,55531042054197),(1295,32989040254996),(1296,9076897086833690296498),(1297,257517825333444957624565121028),(1298,999917327528231054),(1299,9408947493956988068030),(1300,136903425425460),(1301,123157449801782),(1302,571992890495352870),(1303,9371954918370892693659),(1304,628941247698974383220416757902),(1305,8560320698775009566884),(1306,8560262140434176311432),(1307,45633759518740),(1308,572010484829143110),(1309,1139547610493419735),(1310,33551602609416438540681262),(1311,1139537714687410376),(1312,1148554810553598168),(1313,572008834085085206),(1314,1148557008704020642),(1315,292763116058705949),(1316,436900845800923153),(1317,9445881522749001547998),(1318,69823350824992),(1319,1148531716178313370),(1320,1026943868463816800),(1321,32989040255012),(1322,9334908288592877379741),(1323,55531042127945),(1324,572010484829167686),(1325,53331683188753),(1326,76473561146694288360972489),(1327,34088551882790),(1328,628940642424331266672850813070),(1329,9999917124),(1330,486445941139349572),(1331,1040449725517078678),(1332,73753182904656193364074578),(1333,468429890140897318),(1334,571992890495377446),(1335,1153061709319749815),(1336,46734747541533),(1337,9445602264933595480221),(1338,69822679752751),(1339,454917443333685301),(1340,9445881521099734106327),(1341,8412616123095850721344),(1342,77380034150470326601253037),(1343,2398355985748178935845),(1344,1157564207488548960),(1345,100067437764742),(1346,1148555905367113890),(1347,9445804950007846592688),(1348,139650124464182),(1349,77380624464302782478155950),(1350,9003074085041039106244),(1351,454903698095915016),(1352,14026547232),(1353,9187541525778134745284),(1354,55531042054164),(1355,1026940575633997924),(1356,3837377677628094857224),(1357,8412616116498780954676),(1358,4686022485559046840364),(1359,8412616117598292582454),(1360,97311141642272),(1361,53331213156369),(1362,1139536614907257008),(1363,1157562008733728868),(1364,17249017982),(1365,981897982156275784),(1366,77078356151936474907336882),(1367,9002857884215941685285),(1368,69825297104947),(1369,21103644618587364169443817899631476742),(1370,631424986976067851716553605270),(1371,1139533865322020892),(1372,1148553160883396798),(1373,8191286718314249896081),(1374,9002984003701568995476),(1375,77379554463060768196919446),(1376,9445881522749001547966),(1377,140202833797265),(1378,30240126844950),(1379,1153045214564786336),(1380,69825498636320),(1381,9408812373322977427551),(1382,7674624745369370738828),(1383,999903581619470359),(1384,5192923327529889717900547305373858),(1385,1148553160883421371),(1386,77380587539267994372153506),(1387,7674566190327676371077),(1388,141303956013140),(1389,1139534414608859200),(1390,1044962122311065775),(1391,936844940499099784),(1392,35738154696721),(1393,113260906021007),(1394,1153061709118496990),(1395,53332622712861),(1396,7047444454062500708488),(1397,1153052362061488304),(1398,7674638247921580048417),(1399,1918587496001439842308),(1400,1918587497101152796676),(1401,1121523316177813670),(1402,74357239914028594649227462),(1403,9445881521099733999806),(1404,99516271738908),(1405,972865490375475223),(1406,9445746397715736682656),(1407,9445746394417134698656),(1408,9445746394417134690464),(1409,9224227824150620029085),(1410,7969930299079226622021),(1411,126457259958377),(1412,1153060609606852796),(1413,9076843046387410083975),(1414,972894631594852533),(1415,9445881518900173889726),(1416,9408947490108965699750),(1417,69825498636355),(1418,8781690634858913120422),(1419,9445881522749001416894),(1420,8301967182756507205777),(1421,9408852906269715513494),(1422,1040457422433992870),(1423,1139534415011627092),(1424,68916188101871350077071460),(1425,8560262142083443769479),(1426,544991083470569508),(1427,76473118312215738227761288),(1428,69826370822199),(1429,292763114984939537),(1430,9076870068535266418886),(1431,609136323133309965396133789758),(1432,73752444949314401467441285),(1433,1040457422299799716),(1434,633902378470293639577623445666),(1435,9261364533069014925476),(1436,1153045214162182345),(1437,15302172813),(1438,968371786755506323),(1439,314462159819045472837057003526),(1440,8523368653936024666308),(1441,1130507972356915350),(1442,69825498669088),(1443,140204712845502),(1444,1153061709319692478),(1445,6715317451105015078933),(1446,7674777876553801015436),(1447,140204712845505),(1448,16912916534),(1449,74961370777932934717407352),(1450,76473708644076886601162872),(1451,981897982156210240),(1452,47832447205383),(1453,1144034165945630846),(1454,1116972980796063751),(1455,8191340761509778399382),(1456,1148524020469465248),(1457,1040457422434017446),(1458,1134987380178149508),(1459,9445773411066156859526),(1460,972895730905170070),(1461,1117010915222388856),(1462,69827176046639),(1463,1153061706366836926),(1464,9408979022453853921468),(1465,972895731106496695),(1466,4021795574921199894572),(1467,4021795576570601553969),(1468,32038895664264827462058000),(1469,62568921720526574835605640),(1470,279253416822579237),(1471,1040453574143418569),(1472,77379775832995203437215877),(1473,9076798001594171465878),(1474,1148557009711120606),(1475,4685909879624235933725),(1476,1144032512986611838),(1477,140204712902839),(1478,58830852235300),(1479,1148557008100319422),(1480,13503588686183512129582),(1481,13503588661993182552110),(1482,7379508363184359145493),(1483,247725470584791078),(1484,954862087519248519),(1485,1153061709252640958),(1486,1139547059462455416),(1487,32040260844939413081341956),(1488,9445701345220747591734),(1489,138553432137854),(1490,860289795288826018),(1491,9445881511203122577584),(1492,1139527817539010614),(1493,141299458506806),(1494,17247526976),(1495,9076766462650871070886),(1496,968378385771675814),(1497,9445881510651621875888),(1498,8523702366),(1499,69825297104955),(1500,69825297129531),(1501,17248010304),(1502,1153061707843354814),(1503,139102516789276),(1504,1135017616814973060),(1505,1148544913740849353),(1506,1022376496021151780),(1507,103908211408928),(1508,572024229194244175),(1509,14942159966419147726854),(1510,108312969494662),(1511,57177154953221),(1512,14905446628856040898589),(1513,1148555359436914878),(1514,1040449725718405270),(1515,7969961829224622252167),(1516,105011884277854),(1517,468429892288651341),(1518,869294795519344656),(1519,257511477439793238003758972932),(1520,9445804952206936744081),(1521,1144020420103487504),(1522,69826370846779),(1523,5111771402567281864138860839272596),(1524,1148518522240155798),(1525,9445881522748866920621),(1526,9445872513900344737965),(1527,7563903741933061734533),(1528,9445795929612170174575),(1529,62870636594536925292011662),(1530,68010121088617062100770900),(1531,127008023109777),(1532,8191075030989150470285),(1533,117107652263952),(1534,423386197420032007),(1535,468410097790492680),(1536,722988418703555089213396664324),(1537,4095654608808867905580),(1538,1819512527936503857),(1539,1031444175731146949),(1540,2150150837085366486082543669100548),(1541,140204712566957),(1542,981902380337037398),(1543,67103426624814250410000526),(1544,53331481927712),(1545,35737819275296),(1546,9408947493957323702462),(1547,76776124638478873618284631),(1548,292768064599228445),(1549,21103644601263457654040081686669410348),(1550,6107603012),(1551,14905541226988472598560),(1552,1139547058992291960),(1553,1139527817538994228),(1554,9408979015305484730420),(1555,1153027620231151761),(1556,232759024621524324023240015876),(1557,8523368657784785150088),(1558,1117012568382709880),(1559,125357748953220),(1560,604183655912936430039030988932),(1561,1008923424519667808),(1562,9445746397715736690881),(1563,7674566190327542120583),(1564,9335065857397042421813),(1565,4949442797771027061301771655233544),(1566,53331682893841),(1567,5152358511949326726228457726599233),(1568,140204444541150),(1570,122408425186410819356295234),(1571,436900846203641888),(1572,9224227824150620029075),(1573,1004420928095387712),(1575,77078245480477032680317118),(1577,292768064666525749),(1578,968391031363379333),(1579,8523395679932774949014),(1580,9076770979996205965513),(1581,42041825443638678169279933591151755396),(1582,74357498236005667501949062),(1583,13429698115552707969092),(1584,15089914069593136472110),(1585,77379554490087314904318097),(1586,8191327264457543311495),(1587,69823657410009289765077124),(1589,76473561133181838197891236),(1590,73752334196780272759226532),(1591,8560262142083443261511),(1592,3837359659931050475552),(1593,569517405508739995735025655944),(1594,423386197419933718),(1596,981901280825409620),(1597,7674638256168252850309),(1599,4219246330294658346999938901147780),(1600,9445746394416597770400),(1601,7674566192526900969608),(1602,9187451443338951557268),(1604,17114521813),(1605,40878426359450087458638502489129926804),(1606,1044961021390258340),(1607,9076798002144061571255),(1610,7785431311700773118084),(1611,4990042280206309504225034221305990),(1612,571992890495352854),(1613,9408852905719624155286),(1614,549707644132965457773498335366),(1615,9003056068993060610221),(1617,1121526065091354820),(1618,55012286725641910808019078),(1619,9076770979996407218326),(1620,136905171460325),(1621,3837377684775725768740),(1622,53332421566496),(1625,75566940623003906559590578),(1626,77078097838972647616594086),(1627,73753182904656193365123273),(1629,572010484829003805),(1630,81917643235378),(1633,7932955736241568268438),(1635,1148555359906676919),(1637,8191327264457945694343),(1638,8449581680390569533588),(1639,1153061707440578750),(1640,35737685041172),(1641,140202833805520),(1642,9408911461862038323398),(1643,382841706011574301),(1644,382841706145816605),(1645,999917878962151559),(1647,8523368657784919343254),(1648,1153061708313141438),(1649,8560257638483816398993),(1650,130304208838788),(1651,140754602811582),(1652,77380587633871627314798765),(1653,1148545463832068262),(1655,571992890830938160),(1656,9076770979996205965462),(1657,999917878961578119),(1658,69826371084375),(1660,972888030498160785),(1662,1121530463204942039),(1663,8744788127965018103940),(1664,140204444541157),(1666,7563957791726800871560),(1667,8302034716959037333646),(1668,572017629976780822),(1669,73753182904657293078077641),(1670,2576128490155799620174094440783916),(1672,15089819494550180372486),(1673,959366236768223379),(1674,981889732597473426),(1675,9408979025753060155582),(1677,549711270947254737214635131022),(1678,1013431976379072695),(1679,73752924623204367514050724),(1680,9445872506202622533789),(1681,119311306784854),(1684,1121513419298078901),(1686,572010484829167638),(1690,1013406682913554568),(1691,32040224014508261408079938),(1693,1148544913942175945),(1694,136903760986196),(1695,9445881522748867059900),(1696,70126220951342272520568966),(1697,1031448573777617060),(1698,21103746020738209601300213889958559748),(1700,1031442526463664276),(1701,1026938368556441637),(1702,1135017066924613713),(1703,1153061708312076351),(1705,631423777755100336306609701014),(1706,1071984268623061157),(1707,572017632325853246),(1708,1008926177124515936),(1714,14905446628855973863456),(1715,292763116192956445),(1716,999917878961954963),(1717,9445872504003733618864),(1718,5192923329947888899567644306800796),(1719,55528894382100),(1720,4503229787095005882048728666259588),(1721,572004986935435337),(1725,119687567288493311217205314),(1726,57177826041861),(1729,1022421581635739802),(1731,609138438938087850119729102982),(1733,7181320242),(1734,959377231616049297),(1736,963883583378350217),(1738,81917307691044),(1740,3136189716049103593478),(1741,468429890140897288),(1742,123709488275639),(1744,119989097627488584571437060),(1745,9408911464061128679632),(1747,110621398391121689698615342),(1749,9445881521099197178046),(1751,122060287959238),(1753,9408965512754617917662),(1755,53331213426705),(1758,1035941177416278183),(1759,136352328237109),(1762,55529364168754),(1763,69825498636368),(1764,5111783781967674717941609830908100),(1765,468429893161000965),(1766,1035941177416278159),(1767,454910297112125460),(1768,468429890946179080),(1769,468429893161099269),(1770,2150098843603716468584701136879620),(1771,1031448023216472260),(1772,14905541226988472623148),(1773,67102983902946036691419280),(1775,35738289143825),(1776,972863841108107399),(1778,123158255108150),(1779,125357278396470),(1780,7305658333200229924999),(1783,9408695262138332397718),(1785,139646432968758),(1789,1139536613296603300),(1790,125351036977206),(1794,46732935602181),(1798,123158255108148),(1799,123151745286196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c940898c39167d 0x30fc465836b0f72 0x305c4a4893b115e 0x2f2c3d44b3f8016) (w 0x2f2e4a0899d0f53 0x24f461cc6cb0381 0x21fc61fc1cd136e 0x30fc1694c4393d2)) (q (w 0x2d646218bcb1b8a 0xc0c46582b106e2 0x24ec3bc8b3f11ca 0x2c60b88af1292) (w 0x1b0c2a283d4967f 0x305c49d8b3f1797 0xac46e24b3f8016 0x30fe19a8dc4982f))) (q (q (w 0xf843158a8d1999 0x223a546c6cd0c8e 0x27dc3f8488f81ca 0x19c644d86df0ce2) (w 0xf5e16c82b507ad 0x15ec37d873715c9 0x27de2b48a968fe3 0x15ec621c569032d)) (q (w 0x3136476838319ce 0x1052628c3030291 0xbe43088625093a 0x31a600d81c70396) (w 0x31a44f0857b085d 0x1b7c33186fb15ca 0x313436685070e2e 0x96630e825898ef)))) (q (q (q (w 0x37144b74c7d8c8e 0xc0c46c82b118fa 0x321e16586cd0656 0x125c24a81151b0d) (w 0x1c5434786ad0d6a 0xecc1bc837f0c9e 0x32463328303034a 0x27843318c6915c9)) (q (w 0x324e36f86fb0e2e 0x2dec0be8a2f0309 0x186410c4a2f813e 0x339c6214b7b83aa) (w 0x1b34283857b1926 0xc244604c438706 0x31b663685f89943 0x310c6504caf83c2))) (q (q (w 0xe261c48ce69943 0x8e2658c72116ae 0x1cdc0568b9d0712 0x1cde44d857b1816) (w 0x361a8831d0019 0xc7632782530d1d 0x32e646183351091 0x1bba18ec4970639)) (q (w 0x1f4c30646ef92da 0xe9c6738d588fa7 0x15ec5b885710ad2 0x259a1d3c6470d9a) (w 0xe9e1d3896d8ae2 0x2dc616982b11bc9 0xdc44f48b590f51 0x24145b88cbf8562))))) (q (q (q (q (w 0x31f44ae4b7192be 0x7340e0895c9983 0x1b3418188cf16e2 0x22cc323857f10ae) (w 0x117c3cc86f696e3 0x15ec21a46f78686 0x1f1418e8a4a886b 0x2b9218ec6690dc6)) (q (w 0x29144ae45a18b42 0x16f405647999112 0x33262638832998b 0x3376146829b0d1e) (w 0x339a32ec5390cb9 0x15ec6ac4ced8706 0x11941e14cf78ad2 0x1e6e2d5879a99f7))) (q (q (w 0x2d9c20280a50951 0x340e12b8386814b 0x270a3ccc7991165 0x2a5a4e1cce7198a) (w 0x216a687c5bd0b6a 0x371419a8d198afe 0x16f461f84329a4b 0x1bec6928ae50afe)) (q (w 0x25a46878ae49a4f 0x15ec37d82b11a4e 0x65c18e89d89a1f 0x2ab42f284eb0c86) (w 0x234c0ea82af0d3a 0x177458388911a4a 0x32e218ec57b0d9a 0x2764327857f0f8a)))) (q (q (q (w 0x1d7a2eec6cd0656 0xad40168c051076 0x22ac16c869f0566 0x185c0ea8b8d1b8a) (w 0xee42ee839f0bcb 0x198c634858b06c6 0xc7436f8ae5043a 0x310c37d87170a0e)) (q (w 0x216218ecc771a1e 0x28441dcc57f031e 0x31dc18e895b12d2 0x17762de85e6863b) (w 0x15a43908389032d 0x224445b85dd015a 0x30921c4c57b0df6 0x2b943318c69148a))) (q (q (w 0x1c5c28383890dbe 0x339c4fb45e78df6 0xe4645a83910e43 0x114218ec31d0bcd) (w 0x154c2e284b1095a 0xac3b185c702b6 0x1d4c3bc8a1f05a6 0x35ea0adc2b117fa)) (q (w 0x172c3ac85c70962 0x219406f80e502be 0x35f22f3c9370afe 0x1d4c3e2c0ef0f76) (w 0x164c1b88cbf0972 0x27de1588b590ef2 0x37145ac8b8d0bce 0x2c30b81d510fe)))))) (q (q (q (q (q (w 0x25722f3c7790562 0xb2c2f38a11967e 0x2ab618188e28bcf 0xc0c4694bfd9192) (w 0x12d45ee8c9098d3 0x15a42bd85c50292 0x31a418182750656 0x7545c686cd0afe)) (q (w 0x31a66f985930c2e 0xce4415855316e9 0x12c4256815f02ba 0x15fc2e285c71096) (w 0x2e343f08c6904ea 0x37cc2c9861703aa 0xc0c436427597fa 0x179c508827510e2))) (q (q (w 0xa13ac2cb063a 0x32fc25c833903a6 0x1d4c2bf885902b6 0x24244b582b106e2) (w 0x23ac4b98de70b26 0xc7413a895b1256 0x56e2bf88648007 0x9d61588dc5066a)) (q (w 0x28e4246826f1805 0x29b45dc83810e46 0x9d42c98bb506d6 0x291a25cc2b108de) (w 0x63c2f3c3350bca 0x2ff6490815b1213 0x1c8c109826f13dd 0x12c41cc839d054a)))) (q (q (q (w 0x10cc2e285c70906 0x139c2bf8333176a 0x7542c98bb9176a 0x226430b8b131212) (w 0x12e45fe8b131212 0xc745088003063a 0x15fc42c44b98596 0x25cc2c98ae709cf)) (q (w 0xc25c895b1423 0x328447b4003863a 0x22b418488e28973 0x32441a8802e97fb) (w 0x12d441182ab0142 0x15ec2e2809b0956 0x22dc2bf81a50ad2 0x164c3668869114e))) (q (q (w 0x3286151802e98d3 0x2b5c0f54cb98452 0x8e415f86451676 0x193c5f041eb90e2) (w 0x209c0508cb903d6 0x12ac25a81890cca 0x15ec2e285c716ae 0x42418488ed0ad2)) (q (w 0x12e42c98c690afe 0xc5fe8003063a 0x19140018e0e8c8b 0x9bc6e58d448c8b) (w 0xe0439181870d2a 0x164c1b589dd0ea6 0x304c5e88d649677 0x163460887d917c3))))) (q (q (q (q (w 0x21940c78ae70b22 0x18542bf8b3b130e 0x2b9c4284b3b8ef2 0x2cec49b857f0b26) (w 0x63c2bf88469677 0x2be25fec8c11592 0x15fc5448ac9031e 0xc3228b3b17fa)) (q (w 0x1b46e84b3b863a 0x198440187570f42 0x1c8c0c38d7304de 0xdac3a981130702) (w 0x2ffa3abcbb91486 0x1d5c5154bfd80de 0x2ffe528895f120a 0x7c45168aaf1649))) (q (q (w 0x3014677832b17a2 0x10ac5bb8218955f 0x1d7c0eb806d0bd2 0x2dde3ec83cb0156) (w 0x202455782211725 0xdac392810916ee 0x165c2cc895f120a 0x165e1b38c188443)) (q (w 0x215c5ff82211455 0x24a445989670afe 0x1b343228b3b14a2 0x22d22ccc003063a) (w 0x2b9c47546458612 0x15fc2c988590c8a 0xc2cc895b12e6 0x1fc3f74003863a)))) (q (q (q (w 0x31dc0ad431d8556 0x166643f85c702be 0x2d9a322cae51899 0x15a42bd8b5b022a) (w 0x23dc4be857f034a 0x37142cc858b18ee 0x230a2ccc2e50562 0x324c10e8663088e)) (q (w 0x17142558c4d0c4a 0x111e6f986cd0a0e 0x2b9417a81b311a5 0x111c2c58df30df6) (w 0x310c45341b38b32 0x32c20d9c1b30972 0x1bec2b4842f015a 0x12e462188710af6))) (q (q (w 0xc0d980ad8596 0x21fc4fb8dc48367 0x185c5da800b0562 0x2ea217ac1d50b26) (w 0x136403f80c30142 0x21240c68bdd104a 0x171c2bf81890606 0x284017442f8b26)) (q (w 0x12e641082ab088f 0x14f4090807f080d 0x2d5c255818d104e 0x15a42bd85c51096) (w 0xbd421788c30afe 0xbd62c985c70312 0x12ac0c6831d1045 0x15ec2e288470136))))))) (q (q (q (q (q (q (w 0x624184857f0ad2 0x1ea18ec5931592 0x43c435851107f2 0x1ee08484d919f2) (w 0x2b240c688270a7a 0xc74453857f1096 0xc0d982f50b26 0x23ac62189728367)) (q (w 0x30c0508a9685eb 0x136403f85690af6 0x21640c688350556 0x23ac56481890afe) (w 0x6ce00181b305ea 0x2224001896112b9 0xb2c4cc895c85eb 0x23a417a89670dd6))) (q (q (w 0x6cc4748e0d0366 0xbd61b183b48367 0x212213acd0f04e9 0x21942de886514de) (w 0x242418ec57f0866 0x9d60d982750fc2 0x1bec6738cc51669 0x230461288b6880f)) (q (w 0x162c5728388885f 0x101c21943898df6 0x171c0c788450b33 0x2c8a1c4c57f0712) (w 0x225c05247e18a7a 0x12fc2e3858b12fa 0xe244328b5b031e 0x15fc2b4857b085e)))) (q (q (q (w 0x101c0a440a585ca 0x162c537886d114a 0x15a418e818f0b8e 0x18944d4431d8af6) (w 0xa6c42084d912fa 0x1f645e883a5051a 0xe261318921130e 0x175c4be862515b9)) (q (w 0x172c234846b0bc6 0x2b9c2c8858d0712 0xab21c4c18f0c2e 0x12ac4be8625112e) (w 0x171c2e58b5b0b16 0x63c1c485690af6 0xc7446e857f10ca 0xe540018275014a))) (q (q (w 0x12344ca40a58366 0x2ac41768a3904de 0xdac08983810e46 0x179213ac593142e) (w 0x35f461442ad873a 0x35bc5598ab0863b 0x29ac10c8049063a 0x75448485c7055a)) (q (w 0x2ed4589800b0c2e 0xab620d82750b26 0xe262bf8af9108d 0x9d41568ac9031e) (w 0x6cc001841b014a 0xe841b18720814b 0x6cc2bd80a5066a 0x15ec1c880a509ce))))) (q (q (q (q (w 0x28440d980a50772 0x233a052c1b3014a 0x2943cc8d0f086a 0x18944f842758366) (w 0xe8c4ae828d055b 0x179c4598a2b06d6 0xc2bf8cf710ae 0x259c0d9895b120a)) (q (w 0x257213ac0a504ea 0x50c04b81211702 0x2f40618c830552 0x20cc29e80a100fe) (w 0x33dc42b84bf0316 0x6242bf85690af6 0xc0d980a504ea 0x162c37d86448007))) (q (q (w 0x2b541678692814b 0x23dc4518b5b0dee 0x15ec2b48647014a 0x2962e385cb0956) (w 0x1b344ec8c7d1899 0x225c4be41b38c8e 0x21045f184c70d1e 0x23dc4328b5b031a)) (q (w 0x15a42bf86470366 0x29605680a50af6 0x2d643a9836f08d9 0x2edc44540ad8562) (w 0x1d4c05682d316b2 0x3142056cbb50562 0x6ce2bd85690dee 0x2114232818d0971)))) (q (q (q (w 0x6cc00f80150036 0x164c1958351015a 0x15ec2b4857f1626 0x63441041b38312) (w 0x7c00a801b108a 0x196c34782ab15aa 0x6cc58486f10e36 0x6ce2bf85930c8e)) (q (w 0xbe060825f005d 0x1f4412fc32102f9 0x48401782a906ba 0xb2c19580ad1186) (w 0x8e45f8871a84eb 0xb3e58487690de2 0x209c0508cb904ea 0x21c44258b57031a))) (q (q (w 0x2c4c2c986470366 0x6242bd85690afe 0x21a437b809a8367 0x31b44344275869a) (w 0x196c3478ad5038a 0x1ad435c86f10e36 0x191c36682751612 0x8e213ac57b0ad2)) (q (w 0x1da435a86b9195e 0x28465c854f1612 0x212c5ab818d104e 0x6cc13a8871114e) (w 0x171c2e281890956 0x1b342bf85690af6 0xc05285930c8e 0x12ac146868e814b)))))) (q (q (q (q (q (w 0x1a3a0d9c5c9074a 0x68c01742758376 0x65c33484a71082 0xa3414d84ab0d1e) (w 0x63c19583a50b96 0x191c3668c7d1a32 0xb2c2bd85690afe 0x1a3c332897c86a3)) (q (w 0xe942e5828d0956 0x21945ad818f066a 0x191c366835113b2 0xd462bd85690afe) (w 0xd743e8812104bd 0xbc05682a91092 0x32e416782cb0656 0x27d42198bfb0142))) (q (q (w 0x12ac0c4818f0322 0x164c58985c50b8e 0xe54323800b06a2 0x35a12fc57b0afe) (w 0xe941d0828d06c6 0x191c460809b0cd2 0x353c0d940d78656 0x11942a7866b0742)) (q (w 0x6ce195864716b6 0x19b433488a30a9d 0xa34548868e859f 0x6cc1678351874a) (w 0x15ec2b4864701ae 0x166206bc25f0656 0x63c432884713ea 0x18ac49b41b38afe)))) (q (q (q (w 0x12ac4f786890962 0xcbc2e385cb0b1a 0x24844c38351066e 0x78411c82630cda) (w 0x2d6c4608c6d0906 0x1ad435c88a310ca 0x35c584876913b2 0x191c366800b0366)) (q (w 0x97c2bd85690afe 0x131c151802e81af 0x10cc5fd854f014e 0x63c0c8884713ea) (w 0x15fc0058ac90312 0x32e411c402f8af6 0x31b426380a103c2 0x211c4fa843317f6))) (q (q (w 0x2b240c4818f0322 0x2c243b486b50d72 0x15ec12f80d7005e 0x1b3400580a50afe) (w 0xe9a017c0030c8e 0xbc001830916e2 0x33044448406814b 0x191c36689d919ee)) (q (w 0x8e206bc02f0006 0x12fc49441b38546 0x97e309861b0d12 0x62c41984c71971) (w 0x337405383a50312 0x215c660854f0cda 0xcac2bf857b19ee 0x222400186470d9a))))) (q (q (q (q (w 0x98e01780a511d2 0xe9466e866512b9 0x2574332825e859f 0x242c30e895c84bf) (w 0x131c0508cb90472 0xb3c0c4818b1066 0x215c4448647066a 0x233c05782fe859f)) (q (w 0x3282057c36306d6 0x6240c58833098e 0x7bc05380af0746 0x8e43368cdd0426) (w 0x31b40e681e503c2 0x215c12f82cf1166 0x1ae42bf857b19ee 0x2c243b486ad0d6a))) (q (q (w 0x23a406b896704c6 0x191c0178889014a 0x288a001c6cd0006 0xac415a89a501ca) (w 0x7546e282d90d3e 0xbe47588a71096 0xad44d2802d1445 0x7546e282d90d3e)) (q (w 0xeca016c0ad1156 0x209a052c383034a 0x6240c684ab169a 0x3ba053c5c70b8a) (w 0x14f466640d78ea6 0xc5648bba84bf 0x1cc4c442638b82 0xaa406180c118f6)))) (q (q (q (w 0x2d5c0508cb903d6 0x12ac2b4857b0e1e 0x4240c481590b8a 0x1d1c366818d104e) (w 0xb40f5cbbb0b26 0x2eec2c98bad005e 0x98c0ac88eb0c2e 0xb62e080030e8e)) (q (w 0x1ffc12681eb114d 0x2eb425884ad0fb2 0xbe3a388ef11d6 0x1a642358bc916e9) (w 0x7ae19c8d6f1056 0x274c0f5807b114d 0x17142a9802f11c6 0x209c016815f02ba))) (q (q (w 0x2eb40058263031a 0x23ac30b8bbb0b26 0xb62e080030e8e 0x1d1c016857f1095) (w 0x22aa016c5c10006 0xbe0ea8dc507ae 0xb203dc5931775 0x12418e415d95ce)) (q (w 0x7541268a6b0432 0x2ee43ab8c050712 0x1fec0c887e502b6 0x1e9c3ec85c70b8a) (w 0x1de430b802d0016 0x1704001873502ba 0x93639a815a83d7 0x202c109879f11fd)))))))) (q (q (q (q (q (q (q (w 0x2a7433081d11ba2 0x171c1b6839b13ba 0x93437982a519ea 0xb42e0800303d6) (w 0x261a0f5c15d0c2e 0x1a5454e4263976a 0x11a42f185e903a2 0x7ac12685c508d6)) (q (w 0x98c0ae8617005a 0x7ae2e080030e6a 0x121424489d51471 0x1cd40f5815b0b8a) (w 0x5760ae85c10006 0x63c3ec8be11511 0x1de448488c1130e 0x1894637850e83d7))) (q (q (w 0x1fc67c897d021e 0x178c49b869b0a7a 0x11ac23484b11082 0x172c25581eb0966) (w 0xc005873513da 0x16342c885930b82 0x185c484818f02ba 0x9320f5c02d0ef2)) (q (w 0x5740f5824d8b26 0x32e20aec5c10006 0xa541d241eb813e 0x1cd450842cf866e) (w 0x57401685c10006 0xe0425e871a805b 0x342c476415d8d2e 0x1b343a3864711c6)))) (q (q (q (w 0x1d1c00143518c36 0x5721c4c5c106bb 0x12c425687d91012 0x23bc3bc84e50b8a) (w 0xbac4df43919776 0x8540f782971186 0x7040e685c50842 0x142c28688ed0c3a)) (q (w 0x1b343238bbb0722 0xe2401685c10006 0x1ee2e0800300f6 0x94412d80a716ad) (w 0x40c0f3884b0af6 0x2a342b4803d0212 0x238c4e983e11bf6 0x2c5dd85930e8e))) (q (q (w 0x1ec01685c10006 0x1ec309835080f7 0x1ee01685c10006 0x2f42053c1cd0381) (w 0xd8c1d083a3051e 0x2f8446e8121030a 0x21043ec80a10346 0x163439a898716b6)) (q (w 0x12d4256858b0b26 0x15a42bd85cb0b8e 0x1ec2e080031822 0x1cd449b425b8ef2) (w 0xc12d85c70b26 0x25dc4f6425b8b82 0x37ec54681cd01ba 0x164c39a853d07c2))))) (q (q (q (q (w 0xc005825b0b8e 0x96e03d802d0b82 0xa5e2e087350005 0xa5c2e3859302b5) (w 0xa8c517415b84b6 0x216c053821884b7 0x57428540a78842 0x21945dc8c05014e)) (q (w 0x22da053c80904c6 0x7340e088d30602 0x202c3cf81f70426 0xe6c18e866119a2) (w 0x1c6c4ee8a9d06da 0x63c366800b0e3e 0x143402784490c8e 0x57637984e50a16))) (q (q (w 0x12c40ae87d9014d 0x10cc2e288650906 0x1de40c786cd0afe 0xb4323807b02b6) (w 0x1704001873504c6 0x1ec0ad818f1132 0x1dc593801c814f 0xf140f3881d0af6)) (q (w 0x17c408481070206 0x18ac6fd8a8d0ad2 0x29c1f0853d077a 0x63c01686cd0c8e) (w 0x29e03d815b0322 0x63c2e0824d0005 0x29e0ad80a700f6 0x63c42d8d0b10a1)))) (q (q (q (w 0x1ec366861b0b8e 0xb432380a70c26 0x32dc49b407b8afe 0x191c4be861b0bb6) (w 0x164c30986cd0e6a 0xc01680a700f6 0x3940ed402d8b82 0x29e0888da080f7)) (q (w 0x56e1fc85090fa5 0x23520aec4c10889 0x15a400e41db9716 0x11d423885f083ef) (w 0xa5e1b589be849b 0xc762b8802d12b9 0x5a1a8c75f17a1 0x23a21c4c4bf0996))) (q (q (w 0xa1aec02d06ba 0xc721c8c02d1502 0xe9e38b802d167e 0x8864ad822117fd) (w 0x20cc67b807f02b9 0x33da0aec6250316 0x68c26c80c30142 0xa3414d883300fe)) (q (w 0x24a44e4815d0746 0xc74366800b0442 0xd741c883a706d6 0x5760168ab7005a) (w 0xb41c88717167d 0x233c1808221863a 0xb4528802d02ba 0xdb41cf415d8ae2)))))) (q (q (q (q (q (w 0x1bec36f8d168723 0x7c40368350874f 0x186c67782130432 0xa6c664868c86a3) (w 0xf1c0558351051a 0xdac2f881cd0e4a 0x80c30e86650382 0x186c4af89050bb6)) (q (w 0x15fc67b870d10ae 0xc740ae86cd1456 0x24a41ae82210006 0x17e2001c571005a) (w 0x2742016c1e507da 0xc2ed86210d9a 0x1fb2001c15d063a 0xc4bc415d8e86))) (q (q (w 0x88618688ec8407 0x1ea46e2431d8406 0x30fc42d43519ade 0x15fc45b82b112d2) (w 0x15ec43e431d863a 0x80c18388d286bb 0xc39b4203863a 0xc1858978863b)) (q (w 0x6342e442038406 0xaac41e83b9896a 0x15fc4308b9d1922 0x19c44c68c870b26) (w 0xc45e889b0d9a 0x101e00187f087af 0x10be564818f1321 0x23cc2038433931a)))) (q (q (q (w 0xc101893307ae 0x101e001842e87af 0xc24479831d0865 0xc4b183d70006) (w 0x29345e883a0863b 0x12c45a287d91bb2 0xb3c0c78a01095a 0x24642bf8861031e)) (q (w 0xc4c6893312fe 0x258c18e873502ba 0x188c1a5431d8006 0xc741a5c6d90e86) (w 0x64440e431d8406 0x14dc10143d7831e 0xc32e4203863a 0xc743a28203063a))) (q (q (w 0x1bd41b7871e8407 0x10ce0948a66863b 0x2b743038a7d0471 0x36ac35a87010e06) (w 0xdf43a086630f62 0x1f8c3118a40886b 0x5c01087fc8893 0x16ec0ed446b803a)) (q (w 0x76e4a889871306 0x1afc55f884d0309 0x15443a286dd034e 0x11b609486e90a5a) (w 0xa6c35082cd09f5 0x147c41c84dd0322 0x160400b840f17ee 0xa0402d82010ffa))))) (q (q (q (q (w 0x4a437486370c72 0xb362b689751282 0x5a238c19115c1 0x17425087fd0b02) (w 0xb3466186bf0a3e 0x66c0c081850296 0x257c116885d0ada 0xd8c4ba894108da)) (q (w 0x23bc5da871d0b16 0x260c18083031172 0x4a437486350c72 0x162c391405d91aa) (w 0x11b61e68632859b 0x13ea23ac6651659 0x1740ed44b9946e 0x19dc6aa405d92a2))) (q (q (w 0x76e11484530996 0x259225ec1f11ba9 0x14d449a44c18e96 0x139e4b2894712e2) (w 0x34d419282a90471 0x2b7c58c80a102fe 0x105a284c1b70986 0xc5a29ac51b0b72)) (q (w 0x18c0fe43178d4a 0x2c0a29bc6090c0e 0x13f22a9c6ad0d66 0x1a8c28c4599879e) (w 0x239400188e68bcb 0x17a618188ca8bcf 0xe4a319c18b1655 0x72c3604287850e)))) (q (q (q (w 0x18c17f46378392 0x22bc00588b08c8b 0xc005880e8cbb 0x5400d88850cc3) (w 0x2db410b4671803e 0x2c63c467783e6 0x1aec3084689981a 0x1c0e37088c68deb)) (q (w 0x1c8624a801d082d 0x5c04081230289 0x14b40dc801d0042 0x2c042b285790aea) (w 0x51629681b90e92 0x7423281231ae1 0x14b426285cd0fce 0x2bfa39bc5650aea))) (q (q (w 0x1d5e3a4852d0372 0x1d5c27a87370289 0x169463181448e6f 0x6e43a48571163e) (w 0x2b1a0a2c7370a5a 0x1d240dc81450b52 0x16a40d68528828b 0x19bc2078cd48a53)) (q (w 0x136415480c48cdf 0x1b842d383ee8e6f 0x208c03f88ac87df 0x1bfc1a18c488e93) (w 0x1be403180868687 0x156c2b98d148eaf 0x1aac35f81608f33 0x35e06b8c288f3f))))))) (q (q (q (q (q (q (w 0xc860b5832106c1 0x36a149c2930fc9 0xd8627882c5025e 0x1e9e1e083c30a29) (w 0x196c331871d1029 0x233400588ca8fa3 0x1f8e00488e68fa7 0x187c2fb47e58bce)) (q (w 0x2c001893a8fdb 0x1fee620898e8fe3 0x10240e381cb0c19 0x26a3fec8850dca) (w 0xbf4404c5b70b62 0x22c4001865c85fb 0x20e63a5891e9057 0x1b142fb8ce51525))) (q (q (w 0x25d440748458c52 0x1c8c34a858b1956 0x182432d82f90fa2 0x1b9c5d78363078a) (w 0x2c52426c1c9038e 0x206a435c1cb038e 0x14cc44f86c307aa 0x21b600d8015003e)) (q (w 0x227a438c00b113d 0x224444d86d90ef6 0x1824332841510e2 0x224436c86230c1a) (w 0x21b444281cb038e 0x30e23bdc01b1136 0x1a546e5486d8c8e 0x1f445f280c9097a)))) (q (q (q (w 0x29b43dc89e908de 0x213440c82b106d6 0x6c00a801f03aa 0x182432d889510ee) (w 0x3260e381cb0dca 0x220465582051531 0x1a6434a84e9145a 0xdac3bb87d10c6e)) (q (w 0x182400d8015003e 0x71c372860d07f2 0xc0440c42058396 0x32443486cf040a) (w 0x21b440388a3075a 0x7c0e28661102e 0x18da064c01b002a 0x2032102c4e90d9a))) (q (q (w 0x7c00a889f0192 0x1b9430486630036 0x71c44f8661102e 0x7c00d80150396) (w 0xeb660383f28193 0x5444880c91021 0x227a064c01f0036 0x54306c8850cc2)) (q (w 0x316a31bc01f0036 0x13a444f86cd0af6 0x6c00f8015101e 0x1cc437d889e8d33) (w 0x20641b588150b76 0x71c0e48363175e 0x18dc44886e51022 0x1dde00f801b002a))))) (q (q (q (q (w 0x20542dd8b85113d 0x7c00d88910dca 0x295a3e8c637002a 0x2f6c3ec87ff18be) (w 0x201c1e68425095a 0x5400f82a50c3a 0x184c44a88770036 0x24442ba84648fff)) (q (w 0x1ffc444852d0b52 0x103c1fc86e5113e 0x1a6428389b10fa2 0x2244372886b081e) (w 0x5440680c90c6e 0x18de3bb801f0036 0x206234cc5a70e05 0x1c0e1b1836b175e))) (q (q (w 0x2064087836b1a11 0x14b42d48d1d0a2e 0x1dde00d8015003e 0x11943e784670f65) (w 0x303c02784a70802 0x8bc40c83931342 0x7c44a8877046a 0x13ea117c01b002a)) (q (w 0x21dc20087d71a22 0x2a3c58e888c846b 0x21d411a804b00a2 0x147c277822f0602) (w 0x165444089b10ffe 0x1c8c15282050d2e 0x141c0e388670e3a 0x227c45187771112)))) (q (q (q (w 0x17fc40688910bfa 0x204431b865b0192 0x81600d8015003e 0x540e4801f0e05) (w 0x8120e3c1c70036 0x228c0e387230b16 0x22442fe88110cb6 0x6c00a86370192)) (q (w 0x224431b8663003e 0x6c00a801f0c1a 0x71e31287fc8193 0x5400f889f0cc2) (w 0x32606488910036 0x1ba4094853512e9 0x2c220e4c52709d2 0x26aa102c6fb0e6a))) (q (q (w 0x1dfa117c1cb038a 0x8d615880e301d6 0x1b8425084a71aa5 0x38c1194465830a) (w 0x326064877a8467 0x129e07184e309f5 0x145c14284a102fd 0x72c0e28d42850b)) (q (w 0x19a420b851e8a6b 0x1b84395872d0d6e 0x17fe24a84168bfb 0x282a306c13317d1) (w 0x147a31bc52d0246 0x26c428f47038b76 0x1dde28383c30782 0x3172292c5251909)))))) (q (q (q (q (q (w 0x37223bdc6d90c4e 0x69c08a477f8a7e 0x41c28241158b5a 0x46c09288168f67) (w 0x1e403988168237 0x1d603a8c36824b 0x23023e7c00b131d 0x103c23a47d18616)) (q (w 0x94412e8a8a88eb 0x17bc28247fd8452 0x1f463e8898c8bdf 0x1ff23ffc91f12f9) (w 0x21bc00b47fd8c52 0x27fc3fe484d8afa 0xb2c0f381ed0a7e 0x219e19a84708ffb))) (q (q (w 0x21023fecaa90ff9 0x66c0d1886510ce 0x143c0ad897c90d7 0x21320adc2b10b8e) (w 0x64443288410afe 0x21362e088f7031e 0x21340ad886b15f5 0xc1c46e88f70dda)) (q (w 0x13ac35d84dd0d62 0x1b1c28284e912b2 0x1b1c3ff81070a7e 0xcc02080390a7e) (w 0x25b40adc30d0ffa 0x130426188728ddb 0x15bc2b18b5b0b5a 0x56c4b386ed034e)))) (q (q (q (w 0x13a4292415b931a 0x25240ad87d08a4b 0x25dc18188f682b7 0x1bb44f488dc8ddb) (w 0x3744f6810310ca 0x301a376c1cd1292 0x319c28d8555093a 0x2e244be86e50fa3)) (q (w 0x228c29385050082 0x1bb44a486d109d2 0x1b9427487d08ddb 0x127c25185168fa3) (w 0x1ff65098c5c8947 0x1ffe2be856b002d 0x2136372840f15e9 0x21ae2b78563002d))) (q (q (w 0x149c618831b12f9 0x7b416586d513da 0x2524376812309d2 0x2ebc30081fe90df) (w 0x5cc0d2830f0ea2 0x155424e8b5b08e6 0x1aac366851b0a32 0x149c0a185050d46)) (q (w 0xf4020803309d2 0x7a4114825104ba 0x17044378041064e 0x56c37681230dd6) (w 0x16942f241e99292 0x13a401e886b0a0a 0x169466541ff8a42 0x158c07e8b5b102a))))) (q (q (q (q (w 0x7b436a85050ade 0x7b629084e903fe 0x16a44518c6712f9 0x259c0f680410a42) (w 0x2524376812303d2 0x334069817083d3 0x2564001898e81a7 0x25240ad81e903db)) (q (w 0x7a62cf891082b7 0x7fe36285db0fd9 0x1eca12ec5b3180d 0x1d0c377452187c6) (w 0x9dc6f4459f8c52 0x179604e8a31145e 0x1806297862d1475 0x50c43180dd1301))) (q (q (w 0x1dbc03e857712e2 0x35a428e87a7028e 0x255c37481e918ca 0x69c2a1889f0012) (w 0x29c443146ab8242 0x204c4ab878709be 0x1b9c2ec82e718ce 0x25c44bd85db0ede)) (q (w 0x162c09086ab0c2e 0x281a376c543113e 0xfe40278dd71b32 0x255c26f850b1326) (w 0x17643b788130a06 0x1aac2d489568ddf 0x1bbc4bd46ab8012 0xb94355861712e2)))) (q (q (q (w 0x1cfc5d346ab8dda 0x1bbe08e851a8ddb 0x1d0e3db8403002d 0x155424b84730135) (w 0x1ede07f81428f67 0x19723f6c11d10e9 0x22b445f84f50c02 0x16cc3a1851a90d7)) (q (w 0x4cc274857b1706 0x21ac4dd83d490df 0x22dc36488bf0dd6 0x1b2429f859e90d7) (w 0x22fc283865d0406 0x1e9a2cfc86b0836 0x19766338131025a 0x22c4364853307a9))) (q (q (w 0x26a2cfc8bf0b3e 0x15b428b85b90b02 0x167e2cf88b68d93 0x1e3a3d3cb010f69) (w 0x20ac45f478f8c52 0x1aa435d8a6890d7 0x104c09a48718a3e 0x1b5c587874c826b)) (q (w 0xd3e2dd834e90ef 0x2a0a43ec30d1179 0x18e303860900c6 0xbf244ac00b117d) (w 0x22dc43487b11766 0xbf644a88b11182 0x225e43487b1116d 0x31404885bb0f2d))))))))) (q (q (q (q (q (q (q (q (w 0x1bc41181b509a6 0x22c4370886900ce 0x193445f4091912a 0x2a6c21584ab0d1e) (w 0x22dc3318aeb0c3a 0x21f430d88970122 0x24646082fd115a 0x22dc3318a4b117d)) (q (w 0x6d61fc890c818b 0x1b8404888090189 0x24644a88b11182 0x316150845f15a9) (w 0x34428c855d0d81 0x35436040cd819a 0x33428285590fa2 0x176c37286d109d2))) (q (q (w 0x3463728474819b 0x301c06ac64904d1 0x11d630d88ac85fb 0x2dfc20487b3086d) (w 0x184c23a83e1116e 0xc6445f455d8fd6 0x148c45686150a02 0x63c5e3455d8aba)) (q (w 0x4cc374851e8fa3 0xde40c888a68fd7 0x1c54263864f1046 0x147c0b586b70d52) (w 0x21a4091817f030a 0x126c24a81890f66 0x21f626388229013 0x22cc23988090b09)))) (q (q (q (w 0x149c28a480988ba 0x12543d9880909d2 0x173c2e987a68a2b 0x12546d745cf8ba2) (w 0x21f22e8c82b0f66 0x2fb41bc45d38322 0x5fc0c2858502d6 0x21a42e881230a4e)) (q (w 0x170424d845d08e6 0x1ab435181890f66 0x174645387471056 0x229c2e887470a29) (w 0x170425585cb0ba6 0x173c45945159056 0x35b228ac82b0a2a 0x147c35187470c9e))) (q (q (w 0xf1c1e683188b9f 0xfe425588ad084a 0xde422f85cf09b2 0x48c0bf8181013e) (w 0x6340c78823114e 0x12ac43485cb0312 0x155c2ad882b0f66 0x11cc04d856d108e)) (q (w 0x1ed44598c23115e 0x1ba464743198a2a 0x136461e882288bf 0x26c2b688470956) (w 0x14543da88b308e6 0x117a18cc31908ea 0xc6445f44758a62 0x1be43ab84148633))))) (q (q (q (q (w 0x138c25e82f08a2b 0x1d0457242f18d3e 0x173e09189108aaf 0x126424a899f1335) (w 0x1b6c29985ce8ba3 0xc642cf88bc8b9f 0x174e2c58dae8633 0x26a18cc3190d25)) (q (w 0x3123d9c5b30b72 0x280c4da40c58e8e 0x202631586470d96 0x338c2c0856d0e85) (w 0x63c411884709b2 0x22f441588690322 0x2a94459862b0b3e 0x102445b48699012))) (q (q (w 0x14c42e385d310fb 0x21a42cf88bd1056 0x21a64048aa51166 0x21a445387470631) (w 0xc66323862b1012 0x3252404c12319f1 0x1ecc28b486980fa 0x1b845c248958246)) (q (w 0x22f443e882a912f 0x92c421487d8b3e 0x14c42e9424b9166 0x145c4ed87ec8ba7) (w 0x14c444a47ed8b66 0x167c45e887d1056 0x22f4091882a9087 0x63441148998b3e)))) (q (q (q (w 0x1ecc42383df0b8e 0x20ac44c85170d92 0x167c45e824b10fa 0x50c0df84388d93) (w 0x6240c687490246 0x132c2c088470b8e 0x20ac36487ed0136 0xc64125887d0836)) (q (w 0x20ac298859f117a 0x20ac2e9859f117a 0x26e43e859f117a 0x26e04d84531085) (w 0x6fe33485b7112d 0x7741e7802b09f9 0x6140a6844e83bb 0x342125c19b13ce))) (q (q (w 0x12b42e240d18c3a 0x22a45ba83198b2a 0x10021e7c09b115a 0xac02587630fae) (w 0x138c27f842b084a 0xf3c221845917b6 0x22a465585e30492 0x185460e882b0a0e)) (q (w 0x167c45e809b115a 0xf3c34d8a56879f 0x26c45688b51536 0x10ac0258400879f) (w 0x1b843cb4401884a 0x11662098cde889f 0x30ea2e9c1071661 0x33cc1fc887501ee)))))) (q (q (q (q (q (w 0x22b42e985b9112a 0x26c3668c230af6 0x149c2ae806709d2 0x10c41d6455d917e) (w 0x3dc29281610aaa 0x146c678805910ea 0x1b1c36d81c30ba6 0x149c274855d117a)) (q (w 0x15ec45f41c38246 0x2a8c41143ad8f66 0x15c40c481a31166 0x10c604d88ad0286) (w 0x3dc43a8cdb1845 0x70c45f8431020e 0x70e0918527075a 0x11621d6c6e50a31))) (q (q (w 0x54c59e44318262 0x157611f83a28a4b 0x2ef21a7c6e1069d 0xdac32045d38e82) (w 0x1a6e1928ba48bc7 0x2fc06181af012d 0xec23e83f0817f 0xc7c1298ba488fb)) (q (w 0x1d6266807484a7 0xc7e20a849d189d 0x108441f8aed0b91 0xe401982151492) (w 0x27c1ec4039839a 0x6240c78c7b10c6 0x11c441f85c7113e 0x142c01c82e30656)))) (q (q (q (w 0x1a1c5dd858b12ca 0x1cc40f7873f0d0a 0x18bc33186111b56 0x137430987170216) (w 0x24d437586d50d82 0x247400188fc8073 0x1b9c20681fa8217 0x13362798a208843)) (q (w 0x18be44f81c510d9 0x7ea343c6d3193d 0x1dda0fdc6e70826 0xfac2fc46c18b16) (w 0xb8a364c6d303ca 0xd5e36981e106ae 0x1d2636981e11a3d 0x1dde36981e118d5))) (q (q (w 0x1e5e3688c070be1 0x1ece4a2800b12a9 0x301c3cb8cff03fd 0x29923f6c61f0bb6) (w 0x41c22d4823879a 0x224c436484381ee 0x27ba423c64704d2 0x27fa2cbc5971822)) (q (w 0x189417c474b8e96 0x191c315819285f3 0x7160e581c50327 0x7f20e5c6d11965) (w 0x12a4373805b0502 0x60a43ac6070c16 0x1b0c1ea487d829a 0x224e3a08cec87ab))))) (q (q (q (q (w 0x33da44ac571163d 0x4a408d48998ae2 0x173e2d985ce8237 0x2ce2292c2c70a49) (w 0x1b2c52e489b8a86 0x6ae0d58b189147 0x2faa016c6d30059 0xddc1a148a58e6a)) (q (w 0xdde27886ee8687 0x27822e8c5b70ba1 0x1d1c37e46ef8e72 0x1ce630a8a988dfb) (w 0x119221ac6e30869 0x1b9432e44658b7a 0x229e31a8c028cbb 0x142237bc7470ded))) (q (q (w 0x88c14945098b5a 0xa4e6788c8a8447 0xba21ffc6c507fd 0x3ac2cc42e98936) (w 0x88e11182988b33 0xbc211ac7790469 0x33bc47342998776 0x1bb2178c959119a)) (q (w 0x1aac47a43bb89aa 0x2c18088bf0606 0x204c20287868d57 0x1dbc2ec8dd710c6) (w 0x19cc27d88bf01d2 0x252339c4df0016 0x218c19589af0902 0xa6c1d1818b073e)))) (q (q (q (w 0xc2441f88f506d6 0x150c0d3811919f2 0x2c2ec881301ea 0x16b42028874812b) (w 0x352240c4d50cca 0x25446d454387ba 0x283434386ab0016 0x19cc00486130bb6)) (q (w 0x5c1e086f8812b 0x17665ad8021003a 0x176c00486130902 0x1a32240c09505f2) (w 0x198c4c7467380c6 0x19242a186a30ce6 0x24309800b0902 0x120604a85db09aa))) (q (q (w 0x368a355c88709f5 0x19242bb86ab0cc6 0xc0437382e70bb2 0x2430984df0902) (w 0x25417c85db09aa 0x1cfc38085a085f3 0x25417c87cf0903 0xbe62ad8180812b)) (q (w 0x256005809512f5 0x2c2d0c61712e1 0x182204ac0950012 0x1b7c35a8a8504ee) (w 0x176626184a884ef 0x1a866c58d370d41 0x254355c61b1269 0x206204ac00b0012))))))) (q (q (q (q (q (q (w 0x1e1e1e083c316e6 0x25343e7c00b1279 0x221e5cb821290eb 0x1d1c3238b371611) (w 0x23c03a48a98d96 0x794216867280eb 0x7042ed86e50c0e 0x10b6369861d04d2)) (q (w 0xb22303c62919f9 0x11cc57f42c98316 0x2c001893e8ce7 0x15bc2ad8146915b) (w 0x69c39f818119ce 0x150c0a348b18b5e 0x2d7a45ac6a50e02 0x231e2da88b98336))) (q (q (w 0x23f641f8d4d14b5 0x14b44a3809512ad 0x335c47a48ff8a72 0x11cc0a34905861a) (w 0x1b5c50a8af70e02 0xd8c1b58abf131e 0x25ea484c1a70a8a 0x51c24c84950c22)) (q (w 0x243636b86b50e02 0x159c05a88e11979 0x1c9c24c81470ab6 0x16bc50a8473121a) (w 0x69c2a282b10dae 0x2d64848a5f03de 0x251a24cc30b0b3d 0x242643182b119ae)))) (q (q (q (w 0x50c3cc80130101 0x2afc08a884302fe 0x11cc0a3849b098a 0x69c2b181570b9a) (w 0x51a08ac545113e 0x173c0a3449b8986 0x21cc23985d10b9b 0x69c29585a70e7a)) (q (w 0x174623985d48a57 0x1f722eac83912f5 0xdc428583fb1b4e 0x16bc4c7836b1306) (w 0x168c2d6814708ce 0x247405388050b16 0x264c26f84990b32 0x1b1c2ea40a78b16))) (q (q (w 0x29e2a280a7128e 0x158c439856f0935 0x29c2e084c1034e 0x1d2c4bd40a7928e) (w 0x824455449b92e2 0x13f4071875f06e2 0x166424d8619079a 0x137c18588bf046e)) (q (w 0x1514053891d1306 0x51c1b18b6e814f 0x43c2b3857705de 0x3a450a80b510c6) (w 0x151424c82b109fa 0x137c053898f0e7a 0x15143c740b5879a 0x263c05a89710d8a))))) (q (q (q (q (w 0x15cc08a40b5814e 0x24d208ac545142a 0x242405a856702ae 0x285424c8115128e) (w 0x150449a41158a8a 0x4dc46d88f5016a 0x14ac4ab8307061a 0x366c4b840b58b5e)) (q (w 0x20fc4ff829b00de 0x55c3f3893512f6 0x4642b188f51026 0xc343098a15023e) (w 0x126405a8947138a 0x23d205ac5450dae 0xc1c18688db022a 0x2d62958957016a))) (q (q (w 0x51c2bb890510c5 0x236c18588bf0562 0x168c2a04115860e 0x69c2a28c81022a) (w 0x158c2b78146822b 0x15146408115128e 0x12540a34115834e 0x18dc2e7867315fe)) (q (w 0x23d20abc1a70a8a 0xc1c18688db014e 0x126e1958952814f 0x263c08a80a71269) (w 0x29e0ab8957016a 0x29a05ac07d0f6d 0x29da053c5c10982 0x15dc3a14115878e)))) (q (q (q (w 0x13062988c5682af 0x2d92295c5311011 0x1d922a0c0bb135e 0x204c0a684f30232) (w 0x28404e8239028e 0x234080889f013e 0x244d84545811e 0x15ac2aa894713ce)) (q (w 0x30c2638147029e 0x15062a0808f0a8a 0x5bc574832102f9 0x227c1aa83d9013e) (w 0xc860d18165072a 0x278a1aac4c7028d 0xd540a7817104a6 0x2f405d889f08e6))) (q (q (w 0x15542c143558346 0x53c0a3458382fe 0x40c26384d30b06 0xd540d180bd0b82) (w 0x51c0ef8bee817b 0x204c0a6814f0472 0x227c1ec89af02e2 0x28404f81a3061e)) (q (w 0xb941ca86eb013a 0x30245d1895686ab 0xda41b2836b0302 0x294c0158a7f06c6) (w 0xcac1ec88bf143e 0x204c063814b02e2 0x227c4c1835500f2 0xae04e809f0346)))))) (q (q (q (q (q (w 0x262a063c08d0e6d 0x22fa1aac0a7012a 0x164c26f83010992 0xb941aa8965131e) (w 0x236c14b897a8993 0x263c00486130992 0xa5e1aa89651316 0x91402387d70a25)) (q (w 0x13c30d8309117e 0x26fc1b78a591326 0x184c26f891d1306 0x25944c585930012) (w 0xc0c46d897b06aa 0x11e4c7829711ea 0xa5e08280f51025 0x22d41208cc70a6d))) (q (q (w 0x11341fc850b0b16 0x1b7c33185db0df2 0x11c2d086ab12f6 0x137c4c580090c26) (w 0x90620a8c5c808f 0x93a20ac3f10022 0x260c18688f50666 0x2474075875f14a6)) (q (w 0xac407182d681d7 0x162c2c987fa889b 0x1326023835512ca 0x182c4c7865b1aad) (w 0x25944e083f919d6 0x1324023862306aa 0x13244c981ef05d6 0x3ac176435592f6)))) (q (q (q (w 0x11341aa82d70562 0xac426f8761008e 0x3ae45f897b0992 0x11ec33c889d0829) (w 0x176c0e081ff0cca 0x1d540ea89711952 0x1b6431180eb039a 0x13d428388bf12f6)) (q (w 0x2f02075c2e5008e 0xc2c02341c180fa 0xc1446d40eb81d6 0x7fe47a804701d6) (w 0xc1639d866310ed 0xd5638085b50e55 0x11c075830711b5 0x20fc6a68c3c808f))) (q (q (w 0x294c3d489e881d7 0x1e40398812882b 0x147c3f587fc889b 0x11ee27786e50b66) (w 0x3332264c40919c5 0x51c40984eb007a 0x110421e84bf081a 0x2ccc29e83bd0382)) (q (w 0x251c368854307c2 0x1684355897b008e 0x132c21d440d8c26 0x15c23d814707ba) (w 0x3445b1840918ba 0x255c30985db0dca 0x1aac4bd85a1081a 0x132c29884368877))))) (q (q (q (q (w 0x13bc219447b87ba 0x34421d847b028e 0x25ec20689570812 0x103630985a10d56) (w 0x10ee093811d1025 0x54c0f583930355 0x13b43b2856f028e 0x136c2268cd30ac6)) (q (w 0x69c0a183090602 0xdac458898e82a7 0x15cc0a9439386c6 0x424185898b11fe) (w 0xb242b9886282a7 0x2d441c98153107e 0x18c20a9c30911ea 0xd8c1b5898f0cc6))) (q (q (w 0x25ec2b988630592 0xe4e18488f516a2 0x196c2ec869f0051 0x342405085ad05de) (w 0x15bc4c7814706d6 0x20fc26d8cd30ac6 0x43c09189570726 0x2d4418488f502a6)) (q (w 0x2594185898b11fe 0xd8c18f8b108053 0x1af4652897b05de 0x20fc35982af0d72) (w 0x10401d88bb05c6 0xc0436a8109078e 0x59409c811f081a 0x48c4ab8a17131e)))) (q (q (q (w 0x23d449a810f16a2 0xc2c4c580290612 0x32c01c87fc82a7 0x77c0f283f912f6) (w 0x137435d82e30a1e 0x141435886b70d7e 0x1b54084889f02a6 0x285c4c781650602)) (q (w 0x43c5a8812312ae 0x262c014830911ea 0x22c2c340398616 0x141402184eb02de) (w 0x51c1fc8cb48087 0x137435d84eb0a1e 0x5ac527408b8dbe 0x1b545f3878907b2))) (q (q (w 0x2f4c17a886282a7 0x54c2ac85550ad6 0xec652897b0116 0x20fc02183e907da) (w 0xe419582dd08e2 0x48c4ab8a17131e 0x43c08f813902ca 0x170436a8109113e)) (q (w 0xc2447a8b510602 0x52c5f340398052 0x1b54276876502aa 0xec22688fc8077) (w 0x170408480390286 0xe6014830911ea 0x4240a1803b0381 0xee01c80290b82)))))))) (q (q (q (q (q (q (w 0x143c1fc83890871 0x26cc4ab84dd09d6 0x4e40b2812307c6 0xe601c803b021e) (w 0x32b44f7403b826e 0x172c25984af0087 0xcdc197864106d2 0xa448e8983074a)) (q (w 0x66c14d88630312 0x68c41f81a511ea 0x25ea045cb510072 0x13a45f388290dca) (w 0x66c01d808b12ae 0x170436a81090072 0x12b402140398052 0xe8c19785cb051e))) (q (q (w 0x63c1da82cf1822 0xae01580bc8077 0xac044854517f1 0x20fc01d88630087) (w 0x42448e89830c82 0x23d409f81410276 0xc24293895716a2 0x262c29e89350052)) (q (w 0x25ea045c0390a7e 0x22c1b5898f0dbe 0x22e18488f516a2 0x51c45d80a1107d) (w 0x2c9205ec4670796 0x1d4c3af82eb03ae 0x13942c682370a1a 0x12b41fd84928273)))) (q (q (q (w 0x2f409c89ef0b22 0x198c29b861d12e2 0x263c206891d0cbe 0x1eac405897b0132) (w 0xd941b4898b1306 0x8ec12787010d6a 0xd8c4bd8bd3150a 0x260c44f836b131e)) (q (w 0x7f440f409991ea 0x20fc04e80a10cc6 0x1ad405180990536 0x6144c7897b17a6) (w 0x255c47a836306d6 0x12546f44099926a 0x51c40980bf04fe 0x53c0a5869b0472))) (q (q (w 0x15140bf8185064a 0xac0478089011a 0x190401d883f10c6 0x24744c1808b0132) (w 0x4ec1808109113e 0x2d4447a813f0282 0xa4184852712ae 0x14fc4c5853d126a)) (q (w 0x12746f4408b8072 0x15ac0c3814703de 0x32c689898f1026 0x2662c5889f02f2) (w 0x204c11c85bd0bc9 0x157c0a5814d028e 0x2342a2809913c6 0x218c015808f0112))))) (q (q (q (q (w 0x260c320803b107e 0x1704084889f123a 0x23d409f81410276 0xc24293895716a2) (w 0x262c29e89350052 0xee04580390a7e 0x218c47e808f0055 0x16f42da814715ce)) (q (w 0x162c01d836b131e 0x4ec0a088f50116 0xa40848b510612 0xe429e853f1316) (w 0xe607c844c8053 0x251c023812312ad 0x138c1db403b8052 0x22e27f84fb09c2))) (q (q (w 0x25ec29685a90cb9 0x26644f864112ca 0x7bc4bd84131bd1 0xdac0238957030e) (w 0x25c19085408147 0x30c05d822908ee 0x162c04e877114c2 0x113418081270146)) (q (w 0x441b58099107e 0x251c0238957081a 0xc2447a80190052 0x1bd200cc98f16a2) (w 0x25ec18d86e50812 0x61c39181ef0cb6 0x145c204897a812f 0xec04b858b0133)))) (q (q (q (w 0x251c02389570a62 0x1b2204bc36b0052 0x19c39c89710c92 0x41435d81470286) (w 0x319c20785191222 0x145c1fc897b0dca 0x251c0238957113e 0x18744b840a38052)) (q (w 0x25c205dc0670e72 0x2ec39c86090bb6 0x11c4ab86e50cb6 0x1aec28d40bb80ce) (w 0x50c05d83f90c22 0x7bc32d897b0dca 0x28c2c581870e46 0x6414b804712ae))) (q (q (w 0x24d41b58029128e 0x165a051c98f012e 0x63c2ca8a4d059e 0x22401540bb95ce) (w 0x218c07c8813089a 0x178c152883f0176 0x260c051852d12ca 0xa5c0238957123a)) (q (w 0xdac01489470032 0x48c4c78097126a 0xa44a3804712ae 0x2b9a00ccb51001e) (w 0x3c443184dd1596 0x11c4ab8101027a 0xc2447a8029128e 0x108c25e82148057)))))) (q (q (q (w 0x30740ee80e101ce 0x208c3c984e10a9a 0xa3c12187a50fb2 0xb3c5f0832f095a) (w 0xed42e58c110746 0x24744c18ae7031e 0x255c5d18042812f 0x1c5c0148947008e)) (q (w 0x190441f80438032 0x23d404b88630056 0x103400c8b510612 0xe41658029128e) (w 0x190441f809710c6 0x255c165830911ea 0x251c2068b51008e 0x11c4ab81230052))) (w 0x109201cc029128e 0x12c41e48147036a 0x25e023895708ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,1491011),(4,66527433515093),(5,16979255381),(6,9408979023550479835298),(7,16912916544),(11,119860593524869),(12,1144052855965220985),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(20,16913178805),(21,9408974484213838553185),(22,8707894651364685815941),(23,257522056647699684107009564678),(28,76169005077718788207091774),(29,16912916631),(33,2810140286036253900713886147010336275254747191),(35,16912146517),(41,468426593351049284),(46,7181353014),(49,74357719601440902302056625),(56,140204644794407),(58,7564070381717485133959),(61,3837377671029682577413),(65,70126220906298579530875015),(66,671072082297528349),(67,140203236565158),(69,3911092592480604028934),(72,9445602259431875846196),(74,123703179010133),(75,5172638432976189991568306864758857),(76,9298158931028576116886),(77,139101711269940),(82,1153061705292939440),(83,16913473761),(84,999908529421893767),(85,468422194901843975),(86,38386863152499789184557109),(87,4990027413439234661082624713826367),(90,7969898751339095310469),(98,1139536612759576738),(99,7416370328338242347144),(100,1573027),(101,140200551743650),(102,4685803661178187157829537433280644),(103,90713400713236),(104,127008962699471),(105,6936696433976968110220),(106,1099005318041018564),(107,28412966872730374338822148),(108,116010960257179),(117,1135017066924613661),(119,3099179116718851145732),(120,9999917138),(124,118209647976595),(125,117110270566547),(133,66526292639811),(138,887264658506457141),(139,10256777048639016419346),(141,100615448461398),(146,963850594338021462),(154,8523368657785120546951),(162,139103322169537),(163,138553096519884),(164,981897982156128310),(168,66196437058138960729112723),(171,68010121102123462600966301),(173,139649050722388),(174,141304223694912),(176,9002984002601856114836),(177,70125667499474967975755911),(195,572008833883758630),(201,1139536614974365860),(203,126458468614348),(204,123151745204276),(208,8301953676907440742550),(212,76473118285205137123459217),(213,1013423728363749521),(217,837766849014022289),(221,114905475432480),(222,59243416400319521383055493),(223,140204712845519),(224,138551955177609),(225,118211795648564),(226,139103590490275),(227,127007083225174),(228,8486470664937690030214),(229,75566940564456010818404530),(236,2150185501824687082370019671310342),(237,76775349870719781553152165),(243,98967590576260),(244,9076811514592278274198),(245,7674764365205163180177),(246,1144031967391498361),(251,1139527817539190919),(253,8560329705974398378119),(254,100067236438150),(255,138544304267328),(256,126455515504774),(257,1139536064346128471),(258,140204712960188),(260,14905446628856040955950),(264,140204444541154),(270,140204712976574),(272,16711991360),(273,17614096561584327188257083269163991089),(274,617050328923709508),(275,32038895677780574146494492),(278,46733606690845),(279,139103590449315),(281,14647097636781151133702),(282,25995041347460474903633926),(284,102266259734690),(288,4990047236500344315688311944822918),(290,314468809722737115787904327700),(291,10805313564),(293,8191151596581332107406),(294,9003056068993060839629),(295,14905446628856175190060),(297,105016045478050),(298,1031448024156020871),(299,1153052362061512877),(300,9003074084491283112116),(301,5152286701149666038394332898271368),(302,8449613206687674122437),(303,1031441426750709908),(304,76471494859125663271723153),(305,17046528094),(306,10804756496),(308,1099008066954502340),(310,7637857358011517993096),(314,77380034168461628520775712),(315,631425288912419899384035377314),(317,68009752131199995640807559),(322,549710667369788644338594611334),(323,9372022455321329352886),(328,1139533864852758624),(329,4990042280206309504225031604060308),(331,138550613024902),(332,262468981064588184402272632836),(334,9408979019704268750876),(335,869296994543485073),(338,69825498669118),(342,1153048512093036720),(349,1008892638194090080),(350,534850247008262334054359171206),(353,67102135271651103980306574),(356,35738288889873),(358,122604070223934),(359,35737148063773),(365,1153061709118496958),(371,1108012517094449353),(372,4239536171769933726358021562695837),(376,76774685616783690067050544),(379,53332622712849),(380,999919526551486614),(382,73752998423698609201070285),(386,1148554809748283582),(393,33539064520742),(394,105015642783906),(395,1103486374928408733),(396,69825498570825),(397,8523368657784919367830),(398,69825297080375),(403,118211795779765),(404,972878135564599432),(413,1139523968308584512),(414,32038784983802034472189980),(415,140204712927415),(416,869298643609600157),(417,1139516821147631763),(420,1139514621251829917),(421,139104932913365),(423,1148536115432800413),(424,262473816140654823666065055750),(426,1153061708849963198),(427,9335083925129450070164),(430,77380661434360918514786424),(431,292768063861006357),(432,968374535534575763),(440,69822679785519),(443,1108004270018969747),(444,106115691282594),(445,106115690905654),(448,69825297276990),(451,1148522920622260386),(454,9408852906269715611798),(456,571992890830880815),(467,1148557008704381118),(470,8523395679932775022742),(471,752170963067977783),(472,9445881507353758081184),(474,436884902144081949),(475,262470492295739760873408970758),(476,436900845800628241),(477,9408884439714115428528),(478,125908377215123),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(487,76472970616640665281011764),(489,124809201172684),(490,139104932913368),(491,702640713217089569),(493,11953940565911115702276),(495,7969916788280344584325),(503,1148557008301646014),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,2150098845719558045365482201071620),(511,626472924587516475052981395657),(512,98531291608713162979352644),(515,76473708635022401366319169),(518,16912425065),(520,14160666644),(522,262463237633904823839481896966),(523,1035941177416278150),(524,1035945575865442438),(526,53332622811205),(528,8560329705973458854023),(534,589330793846625478553500041397),(535,626472621138103524637941620801),(536,1040450275608510599),(537,1040449725517078711),(538,9408884439711967797410),(541,138552894742660),(546,70126220906302428560302216),(547,515045625780947561594479673489),(548,140204444541144),(549,140204712976577),(550,138548264181897),(551,9408839394919600980130),(552,15053020595190753755202),(554,923326993851793540),(556,8523368657784918950023),(557,932334193106534532),(559,999917878962176183),(560,986377388634980484),(561,29140078272532),(562,9408807865323961450646),(565,119860593524843),(566,481942341511979081),(567,454899300049502253),(568,53330676514833),(570,999917328870744247),(574,116561655931021),(576,140203236532443),(583,1013429776751501447),(584,262463237818372264576107577350),(588,2039860),(589,851227062508625949),(593,1076479072627450006),(595,5704687635),(603,292763115857379348),(604,46733271146516),(606,262463237744594294381683556356),(608,1040453574143320214),(612,8560329699926614810769),(614,9076897086833690034323),(619,77378373754336014845100192),(627,9297771557680960929864),(641,127008023060627),(644,8301967167362673287304),(650,9408879935014238273736),(651,999917878962077846),(654,1013428127551529110),(656,9002984002601856082053),(658,118210050556051),(660,1153045214095024321),(661,118210990080145),(666,125908377215139),(667,74357719601440902302056622),(673,1099005318041018569),(678,52232909922324),(679,1139514621721690274),(680,135255031472338),(681,1112493574183149725),(683,1148555359436914881),(686,292768064733552672),(688,8191327264454791561351),(717,9445881518899099697314),(718,311992929939422362203222278210),(719,16711581748),(735,7748456756011550802067),(742,1135044009725116620),(743,16711901399),(744,9445746397715736666272),(745,1148544913472233662),(750,140203169407180),(752,32038895677780574146437148),(753,572010483352526865),(755,9335016377178527531072),(756,116561185243190),(757,571992890830938144),(758,118209647952019),(759,604185167070210948325499510932),(762,1062977070777794724),(765,9408654724793481052317),(766,5192928277476289123064483268444294),(767,1035942826683719814),(768,139104932782281),(771,1121530463003615447),(774,1148536114761842854),(775,9408879921819226218658),(791,15504023715),(793,35737684910097),(795,15101255878),(797,140204712976567),(798,9408979010355669147810),(799,69826371149886),(800,53330676531217),(802,74356280566225577106915463),(810,76473118411324069168709764),(812,1135037413527748780),(814,8523395679932774629508),(816,9334710100518767632471),(823,9408884439714182652111),(824,139102583545977),(825,9445746394417134674080),(827,4686022491054524137479),(835,1044961022799421613),(836,9335034403677772824780),(844,1148557009174143191),(848,302087596051906424127971934258),(864,74356870735914802328141919),(868,8707894651364148945029),(878,1153045214564909201),(886,9408884439714115485872),(887,9408979022453518377122),(891,76473265890690621108625570),(892,140203236565190),(894,9335083936125573103778),(897,9408947481311798935702),(899,139654890217658),(900,8781713156155114905767),(901,74961813071872313356689428),(904,574473998380395573308752715798),(905,1148557007630278818),(912,8486484173537817460935),(914,47832917008403),(918,1153061708313116862),(919,1135032463845400645),(921,1148557009912447198),(924,4464566976134219612168),(929,8043748802220925706402),(932,8449626711987857039533),(934,1121527164670107874),(937,51682885427219),(939,140203236565127),(940,1787965337157812228),(941,46732801245204),(942,1751958533056086060),(943,1823994134176776196),(945,1842008532686258180),(946,7748447747163028619411),(947,3837377684225969987616),(948,1153060608197230779),(949,65894390187780076672786567),(950,9003051565393433362596),(951,125909182521477),(952,628940642424331268322118254734),(953,1026903737162039396),(955,9335083949869669720237),(956,67),(957,75264155684696749931675782),(958,454910296507981844),(959,623997043697225916068012851396),(960,1153060608666992819),(961,3350807),(962,126455515504783),(963,65289927088805083517845558),(964,4949472509843348838667799039115412),(968,2150158270771006118239079124811820),(971,71335183677961896652873934),(973,1148557008704381135),(974,140204645851302),(975,972894631259168916),(976,1769972931565568044),(977,125907840344228),(978,1783483730447679532),(979,633901772974213054942042914868),(980,262463237855265752723526688774),(981,1842030525603495980),(982,140204645851175),(983,5192928284428424283132886750036124),(984,1148544911525945506),(985,1139547059529613432),(986,1139534414608760884),(988,571992890495377430),(989,32038895677780574347837468),(992,74960116002972966844801046),(993,9187519004480523280566),(994,144297005242303993884846205946232215584774),(995,3252549),(996,9187519006129790722230),(997,16912932928),(998,9408654726442077364369),(999,1139536064278200407),(1000,851233660249554973),(1001,1139528367697477686),(1002,1040432131183337622),(1004,14942340130748496445506),(1005,7969714098256210960517),(1006,14610298737421724516418),(1007,9408879931166014644374),(1008,8560248631284561657991),(1009,7896071221203576725568),(1010,9335016377178527694912),(1012,3318097),(1013,999917328870719671),(1014,5050891988826462693983510668411012),(1015,7674777876553801015432),(1016,1139533859148005463),(1017,5132024103121443089840329350086788),(1018,1139547060267761784),(1019,9150661540731674001528),(1020,4949482416688578074037550645952645),(1022,74357498236005667501949079),(1023,117111814070405),(1024,9408979015303471472802),(1027,1026900988382969956),(1030,900800198816596040),(1031,954843394345042004),(1032,864771401797632064),(1033,138548264091780),(1034,1143994578694602878),(1035,963850593599782998),(1036,819735405523927094),(1037,126453636186244),(1040,657604719426961424),(1041,486445941139349577),(1044,1108005919353659542),(1045,1139528365549494324),(1053,468422195505561607),(1058,9187509997279993299076),(1059,9335151506615074193608),(1062,8523409190731657134287),(1063,1008886589873487968),(1071,32038895686789422668619804),(1075,436884901539848209),(1076,950370033166598281),(1077,117659824758836),(1078,139103724937380),(1079,626472016786270549667090981026),(1080,40878548093526022308924255237013413970),(1082,1139536064413335652),(1084,3837377668281373466660),(1085,126459139006569),(1086,8191210155471317213326),(1087,55529028624404),(1089,76471273520688934074892316),(1091,3837170492802037235748),(1093,2576128482901506738140630264987654),(1095,454892702778236933),(1097,17114456257),(1098,139103322095700),(1099,1148557009174118615),(1100,139102516789344),(1101,140752589545673),(1102,1153058410180960457),(1104,468414496642482183),(1105,9335097462319832735945),(1106,1148557009576493229),(1107,499942443484299308),(1108,9335083933376794034340),(1109,468429891147628597),(1110,139103656943703),(1116,999919526551462038),(1117,468427692459982865),(1122,9076622340864584368191),(1123,1148538314254688406),(1131,572024230267854903),(1135,32038674285319895036256262),(1136,1134992872366907445),(1144,9150242665829321703544),(1148,1117003218305491064),(1149,125357748330601),(1150,1135017066924613697),(1153,127007486189734),(1155,8449581680390435315848),(1157,9445872504002324045969),(1159,1117012568181407864),(1160,9076798003793396162710),(1161,9445881522749001294014),(1162,136902083084340),(1163,9445804950009323200717),(1165,1116972980930379896),(1169,17282012711237326575327518455906025508),(1176,16911958070),(1185,4990064567963310287404148496711814),(1193,382838957366747165),(1210,122060220833975),(1216,454899300049330196),(1218,16913014838),(1227,6383316631413488566420),(1230,139103321096220),(1231,1153061708313116883),(1233,9371972920119111884869),(1235,34088551882774),(1238,140202229817554),(1240,10134519894),(1243,130306355789908),(1244,9408979018605227597986),(1246,119305065365576),(1247,70126220505421030774784055),(1249,1153061706232332450),(1251,9445804952206936891567),(1253,119303454769224),(1254,468429892288585764),(1255,9335151505515361149124),(1259,103915929772164),(1260,9445881522748867313852),(1261,999917878962102407),(1263,9408852905719019782279),(1265,855770251199168654),(1266,81919253839900),(1268,30240126828564),(1269,139104663568468),(1270,1143996227424780340),(1271,262470492037476332793191841836),(1273,7933005284632488460420),(1276,972863841108033671),(1277,8560262140434176327816),(1278,76473708716133930815651940),(1279,1153058409308528856),(1282,88521222914112),(1284,1013428677844263047),(1287,9445872507302470000848),(1292,292763116192899092),(1293,292764215905853460),(1294,55531042054197),(1295,32989040254996),(1298,999917327528231054),(1299,9408947493956988068030),(1300,136903425425460),(1302,571992890495352870),(1305,8560320698775009566884),(1306,8560262140434176311432),(1308,572010484829143110),(1309,1139547610493419735),(1310,33551602609416438540681262),(1311,1139537714687410376),(1313,572008834085085206),(1314,1148557008704020642),(1315,292763116058705949),(1316,436900845800923153),(1317,9445881522749001547998),(1318,69823350824992),(1321,32989040255012),(1322,9334908288592877379741),(1323,55531042127945),(1327,34088551882790),(1328,628940642424331266672850813070),(1329,9999917124),(1330,486445941139349572),(1331,1040449725517078678),(1333,468429890140897318),(1334,571992890495377446),(1335,1153061709319749815),(1336,46734747541533),(1337,9445602264933595480221),(1338,69822679752751),(1340,9445881521099734106327),(1341,8412616123095850721344),(1342,77380034150470326601253037),(1345,100067437764742),(1346,1148555905367113890),(1347,9445804950007846592688),(1349,77380624464302782478155950),(1354,55531042054164),(1355,1026940575633997924),(1358,4686022485559046840364),(1359,8412616117598292582454),(1360,97311141642272),(1362,1139536614907257008),(1363,1157562008733728868),(1365,981897982156275784),(1366,109963444289600),(1368,69825297104947),(1370,631424986976067851716553605270),(1372,1148553160883396798),(1373,8191286718314249896081),(1374,9002984003701568995476),(1376,9445881522749001547966),(1377,140202833797265),(1378,30240126844950),(1380,69825498636320),(1382,7674624745369370738828),(1383,999903581619470359),(1384,5192923327529889717900547305373858),(1385,1148553160883421371),(1387,7674566190327676371077),(1388,141303956013140),(1389,1139534414608859200),(1391,936844940499099784),(1393,113260906021007),(1394,1153061709118496990),(1395,53332622712861),(1397,1153052362061488304),(1399,1918587496001439842308),(1400,1918587497101152796676),(1401,1121523316177813670),(1406,9445746397715736682656),(1407,9445746394417134698656),(1408,9445746394417134690464),(1409,9224227824150620029085),(1410,7969930299079226622021),(1411,126457259958377),(1412,1153060609606852796),(1413,9076843046387410083975),(1414,972894631594852533),(1419,9445881522749001416894),(1421,9408852906269715513494),(1422,1040457422433992870),(1424,68916188101871350077071460),(1428,69826370822199),(1429,292763114984939537),(1431,609136323133309965396133789758),(1435,9261364533069014925476),(1439,9372085527155850346583),(1440,8523368653936024666308),(1441,1130507972356915350),(1442,69825498669088),(1443,140204712845502),(1444,1153061709319692478),(1445,6715317451105015078933),(1447,140204712845505),(1448,16912916534),(1449,74961370777932934717407352),(1450,76473708644076886601162872),(1451,981897982156210240),(1452,47832447205383),(1454,1116972980796063751),(1456,1148524020469465248),(1460,972895730905170070),(1461,1117010915222388856),(1466,4021795574921199894572),(1468,32038895664264827462058000),(1469,454903698095996936),(1470,279253416822579237),(1475,4685909879624235933725),(1476,1144032512986611838),(1478,58830852235300),(1479,1148557008100319422),(1480,13503588686183512129582),(1482,7379508363184359145493),(1484,954862087519248519),(1485,1153061709252640958),(1486,1139547059462455416),(1487,32040260844939413081341956),(1488,9445701345220747591734),(1489,138553432137854),(1493,141299458506806),(1496,968378385771675814),(1497,9445881510651621875888),(1500,69825297129531),(1501,17248010304),(1503,139102516789276),(1505,1148544913740849353),(1506,1022376496021151780),(1507,103908211408928),(1509,139104932913377),(1510,108312969494662),(1511,57177154953221),(1512,14905446628856040898589),(1513,1148555359436914878),(1514,1040449725718405270),(1515,7969961829224622252167),(1516,105011884277854),(1517,468429892288651341),(1519,257511477439793238003758972932),(1520,14905446628855638130717),(1524,1148518522240155798),(1529,62870636594536925292011662),(1530,68010121088617062100770900),(1531,127008023109777),(1534,468414497783316497),(1536,722988418703555089213396664324),(1538,1819512527936503857),(1539,1031444175731146949),(1540,2150150837085366486082543669100548),(1541,140204712566957),(1542,981902380337037398),(1544,53331481927712),(1546,9408947493957323702462),(1547,55529364185141),(1549,21103644601263457654040081686669410348),(1550,6107603012),(1551,14905541226988472598560),(1552,1139547058992291960),(1555,1153027620231151761),(1557,8523368657784785150088),(1558,1117012568382709880),(1559,125357748953220),(1560,604183655912936430039030988932),(1561,1008923424519667808),(1562,9445746397715736690881),(1570,122408425186410819356295234),(1571,436900846203641888),(1573,1004420928095387712),(1577,292768064666525749),(1578,968391031363379333),(1580,9076770979996205965513),(1582,74357498236005667501949062),(1584,15089914069593136472110),(1586,8191327264457543311495),(1587,69823657410009289765077124),(1592,3837359659931050475552),(1593,569517405508739995735025655944),(1594,423386197419933718),(1596,981901280825409620),(1599,4219246330294658346999938901147780),(1601,7674566192526900969608),(1604,17114521813),(1606,1044961021390258340),(1611,4990042280206309504225034221305990),(1612,571992890495352854),(1613,9408852905719624155286),(1614,549707644132965457773498335366),(1617,1121526065091354820),(1619,9076770979996407218326),(1620,136905171460325),(1621,3837377684775725768740),(1622,53332421566496),(1629,572010484829003805),(1633,7932955736241568268438),(1634,140754602811567),(1638,8449581680390569533588),(1639,1153061707440578750),(1644,382841706145816605),(1645,999917878962151559),(1648,1153061708313141438),(1651,140754602811582),(1652,77380587633871627314798765),(1653,1148545463832068262),(1655,571992890830938160),(1656,9076770979996205965462),(1660,972888030498160785),(1661,65894242622850078675615876),(1664,140204444541157),(1665,633902377916810261919564226722),(1666,7563957791726800871560),(1667,8302034716959037333646),(1670,2576128490155799620174094440783916),(1674,981889732597473426),(1676,139103657697308),(1677,549711270947254737214635131022),(1678,1013431976379072695),(1680,9445872506202622533789),(1681,119311306784854),(1684,1121513419298078901),(1686,572010484829167638),(1693,1148544913942175945),(1694,136903760986196),(1695,9445881522748867059900),(1696,70126220951342272520568966),(1700,1031442526463664276),(1701,1026938368556441637),(1702,1135017066924613713),(1706,1071984268623061157),(1707,572017632325853246),(1708,1008926177124515936),(1715,292763116192956445),(1716,999917878961954963),(1717,9445872504003733618864),(1718,5192923329947888899567644306800796),(1719,55528894382100),(1726,57177826041861),(1729,1022421581635739802),(1731,609138438938087850119729102982),(1734,959377231616049297),(1736,963883583378350217),(1738,81917307691044),(1742,123709488275639),(1749,9445881521099197178046),(1753,9408965512754617917662),(1755,53331213426705),(1758,1035941177416278183),(1759,136352328237109),(1762,55529364168754),(1763,69825498636368),(1766,1035941177416278159),(1767,454910297112125460),(1768,468429890946179080),(1769,468429893161099269),(1772,14905541226988472623148),(1773,67102983902946036691419280),(1775,35738289143825),(1776,972863841108107399),(1783,9408695262138332397718),(1785,139646432968758),(1789,1139536613296603300),(1790,125351036977206),(1794,46732935602181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27404f81fd010d 0x10a4037897b107e 0x14c24584870e5e 0x645a882e50836) (w 0x255c0918185081a 0xd8c0148947008e 0x28e2c589650072 0x23d40c7804310c5)) (q (w 0x19c037883f0612 0x251c02389570246 0x63c00740438052 0x1d2414485fb10c6) (w 0x147c35b86bb0e62 0x172c021842907f2 0x645a886e1113e 0x255c0918185081a))) (q (q (w 0xd8c0148947008e 0x19f4513400f8072 0x105c2fe88710a3e 0x27c0fe80870c92) (w 0x1cbc0078d4d013a 0x30740a380f1078e 0x28c2ce854b09c2 0x48c2328185012e)) (q (w 0x1c5c48e89830b16 0x106c02389570dc2 0x103400c8b5105ca 0xe41b18029128e) (w 0x1e744b8400f92ca 0x27c04e81fd14ae 0x48c0c2841b1a9a 0x1c5c5d1803906c6)))) (q (q (q (w 0xa44a3804712ae 0x25e00c8b5105ca 0x105c39c808712e1 0x10c26e851f07f2) (w 0xa5c0fe85c7012e 0x1b846a6809d013e 0x11945a882e50836 0xe41b18123030a)) (q (w 0x255c00c87171746 0x17140148947008e 0x25ea007c965001e 0xac0a181c10a06) (w 0x3c49a85310076 0x251c023895712ca 0xe32007c0190052 0xae296811d09e2))) (q (q (w 0x14b44ef82970285 0x64007802b0382 0xa44a3804712ae 0x128c6d940398076) (w 0xec1c686b70b4e 0x6400786e10a5a 0xa44a3804712ae 0x1ce436489708087)) (q (w 0x1584033844d0102 0xe449a802b0286 0x2c6c1fc838d0d76 0x7a4021814708fe) (w 0x642d386e10076 0x251c02389570a5a 0x17e2015c00f0052 0x13f44b883c705c2))))) (q (q (q (q (w 0x24d401580dd1b9e 0x1aec26e86a90072 0x10c0a3847f071a 0x64370803b03d2) (w 0x251c02389570a5a 0x262a007c00f0052 0x3e00780198616 0x3ac2c585310131)) (q (w 0x66c0d188630b8e 0x62402389570246 0xa60148947001e 0x3c01481a712c9) (w 0x34343c18116801f 0x1a7c27084e308a2 0xae3a785288053 0x6ca01cc3830ba5))) (q (q (w 0x1b14303403b8552 0x2060918cf08087 0x25e205807f0579 0x145a04cc32b02e1) (w 0x2c2c62e4097812e 0x164462340a39b22 0x2f60468acc8177 0x2fe20785a51a39)) (q (w 0x167c45e882b0f6a 0x211a075c8b3117e 0x22bc1e786cb0136 0x3ae45f80eb1182) (w 0x22f407581c310d5 0x87445f40eb8b3e 0x1d04048411781d6 0xe3c08b40918e2e)))) (q (q (q (w 0x14c404b40eb81d6 0x45e07f87da812f 0x135a075c0eb116d 0x70c415411d8e8e) (w 0x1b2c42388b68273 0x244460809b079e 0x24645988bf115e 0x244075859f061d)) (q (w 0x167c09c88bc8123 0x1a32048c091117e 0x69c048409b8c92 0x1d1429687a681d7) (w 0x2442cf88bd1056 0x3732048c0eb117e 0x122468640eb8942 0x287c1c0871b0672))) (q (q (w 0x13fc34b84e108d2 0x4e62e280e914e2 0x2154573830911cd 0x1d14507413d9296) (w 0x5960f8888682a7 0x1c520b5c5ab15f9 0x31455241b38dee 0x1cb4129868e836b)) (q (w 0x30342d586690986 0x191c58485650aea 0x2420e0c6fb110a 0x15c449c41c38612) (w 0x253a0eec85501d2 0x1b2c0da8571108e 0x15e40ee41b5910a 0xac40da894d1ade)))))) (q (q (q (q (q (w 0x253a0dac303119a 0x15d460641dd843a 0x187434341df8aca 0xc3e742378bb6) (w 0xa2608f87728487 0xa5e2dc85b3152d 0x12a215ec28902fd 0x15fc4b840b7816e)) (q (w 0x131413d80c285bb 0xa2c05c84a884f7 0x2da05cc9730cea 0xba406140b780b2) (w 0xa2e403805500be 0xb7449e800b12e1 0xa5e0478297129a 0x52c14f828b152d))) (q (q (w 0x60c43e8185029e 0xa5c044808f033a 0xa2e446808d06f2 0x201c38282c71605) (w 0x27454b82390682 0xde414580a1013e 0x224047808d111a 0xb1c0b78b028517)) (q (w 0x2a5c11c88070e0a 0x2234050809f013a 0x5be044808f011a 0x9ec4ad8d2d0171) (w 0x154030805f129a 0x43c54b88070262 0x6140a7814b0472 0x22340b7818310fa)))) (q (q (q (w 0x224047808d033a 0x2e614b82dd127a 0x30c24a828900c9 0xa1c13f8279016e) (w 0x223406583150472 0x8c41448a6080cb 0x2234065831500ca 0x2a5c0a782bc80cb)) (q (w 0x224047819d00ca 0x23405c828b052e 0x201c0a582bc80cb 0xa5c044819d00ca) (w 0xc8c0b680da80cb 0x2a5c11c880709e6 0x28404f809d02ea 0x22405c806502f6))) (q (q (w 0x196446808d011e 0x5c4046c34912e1 0x674446809f01e6 0x2a5a047c14b00ca) (w 0x15540608473092e 0x3cc446817104a6 0x1940ce808f02fe 0x232047c2890296)) (q (w 0x6740a5817d013e 0x2360478289111a 0x28454b858112e1 0x34c0c0817d0aaa) (w 0x6740a5808f011a 0xc04048406580ca 0x255c0238946811b 0x11e0058046811f))))) (q (q (q (q (w 0x3334519803d1089 0xf629d862d07c2 0xde41bf864b1515 0x16c448840b78752) (w 0x148c43740b98dc2 0x604252817c81a7 0x4c6114865881b7 0x5b64a78095127d)) (q (w 0xdca0b7c353184d 0x22b44a741758f7a 0x5f63f8894a82f7 0x2532069c6e901a5) (w 0x1e840ba41838486 0x104c3fe845882eb 0x18e03186908463 0x307a121c5331199))) (q (q (w 0xf2104ca4d0412 0xfac00b403d89d6 0x9ee053896484f3 0xa1e429800b10a9) (w 0x762144c6bb0635 0x1a320ecc3a106da 0x4c654181fd0262 0xf54283853f0fa5)) (q (w 0x236c1ea824311b6 0x160463c4243860e 0x1f64104428b8ada 0x15c33f843e852f) (w 0x90c1728af30ef6 0x11c4ac429f8bb6 0x263c29983d4857b 0x1cc1e142bd857a)))) (q (q (q (w 0x263a16ec143022e 0xaf44a4853f07aa 0xba63ff8c30857b 0x44e08983fd0a21) (w 0xb5c11ac04d0469 0xac41b587b914da 0xbbc11a82ec85d7 0xb3463342358562)) (q (w 0x24ec005827a859b 0x1124299853f1296 0xc2c59f894a85df 0xbbc13d83d50a66) (w 0xbbc5e5827a85df 0xbbe1ea88f484f7 0x140b28b5906a1 0xbd60ea82b105ca))) (q (q (w 0x7fa180c53305dd 0x7fe18088e70016 0x7fc472853f05dd 0x250c05189f883ff) (w 0xb9436c874d0cca 0x4c2051c6230486 0x12fc20289030fc2 0x48c5b441318cca)) (q (w 0x7fe18681fe85df 0x2732180c0170fe5 0xc1415e430f83aa 0x7fc121836306d6) (w 0xa243e1431f8c46 0xa2612182e50a5e 0x24f2190c5330891 0x1b0c005889d0406))))))) (q (q (q (q (q (q (w 0x34044b8894d154e 0x21d2190c7170642 0x25c41ea85330a7e 0xc963328ca90647) (w 0x13a4386847f0efd 0x9ec2e08c070f2e 0x14cc4ff861f0bb6 0xd441ea894686a3)) (q (w 0xd4619183250a66 0x24e21b4c5e3105d 0xc8415e836b1aae 0x9ec654865b03fe) (w 0xc2c3f6436d8486 0x904008801d06da 0x90c17286d906a2 0xc8c30f85db064a))) (q (q (w 0x194c23c8ca286a3 0xc8c192808f0d12 0xb321b6c35109ea 0xf5406a83eb0876) (w 0x90c1b583950192 0x1b140ff8321057a 0xb362998ca90cb6 0xc2c1668301028d)) (q (w 0x187c1a884f506da 0xb3619283230bb6 0x150c0a383ff0d11 0x1f244ff829f093e) (w 0x1b6436285db1952 0xa7e313824305ca 0x151c14f83d512e1 0xf54047429f859a)))) (q (q (q (w 0xa7c2a3830b007a 0x255a01ec3230bb6 0xaf41b583d51aae 0x32a432d81ff0642) (w 0xb36121832304f6 0x23c1f886471945 0x90400882cd0a7e 0x90c17286d9007a)) (q (w 0x176c14f845708ba 0xfc201ec3230c3e 0x328c0208bcd019a 0x27fc11886790be6) (w 0xf429987c909de 0x1b142ed861f1952 0x1b6414f84570646 0xe54064824305ca))) (q (q (w 0x19942e6403d83fe 0x51c0798150819b 0x10ec22c8cf11026 0x1864655894682a3) (w 0x2af2118c1d5126a 0x54407f8231022a 0x1a9c35e86bb0bae 0x24d436c80cd0e9a)) (q (w 0x7fc6b388630c46 0x2440ea82430562 0x33601e86eb0032 0x1aec2eb87890461) (w 0x8c208ac5df0d4e 0x13a417441518c7e 0x1d3432d81510d8e 0x218c31185df022a))))) (q (q (q (q (w 0x7fc22482bd1ace 0x75412182b1063e 0x1df44a34115807a 0x54649a80dd0206) (w 0x33422984570229 0xac46b3886302a2 0x1bac00c809103aa 0x33612181ff007a)) (q (w 0x28c08b86bb1861 0x1ee441f8265021e 0x255c36385931492 0x218c0a880cd011e) (w 0x9ec22482bd1ace 0xac449a85df03fe 0x6404881d50486 0x2152051c03d0dd6))) (q (q (w 0xf5405140cd8afe 0x2440ea82ea8147 0x28c01e8d3d0616 0x2f1208ac1ff0486) (w 0x199438a80630c86 0xd2411c828b0dfe 0x188c485814115be 0xb9436c84ab15b2)) (q (w 0x90c0ff83950192 0x14fc04786190d86 0x9ea031c03d0a66 0x99441780631b8e) (w 0x359c14385931492 0x90c0ff827b0562 0x23c005803d03aa 0x249451485330a7e)))) (q (q (q (w 0x14fc04781150016 0x28a2031c0a30a66 0x14cc29f808f0016 0x229406541158146) (w 0x188c18282d30656 0x32408a82b103aa 0xf412181ff072a 0x14cc29f808f0d86)) (q (w 0x45603182bd0146 0x186410885d71955 0x18c15e803d03aa 0x14cc08a89271a7a) (w 0x27ba031c4990146 0x4c40a340a3865e 0x359c431856b0afa 0x189c2ef81ff05ca))) (q (q (w 0x75412182b100c6 0xf437580190122 0x48c14440198696 0x6600c8063011e) (w 0x18c00c854707a9 0xf600b8cfa8033 0x18e472800b11cd 0xf208ac6651129)) (q (w 0x6b4339403d803a 0x5462d98d588263 0x6b6278812d0a31 0x10620ffc7130121) (w 0x16f455a40a98152 0x8c62de8aba8423 0x906201853105dd 0xeea096c12d0a2d)))))) (q (q (q (q (q (w 0x301c13442438c4a 0x1ca213dc6d10c8e 0x166a144c66b138e 0x404048429f8b76) (w 0xaf60d187da8203 0xb52160c2c10121 0xe9413384b70f22 0x1a9459b42cd8742)) (q (w 0xbf636882fc85d3 0x2502180c38f06a9 0x2cfa182c9830006 0x35f2185c44b0612) (w 0x105411380d7047e 0x222c12280ad06e2 0x1d4c18e83090122 0xc1418585930226))) (q (q (w 0x112c4a483950216 0x232a06bc0090006 0x164c0858303015a 0xd3404880090656) (w 0x19ec29b40ad8006 0x154c58187150d7a 0x47418b82a10dfe 0x18944df83630766)) (q (w 0x220417280d7124a 0x2b43a380090006 0x20ba085cac90312 0x214c312818d0352) (w 0x232c06b810b124a 0xc4408ac90606 0x2252056c0ad0012 0x2cfc49f410b9136)))) (q (q (q (w 0x141c0be889519ce 0x2522089c00b0e8e 0x141c0bd80ad0896 0x1b2c12c40ad8016) (w 0x24940c189b70dfa 0x141c30d893f0c2e 0x1a4a0d4c00b1102 0x193c11fc17b0c3a)) (q (w 0x1d1c0898379054e 0x60c44a84c31102 0x2b40be899d05ea 0x2c04889410352) (w 0x26fa056c3090a0e 0xdac283817b0c4a 0x5f43a2810a8227 0x141c05680630226))) (q (q (w 0x13445fa410b8016 0x42608480908227 0x4320d4c2e30121 0x3d4048410d8596) (w 0x3f607e809081eb 0x242082c1050121 0xb84048424585be 0xa86367809084b3)) (q (w 0x24216fc6d50121 0xafc04842e18da6 0xb8e1a28090857f 0x242184c3470121) (w 0x79404841e183c2 0x79e16581e683cb 0x242185c3590121 0xc9c0484317961a))))) (q (q (q (q (w 0xc862a78090863f 0x24207cc0f90121 0x302c04843238c7a 0xc9e6398090864b) (w 0x2421a2c5ed0121 0x315404843478eca 0xd2e3e680908693 0x2421a6c2cb1731)) (q (w 0xb2c32a43519106 0xd661658b9486ab 0x2421b6ca450121 0xb2c59f43739002) (w 0xb6016809086ff 0x275a1c4cd290121 0xd5c04842cb8596 0xe363bb809086af))) (q (q (w 0x2421c9c42d0121 0x4f4048400f801e 0x24611b8090827b 0x251411bc019127d) (w 0x6d60da81c28777 0x3fc0de43cb811e 0xdbe1b7888a837b 0xf3e1dd800b129d)) (q (w 0x6a21eac14b08a9 0x1d7a15fc2bf05c6 0x3762171c4bd1142 0x63c3ec83b5059e) (w 0xfa6064878687b3 0xff663a87110a21 0xd8c1b583a71291 0x8740858948874f)))) (q (q (q (w 0x23941b180d7124a 0x2b41dd40d7874e 0x16c439340ad9272 0x236a085c6e10e02) (w 0x251c4b289571b3a 0xa8e151868e874f 0x17c21ffc6191399 0x100e1ee86490c56)) (q (w 0x1dc29881270285 0x3fc0798454824f 0x3360668956880b 0xcd442a857912ad) (w 0x255400c894e881b 0x2b04129868a8827 0x105e102894c84a7 0x1cd41028cc50641))) (q (q (w 0x15a42bd8c0d110a 0x187460b894c8833 0x2d84606832b15d6 0x174c3d886630b6a) (w 0x224c1c18741110a 0x10b60d281c3129e 0x10b621683031199 0x40c12f443b91ce)) (q (w 0x21a429e890684bf 0xf2224c3bd0a6a 0x13ac2248473097e 0x1884041403d877a) (w 0x10dc03b83c08107 0x62405444378882 0x15a420584e70b96 0x20c21e85550ab6)))))))) (q (q (q (q (q (q (q (w 0x106c2ef8077003a 0x12fc23984ab09ea 0x1b44290862b086e 0x14f401e8535077a) (w 0xd542c3408387c2 0x13540418461078a 0x1484315843708e6 0x14f401e831704be)) (q (w 0xf843688535077a 0x1860308644807b 0x333a041c6af1829 0x12c3b140a98e7e) (w 0x29e2b880a684bf 0xe4a11ec23d14a5 0x14b422f4317811a 0xef62ae83a086ab))) (q (q (w 0x25a1f0c0e90971 0x4bc28f40978246 0x269a097c6e909e2 0x22a205ca5f009a) (w 0x37641da44378466 0x112653181a8887b 0x112e21584850e71 0xf2a22bc61b1141)) (q (w 0x2b21e5c4f50016 0x2b60a283cb0ae2 0x24940058145124d 0x640cb43cb8ae2) (w 0x2c1dd4459921e 0x11762b887b28777 0x11a6497846d12d5 0x11b602480510e71)))) (q (q (q (w 0x106c20982030775 0x11de3cd88948777 0x7ac36e813b14c1 0x16b405081b70e8a) (w 0xb243cd882f0226 0x15d42b2899d112a 0x35c05682e50af2 0x2b43f2800b0c36)) (q (w 0x44e1dd861b02f6 0x1ce223dc579050d 0x1d7c1068299009e 0x2f844e68a5705c6) (w 0x1419b815f065e 0x39c070861b05ca 0x112c5ed84ba809f 0x1fa43af806b0856))) (q (q (w 0x27320afc3cd0c36 0x301412782b716fa 0x1414a829b02be 0x39c070861b05ca) (w 0xd8c67381de81cf 0x1d1407382f1073e 0x254402785c105ca 0x2b430d87e50306)) (q (w 0x15e442a84ff0776 0x60c0898939079a 0x5ea027c5710776 0x1d1426d868f022a) (w 0x2c001828d136e 0x44e0c5847a81cf 0x4560e6886d02f5 0x39c30d804f0432))))) (q (q (q (q (w 0x20ba073c04f0bbe 0x179c00180e70226 0x8fa073c0ad0016 0x26dc417874509b6) (w 0x13c2ef828d0536 0x2b400585e70006 0xc06b817a8227 0x300206bc00b0c36)) (q (w 0x6545e8833703e2 0x1d641bf87950f1a 0x1b403584770ebe 0xe7c073817b00de) (w 0x44c06b87250746 0x170417280050c36 0x179c182804f0bbe 0x80a036c0ad0016))) (q (q (w 0x1b8414f40d780fe 0x189426c8d5481cf 0x1094013825e8227 0x12c577415f8856) (w 0x9e2158425004e 0x12e4a4800b12b1 0x233c46580951199 0x5c13c8c8c8407)) (q (w 0x20bc0058830841b 0x8b43368320847f 0x130c1d2828d0d1e 0x22142bc81df10aa) (w 0x1d1432381b511ce 0x93e2b889390656 0x20c40f583e10641 0x77c42a84c30316)))) (q (q (q (w 0x15c449c85790aea 0x6d44738885049e 0x23320c5c1a70656 0xb241b5824f811a) (w 0xe3212fc8551062 0x8e40608aa508fa 0x97c0f580a10076 0x239c44281a7045a)) (q (w 0x1da40e08959036a 0x15e442a86b50aea 0x1d1458481df0986 0x3060c585711272) (w 0x304493804f049d 0x10346a588788317 0xf3430a818b129a 0x253449385711272))) (q (q (w 0x226a0c5c4130182 0x62e0ef818b0e8a 0x25620e0c1a31575 0x132c21c41df8876) (w 0x23ec58e8b0684bf 0x7de2bd81f684f3 0x198c28a87b1150d 0xa6630e87410df2)) (q (w 0x16dc33786b50aad 0xb8e2dd8038853f 0xb8c178c17d12c9 0xc3a171c01912c6) (w 0x16e40a843378c2e 0x1bec3708a7882a3 0xd9c14a87aa871b 0x293463083a1074a)))))) (q (q (q (q (q (w 0x10363278ce88777 0x10ae2aa857b1819 0x54e26a862b02a5 0x112e46680030fa5) (w 0x5262c0856d0291 0x11de11a840b0115 0xa3c14a82b70eb9 0x3b410b8a2d0eea)) (q (w 0x1c00081f500d6 0xbcc5e78af08003 0x1b943608b2e800f 0x400381ef1036) (w 0xf4c01083c108ee 0x1a24235801d002e 0x186c1b583950192 0xa2a000c00b0632))) (q (q (w 0x5dc28f40078afe 0x3502005c11b0dd2 0xcdc40640ed8c4a 0x198440b85310237) (w 0x3b40cb4177900e 0xb9419b8aab01db 0x205c1e281770f0e 0x118422d83c10cc2)) (q (w 0x14120bbc80708aa 0x1b3429387871b2a 0x205c0ea8177101e 0x201c1df83c30cc2) (w 0x65e1e0863682ef 0xf141e082e501d9 0x3b622a846108b6 0x2242145c6cb139d)))) (q (q (q (w 0x206215bc3bf038e 0xfd219bc303015a 0x11c40742b7856e 0x71c61742b7856e) (w 0x204a1e9c3bf1122 0x324186891b0006 0xade1e982b7077e 0x23121e9c62f1121)) (q (w 0xf4c1df43f58dd2 0x365455e42b7856e 0x19c418185271032 0x70c18681d51236) (w 0x1b3415b822f100e 0xefe06488131102 0x224448d81c70235 0x8bc40381c3061a))) (q (q (w 0x3241df8047056e 0x204c0bb80c99026 0x70c186891b0237 0x191c06785f882ef) (w 0x1e1c55e80dd02ee 0x246c00188170a4e 0xadc1e281c3061a 0x33e40986cd0192)) (q (w 0x1e1c55e80850045 0x32415b85270afe 0x33c40888130d9a 0x205c0018458810b) (w 0x1154230845b010a 0x246a042c8130192 0xc7c1c488170006 0xf0c40982b7010a))))) (q (q (q (q (w 0x3b43c340858192 0x118404286890a62 0x204c064845b08aa 0x11542308aab019f) (w 0x2f62076c0c908b6 0x1ab4378811d0d82 0x1a243a3840d034a 0x11544098461010a)) (q (w 0x5de11580c908b6 0x12ac4cb800b0179 0x1b043ad85c501ba 0x99440c88210dd2) (w 0x8b41758bfd0046 0x81440a81771022 0x17e40e682cb03ce 0xadc1e286cb0c8e))) (q (q (w 0x11c34483c30782 0x3b430d8085101e 0x116c22a84611026 0x1c0a005c11b0192) (w 0x8a076c6e10246 0x14b43c38cd90af2 0x2c42783371022 0x11840428689101e)) (q (w 0x32422d84551026 0x116c22a846108b2 0x8e24c800b8192 0x32208dc0470609) (w 0xb1c1a1401f803e 0x5de2dc8cda8193 0xc020e3c17b079d 0x16a40a8422b8dc6)))) (q (q (q (w 0x7160e286fc82a3 0x1d208bc1af022d 0x4ac2df4075833a 0x8be22982fc8257) (w 0x6f2009c01300c9 0xd6c130406580f2 0x4e0098b20837b 0x28f2130c6151045)) (q (w 0x6bc16e42c78c6a 0x6ce3a381b28597 0x3022129c73504a5 0x65c34441d383a6) (w 0x7c22a845b08c2 0x2320cbc813010a 0x56400042dd8016 0x20646ac8585152a))) (q (q (w 0x65c0ff881505ba 0x70c0678811101a 0x116c23086890016 0x201c409801f08aa) (w 0x8c48d8085101e 0x191c134881a8003 0x2c40982a1056e 0xcac52940018002)) (q (w 0x8e13f81fc8017 0xb4c017869f1075 0xe3c2328dda805f 0x6a2042c13317d2) (w 0x2d0c5e940cf85be 0x134c3464197871e 0x51c04282a90ca2 0x1814301840f027e))))))) (q (q (q (q (q (q (w 0x1c0454285190fd6 0x7e45e986b70d72 0x1b9c44f838f032e 0x198c35a8d86810b) (w 0x64110413f95ca 0x1ac13788de832f 0x7400b800083f3 0xc49240178042)) (q (w 0x47c08c80008043 0x47e278812a8233 0x6120fecc97194d 0x79a110c51701d6) (w 0x18ac51a41db83b6 0xfb418f426f87ba 0x50c6df81048553 0x7f627481fc856f))) (q (q (w 0x15602a8059194d 0xbc216ec01912b9 0xb7616e89630a0e 0x2de2145c5db0515) (w 0x12f4535821500d2 0xce4198841501be 0x305c0ea8d6f02ca 0x32034c2b1111e)) (q (w 0x22240ff400d8dc2 0xa220b2c96502fa 0x193469f832108e6 0x24ea144c2a10df6) (w 0x42c14e822d0ad2 0x8b449d429d82fa 0x6fc14e8d590af6 0x160442b42f182fa)))) (q (q (q (w 0x59414e8d5905e2 0x25940be81bf11d2 0x6fc148885682cb 0x2262148c96502fa) (w 0x8b4148429d837e 0x25940be829d1276 0x19ac085417d91d2 0x1b84144832116ae)) (q (w 0x2392148c00d037e 0xcac2b4829d87c2 0x340df833b1096 0xa72178c2050522) (w 0xcac1788b570af6 0x340df833b1096 0x7a006c2050522 0x1d6a00ac0150036))) (q (q (w 0x2e8200dc1d501d2 0x198c1c6401f85ca 0xe65d180388523 0x2b4414ec1c5147d) (w 0x254c43242f18c8e 0x25f217ec32b06a6 0x70c17e84f5053a 0x31430e82f0853b)) (q (w 0x35b423c88a885e3 0x12e43ad832b039a 0x3a44b986470d96 0x5a17ec4f50036) (w 0x18da180c5750aca 0x2b42f44305881e 0x191c18b430d91ca 0x218c47083e0862f))))) (q (q (q (q (w 0x1dbc12a8000866f 0x34448b814684ab 0x95c13b41478c3a 0x9de33186ed04af) (w 0x195c0f183eb05d1 0x5ae0b5801683c7 0x4fc308805f1935 0x1ad4331899f0dbe)) (q (w 0x1a3a02fc5a715ca 0x103c00b84cf0ca2 0x14e461a405f80be 0x130c2b18016827f) (w 0x5a09fc13f0ade 0x16b400b42e99602 0x15dc00b43438ac6 0x6e60dc8b010ace))) (q (q (w 0x4fe09f856f0685 0x252a1a1c7e311c9 0x24466435b85ba 0xd8c11a43899196) (w 0x5260a48848877f 0x15b41e0c581002d 0xf3e2c08850878b 0xc021e9c18b011d)) (q (w 0x7fc00743dd837e 0xfb6050801687d7 0x2162206c0c1009d 0xf1220ac863001a) (w 0x8b442488db037e 0x48c05c801688a7 0x7a05cc5310482 0x23a00fc7171776)))) (q (q (q (w 0x105e1958047082e 0x68c4638231002d 0xf1c35e84488463 0x112617085f50be6) (w 0x5a22ac18f1959 0xb4427d44598b62 0x6040f183d488b7 0x231c0cd8a85002e)) (q (w 0xd8c5d1886317a6 0x2b1452f8cd9021e 0xe320f1c71711b6 0x94c4ec438d8e6a) (w 0x198c36f87351372 0x23d45dd829084a7 0x133c00b42918e2e 0x2b9435a82770cde))) (q (q (w 0x9de240873f0b4e 0x1d04085829f002d 0x42c00b429f8cc6 0xf560df87350512) (w 0xe344a34461801e 0xa0c100438d8cc6 0xa0e03087311bde 0xa0a100c2810401)) (q (w 0x188445142818d7e 0x73415f42838bb6 0x7bc13f82390426 0x1c04426801684ff) (w 0x48c15e44658d6e 0x11d41408516857b 0x802140c1290dc2 0x774047405b80b6)))))) (q (q (q (q (q (w 0x2c1c10e893483bb 0x8744b842018c36 0x112a235c61710f6 0x11de00a8323171e) (w 0x1cc4306866b0f09 0x11e637086b70d7e 0x11e4076847501d5 0x4a40cd8185010a)) (q (w 0x2d1c5d188db10c6 0x8ac00b40858e2e 0x1604090819b0422 0x215437186fb0e6a) (w 0x21604288cd011e 0xe540be818f0749 0x11c1b18085066a 0xe9419587ae81db))) (q (q (w 0x56439a82a108ee 0x664042800f031e 0x3b61b180ed008e 0x11c21d801f1185) (w 0x34ec006897a803f 0x2eec00a820108d6 0x2d3c4c2400d8e2e 0x3b421d8bbb1742)) (q (w 0x2342076c717008e 0x93404d41999a76 0x20b4352803b0137 0x2b4c041801711f6) (w 0x16ec55c87df17a6 0x186c30986e1002a 0x66446942118cc6 0x100c00b41999192)))) (q (q (q (w 0x11d618188ec8457 0x10d44758d3b11c5 0x11de0e188ea886b 0x1c2223ccb4712f5) (w 0x1a9412681e30c92 0x1d5c043861d002e 0x2f4c04187ad01a2 0x8745d189711572)) (q (w 0x5438b84790cc6 0x1b8407682e506c6 0x78e5a389828107 0x11bc126c0e30979) (w 0xb94002887f14d6 0x20c237c2b11c0a 0xd8c07681e306ca 0x11ac69d84788107))) (q (q (w 0xa2422c41e38402 0x1b8439a8b8f037e 0x78c0418289801e 0x25a041c363002a) (w 0x24b441b885b0b76 0xd8c02381dc812f 0x2d2447a40838106 0x105438b8bbb069e)) (q (w 0x1c5c5dd801512a6 0x78e023843b06c6 0x39c47a82a70149 0x540f1832b1692) (w 0x11c21d87171776 0x2e3412640e786c6 0x75443f8a6b0622 0xb9400280e7182e))))) (q (q (q (q (w 0x20c023843b001a 0x39e0768e0506c6 0x7d43af87bf06e9 0x73c4f4821301c6) (w 0x3814073821f0436 0x1c5c07682e5000a 0x20c023843b001a 0x11c21d828906c6)) (q (w 0x20e0418363002a 0x24a44ad8d3b06b5 0x186c30b895d01c7 0x236c35b835481cf) (w 0x1b841f785a70e56 0xcfc04740ed8e7e 0x86e12881e683c7 0xb6c121862504ad))) (q (q (w 0x87e26a873f0cc6 0x2e6a126c3ef1261 0x1cfc128c3ef0b4e 0x3384331816c84af) (w 0x20c39f836304ae 0x1ad4380822a8107 0x1cac43d8b070d4a 0x5437085a704ee)) (q (w 0x2a630980a90e7e 0x2a40b6821f124d 0x212054c0150c36 0x23210fc3a3031e) (w 0x87c0bec8cf02fa 0x240418257872a 0x2eec5a48930854f 0xa9e15382db8e2e)))) (q (q (q (w 0x297c11a8d6f00e1 0x1c6004800f0562 0x2188c083168e 0xc44153433f80e6) (w 0xc4653788d0854f 0x2b94188830f012d 0x5437d8735040a 0xc46041839f0656)) (q (w 0xc921a7c38f11b5 0x63c065834f0622 0x20c1d180150c82 0x5f61ca817c8197) (w 0xa9c0be85bb0195 0x236c1be88f48197 0x1c5c1bd801e82fb 0x32e15380cb003f))) (q (q (w 0x7fa153c06b076d 0x2b9404b8969061e 0x16ec39a86fb002a 0xc460c78641040a) (w 0x8e04387570045 0xcac1d1831100e1 0x1c60658083073e 0x32e0b2873512c9)) (q (w 0x23b2038c071072a 0xa420b2c97b169e 0x5943318a4b0072 0x16ec38b8bbb0dc2) (w 0x5961c188ec8073 0x95a038c0710071 0x95e21d88cd071e 0x5a148c32d08dd))))))))) (q (q (q (q (q (q (q (q (w 0xa44192856d1386 0x1cd41028581129a 0xe7c1958951002a 0x23c004843b0106) (w 0xe8c0c7885504ae 0x20c038843b1296 0x7c16d40718012 0x95e004843b003f)) (q (w 0xe600480390875 0x1c407683dd069d 0x3b6038800907a6 0x51c4b88291001d) (w 0x25ec4c186630902 0x3b41cf83dd0e7e 0x1192076c0710106 0xf4a0a3c5a70ba2))) (q (q (w 0x3b603880ed0012 0x10ec1ee817d0499 0x24128843a82fb 0x4dc0a3424d8e7e) (w 0x2b94370852d0a32 0x169c331873f133e 0x3b421d824d02ca 0x2572038c0710012)) (q (w 0x3b62838083043e 0x4de1008d3b08d5 0x24d2076c07101da 0x94a0a3cd3b147e) (w 0x23ec4b88bc30d4e 0x186c3098015028e 0xe3c07642018c2e 0x1c430b861b0332)))) (q (q (q (w 0x20c20b839e81db 0x233210fc0710c2e 0x54023808f06e6 0x3b6076821e849b) (w 0x10d4476837d0019 0x186c30980150332 0x11d4469400d8c2e 0x94601188d0843f)) (q (w 0x34148c0470875 0x105a006c07101da 0x185c30d8015012e 0x141c11a89e8812f) (w 0x185c52f8417040e 0x340388083073e 0x344091821081db 0x20d4080852a8423))) (q (q (w 0xb6e30b88fb10b2 0x84616d80230421 0x216441a834b0025 0x4e30b801511f6) (w 0x8440098205011d 0x63c195809701da 0x20c1d1839f0c82 0x3403880e705ca)) (q (w 0xcac0e2897a8027 0x21ec52f820714a6 0x20c47681c3160e 0x25e009800d00e2) (w 0x102435386ef011d 0x33ac30488fb11d6 0x5452f81ef010e 0x1c430b86130106))))) (q (q (q (q (w 0x198c36f8013001a 0x192414f4087812e 0x198c69d839311c6 0x185c30d861308ee) (w 0x25c043829101cf 0x1c400682e50026 0x2a41c788d2801b 0x4e0068071012a)) (q (w 0x94449384d51a05 0x54009866304ee 0x1cfc30b861b0c26 0x3403880950152) (w 0x6241d181648027 0x20c0b68b070762 0x1c404a80a90e7e 0x8c4a64083801a))) (q (q (w 0xb940418277010f 0x3404a80a90026 0x5403886130c2e 0x8b40048084801b) (w 0x1c6229838f0027 0x20e03880150511 0x236c10287d106a1 0xd8c1c785df0e2e)) (q (w 0x1c41ca80cb0106 0x5403883ea8107 0xc8a00fc01f00e3 0x541168ae70b16) (w 0x2400f894e810b 0x25ec39a8d6a803f 0x87c14d883709b2 0x7c309887b160e)))) (q (q (q (w 0x36fa00fc00d051a 0x25e375839505ca 0x8141ea866b0641 0x25c00780a98dc2) (w 0xefc43f40ed802a 0xfac004896908f2 0x36fa076c01501da 0x3b44a741658dd6)) (q (w 0x3b601c8009003e 0x253c102800b0151 0x83c43d804712f6 0x3400a801f01da) (w 0x4e1a780128017 0x23c00fc6cb04a5 0x5430e80830712 0xc3c41a40838016))) (q (q (w 0x1a3c1e784d301db 0x42c00b864d1766 0x341468735037e 0x2c11680130cc6) (w 0x1184041800d0536 0x2c33186df002a 0x6f408989268027 0xe1c0428287061e)) (q (w 0x23c1268831129a 0x20c009838903ba 0x3414680150536 0x32c004800b0cc6) (w 0x26a009c257072a 0x2ae45e980170d4a 0x8c068821d1746 0xa3438b861d0bb6)))))) (q (q (q (q (q (w 0x2c33186df001a 0x9d2041c01305ca 0x5c629864d073a 0x225c08583630b16) (w 0x1cd40df821d07aa 0x21633186df051a 0x305c43f83970469 0x2144b8800f0137)) (q (w 0x2c00680150106 0xdb2041c0130012 0x23c01188750136 0x3400a808303ba) (w 0x4c17280090016 0xb8c06540138072 0x1322009c00b0026 0x66201cc62509b2))) (q (q (w 0x20e30b861b0402 0x2334047801f1299 0x185c30980150106 0x51c0428970803f) (w 0x21c0ee4083802a 0xd8c52f80e6810b 0xb9404281370106 0x186c0058047003e)) (q (w 0x34009820b0c2e 0x4c30d861701c6 0x78c1c4400b8016 0x5f2009c00b00e2) (w 0x5b2038c00b012a 0x4c00f897b07ba 0x4e005809500e2 0x7e4bd83dd0015)))) (q (q (q (w 0x198c34c8ac3107d 0x2c006829b003e 0x249c121816c803f 0xa3400f808f081a) (w 0x4c0058095001a 0x198c240805e803f 0x113c4bd82290e7e 0x10ec2d383dd11ea)) (q (w 0x5400982e5003e 0x2c04a800d051a 0x3609082308017 0x251a009c00b127d) (w 0x7e00580130c76 0x232a017c1d5005d 0xe3200fc00b003e 0x1604429405f8016))) (q (q (w 0x16f46298017066a 0x87452583630b6a 0x251c33186df0e6a 0x7e00f80130016) (w 0x5400f836d128d 0x4a00fc0130016 0xa6449e405f80be 0x5c195860f182e)) (q (w 0x1ec43a08893014a 0x36ac38081c3002a 0x7c47287410706 0x2c02f80130cc6) (w 0x2394181800b1196 0x5a005c00b003e 0x322400540138ad2 0x14e029859c803f))))) (q (q (q (q (w 0x341202fc1070001 0x4240b04071835e 0x20e16f84e90a4e 0x216583822f11f5) (w 0x2192043c4091681 0x25647b8949045a 0x26e07980ff1029 0x2964f485e1143d)) (q (w 0x67403883ed0185 0x32e3a3816e80e3 0x38e27880f30255 0x18e431a88d700b9) (w 0xf3427b86a081cf 0x42e158815f0792 0xbc2089c3c90051 0x5446188db1756))) (q (q (w 0x216c00d8968826f 0xabc1fa8ab0828f 0x122c13889ee82df 0xcb419984290a9a) (w 0x292460880b105a2 0x19045fe806f096a 0x1be0c8829b08e2 0x28405e85b90585)) (q (w 0x540ce8133098e 0x21044c780b1878a 0x2374283805d00de 0x7c3bc8df3003e) (w 0x5fc3b88bf28267 0x5242dc84c70142 0x99446d88250246 0x17400f839500de)))) (q (q (q (w 0x37f20bec1590a0e 0x5f44698137061e 0x170c14b41378ef2 0x10a20bec58f0962) (w 0x20da0bfc425054e 0x3b20ccc97b0162 0x1bc0cc883f147e 0x4dc283805d0ef2)) (q (w 0x8540e6806480df 0x107c02280510786 0x137427c83c7076e 0x5fc1fc851f025e) (w 0x1ba42c5858f02fa 0x306a028c0150252 0x1ac0f98219039e 0x1f74602843708ae))) (q (q (w 0x862032cbb90fb2 0x2a741cd8423039e 0x19437982a5183a 0x1442e385c50962) (w 0x1de403784a70632 0x4dc099850700ba 0x1f2c51f847480a3 0xc3c02881371bfa)) (q (w 0x172c259845080a3 0x163c2ca81910776 0x20b4032c1910b8e 0x24dc3bc89350162) (w 0x1444648aad003e 0x212a028c50700ba 0x2eec17e406f8606 0x219404a822d131e))))))) (q (q (q (q (q (q (w 0x5f40af40958b82 0x8ec2338a9d08a2 0x13e40f383f10d2e 0xf1c0208c1d09fe) (w 0x1b2c42d826910da 0x8b419b88590c8e 0x129c283805d0ef2 0x14404a8319061e)) (q (w 0xcac45440ed803e 0x236c097c3c7039a 0x230c27f875b0972 0x27ba099cb4b11a2) (w 0xf24198806b0cee 0x13fc25c808b0d2e 0x1bc074846314e2 0x9cc0ba406f8b1e))) (q (q (w 0x1a5c1c083310e36 0x3a42318a710972 0xc6403783031096 0xc3c099850700ba) (w 0x14404a877901da 0x4bc471406f803e 0x12e4495893501db 0x6c11684ff0eb6)) (q (w 0x144037885106b2 0x23dc14e898e80a3 0x1be187801f12e6 0x29404581f50625) (w 0x42c228408b943e 0xc642e2858f0e32 0x312c0508a24814b 0x1da441a410b904e)))) (q (q (q (w 0xd4c3a380cb023a 0x16042b680170216 0x292065c0150336 0x29645d84b50792) (w 0x53c0a5844d00e1 0x5c405980708217 0x60404f85b30682 0xaac091810b13c6)) (q (w 0x162c45c409f802a 0x131c26985c5002e 0x67c091809f0956 0x29406588f5107e) (w 0x22c06e823506c6 0xc6418784a70a0e 0x22e0ac806f06e2 0xd4c3a3836314e5))) (q (q (w 0x260c477871d018a 0x22c31c863508d2 0x1443bc809700de 0x102c1fb406f802a) (w 0x22e1b8836b18a6 0x5c04bc14d01b5 0xd4c2b68581023a 0x24d404fc015033e)) (q (w 0x22c47183630246 0x7c49b84a7125e 0x24aa052c7791c0a 0x21fc0e6893510da) (w 0x29411a892d13d2 0x1be028850700de 0x13fa045c0e70115 0x3a42318a710226))))) (q (q (q (q (w 0xbc442d40a58632 0x218c00a884b0e8e 0x22c052830f10b2 0x13fa052ce05094e) (w 0x3a44a989e9025e 0x2174234898311de 0x129c04a808b014a 0x38143bc801f0a0e)) (q (w 0x24aa045c06f00a2 0x254c4f484ff01da 0xd6449a801b19b2 0x144037808b10a2) (w 0xb5442f82d680a3 0x22e2d9801680df 0x204ac5b904b9 0x5a052c127016a))) (q (q (w 0x1f02059c4c509a2 0x243a065c10f0252 0x3b667885190abe 0x42e296874f0371) (w 0x44e2be856b002d 0x2512097c1bf1739 0x2d544c5413399b2 0x31643ff8000826f)) (q (w 0x13a437480fb17ae 0x20a400b414f8a46 0x1afc02d8cc282e3 0x8e202dc0eb0fd6) (w 0x541bc4175802a 0x5fe00a832082fb 0x7fa0c8c0150785 0x543a14199802a)))) (q (q (q (w 0x67e00a8314833b 0x19720dcc0150a11 0x5443441bd802a 0x77600a8786837f) (w 0x472062c0150189 0x5401d411d802a 0x55e00a81568077 0x34a05bc015016d)) (q (w 0x5416540d3802a 0x6ce00a81b283c7 0x27ca0f9c0150809 0x544e141ff802a) (w 0x81e00a82f08403 0x2a2105c01504fd 0x16c0c24015802a 0x26b435b828080b7))) (q (q (w 0x2a629885bb071e 0x7a40d38d1b00b5 0x14b46b486e90252 0xbba02dcd1d01d6) (w 0x25146918b9d081e 0x1df44b740eb8a0e 0x3ac27a80e9040e 0x23cc499886102ba)) (q (w 0x1622075c9791316 0x14b409181311052 0x2e1c4c64131828a 0x262c4308335025e) (w 0x21840758133041f 0x258c2b8898a8423 0x21840998211042b 0x7dc4c5421181d6)))))) (q (q (q (q (q (w 0x13a42838d2319e2 0x23640e486e90252 0x8b44a241c98422 0x72643081c901d6) (w 0x4ca108c5eb1319 0x63c19a8211025e 0x262c075886112c6 0x4ce60b896e825f)) (q (w 0x25d4653849d1739 0x3ac11689450a4e 0x4a40e486e510c2 0x3ae4c5812f11b2) (w 0x4be37284e90aa1 0x72407583050fe9 0x9045ce40eb9316 0x126c0e241c981d6))) (q (q (w 0x2514074887f12de 0x23cc07588610392 0x23cc181898b11b2 0x63c19a85ea838b) (w 0x8464c688610393 0x76a09bc13701d5 0x18ac13787a300fa 0x2514074870b03b7)) (q (w 0x1ba4414890f026e 0x48c120821111b2 0x4de43080eb0a62 0x2e40d681bf04dd) (w 0x21fc4b785bb135a 0x2184107894501d2 0x2e637080eb0a62 0x4dc05c80a911b1)))) (q (q (q (w 0x2a64b180eb038a 0xc6c61681bf1855 0x1b9429881231052 0x3ac05480b98a06) (w 0x4de075802b0153 0x2a4065851d0fe9 0x4dc479898b01d6 0xf744c540cb931a)) (q (w 0x78a054c0a90196 0x2822065c29309e2 0x27f44bc40eb8a5a 0x24ca09bc0a90afe) (w 0x15fc4a28137143a 0x25e2054c98b0152 0x1c82054c0a90172 0x69c31b8aff0ce6))) (q (q (w 0x236c50d88628173 0x37408181f7060e 0x7f4678801d02c2 0x1b6c00c84e90d8e) (w 0x173c09181970a66 0x25a4187893e803b 0x18a43098019125a 0x28ec4bd401d803a)) (q (w 0x762998019003a 0x74300801912f5 0x11cc3fb401d8152 0x2a62b4868b0d26) (w 0x76209bc73506b9 0x187405441c5866a 0x4ca054c0c50c8e 0x1e40c84133807a))))) (q (q (q (q (w 0x131c3f7407380e6 0x64615587b3173a 0x64406b80a912f1 0x26342c983b9107a) (w 0x21844aa8933034a 0x744c587b30afe 0x2a44498b9c8153 0x262c3d988f302ba)) (q (w 0x1ecc09980a9803a 0x23cc18188d91316 0x74c16940d7803a 0x4461588111063a) (w 0x25e2099c1a511e5 0x23e40d98683088a 0x4741d980c90dfe 0x743d98b9d097e))) (q (q (w 0xea415689788193 0x743d98b9d0192 0x11c4de815d13d6 0xcac054898b0836) (w 0x744aa88f301ae 0x224c08940a98266 0x262c2bf87b28193 0x2a400e81c910c2)) (q (w 0x3dc02f40d7931a 0x2d1405d83d880bf 0x246419a818f1822 0x2554499898d12fe) (w 0x23c2099c0a9003a 0x15fc4c5407980f2 0x2512099c13310c2 0x744aa815d808e)))) (q (q (q (w 0xe2c12d41338266 0x41c5ae81c48323 0x20f467c80dd01ee 0x26f401e896f10ce) (w 0x24640c78047128a 0x744aa898d12fe 0x48405481330836 0x50a07bc0d711b2)) (q (w 0x26f407d810311f2 0x66c090841b128a 0x255407b8861008e 0x4cc06b88d9003a) (w 0x3de263844681af 0x2a605483951b7d 0x35c05481371315 0x85400e895502ba))) (q (q (w 0x2a600e895502ba 0x35e16987a905ad 0x4a083c03d12e1 0x17742bd87330cd2) (w 0xf44b941338af6 0x65c0544137926e 0x234c0e48d18832f 0x2a400c8197060e)) (q (w 0x8dc054801912f6 0x644be41978152 0x25ea0cbc1970152 0x65c00c893f0266) (w 0x41c49a41338152 0xd6c05380a8832f 0x6449f801d0266 0x7420980470152)))))))) (q (q (q (q (q (q (w 0x6402888528033 0x640288948803b 0x10040af87d6814f 0x4ce0bd897a8153) (w 0x57e431800310a9 0x251a0bdc1b511cd 0x5ec4ab41b5861a 0x25f400f894e82f7)) (q (w 0x259c0288958838b 0x72600c800b1292 0x766466801f11b9 0x7de4c7801f12ad) (w 0x83e00c8051127d 0x84600c8051128d 0x239a10ac0511195 0x259a10ec8f7003e))) (q (q (w 0x236a10fc94b003e 0x311c3ec42298896 0x63c6088b45188a 0x8c62b48796845f) (w 0x8e619a822f0879 0x8f6199823d19dd 0x4a121c0d104f5 0x5ec4a540138af6)) (q (w 0x6d60da893a82f7 0x4cc4b48d49127d 0x7c4a6424d925a 0x67c5d8425192e6) (w 0x95e0e6886c84a7 0x96e00c80511249 0x97649380471249 0x12a08dc11b12a1)))) (q (q (q (w 0xf2c49442718016 0x84493427391c6 0x9d604e80008043 0x32600c80c90015) (w 0x2152045c5b90115 0x252213bc865003e 0x4b4000427b8016 0xf8c0ce85b902ee)) (q (w 0x148c28285690026 0x5ea096c6cd09d2 0x5ee1ad89570316 0x230a09fc74f027d) (w 0x57a13fc8db028a 0xeb2140c0190afe 0x255a144c52709d2 0xc47a42818502))) (q (q (w 0x1b9404080128523 0xa5e293808189d2 0x5c214cc747040d 0x5c629881230482) (w 0x5ae2b1856f02d5 0xa7639f8539034e 0xd8c58b89130855 0x15fc42a8335076a)) (q (w 0xa7e47386e30e6a 0x2392153c57f12ad 0x8e2155c8cb06d2 0x6211cc18f059e) (w 0x11c441f416582ca 0x34c0a7852b11c2 0x34e2748bd700be 0x1820a7c10313f1))))) (q (q (q (q (w 0x25d4149879f02e6 0x20a400b81fd194e 0x1ba409484e919e2 0x28645df88e080c3) (w 0x53c03080dd05aa 0x7f46de805502de 0x4a42748cf1194e 0x34c4ba858b0dd2)) (q (w 0x3ec3ff83e880c3 0x68c41f40d385ca 0x85c1468a7c829f 0xbfc0f786030c0a) (w 0x14941b0817502f2 0x5be09487d50dd2 0x5bc1f482bd107d 0x11c40a7814300ce))) (q (q (w 0x1b343a880d311c2 0x20a400b81610f3e 0x1bac030813500be 0x25d400c82e5003e) (w 0x4a42748cf1194e 0x23b4030c1650dd2 0x58436688f4829f 0x53c09a805f1896)) (q (w 0x594274897500c2 0x49c08f81dc80c3 0x4a4172819b016a 0x20bc5958852816b) (w 0x1f64257881c823f 0x47c1168b450b92 0x2d41eb8209188a 0x174094877919f2)))) (q (q (q (w 0x5c4233850705ca 0x1c4a3411f8dd2 0x13f41e3825e800f 0x1dc5eb84dd000e) (w 0x3cc07f81f303fe 0x37437481710482 0x26040ed893c826b 0x8b442d414f90a6)) (q (w 0x4d400c801f029e 0x1ba40b8811f01ba 0x6ea0a7c06102ca 0xfc1ef843907ae) (w 0x5c408f8135021a 0x10cc26081bf0b16 0x1ba40a785030812 0xfe03081650252))) (q (q (w 0x171c26e858b08bd 0x212c0c680e909f6 0x4a467c80b5104e 0x7cc2088bd681d3) (w 0x47e06e86e902e2 0x13744758a6703b5 0x47c42584fb0036 0x23940b880e901ba)) (q (w 0x4a4374801f007e 0xfe030801902ca 0x842074c7790471 0x746db882f0162) (w 0x96c472811f81d2 0x174030803f00a2 0x64283816505ca 0x20cc3198856807f)))))) (q (q (q (q (q (w 0x1860948cf9016a 0x5c409ac58112c9 0xa0c4ae414f8dd2 0x215c4c0896512b6) (w 0x5c403080dd029e 0xfc47481650dd2 0x15467880d280c3 0xe7a02ac6e909d2)) (q (w 0x2bc04981790132 0xa6c35f82531986 0x15c00b88330a36 0x5dc6f0856100b2) (w 0x50c37488290022 0x832008c1290336 0x1ce4019895b0c3a 0x146c09583f903ba))) (q (q (w 0x20a4172801919e2 0x66c0a180670dd2 0x1db44ad40938252 0x77401a8033143a) (w 0x24c35486bb09e2 0x15449d801112ba 0x4a4172819b0286 0x18449488e902ca)) (q (w 0x1b341d34011807e 0x13a44ba815102c2 0x186172850709ea 0x24ea049c28f0721) (w 0x215c19a806107c2 0xfc47481650022 0x5dc09a80168023 0x1ba409488290576)))) (q (q (q (w 0x30cc25c893a80c3 0xcd40498491008a 0x4406e806110ae 0x1743bc803f11d2) (w 0x46283816505ca 0x252201fc6cd03ed 0x12e44a4406187c2 0x50c02a81c88133)) (q (w 0x141c094819b016a 0x58202ac1650022 0x13a46788017007e 0x4a437480190a0e) (w 0x15413b833500c2 0x141c10e8829003e 0x1ba409480110032 0xbdc420403f82ca))) (q (q (w 0x5c63280750b16 0x26c0818177014e 0x4a44148019003e 0x99c24840558dd2) (w 0x17c02283a1074a 0x141c172805d0ef2 0xcd404c833501ba 0x37402a8277031e)) (q (w 0x4410e8967007e 0x59400c801f0a0e 0x72408f825a8023 0x141c0b282e500ba) (w 0x149c298805111ca 0x259201fc0190022 0xe9414d88330162 0x15651f895c808b))))) (q (q (q (q (w 0x24ec3be895b12ca 0x1d6058883280c3 0x594168896517fa 0xfc28389cb11d2) (w 0x1544ad40998022 0x1ac0ca829b16f6 0x1e943d082330f16 0x141c172805d0ef2)) (q (w 0x1d202ac1591276 0x1541b3839f0536 0x724022809312ca 0x7bc12940458a0e) (w 0xa541698213055e 0x264022823b039e 0x14c4293816500c2 0x141c01f89cb11d2))) (q (q (w 0x24ec11688570022 0x44293803f11d2 0x251c22d8bfc8023 0xfe2bc883f126a) (w 0x68441f83631bbd 0x15e431b81290aee 0x35a426e81e3007e 0x36742d48551016a)) (q (w 0x14b40b281290dd2 0x159c247403f8022 0x3cc07f800101d6 0x251a01fc011007e) (w 0xfc0b28d9d066e 0x1f5464e40458022 0xa1402d8d15017e 0x50c2b08073037e)))) (q (q (q (w 0x1ba40f48d69034e 0xd5435f852d0246 0x128457140558b52 0xa1468a81851762) (w 0x284180405b9ad2 0xc402d80b31906 0x1afc02a834d021a 0x36746b4835503d2)) (q (w 0x14b402281650dd2 0x69c0918637007e 0x2bfa018c0110b52 0x12ac2fb85f90d02) (w 0x10a4019803514f6 0x15840338001084e 0x55c47183f90286 0x48c29685670b52))) (q (w 0x1aa431b85c1140a 0x239426e80f10d76 0x36fc6ce8d6906aa 0x4429686eb0b52) (w 0x19c0190062 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,139102516093015),(2,1491011),(3,116562058256468),(4,66527433515093),(5,17114497145),(6,9408758316381741752465),(7,2064436),(8,1008924526916730933),(9,16980287694),(10,1148557008570081332),(11,14631420108),(12,983093),(13,55531041890333),(14,532378297340553341759687925788),(15,17114521721),(16,9335016381576574042184),(17,1148544913941979318),(19,257515709381282297887949234194),(20,21103644581454906052675932435790618668),(21,123709488177345),(22,8707894651364685422644),(23,257522056758416179546114457653),(24,968379479980777525),(25,968379483537866805),(28,127008023060625),(29,12483698833),(30,15369674953),(33,136904567431383),(35,712789),(37,1144053407936053374),(39,9335079445721493610551),(40,532378297340395715772730220597),(41,20937491126550655555676128851983368258),(42,1013428125940547732),(45,2475679479154371324063569028055858563188392070),(47,14295408774),(49,1139528367697559616),(50,38387305919393554823028753),(52,262474724126350174289956085789),(54,76472860089295311148228663),(55,262462633466142923903941705748),(56,8043717261627418091656),(60,1116972981668618360),(61,3837377671029682577413),(64,1139537713815019733),(65,118211795853364),(66,8043739795571359031401),(67,8523368657784785150148),(69,14967038156),(70,1499188),(71,16913187028),(72,127008962355252),(74,1031446924644491461),(75,7637807833260030664854),(79,1139516821348786326),(81,17614096554156082120668584883545014301),(82,534855084150400344967911473298),(84,2109583548647925222666039590035474),(85,468422194901843975),(86,139103321989175),(89,123709689569425),(91,77380624446287284390076607),(92,77379738971039950998003912),(93,436896997912944672),(94,7674624745370176069774),(96,1139536614907363414),(98,139103590424753),(99,7416370328338242347144),(100,140200685838389),(101,40878426359450087089496431791908749457),(102,117662039064604),(103,7859159749997756579892),(104,127008962699471),(106,1099005318041018564),(107,262463237560104336745761579014),(108,116010960257179),(109,932349587209011350),(113,118209782194323),(115,69826169716801),(116,38387305919397403113725981),(118,5030646713494869977243921566318712),(119,3099179116718851145732),(122,10000425012),(123,62569438229367236443996305),(124,118208037281844),(125,117110270566547),(126,117107988783156),(128,10537312308),(130,10000310324),(131,138552760934500),(132,14295408692),(133,123709488111773),(136,2576128491365057409118408364376087),(137,14295875741),(138,1139536614168404005),(139,972863841242325125),(140,1237124),(141,14362288235),(142,9334921800491338252448),(146,963850594338021462),(147,968384431541878919),(150,9335020892328597987476),(151,127008694264021),(152,77380329266848660167598236),(153,15436791929),(155,1144031411797000264),(156,2576128492272010140842450311618589),(158,8265105201110352314420),(159,15101239489),(162,139103322169537),(163,1035953269090459701),(164,1139523967636652060),(168,122609976574048),(169,1139541562978214089),(173,139649050722388),(174,136353669906519),(175,963887428715618332),(176,9002984002601856114836),(177,70125667499474967975755911),(178,12886392885),(181,9445881507353825288352),(182,1035951623716372601),(184,135254360293577),(186,12483674284),(187,118761685901447),(189,14362083414),(190,12953575596),(191,139100905914420),(193,1139536064412590180),(195,572008833883758630),(197,1139534415144861761),(200,5152286701149407783977300964548744),(201,1139536614974365860),(203,138552760107080),(204,140204712845364),(206,981902929958609095),(207,12819292332),(212,9002857882567748780084),(213,1013423728363749521),(214,1108007568621101203),(217,76473782561670215486791873),(218,116554675683392),(220,1013423725679353992),(222,1040453574210543748),(223,116011966808201),(224,999912929481638033),(225,1581108),(226,126452293902422),(227,139103657705684),(229,75566940564456010818404530),(233,262469584605147276133123006482),(236,819724409534857270),(237,76775276079245934670192693),(239,117656200593472),(240,125905692565556),(242,125905155432500),(243,94569074032693),(244,9076811514592278274198),(245,7674764365205163180177),(246,1144031967391498361),(251,138546921807958),(252,274854727949060081930484375561),(253,8560329705974398378119),(255,968384434159108228),(256,140754602811564),(257,7896161326732369723446),(258,140204712960188),(259,9445872503453977837761),(261,4949380888375986761804326619217968),(262,8560320694376492990597),(263,69521167682665951798239285),(266,4361243011814772282952241293738037),(269,97317853102133),(271,1008875593884500054),(272,569519521424225362099119063190),(273,17614096561584327188257083269163991089),(274,617050328923709508),(275,32038895677780574146494492),(276,117659958976566),(277,9003042556544374390985),(278,46733606690845),(279,1002769819127077420071471554589),(280,76473265998789109008212174),(282,3173222820734921252885),(283,16711843924),(286,571992890495377453),(287,1139528367697166352),(288,14430101705),(289,9335092958719668576469),(290,12684795956),(291,10805313564),(293,8191151596581332107406),(294,8486168873178409631816),(295,117653515976756),(296,1026889992394014806),(298,1031448024156020882),(299,139103724937253),(300,11074183220),(302,117661972889672),(304,544994935318421577),(305,17046528094),(306,10804756496),(308,1099008066954502340),(310,7637857358011517993096),(311,1031443075682607240),(312,1139528367697019001),(313,1139520663330553920),(314,80274080784516),(315,702630819223224348),(316,7933000780483373506665),(317,116556689252436),(319,1013428125872685110),(320,963887424017440796),(321,1139537714687353033),(323,1139528367697264668),(324,1040453574143418518),(325,1139537714687320260),(328,959372281867067456),(331,139103724822741),(332,1139537714687410369),(334,17114603733),(335,5172640911276444887675449429901365),(336,16980549684),(337,9445804952206936760465),(338,69825498669118),(339,117662039646294),(340,1031442526463107124),(341,64080152809033956269498452),(347,614083548564177273733046665349),(350,972895726945312901),(351,9002853371271070253108),(352,12013690932),(355,4095582551216038101038),(356,35738288889873),(358,17614096554156082120668584334258864148),(359,35737148063773),(366,15033172055),(367,16443416628),(368,16443547700),(371,1108012517094449353),(372,77379554472072916932067488),(373,38386567995586860485615652),(375,118761685901510),(378,32040371597466399528099869),(379,53332622712849),(380,999919526551486614),(384,16980385998),(388,139100906020916),(389,139100905775156),(391,468429892288585781),(395,76473339781261803480842292),(396,69825498570825),(398,69825297080375),(399,118211795779636),(402,140204712501300),(403,569517405508717467290722959412),(404,972878135564599432),(413,1139523968308584512),(414,32038784983802034472189980),(415,80274080735364),(417,7896161332229927927872),(418,118207835955252),(419,7748326147773932134452),(420,968391031362986036),(422,954848892909838389),(423,140204645539894),(426,1013431976379170999),(427,9335083923479846879284),(429,15034138720),(431,292768063861006357),(439,2576128482901691205581367360503814),(440,69822679785519),(443,1108004270018969747),(447,9372085527150213128245),(448,69825297276990),(452,7896161326732369788982),(457,589330793846625478553500041268),(471,752170963067977783),(478,35738289020960),(480,139102852333725),(482,16980230301),(491,702640713217089569),(492,21103644608691097889752363336064270365),(493,11953940565911115702276),(505,1026932878649892996),(510,70126220505419381507285014),(511,55531042054180),(513,1099004218328064201),(515,76473708635022401366319169),(521,14362280022),(524,77078356084375883627544628),(526,53332622811205),(528,8560329705973458854023),(534,140202095419478),(535,626472621138103524637941620801),(536,1040450275608510599),(548,71335183677941002307018804),(549,1139528365683712054),(550,138548264181897),(552,15053020595190753755202),(554,436899197473005597),(558,1139547060267827320),(566,4464566976134219358215),(568,53330676514833),(588,2039860),(593,1076479072627450006),(608,1040453574143320214),(614,9076897086833690034323),(641,127008023060627),(650,9408879935014238273736),(651,999917878962077846),(661,118210990080145),(681,1112493574183149725),(753,572010483352526865),(755,9335016377178527531072),(759,604185167070210948325499510932),(767,1035942826683719814),(793,35737684910097),(795,15101255878),(800,53330676531217),(836,9335034403677772824780),(892,140203236565190),(899,139654890217658),(912,8486484173537817460935),(937,51682885427219),(945,1842008532686258180),(947,3837377684225969987616),(948,1153060608197230779),(949,65894390187780076672786567),(951,125909182521477),(952,628940642424331268322118254734),(956,67),(960,1153060608666992819),(976,1769972931565568044),(977,125907840344228),(982,140204645851175),(989,32038895677780574347837468),(994,144297005242303993884846205946232215584774),(995,3252549),(997,16912932928),(1004,14942340130748496445506),(1006,14610298737421724516418),(1020,4949482416688578074037550645952645),(1044,1108005919353659542),(1053,468422195505561607),(1078,139103724937380),(1082,1139536064413335652),(1085,126459139006569),(1087,55529028624404),(1101,140752589545673),(1107,499942443484299308),(1109,468429891147628597),(1110,139103656943703),(1116,999919526551462038),(1117,468427692459982865),(1135,32038674285319895036256262),(1149,125357748330601),(1150,1135017066924613697),(1153,127007486189734),(1162,136902083084340),(1169,17282012711237326575327518455906025508),(1216,454899300049330196),(1233,9371972920119111884869),(1235,34088551882774),(1240,10134519894),(1247,70126220505421030774784055),(1261,999917878962102407),(1266,81919253839900),(1268,30240126828564),(1270,1143996227424780340),(1271,262470492037476332793191841836),(1277,8560262140434176327816),(1300,136903425425460),(1308,572010484829143110),(1311,1139537714687410376),(1313,572008834085085206),(1315,292763116058705949),(1316,436900845800923153),(1318,69823350824992),(1321,32989040255012),(1322,9334908288592877379741),(1323,55531042127945),(1327,34088551882790),(1328,628940642424331266672850813070),(1330,486445941139349572),(1331,1040449725517078678),(1333,468429890140897318),(1338,69822679752751),(1341,8412616123095850721344),(1354,55531042054164),(1359,8412616117598292582454),(1360,97311141642272),(1362,1139536614907257008),(1378,30240126844950),(1383,999903581619470359),(1387,7674566190327676371077),(1389,1139534414608859200),(1391,936844940499099784),(1395,53332622712861),(1399,1918587496001439842308),(1400,1918587497101152796676),(1410,7969930299079226622021),(1411,126457259958377),(1412,1153060609606852796),(1428,69826370822199),(1431,609136323133309965396133789758),(1442,69825498669088),(1449,74961370777932934717407352),(1452,47832447205383),(1461,1117010915222388856),(1466,4021795574921199894572),(1469,454903698095996936),(1470,279253416822579237),(1475,4685909879624235933725),(1476,1144032512986611838),(1480,13503588686183512129582),(1487,32040260844939413081341956),(1500,69825297129531),(1507,103908211408928),(1510,108312969494662),(1512,14905446628856040898589),(1514,1040449725718405270),(1517,468429892288651341),(1519,257511477439793238003758972932),(1520,14905446628855638130717),(1531,127008023109777),(1542,981902380337037398),(1544,53331481927712),(1547,55529364185141),(1550,6107603012),(1552,1139547058992291960),(1560,604183655912936430039030988932),(1570,122408425186410819356295234),(1573,1004420928095387712),(1592,3837359659931050475552),(1599,4219246330294658346999938901147780),(1612,571992890495352854),(1629,572010484829003805),(1634,140754602811567),(1656,9076770979996205965462),(1660,972888030498160785),(1667,8302034716959037333646),(1680,9445872506202622533789),(1707,572017632325853246),(1716,999917878961954963),(1719,55528894382100),(1729,1022421581635739802),(1734,959377231616049297),(1742,123709488275639),(1755,53331213426705),(1762,55529364168754),(1768,468429890946179080),(1769,468429893161099269),(1789,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2cc56b80a115b5 0x435f805b006e 0xd540f4834d11ea 0x1ba46ce80551ad2) (w 0x48c0d385a902ca 0x14b401880330c6e 0x15c13c40118022 0xc600c805900ee)) (q (w 0xce03e85030001 0xc6309803102c5 0xd600c81db10f5 0xd4019840913f5) (w 0x6400f81710062 0x2142018c6e90c26 0x3541168bcd01c6 0x7ec49a86cb10da))) (q (q (w 0x2c1c30988fb0bb6 0xce00c861b124a 0x3444148017010a 0x440188b0711f6) (w 0x59409486e90032 0x8b42b688508063 0x3440198935002e 0x14c44928b0711f6)) (q (w 0x186c0b280310a4e 0x100a018c0190022 0x48c0b88a670d52 0x23b4019c5db0dca) (w 0xc447188eb006b 0x64008861b0c2e 0x162c35d8b2e8023 0x7bc08784c114ce)))) (q (q (q (w 0x10243728a5f134e 0x35bc2bd81068063 0x49c2d980dd002e 0x440d2853113b6) (w 0x4b201bc2b10482 0x17c4bd803f8af6 0x16cc17c4037806e 0x76c31580b7002e)) (q (w 0x48c2988019003e 0x443a381a50482 0x15612083c4808b 0x11402a8147127d) (w 0x6041d580b6808b 0x1fe44ed800102aa 0x5c35186af0b66 0x7c0ed862b02e2))) (q (q (w 0x69409185310032 0x25ea02bc2410022 0x232a01bc037008a 0x154424801b0026) (w 0xdc46888db0482 0x1bc018403780ae 0x94449e813906e2 0x1de4158887f12b6)) (q (w 0x98c5ea83950a0e 0x6400f84c10b16 0x440d2814301ba 0x299c0df89fb0c42) (w 0x102429885030246 0x232a018c6e502e2 0x50c06e803109f6 0x299c5ea84dd037e))))) (q (q (q (q (w 0x48c29880370a06 0x440158011034a 0x6ca015c0110606 0x884356817d0c9e) (w 0xbbc2dc8cf10e42 0x1b342b4857b0026 0x48c01584e912f6 0x2572018c011034a)) (q (w 0xc44bd8145041e 0x83a018c02b0022 0x14b4293895d0056 0x85400c40318062) (w 0x1eec5bd40378056 0x24d44b88c1700d2 0x98c18e86cd0da2 0x5c2c5806702c2))) (q (q (w 0x20a467882890286 0x1de41b88123034a 0x7c0158011072a 0x10c402f86e50032) (w 0x116293803109d2 0x141c022808103ed 0x11629380310032 0x81c00e80691279)) (q (w 0xe543bc87470b02 0x1444a080310022 0x7602280190056 0x193c0f78d210c21) (w 0x5f4207866514be 0x15b404f801706c6 0x81c49e806910a6 0x1b943bc8747003a)))) (q (q (q (w 0xe544a081230062 0x6401580510022 0x1140288947008a 0x259200ec0190056) (w 0xa644ad40518216 0xe54139830f028a 0x114018802b0022 0x1d3c0984055803a)) (q (w 0x1b9402a896500a2 0x11400e81b50062 0xda00ec011072a 0x9fc46d88cf052e) (w 0x740188011072a 0x81a00ec0110606 0x176c3a386470462 0x2c1c47d893501a2))) (q (q (w 0x186c01580110c26 0x62008c019003a 0x2b1200ec0110266 0x8c2de84a1159e) (w 0x8a428a86f90f5a 0x1f12011c0190022 0x74c52989e901ae 0x2d642c9831d0ea6)) (q (w 0x64008811b0ef2 0x2e42015c3710562 0xd8c37888030632 0xcc41d98b090f42) (w 0xdc40d2832b0672 0x294a018c0c50e8e 0xf44938031022a 0x15fc42a80690306)))))) (q (q (q (q (q (w 0xac4ab811b0ef2 0x4400c84f5072a 0xc4064898e8063 0xde00c801102be) (w 0x4400c80230265 0xbd40838971131e 0x69408d8957006e 0x6411481650062)) (q (w 0xc0ef40238022 0x4411480310046 0x8e0b283950032 0x594011813f06b5) (w 0x20ec07740238022 0xb6434f82b507a2 0xc60ea8dc51156 0x12c1758257038d))) (q (q (w 0x4449c80190016 0x1d1c1038132806f 0x23c00c803700c6 0x360c17340378022) (w 0x5342a98927181a 0x160408e830f0ada 0xa1c03183630362 0x6c175832b046a)) (q (w 0x60c0ea8c1710fe 0xe2449c8037003a 0x23c00c800b0096 0x28e200dc0230022) (w 0x1c8c1c088a7091a 0x164c11e836b063a 0xdc400d80090056 0xe24005808f0096)))) (q (q (q (w 0x64008802306b6 0x76008817a8037 0x170404781c706fe 0x64011800b0036) (w 0xa9c49c401b8022 0xc0c47340238022 0x8c42a80e90057 0x254400d803d124e)) (q (w 0x8e008835b1272 0x3632022c0110501 0x249c06e88310242 0x6c07489810c66) (w 0x114015801112a2 0x6c00c80230306 0x441ad893912ae 0x2564216829e8047))) (q (q (w 0x24e44ab801b0046 0x60a011c01106b6 0x170400e402b807a 0x192011c023003b) (w 0x116008835b0ef2 0x67c06d816904d9 0x1fc2b680c70d12 0x66c09080110b02)) (q (w 0x59c09281428097 0x2f40cf80db0296 0x160434480a1098e 0x8fc02585490ada) (w 0x1bac090819b008a 0x4427a827112a2 0x67c52a40458032 0x1fc0c880c702ea))))) (q (q (q (q (w 0xd0a028c1210022 0x6400d8303008a 0x255c01184f5050e 0xc0c03140458022) (w 0x255c00d8045045a 0x74008802309ea 0x67c04b8174803b 0x44c05084c7017a)) (q (w 0x20fc011c44d0322 0x292409080fb0336 0xd6c00d898f0b26 0xc2ef81970022) (w 0x32022c019003a 0x11447e834f0afa 0xc00d82e5007a 0xd6c00c815f003a))) (q (q (w 0x12446f40458022 0x864199832d04d6 0xa6c238864114d6 0x7544c1801b05ca) (w 0x48407d80228093 0x32011c1af0022 0x20fc2be8023069e 0xd6c02289710092)) (q (w 0x74001801b05ca 0x15cc00c801102be 0x3600c801102be 0x6a011c73f02d5) (w 0x34022c0030f96 0x72006c019003a 0x248a024c0190522 0x3714221869d0566)))) (q (q (q (w 0x65c14781d5005e 0x115419a818f148e 0x3400180090ef2 0x7202ac019003a) (w 0xd6c02a8019008a 0xf6c05540458022 0x37c15987631b8a 0xb344f787c701ca)) (q (w 0x2ec14784510fba 0x260c5238c11059e 0x1de422a8335031e 0xd6c00680030012) (w 0x11400c801d0022 0x11600d83030092 0x3740db807f0651 0x24d43198981107e))) (q (q (w 0x7400188f5032e 0x641818539001a 0x5a024c0450036 0x72c09940558ade) (w 0x341c06c82c505f6 0x2841c28707089a 0x1540d585ad0372 0x6c09081590022)) (q (w 0x14e40db80230ac6 0xc0068633107e 0x8e0228019003a 0x50c41d806717bd) (w 0x371406e80df0d3e 0x25c40ea807b1302 0x20fc0db81210046 0xb943bc8633066a))))))) (q (q (q (q (q (q (w 0x14e400680030036 0x6400e8049008a 0x64001801b0f96 0xbdc11f400d803a) (w 0x6c143804b0047 0x2c4a4835b0b26 0x2400689470022 0xd6a022c019003a)) (q (w 0x2c4a480111976 0x6400e8009001a 0x12e51f893e8093 0x344a38049008a) (w 0x11600c801d0012 0x6c19580510045 0x124143819b0b26 0x34005894906b6))) (q (q (w 0x7400480110042 0x107401740238032 0xd6c2c980231156 0x3400589490022) (w 0x8e00e80190012 0x2dec53581f91aad 0xccc2e3839d0732 0x11449e80230062)) (q (w 0xd6c2c98bb90092 0x252400d82e50022 0x344a389410016 0x8e00c801d0012) (w 0x2c008837f02d9 0x74004800d128e 0x7601185c10032 0x4400d83030685)))) (q (q (q (w 0x3600c800d003a 0x186c008802b0041 0x13d400c800d0c2e 0x3430b861b032e) (w 0x7601b801b8032 0x44406b823b044d 0xdac1b783e503ce 0x21b43a9831d07fa)) (q (w 0x164c4df8b590516 0x184c3bc8371003a 0x9c400681330236 0x64008801b011e) (w 0x86c552401d8562 0x741ad876f10da 0x4404781330452 0x97200ec01b0032))) (q (q (w 0x6400d800d0c36 0x60c04740238022 0x6c0068617003a 0x7601180110032) (w 0x2f3434482c50999 0x1b2c145886d05ce 0x1b9c00d808f0506 0x8c00e85db0842)) (q (w 0x184c00c80110266 0x11c4a6401d801a 0x185c00d801d127a 0x3600c8011001a) (w 0x3408484f50499 0x665e883d88023 0x29340738b45045e 0x63c00885cb0962))))) (q (q (q (q (w 0x15fc283877910b6 0x3400780130906 0x1c3c151817e8023 0x12d43598841019e) (w 0x172c67884a30956 0x4dc0ad8b89031e 0x42427a801104ee 0x15fc27485270a0e)) (q (w 0x3400f800f0026 0x2840f58a608023 0x48c26380950346 0x4447188bb104e) (w 0x177c3238243160e 0xaa4041803d0386 0x3c00985690afe 0x3400f831f078e))) (q (q (w 0x15a42b8824312ba 0x2008c00d001e 0x1b94218840f06ee 0x3404680108037) (w 0x7600684988023 0x33c2f78aa10d19 0x2e1c006836b0656 0x63c5a981770bfe)) (q (w 0x128c35988f309d2 0x26345b588d919e2 0x191c00a801d10c2 0xf40e1810905c2) (w 0x4c00d857f0106 0x3429384e90552 0x1ba400e857112c6 0x4400e8b6b19e2)))) (q (q (q (w 0x149c27482a90026 0x3da008c00d001e 0x8642bf8013051a 0x68c084814300ce) (w 0xf9c4d88501001a 0x21b4134802d039a 0x20c409985db0122 0x5ec11482e10bc6)) (q (w 0x70c2f3808d0c8e 0xf427a80210c36 0x34008800f0006 0x6c20c89588037) (w 0x34008800f0006 0x7e006808c8037 0x4a010c01d085d 0x1cd4102817f198a))) (q (q (w 0x34010801d131a 0x15c41ad40218826 0x245447940218042 0x3c008801b0042) (w 0x1da2008c00d0386 0x93a00dc00d0612 0x342244021801a 0xae006800e8047)) (q (w 0x14ac12c82450045 0x8e00685e3106e 0x64c3d186af02e1 0x24fc01181c4805b) (w 0xcc31586470022 0x66c07c80a48047 0x3409185310202 0x554357822a805f)))))) (q (q (q (q (q (w 0x7fc2788347035a 0x145c01681e504b2 0xbc4248ae70b16 0x14c401181230482) (w 0x12a011c00d05c2 0x504193402d8022 0x1acc3c080cb0d0a 0xafc22481a90076)) (q (w 0x191c17081010616 0xc600681a30246 0xde0c7822f17c1 0x5c3b585b90495) (w 0x794000809d0b02 0x216c2b680f90062 0x24b441b8123006e 0x28fc00685e301ce))) (q (q (w 0x4451f40178022 0xb400b81c48063 0x293400c40178062 0x63c1178c11168a) (w 0xc400b88d28033 0x7fa00bc0050046 0x2dac076851b068a 0x37ec35786bb07ca)) (q (w 0x3429881930f46 0xb62f1883c8047 0x674278855b068d 0x1364137843f03fe) (w 0x34315853100fe 0x79412c8b6b005a 0x8e006898d0046 0x2364011803112f1)))) (q (q (q (w 0x3a00bc02b002e 0x560068017002a 0x4cc2c583af1205 0x28404489b10ee2) (w 0x15b4606807104da 0x2c4ac88cd0b02 0x68c03f84d90022 0xa342338c7e802f)) (q (w 0xe8c62281e103ca 0x4f40c78be10892 0x191c0bf8017050e 0x1fc26c8adf0056) (w 0x20c40d1836b0c56 0x2c4ac88cd0bc6 0x24e42e0839512a2 0x5400289550022))) (q (q (w 0x28fc0154017801a 0x4400a8017129e 0x340e18034802b 0x70c01888ec802f) (w 0x5e00b802b001a 0x8e00681c311cd 0xb627f80e10151 0x5600a80170045)) (q (w 0x5e1b589bf1159 0x4404788ad0c3a 0x8e28382290a0e 0x141c0118271001d) (w 0x8e00680150022 0x8c00a801102b9 0x70c02388e48047 0x8c00a800d0022))))) (q (q (q (q (w 0x340088a28802b 0x5600e80148047 0x54c0c5806d04b9 0x6c0ba8667062e) (w 0x244008800f0e8a 0x251449f800f801a 0x24ec0e188e50046 0x8e00680150022)) (q (w 0x3d201ac00d0351 0x3407e403b801a 0x1160068104807b 0xa82024c00d0581) (w 0x3416f404b801a 0x15600681e480a3 0xc7a02bc00d13c9 0x3407c4059801a))) (q (q (w 0x176006832480b7 0xcf202fc00d0331 0x341a44061801a 0x1960068aee80c7) (w 0x27b2034c00d15e1 0x341ab406b801a 0x1be006839280db 0x402039c00d0121)) (q (w 0x340844075801a 0x1ee00681c280ef 0x82a013c00d004d 0x34041407d801a) (w 0xec0368174801b 0x54c12a827d0092 0x45c19f4049954a 0x16c036c0750286)))) (q (q (q (w 0xc401540818246 0x544ae835b0066 0x12400780b88063 0x1d1429685650036) (w 0x199c0ba400f8056 0xce008807300de 0xcc4bc800f11d9 0x1d14060801b0086)) (q (w 0xac0238647015a 0x6f402a820c801f 0x14b409185a91052 0x6e37280d10c3a) (w 0x3e011800f0061 0x234a011cbc70069 0x3c00a88cf0036 0x80c00e88d88037))) (q (q (w 0x5400780110036 0x4613d8944801f 0x256200ac21f12c5 0x3a00dc9550016) (w 0x276c000400f803e 0x8a000c0630a46 0x10415e86b307ae 0xfc00983f319e2)) (q (w 0x3429381230afe 0x13a4028807700b2 0x8e015800f06d6 0x212446484830031) (w 0x142bf803f0026 0x8c015807711aa 0xdc00388528033 0xaac5fb8039124a)))))))) (q (q (q (q (q (q (w 0x232c4a08005127e 0xf8c08c40078032 0x189426c8cf90882 0x6603b853d00fe) (w 0x6449380370199 0x25444a785e31062 0x1400388cd1272 0x312c14488ec800f)) (q (w 0x2394473800d0246 0x22c0004007800e 0x601f857b007a 0x48c0a8828912b9) (w 0x1c49d894b001a 0xb1c5944007803e 0x170c013400d80c2 0x295c54a84e30702))) (q (q (w 0x16545ed82228033 0xcbc57385cb0746 0x31c453a800c8047 0xe8c1d083bd1822) (w 0xf3401b836b054a 0x2e1c01b80228063 0x8e1b582a5031e 0x48c02d80750149)) (q (w 0xe442d40338a62 0xd61328033103a 0x15b401ecbf70781 0x3c42c883512d2) (w 0x20b401e892c807f 0x9a01ec56d006a 0x7445ba84e317b6 0x98452b8a950632)))) (q (q (q (w 0xa9401e83cd07fe 0x178c015803f06d6 0xf3400c8030804f 0xd401f802710a2) (w 0x6601585e306d6 0x162c49584c112d1 0x3c01b8ae70046 0x39c00281230032)) (q (w 0x2b7c5304019800e 0x9e26385b90142 0x50401381490055 0x232445d882500da) (w 0x16c0cd8033153e 0x3c09187171092 0x2f6c05183d88063 0x2b9c52685cb0b2a))) (q (q (w 0xc40c78b45059e 0x39c002801911a2 0x20d200cc00f000e 0x23ec43d85e30072) (w 0xc600780190c2e 0x64018861711a1 0xe44ae4019801e 0x215c12380328063)) (q (w 0xdac01888330592 0xbb423680688063 0xffc34f81d71932 0xdac1e684f909fe) (w 0xd7a01ac00f12b6 0x13fc1ff869f16fa 0x24a41e6803509f2 0x256c467836b0062))))) (q (q (q (q (w 0x6600780070032 0x30c15b803b04e9 0x68c03f852b09b2 0xe8c2f1828d107a) (w 0x48c29888d906d6 0xcc430403192c6 0x258c0188189031e 0x9c610802a8063)) (q (w 0xce091805b00f2 0x29940e88c1116e9 0x171c2ca83cd07fe 0x23641b58005054a) (w 0x218201ac00f12de 0xd40c4818f0066 0x1c5c46c85e3107a 0x24cc007896f0c32))) (q (q (w 0x644b180070062 0xac013833a8033 0x22ec413806d0282 0xbc02d88e314f6) (w 0x1c5c30b819b0246 0x1c47988e911d6 0x2c12018c00f0032 0xec02284ff03fe)) (q (w 0x209c295807f01ba 0x171c2e2818d0956 0x130447640338a62 0xce09180330b16) (w 0x9240148bdb0059 0x9841ff8a570632 0x185c01988e314f6 0x23ac00280311096)))) (q (q (q (w 0x23cc47488ef1186 0x7c00780070032 0x374c03484fa800b 0x290c0c38695009a) (w 0x185c1b5871f0702 0x255400388e7129a 0x66007800502b2 0x29341de87670019)) (q (w 0xa944a889010742 0x3c4a6861706d6 0x7042c08688801b 0x15b434440299172) (w 0x31c03e89030b02 0x255430b894f0096 0x1c2016c00f129a 0xc614684d90ada))) (q (q (w 0xae40fa8065173d 0x46464c82f3004a 0xa2012c36b021e 0x68c03f8031005a) (w 0xf34112402980ea 0xa42a489270286 0x165400685c3004a 0x185c01580190b16)) (q (w 0x178c41881a3129a 0x1c4a588e709ea 0x1d40ac895112aa 0x2152006c00f000a) (w 0x240430b800d0046 0x1c4738951129a 0x3c002894b12aa 0x7403d80050042)))))) (q (q (q (q (q (w 0xc4798407000b 0x3742003c0050056 0xfec0a188a700ce 0x1894285854904ba) (w 0x355c1c081f1021e 0x5c0c38a430266 0x7c0cd844b06d6 0x23c43a8bb90c2e)) (q (w 0x1c47289450a0e 0x3c0028593008e 0x239465d828700ae 0x141c003808f008e) (w 0x1e03d801d000a 0x1600382dd0009 0x15d43a2856505d1 0x14003c52d034e))) (q (q (w 0x142e0802b02f6 0x97444d8300801b 0x1d140018507009e 0x5e00780050056) (w 0x141c00b801f0451 0x11740024017801a 0x5c006802b0a0e 0x8040094005803a)) (q (w 0x9da006c73500ba 0x1ec47b4013805e 0xc0008958802f 0xac002801d131a) (w 0x600289371292 0x4001c00d0055 0x1411b80108003 0x2102000c001001b)))) (q (q (q (w 0x149c6188db7057a 0x14028841b09d2 0x144b381ed001e 0x4400e898c8023) (w 0x1400b800500d6 0xe00680030002 0x144ac812f12f9 0x141c027802a8023)) (q (w 0x44a488dd0022 0x600780050006 0xc000829d0019 0xe27a8001803e) (w 0x25cc30b80090025 0x360078001000a 0x30741e380870389 0x1d9c25584870fb2))) (q (q (w 0x2b9c0c78be10b96 0x400286170012 0x14c44908987001a 0x25cc30b800903b2) (w 0x7c0078001000a 0x460d78080801b 0x4ec2b680270781 0x21040d7802b0282)) (q (w 0x25cc30b89a31176 0x1447b800d126e 0x2104008800f0002 0x24dc4d186171176) (w 0x144b988f7001a 0x14a008c001001e 0x9dc573818f1822 0x24dc49089870022))))) (q (q (w 0x23dc00689a3183a 0x144b986170012 0x5400f800f0002 0x25cc30b80090036) (w 0x140018001131a 0x1c4c7400d801e 0x185c004801b000a 0x4002898d12e6)) (q (w 0x16006800f0006 0x14005805f1315 0x1400589550006 0x7400080470006) (w 0xf6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h20 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z985 u84 84),(R Z1791 u51 51),Z2627⟩,⟨⟨(R Z190 u84 84),Z3996,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1167 85),(R u110 (R u101 Z1940 101) 110),(R u120 Z2896 120)⟩,⟨⟨(R u76 Z497 76),Z4083,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 (R u76 Z1423 76) 92),(R u110 Z2154 110),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z773 79),Z4157,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1588,(R u110 Z2375 110),Z3428⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),Z1825,Z2676⟩,⟨⟨(R u79 Z335 79),Z4015,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1217 120),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4101,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u85 Z1481 85),Z2250,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u79 Z807 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2411,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),Z1870,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,(R u121 Z1271 121),Z2044,(R u121 Z2945 121)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4118,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1529,Z2266,(R u120 Z3299 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2435,Z3612⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u101 Z1898 101),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨Z466,Z4066,Z466,Z466⟩,(R u92 Z1328 92),(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨⟨(R Z692 u142 142),Z4136,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1550,(R u101 Z2320 101),Z3326⟩,⟨Z927,Z1752,Z2551,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u20 Z995 20),Z1799,Z2642⟩,⟨⟨Z284,Z4000,Z284,Z284⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z501 76),Z4087,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 (R u76 Z1432 76) 92),Z2188,(R u110 Z3187 110)⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R u79 Z1595 79),(R u110 Z2380 110),Z3469⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R (R Z1843 u44 44) u164 164),(R u120 Z2684 120)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1224 120),Z2009,(R u121 Z2933 121)⟩,⟨⟨(R u76 Z548 76),Z4105,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1496,Z2254,Z3259⟩,⟨(R u79 Z811 79),(R u92 Z1637 92),(R u79 Z2415 79),Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u37 Z1879 37),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z408 1),Z4053,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,Z2048,(R u121 Z2976 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4123,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1536,Z2270,Z3306⟩,⟨(R u85 (R u65 Z873 65) 85),Z1723,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3984,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u21 Z1133 21),(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,Z1355,(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨(R u110 Z706 110),(R Z4141 u51 51),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1558,(R u110 Z2361 110),Z3352⟩,⟨(R Z931 u84 84),Z1756,(R (R Z2567 u58 58) u178 178),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),Z1809,Z2646⟩,⟨⟨Z289,(R Z4004 u51 51),Z289,Z289⟩,(R u20 Z1188 20),(R u37 Z1973 37),(R u120 Z2910 120)⟩,⟨⟨Z528,Z4091,Z528,Z528⟩,(R u21 Z1449 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u110 Z3201 110)⟩,⟨Z797,(R u79 Z1599 79),Z2387,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),Z1848,Z2700⟩,⟨⟨(R Z378 u136 136),Z4040,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u57 Z1239 57),Z2022,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z556 79),Z4109,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1506,(R u76 Z2258 76),Z3263⟩,⟨(R u76 Z815 76),(R u92 Z1651 92),Z2420,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z440 65),Z4057,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1305,Z2052,(R u121 Z2980 121)⟩,⟨⟨Z651,Z4127,Z651,Z651⟩,Z1541,(R u37 Z2296 37),Z3313⟩,⟨(R u20 Z896 20),Z1728,(R u110 Z2475 110),Z3645⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3988,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1143 21),(R u101 Z1932 101),Z2850⟩,⟨⟨(R Z483 u12 12),Z4074,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2106 121),Z3105⟩,⟨⟨Z718,(R Z4146 u62 62),Z718,Z718⟩,Z1571,(R u110 Z2367 110),Z3384⟩,⟨(R u20 Z941 20),Z1760,Z2588,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3871,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),Z1817,(R u20 Z2663 20)⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,Z1196,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4097,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u21 Z1462 21),Z2219,Z3227⟩,⟨(R (R Z802 u12 12) u15 15),Z1609,Z2399,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3912,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1866,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z395,Z4044,Z395,Z395⟩,(R u57 Z1251 57),(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4114,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1517,(R u76 Z2262 76),Z3294⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1672 1) 37),(R u79 Z2426 79),Z3601⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3953,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1892 101),Z2804⟩,⟨⟨(R u65 Z450 65),Z4062,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2056 120),(R u121 Z3027 121)⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1545,(R u110 (R u101 Z2310 101) 110),Z3321⟩,⟨Z901,Z1735,(R Z2511 u51 51),Z3661⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3992,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1157 85),(R u110 (R u101 Z1936 101) 110),(R u120 Z2887 120)⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,(R u92 Z1372 92),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨⟨(R u79 Z766 79),(R Z4151 u51 51),(R u79 Z766 79),(R u79 Z766 79)⟩,Z1583,(R u110 Z2371 110),Z3417⟩,⟨Z980,Z1765,Z2592,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z990 20),Z1796,Z2630⟩,⟨⟨Z261,Z3997,Z261,Z261⟩,(R u85 Z1168 85),Z1958,(R u120 Z2898 120)⟩,⟨⟨(R u76 Z498 76),Z4084,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 (R u76 Z1426 76) 92),(R u110 Z2161 110),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z774 79),(R Z4158 u62 62),(R u79 Z774 79),(R u79 Z774 79)⟩,(R u79 Z1589 79),(R u110 Z2376 110),Z3430⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1052 21),Z1831,(R u120 Z2678 120)⟩,⟨⟨(R u79 Z343 79),Z4016,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1218 120),(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4102,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u85 Z1484 85),Z2251,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3519⟩⟩,⟨⟨⟨Z87,Z3941,Z87,Z87⟩,(R u21 Z1080 21),(R u37 Z1873 37),Z2753⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,(R u121 Z1274 121),(R u120 Z2045 120),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z613 76),Z4119,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1530,(R u76 Z2267 76),(R u120 Z3301 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2444,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3959 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨Z469,Z4067,Z469,Z469⟩,Z1339,(R u57 Z2074 57),(R u121 Z3038 121)⟩,⟨⟨(R (R Z693 u46 46) u142 142),Z4138,(R (R Z693 u46 46) u142 142),(R (R Z693 u46 46) u142 142)⟩,Z1553,(R u110 Z2356 110),Z3327⟩,⟨Z928,Z1753,(R (R Z2562 u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z996 20),Z1800,Z2643⟩,⟨⟨Z286,Z4001,Z286,Z286⟩,Z1180,(R u37 Z1969 37),(R u120 Z2907 120)⟩,⟨⟨Z505,Z4088,Z505,Z505⟩,(R u92 (R u76 Z1436 76) 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u110 Z3196 110)⟩,⟨⟨Z791,(R Z4165 u62 62),Z791,Z791⟩,(R u79 Z1596 79),Z2382,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R (R Z1844 u44 44) u164 164),(R u120 Z2685 120)⟩,⟨⟨(R Z375 u136 136),Z4037,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1228 120),Z2011,(R u121 Z2934 121)⟩,⟨⟨(R u79 Z550 79),Z4106,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1500,Z2255,Z3260⟩,⟨(R u79 Z812 79),(R u92 Z1639 92),Z2416,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3946,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1084 21),(R u37 Z1880 37),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,(R u120 Z2049 120),(R u121 Z2977 121)⟩,⟨⟨(R u79 Z645 79),Z4124,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1537,Z2276,(R u120 Z3307 120)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1724,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3985,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1140 21),(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨⟨Z479,Z4071,Z479,Z479⟩,Z1358,(R u121 Z2096 121),Z3052⟩,⟨⟨(R u110 Z707 110),Z4142,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1560,(R u110 Z2362 110),Z3372⟩,⟨(R Z932 u84 84),Z1757,Z2568,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3867,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),Z1811,Z2647⟩,⟨⟨Z293,Z4006,Z293,Z293⟩,Z1190,(R Z1983 u167 167),(R u120 Z2911 120)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R u21 Z1452 21),Z2201,(R u110 Z3204 110)⟩,⟨(R (R Z798 u12 12) u15 15),Z1601,Z2388,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),Z1849,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z380,Z4041,Z380,Z380⟩,(R u57 Z1242 57),Z2026,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z557 79),Z4111,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1511,(R u76 Z2259 76),Z3291⟩,⟨(R u76 Z816 76),Z1656,(R u79 Z2421 79),Z3557⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z2796⟩,⟨⟨(R u65 Z443 65),(R Z4058 u51 51),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2053 120),(R u121 Z2981 121)⟩,⟨⟨(R u79 Z656 79),Z4128,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1542,(R (R Z2299 u46 46) u173 173),Z3317⟩,⟨(R u20 Z897 20),Z1729,(R u110 Z2476 110),Z3647⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3989,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),(R u110 (R u101 Z1933 101) 110),Z2851⟩,⟨⟨(R u76 Z486 76),Z4076,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z760 79),Z4147,(R u79 Z760 79),(R u79 Z760 79)⟩,(R Z1574 u15 15),(R u110 Z2368 110),Z3385⟩,⟨(R u20 Z942 20),Z1761,Z2589,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3872,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),Z1818,(R u20 Z2667 20)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4012,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u20 Z1199 20),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z541 76),Z4098,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1467 21),Z2220,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z804 76) 79),Z1614,(R Z2406 u15 15),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3913,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z1867,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1256,(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4115,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R Z1524 u62 62),Z2263,(R u120 Z3295 120)⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R u79 Z2427 79),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3954 u51 51),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1894 101),Z2806⟩,⟨⟨Z455,(R Z4063 u62 62),Z455,Z455⟩,(R u92 Z1316 92),(R u120 Z2057 120),(R u121 Z3028 121)⟩,⟨⟨Z672,Z4133,Z672,Z672⟩,Z1546,(R u110 (R u101 Z2311 101) 110),Z3322⟩,⟨Z903,Z1737,(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨Z180,Z3993,Z180,Z180⟩,(R u85 Z1158 85),(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨⟨Z492,Z4080,Z492,Z492⟩,(R u92 Z1374 92),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z767 79),(R (R Z4152 u51 51) u62 62),(R u79 Z767 79),(R u79 Z767 79)⟩,(R u79 Z1585 79),(R u110 Z2372 110),Z3418⟩,⟨Z982,Z1770,Z2593,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u20 Z992 20),Z1797,Z2639⟩,⟨⟨(R Z270 u5 5),Z3998,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u120 Z2902 120)⟩,⟨⟨(R u76 Z499 76),Z4085,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 Z1427 92),Z2167,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z775 79),(R Z4159 u62 62),(R u79 Z775 79),(R u79 Z775 79)⟩,(R u79 Z1591 79),(R u110 Z2377 110),Z3445⟩⟩,⟨⟨⟨Z35,Z3902,Z35,Z35⟩,(R u21 Z1053 21),(R (R Z1839 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u79 Z344 79),Z4034,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1222,(R u101 Z1999 101),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z546 76),Z4103,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1487 85),Z2252,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2413,Z3521⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u21 Z1081 21),(R u37 Z1874 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,(R u121 Z1277 121),Z2046,(R u121 Z2974 121)⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,Z1532,(R u76 Z2268 76),(R u120 Z3304 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨Z476,Z4068,Z476,Z476⟩,Z1341,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨(R (R Z695 u46 46) u142 142),(R Z4139 u62 62),(R (R Z695 u46 46) u142 142),(R (R Z695 u46 46) u142 142)⟩,Z1554,(R u110 Z2358 110),Z3328⟩,⟨Z929,Z1754,(R (R Z2563 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1001 20),Z1801,Z2644⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,Z1182,(R u37 Z1970 37),(R u120 Z2908 120)⟩,⟨⟨Z510,(R Z4089 u51 51),Z510,Z510⟩,(R u92 (R u76 Z1439 76) 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u110 Z3198 110)⟩,⟨⟨Z792,Z4166,Z792,Z792⟩,Z1597,Z2383,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),Z1845,(R u120 Z2690 120)⟩,⟨⟨(R Z376 u136 136),Z4038,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1229 u84 84),Z2016,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z551 79),(R Z4107 u51 51),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1501,(R u76 Z2256 76),Z3261⟩,⟨(R u79 Z813 79),(R u92 Z1643 92),(R u79 Z2417 79),Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u37 Z1882 37),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1294,Z2050,(R u121 Z2978 121)⟩,⟨⟨(R u79 Z647 79),Z4125,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1539,(R u37 Z2287 37),(R u120 Z3308 120)⟩,⟨Z883,Z1726,(R u110 Z2463 110),Z3642⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3986,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1141 21),(R u37 Z1911 37),(R u120 Z2842 120)⟩,⟨⟨(R Z480 u12 12),(R Z4072 u51 51),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u92 Z3096 92)⟩,⟨⟨(R u110 Z715 110),Z4143,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1562,(R u110 Z2365 110),Z3375⟩,⟨(R Z933 u84 84),Z1758,Z2570,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),Z1813,Z2661⟩,⟨⟨(R Z296 u69 69),Z4007,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u20 Z1193 20),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4093,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u21 Z1456 21),Z2217,Z3206⟩,⟨(R (R Z799 u12 12) u15 15),Z1606,Z2390,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),Z1855,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u57 Z1245 57),Z2029,(R u121 Z2939 121)⟩,⟨⟨Z558,(R Z4112 u62 62),Z558,Z558⟩,Z1512,Z2260,(R u120 Z3292 120)⟩,⟨(R u76 Z820 76),Z1659,(R u79 Z2424 79),Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u101 Z1890 101),Z2797⟩,⟨⟨(R u65 Z446 65),Z4059,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2054 120),(R u121 Z2982 121)⟩,⟨⟨(R u79 Z657 79),Z4130,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1543,(R u110 (R u101 Z2304 101) 110),Z3318⟩,⟨(R u20 Z898 20),Z1732,Z2486,Z3649⟩⟩,⟨⟨⟨Z174,Z3990,Z174,Z174⟩,(R Z1154 u151 151),(R u101 Z1934 101),Z2852⟩,⟨⟨(R u76 Z488 76),(R Z4077 u62 62),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1368 92),Z2117,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z764 79),(R Z4148 u51 51),(R u79 Z764 79),(R u79 Z764 79)⟩,(R Z1577 u15 15),(R u110 Z2369 110),Z3412⟩,⟨(R u20 Z944 20),Z1762,Z2590,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1045 21),Z1819,(R u120 Z2674 120)⟩,⟨⟨(R u79 Z331 79),(R Z4013 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1206 u56 56),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z542 76),(R Z4099 u62 62),(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1470 u157 157),Z2221,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z805 79),Z1620,(R Z2408 u15 15),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),Z1868,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z4047,Z401,Z401⟩,(R u121 Z1265 121),Z2042,(R u121 Z2943 121)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4116,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R Z1525 u62 62),(R u76 Z2264 76),Z3296⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u79 Z2428 79),Z3608⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R (R Z2827 u51 51) u56 56)⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,(R u92 Z1325 92),Z2064,(R u121 Z3029 121)⟩,⟨⟨Z674,(R Z4134 u51 51),Z674,Z674⟩,Z1547,(R u101 Z2316 101),Z3323⟩,⟨Z908,Z1750,Z2537,Z3665⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3994,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u120 Z2890 120)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,Z1384,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z771 79),(R Z4153 u51 51),(R u79 Z771 79),(R u79 Z771 79)⟩,Z1586,(R u110 Z2373 110),Z3424⟩,⟨(R Z983 u84 84),Z1774,Z2625,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u20 Z993 20),Z1798,Z2641⟩,⟨⟨(R Z272 u5 5),Z3999,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R u120 Z2903 120)⟩,⟨⟨(R u76 Z500 76),Z4086,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2170,Z3155⟩,⟨⟨(R u79 Z776 79),Z4160,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1592,(R u110 Z2379 110),Z3446⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1842 u44 44) u164 164),Z2681⟩,⟨⟨(R u79 Z346 79),Z4035,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z547 76),Z4104,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1490 85),(R u76 Z2253 76),Z3258⟩,⟨(R u79 (R u76 Z810 76) 79),(R u92 Z1633 92),Z2414,Z3522⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3944,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1082 21),(R u37 Z1875 37),(R u120 Z2790 120)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,(R u121 Z1280 121),(R u120 Z2047 120),(R u121 Z2975 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4122 u62 62),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1533,(R u76 Z2269 76),(R u120 Z3305 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R u21 Z1131 21),Z1905,(R u120 Z2839 120)⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,Z1353,(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨⟨(R u110 Z704 110),Z4140,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1557,(R u110 Z2359 110),Z3351⟩,⟨(R Z930 u84 84),Z1755,(R (R Z2565 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3865,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z1002 20),Z1808,Z2645⟩,⟨⟨Z288,(R Z4003 u51 51),Z288,Z288⟩,(R u20 Z1187 20),(R u37 Z1971 37),(R u120 Z2909 120)⟩,⟨⟨Z512,(R Z4090 u51 51),Z512,Z512⟩,(R u92 (R Z1442 u84 84) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u110 Z3200 110)⟩,⟨⟨Z793,(R Z4167 u62 62),Z793,Z793⟩,(R u79 Z1598 79),Z2385,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),Z1846,(R Z2697 u84 84)⟩,⟨⟨(R Z377 u136 136),Z4039,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1235,Z2020,(R u121 Z2936 121)⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,Z1503,Z2257,Z3262⟩,⟨(R u76 Z814 76),(R u92 Z1650 92),(R u79 Z2418 79),Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1102 u150 150),(R u37 Z1885 37),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,(R u120 Z2051 120),(R u121 Z2979 121)⟩,⟨⟨(R u79 Z648 79),(R Z4126 u51 51),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1540,(R u37 Z2290 37),(R u120 Z3310 120)⟩,⟨(R u20 Z894 20),Z1727,(R u110 Z2472 110),Z3644⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3987,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1142 21),(R u37 Z1912 37),Z2849⟩,⟨⟨(R Z481 u12 12),Z4073,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2102 121),Z3099⟩,⟨⟨(R u110 Z717 110),Z4145,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1566,(R u110 Z2366 110),Z3378⟩,⟨Z936,Z1759,Z2583,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3870,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),Z1814,(R u20 Z2662 20)⟩,⟨⟨(R Z298 u69 69),Z4008,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u20 Z1194 20),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4094,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u21 Z1458 21),Z2218,Z3211⟩,⟨(R (R Z800 u12 12) u15 15),Z1608,Z2394,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3911 u51 51),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),Z1865,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z392,(R Z4043 u51 51),Z392,Z392⟩,(R u57 Z1248 57),(R Z2032 u56 56),(R u121 Z2940 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4113,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1514,Z2261,Z3293⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1666 1) 37),Z2425,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z2798⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2055,(R u121 Z3026 121)⟩,⟨⟨(R Z669 u69 69),(R Z4131 u62 62),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,(R u110 (R u101 Z2307 101) 110),Z3319⟩,⟨(R u20 Z899 20),Z1734,Z2488,Z3651⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3991,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1156 85),(R u101 Z1935 101),Z2858⟩,⟨⟨(R u76 Z489 76),Z4078,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1369 92),Z2126,(R u57 Z3124 57)⟩,⟨⟨(R u79 Z765 79),(R Z4149 u51 51),(R u79 Z765 79),(R u79 Z765 79)⟩,(R u79 Z1582 79),(R u110 Z2370 110),Z3415⟩,⟨(R Z962 u51 51),Z1763,Z2591,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1046 21),Z1822,Z2675⟩,⟨⟨(R u79 Z334 79),(R Z4014 u62 62),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1216,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4100 u62 62),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u85 Z1475 85),Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z806 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2409,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3916 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),Z1869,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,(R Z4048 u62 62),Z402,Z402⟩,(R u121 Z1268 121),(R u120 Z2043 120),(R u121 Z2944 121)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4117 u51 51),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1527,(R u76 Z2265 76),(R u120 Z3298 120)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2429,Z3611⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R (R Z2828 u51 51) u56 56)⟩,⟨⟨Z465,Z4065,Z465,Z465⟩,(R u92 Z1326 92),(R u57 Z2067 57),(R u121 Z3036 121)⟩,⟨⟨Z683,Z4135,Z683,Z683⟩,Z1548,(R u101 Z2317 101),Z3325⟩,⟨Z926,Z1751,Z2541,Z3666⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3995,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1166 85),(R u110 (R u101 Z1939 101) 110),(R u120 Z2893 120)⟩,⟨⟨(R u76 Z496 76),Z4082,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1393,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z772 79),Z4156,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1587 79),(R u110 Z2374 110),Z3427⟩,⟨(R Z984 u84 84),(R Z1788 u51 51),Z2626,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
