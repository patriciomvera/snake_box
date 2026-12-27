import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354475212896) (lf 57349) (lf 57349)) (lf 12550840499) (lf 1761367) (lf 1157564758855778496)) (node (lf 11745239183) (lf 103916399665309) (lf 140202833862871) (lf 3350935)) (node (lf 35736342732817) (lf 97926681115943859833552900) (lf 66527500738633) (lf 100066027552796)) (node (lf 1925293) (lf 14027432077) (lf 2007251) (lf 12214689846))) (node (node (lf 1597587) (lf 1499191) (lf 1761481) (lf 3211535)) (node (lf 114361021636748) (lf 11732696719070832541742) (lf 6510223393) (lf 3211601)) (node (lf 6778363941) (lf 56630687948871) (lf 1007723) (lf 12214255651)) (node (lf 15906250925) (lf 14966989007) (lf 16443416757) (lf 13422362691))) (node (node (lf 1543577607) (lf 2039989) (lf 14698569883) (lf 3211553)) (node (lf 10182981059645553156114) (lf 1581121) (lf 486445941139210276) (lf 3244397)) (node (lf 6912598055) (lf 468418346611163204) (lf 13503584176538450182190) (lf 15435874339)) (node (lf 12819243183) (lf 123709085573321) (lf 8523833435) (lf 16643981379))) (node (node (lf 9740205138888510980100) (lf 35738222026805) (lf 5704884253) (lf 3244331)) (node (lf 1946378261) (lf 680003) (lf 495453140528185382) (lf 100065222246416)) (node (lf 3288637449) (lf 1695949) (lf 1153052362330144976) (lf 123157382692916)) (node (lf 12953460911) (lf 5704933395) (lf 69827176546366) (lf 126458065109076)))) (node (node (node (node (lf 155655) (lf 15772450916) (lf 155655) (lf 155655)) (lf 12550824083) (lf 52232641372183) (lf 3227907)) (node (lf 13892968591) (lf 864795044787683500) (lf 17114603743) (lf 3293509)) (node (lf 1297089471455658000) (lf 125908377247941) (lf 15638257893) (lf 109961632350236)) (node (lf 1053944579064430754) (lf 1695823) (lf 2023635) (lf 12885450816))) (node (node (lf 2483101701) (lf 34638307581975) (lf 1843413) (lf 3293461)) (node (lf 1812127763) (lf 140200686117047) (lf 1859683) (lf 3277139)) (node (lf 55528894341157) (lf 98531217821735768159698950) (lf 2056427) (lf 548899)) (node (lf 12684992653) (lf 13893165199) (lf 17114783959) (lf 14362001475))) (node (node (lf 4764917767) (lf 4094124083) (lf 794715) (lf 3178789)) (node (lf 1252030384766599174) (lf 35738221944865) (lf 8707908163813707907236) (lf 3211631)) (node (lf 56628540203047) (lf 114912455614661) (lf 16040911055) (lf 1925283)) (node (lf 12819226767) (lf 14027432137) (lf 16846119099) (lf 116561655005256))) (node (node (lf 95117487743109) (lf 4094124085) (lf 1826911) (lf 3178801)) (node (lf 103364630364300) (lf 1728707) (lf 9076870068535266394278) (lf 109960827043856)) (node (lf 57177155076104) (lf 1925327) (lf 1153052362061512880) (lf 15772057652)) (node (lf 11879686289) (lf 14430150867) (lf 9445881521099734106334) (lf 139652204838996)))) (node (node (node (node (lf 548883) (lf 15772467302) (lf 548883) (lf 548883)) (lf 29140480991253) (lf 51682885550102) (lf 3318163)) (node (lf 44533509398537) (lf 35738356211759) (lf 14967038159) (lf 3342663)) (node (lf 417827) (lf 7822338331541218279556) (lf 15638257865) (lf 125354795368476)) (node (lf 7315267629) (lf 6375989319) (lf 2056371) (lf 117660629778496))) (node (node (lf 4630683653) (lf 34088551759894) (lf 2040033) (lf 3277079)) (node (lf 29139004465171) (lf 12819325111) (lf 1876069) (lf 3244383)) (node (lf 125906229502117) (lf 127007486173319) (lf 13429720636300764741676) (lf 13423108168)) (node (lf 3288719399) (lf 8781650092566125265038) (lf 16577650871) (lf 15301640259))) (node (node (lf 13356032135) (lf 12819341499) (lf 745501) (lf 3326245)) (node (lf 10537361555) (lf 35738154827808) (lf 1892455) (lf 3309935)) (node (lf 127005338427527) (lf 647245) (lf 140203773452495) (lf 17046986878)) (node (lf 3288719377) (lf 15101206729) (lf 1007677) (lf 126457259802696))) (node (node (lf 112711552868493) (lf 35738221912093) (lf 69825498701911) (lf 3277107)) (node (lf 12819062927) (lf 55530505183301) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 368675) (lf 1679437) (lf 1007667) (lf 12214362166)) (node (lf 3691421747) (lf 14430134419) (lf 9445881518900173848766) (lf 14362173526)))) (node (node (node (node (lf 1597573) (lf 16644923512) (lf 1597573) (lf 1597573)) (lf 29140413874196) (lf 14430150857) (lf 3326217)) (node (lf 96766755192972) (lf 69823216672815) (lf 1843297) (lf 3260747)) (node (lf 1466531) (lf 56630151028807) (lf 1925227) (lf 136349911810076)) (node (lf 7315365933) (lf 6375989263) (lf 9224480056518695862450) (lf 12885778496))) (node (node (lf 13221601413) (lf 1581239) (lf 1007707) (lf 3195163)) (node (lf 46732801187861) (lf 140200551833775) (lf 59930162274341) (lf 3309923)) (node (lf 1026915284114751620) (lf 1646665) (lf 130307497500845) (lf 14362632278)) (node (lf 7449468967) (lf 53331750395977) (lf 2056315) (lf 876611))) (node (node (lf 1140924421) (lf 12550824091) (lf 794701) (lf 3309863)) (node (lf 12550627475) (lf 1153027620231151792) (lf 61029808136231) (lf 3219847)) (node (lf 1035923583015338118) (lf 876623) (lf 16040927409) (lf 13087703092)) (node (lf 35737416605713) (lf 8265082710607389065360) (lf 69827243663423) (lf 139651399532616))) (node (node (lf 918828891648401540) (lf 4094074925) (lf 12913153249393756520526) (lf 3211583)) (node (lf 14899429518) (lf 55531042086981) (lf 7047274597) (lf 136349106503696)) (node (lf 876603) (lf 630853) (lf 67076786634802) (lf 117659958689846)) (node (lf 3691405331) (lf 5704933397) (lf 17249067201) (lf 125359358771296))))) (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 12148170899) (lf 52232641470535) (lf 3162371)) (node (lf 13892722831) (lf 106115557138589) (lf 15101321431) (lf 3178821)) (node (lf 53330676293661) (lf 125907840344261) (lf 8121032805) (lf 105563585773596)) (node (lf 1532079) (lf 15906480325) (lf 2007219) (lf 15772074038))) (node (node (lf 873787397950718084) (lf 34638307680295) (lf 2040023) (lf 3178773)) (node (lf 1543675923) (lf 12953575611) (lf 53332622835744) (lf 3260753)) (node (lf 3557072901) (lf 56630687883271) (lf 1941739) (lf 12215148598)) (node (lf 12684992677) (lf 16040730831) (lf 17114800375) (lf 13423370312))) (node (node (lf 2617319431) (lf 2040001) (lf 16846119067) (lf 3244321)) (node (lf 10182981059645083369476) (lf 35738356260913) (lf 130307497435301) (lf 3309933)) (node (lf 3691307015) (lf 468414498119122952) (lf 13503516619794991923246) (lf 15436374118)) (node (lf 12819226791) (lf 15101206735) (lf 8523833403) (lf 16644595832))) (node (node (lf 9887797121271134814221) (lf 35738222026781) (lf 696349) (lf 3260715)) (node (lf 2214830101) (lf 811075) (lf 495452590436827174) (lf 105562780467216)) (node (lf 7046832165) (lf 1679555) (lf 1153052362330144944) (lf 125356405981236)) (node (lf 11879702673) (lf 6107619411) (lf 69827176415294) (lf 14227955796)))) (node (node (node (node (lf 286727) (lf 136354743648356) (lf 286727) (lf 286727)) (lf 1482805) (lf 51682885648454) (lf 3252619)) (node (lf 927837190414786694) (lf 1564735) (lf 140202699612375) (lf 3342661)) (node (lf 1297089473536073756) (lf 117111747289221) (lf 136904835916005) (lf 116558702215196)) (node (lf 1417261) (lf 5436465223) (lf 2023603) (lf 13087801408))) (node (node (lf 4630585349) (lf 34088551858214) (lf 1745097) (lf 3326229)) (node (lf 3422740499) (lf 12953575599) (lf 6913040483) (lf 3178845)) (node (lf 55528894275589) (lf 127007486189767) (lf 1941613) (lf 1335363)) (node (lf 15906349229) (lf 16040845519) (lf 17114783927) (lf 14362894422))) (node (node (lf 4765048839) (lf 4228341811) (lf 6510305309) (lf 3195173)) (node (lf 1252047976952643590) (lf 35738289143856) (lf 9003056068993060733092) (lf 3244399)) (node (lf 56628540137479) (lf 13490512069) (lf 16040911023) (lf 16643981347)) (node (lf 16040452239) (lf 15101206733) (lf 1144052309766652090) (lf 117661166649416))) (node (node (lf 112709673787525) (lf 35738221977645) (lf 53332690034775) (lf 3244337)) (node (lf 10537353356) (lf 1859779) (lf 8781695141208057757862) (lf 116557896908816)) (node (lf 57177826181128) (lf 1794243) (lf 1153051262549885104) (lf 136351522422836)) (node (lf 12953460881) (lf 14698586323) (lf 9445881521099734106302) (lf 123159664394326)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354877866086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 33538661720085) (lf 14967038151) (lf 3326211)) (node (lf 2951623176328392572936) (lf 69823350956087) (lf 17114587351) (lf 3162443)) (node (lf 811043) (lf 8412634141899923931268) (lf 16712016101) (lf 126454307012636)) (node (lf 4094009381) (lf 7449731143) (lf 1859795) (lf 123158187999296))) (node (node (lf 4630814725) (lf 12819292327) (lf 2040009) (lf 3293463)) (node (lf 46732801122323) (lf 140200551866551) (lf 59930162520133) (lf 3318163)) (node (lf 125905692565637) (lf 127008023044231) (lf 15906676941) (lf 14227767331)) (node (lf 4228259887) (lf 1712209) (lf 2039929) (lf 15302418532))) (node (node (lf 108862792384647) (lf 12685107355) (lf 6510256205) (lf 3211559)) (node (lf 12550643867) (lf 12953575613) (lf 61029808365639) (lf 3342703)) (node (lf 127005875298439) (lf 630851) (lf 140203773452463) (lf 100067638165556)) (node (lf 35737416622097) (lf 123709085524113) (lf 892989) (lf 13422649416))) (node (node (lf 95118293049477) (lf 4362575917) (lf 69825498701903) (lf 3178813)) (node (lf 14966546575) (lf 55531042054213) (lf 1908841) (lf 126453501706256)) (node (lf 483373) (lf 5436448837) (lf 811091) (lf 13087719478)) (node (lf 3959857203) (lf 14698569875) (lf 9408965512754617893054) (lf 15772336214)))) (node (node (node (node (lf 1335431) (lf 17046683755) (lf 1335431) (lf 1335431)) (lf 32988905898004) (lf 1761493) (lf 3178765)) (node (lf 114358941237388) (lf 11732696719620923932726) (lf 6510338129) (lf 3293515)) (node (lf 1859747) (lf 56630687899719) (lf 893035) (lf 139648446742556)) (node (lf 11879686309) (lf 7449731087) (lf 16712114405) (lf 15772155968))) (node (node (lf 13221798021) (lf 2039991) (lf 6376087635) (lf 3277083)) (node (lf 46732801122309) (lf 17114325175) (lf 486445941139456068) (lf 3342691)) (node (lf 1368103) (lf 40136939708425) (lf 1957999) (lf 15033172003)) (node (lf 7449600047) (lf 44535388905489) (lf 1040507) (lf 1925187))) (node (node (lf 40133315338245) (lf 16845856923) (lf 6510190621) (lf 3326247)) (node (lf 14698373275) (lf 1597507) (lf 495453140528414790) (lf 85771570872336)) (node (lf 3288653861) (lf 745539) (lf 17248886993) (lf 109963242962996)) (node (lf 4362477585) (lf 1728595) (lf 69827243532351) (lf 117661971955796))) (node (node (lf 918828892453707908) (lf 4094074909) (lf 12913288357932669026382) (lf 3277119)) (node (lf 14899724442) (lf 55531042021381) (lf 66527500755017) (lf 139647641436176)) (node (lf 10994736881380318609442) (lf 893005) (lf 2023669) (lf 123157516910646)) (node (lf 3959840787) (lf 5704818709) (lf 141304358772929) (lf 126458870415456))))) (node (node (node (node (node (lf 286725) (lf 126459138850916) (lf 286725) (lf 286725)) (lf 12550856883) (lf 52232641470487) (lf 3187075)) (node (lf 11745222791) (lf 106115557073053) (lf 140202833862863) (lf 3195205)) (node (lf 53330676293649) (lf 112713432342661) (lf 7047258185) (lf 10469531676)) (node (lf 1925295) (lf 13758931085) (lf 2056439) (lf 136351656640566))) (node (node (lf 1089541) (lf 34638307680279) (lf 15101239497) (lf 3227925)) (node (lf 3422724115) (lf 140200686117051) (lf 17248821471) (lf 3293521)) (node (lf 6778429477) (lf 98530627489893313900199942) (lf 1958123) (lf 12885426211)) (node (lf 11611185293) (lf 14966972615) (lf 16712130791) (lf 14227767363))) (node (node (lf 4764803079) (lf 136352328237236) (lf 1126021967331868826) (lf 3293473)) (node (lf 47832446984211) (lf 35738356260897) (lf 9003074085041039229124) (lf 3342701)) (node (lf 6912663591) (lf 468418346611163144) (lf 13503584176538449985582) (lf 876579)) (node (lf 11745419407) (lf 14027448465) (lf 17114816731) (lf 17046683715))) (node (node (lf 9887797121271134789636) (lf 4362575931) (lf 630813) (lf 3309867)) (node (lf 4093911069) (lf 1614019) (lf 135805726957799) (lf 9664225296)) (node (lf 26390829498376) (lf 1794253) (lf 1071986469257216176) (lf 126455917625396)) (node (lf 106114751766673) (lf 5839151123) (lf 69826371108926) (lf 15772319828)))) (node (node (node (node (lf 548871) (lf 139653278580836) (lf 548871) (lf 548871)) (lf 33538661834789) (lf 51682885648406) (lf 3260675)) (node (lf 1187857) (lf 35738356244535) (lf 14967070935) (lf 3227975)) (node (lf 303139) (lf 125907840311429) (lf 128108608659657) (lf 117658213859356)) (node (lf 3288703013) (lf 6376005711) (lf 2056419) (lf 109964048269376))) (node (node (lf 1409392645) (lf 34088551858198) (lf 2040021) (lf 3211543)) (node (lf 14161240211) (lf 140200686117039) (lf 106993846205060452603936802) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 7315693645) (lf 1597603)) (node (lf 15906218125) (lf 14966972559) (lf 16577781975) (lf 15033172035))) (node (node (lf 11208351879) (lf 8254906427) (lf 745557) (lf 3260709)) (node (lf 1269787) (lf 35738289143840) (lf 9003074083391570215076) (lf 3260783)) (node (lf 88859811120685952352403462) (lf 14027399367) (lf 17114718415) (lf 16644333688)) (node (lf 1450033) (lf 123709085556881) (lf 1007725) (lf 123158724870216))) (node (node (lf 95118293082253) (lf 35738221977629) (lf 69825498701915) (lf 3260721)) (node (lf 12617752730) (lf 1613893) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 57177826164744) (lf 1925339) (lf 1007715) (lf 139650057355316)) (node (lf 864788446912544912) (lf 14295916691) (lf 9445881521099733975230) (lf 125358687682646)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 32988906012708) (lf 1108007568553951430) (lf 3350935)) (node (lf 2951695242168969052172) (lf 69823350956079) (lf 17114587343) (lf 3195211)) (node (lf 1351843) (lf 1630279) (lf 15638241481) (lf 10469859356)) (node (lf 7315234853) (lf 5302181903) (lf 1859763) (lf 125357211287616))) (node (node (lf 2508919334607006007301) (lf 1107989974220161190) (lf 1117015867253227720) (lf 3326231)) (node (lf 29139004465157) (lf 17114325179) (lf 59930162520101) (lf 3162467)) (node (lf 125906229436549) (lf 7896134315035445444742) (lf 15906676909) (lf 14228414548)) (node (lf 7449485359) (lf 53331750412361) (lf 16712130793) (lf 15435874371))) (node (node (lf 1140924423) (lf 12819325107) (lf 794709) (lf 3227943)) (node (lf 14698127515) (lf 12953559217) (lf 61029808365607) (lf 3252619)) (node (lf 819750800901554310) (lf 647235) (lf 131407143362735) (lf 105565196386356)) (node (lf 4362477613) (lf 14027399313) (lf 8188166204) (lf 15772221512))) (node (node (lf 112710479093893) (lf 4362575901) (lf 69825364451415) (lf 3244349)) (node (lf 14966841499) (lf 46734143692805) (lf 66527500755045) (lf 9664552976)) (node (lf 385059) (lf 663629) (lf 811059) (lf 109963377180726)) (node (lf 3557187603) (lf 8043744303020015894674) (lf 17249067257) (lf 136353804124246)))) (node (node (node (node (lf 1597575) (lf 17047576702) (lf 1597575) (lf 1597575)) (lf 12685058213) (lf 15101255881) (lf 3244301)) (node (lf 936845489248256140) (lf 11732696719620923932718) (lf 6510338081) (lf 3342667)) (node (lf 1351717) (lf 47833655336967) (lf 909419) (lf 12080021539)) (node (lf 12685025453) (lf 4058707078566841466894) (lf 16443547861) (lf 136352327729216))) (node (node (lf 107763146522757) (lf 1581237) (lf 14967070931) (lf 3326235)) (node (lf 10182836931262867980292) (lf 17114325167) (lf 486445941139456036) (lf 3178861)) (node (lf 3691372583) (lf 44535120453641) (lf 69826438291535) (lf 15033720928)) (node (lf 4058562945784431820814) (lf 53331750363153) (lf 1007707) (lf 1597547))) (node (node (lf 4899020805) (lf 9224227824150620029082) (lf 794653) (lf 3162411)) (node (lf 1286173) (lf 565315) (lf 495453140528414758) (lf 10939924496)) (node (lf 2617548809) (lf 876635) (lf 17248886961) (lf 116560312827956)) (node (lf 11215908654132681342992) (lf 5839167571) (lf 69826438225983) (lf 123159530176596))) (node (node (lf 1215997189231337478) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3309887)) (node (lf 122058542629006) (lf 97926090784102505085681668) (lf 8121032807) (lf 10940022812)) (node (lf 1433773) (lf 14027432133) (lf 2056437) (lf 125356540198966)) (node (lf 92484965266054652776169490) (lf 46734747664404) (lf 17249018049) (lf 15033262176))))) (node (node (node (node (node (lf 548869) (lf 15301697636) (lf 548869) (lf 548869)) (lf 12282388627) (lf 47834326425623) (lf 3195139)) (node (lf 13892706439) (lf 103915996946589) (lf 15101321423) (lf 3227973)) (node (lf 1297071879269613584) (lf 125908377215173) (lf 8121032777) (lf 13087506460)) (node (lf 1925307) (lf 1062963875027648652) (lf 2023651) (lf 139650191573046))) (node (node (lf 1409359877) (lf 30239992635415) (lf 16711950549) (lf 3277077)) (node (lf 5570207763) (lf 12953575607) (lf 140752589668560) (lf 3227987)) (node (lf 6778298373) (lf 98531217785703672605851654) (lf 1925347) (lf 12886237248)) (node (lf 15906218149) (lf 16040714439) (lf 17114783975) (lf 14228676692))) (node (node (lf 2617434119) (lf 4228358203) (lf 6510305365) (lf 3326241)) (node (lf 47832446984199) (lf 35738356162593) (lf 9003074085041039229092) (lf 3162479)) (node (lf 6912532487) (lf 468418346611146760) (lf 17114718439) (lf 1335403)) (node (lf 16040452263) (lf 123709085556937) (lf 17114816699) (lf 17047249022))) (node (node (lf 86321394720901) (lf 33539064504349) (lf 12839366270349736509468) (lf 3326251)) (node (lf 103914386186381) (lf 1630403) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 57177826181156) (lf 1925325) (lf 1153052362329948336) (lf 12080472116)) (node (lf 12953460909) (lf 102157552558725185994768402) (lf 572024230268092478) (lf 136353669906516)))) (node (node (node (node (lf 286739) (lf 15435915366) (lf 286739) (lf 286739)) (lf 33538661834773) (lf 47834259308566) (lf 3293443)) (node (lf 44532435656713) (lf 69823350956091) (lf 17114587355) (lf 3293511)) (node (lf 319523) (lf 125908377182341) (lf 16712016103) (lf 123155772080156)) (node (lf 4094042157) (lf 7449747535) (lf 2056403) (lf 116561118134336))) (node (node (lf 2483200005) (lf 30239925518358) (lf 1843401) (lf 3227927)) (node (lf 115460667555987) (lf 17114341567) (lf 15504023779) (lf 3211615)) (node (lf 99517413499013) (lf 127008023109831) (lf 7315693613) (lf 13422362659)) (node (lf 1433647) (lf 16040714383) (lf 16577781943) (lf 15033983072))) (node (node (lf 13355835527) (lf 4501284810151336230938) (lf 6107602973) (lf 3309861)) (node (lf 1270064574820999186) (lf 35738289045536) (lf 9003074085041038983332) (lf 3285391)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 17114718383) (lf 17046683683)) (node (lf 4362477615) (lf 14027432081) (lf 8255283261) (lf 125357748158536))) (node (node (lf 112710479126669) (lf 4362575925) (lf 53332690001999) (lf 3227955)) (node (lf 12617752716) (lf 46734412161093) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 385069) (lf 1053962173398220994) (lf 1007699) (lf 105565330604086)) (node (lf 1466419) (lf 14698602707) (lf 9445881521099197104318) (lf 126458199326806)))) (node (node (node (node (lf 1335429) (lf 16643981419) (lf 1335429) (lf 1335429)) (lf 32988906012692) (lf 15101255893) (lf 3178761)) (node (lf 114908697059469) (lf 69823216705591) (lf 9371954918371161194702) (lf 3244363)) (node (lf 1368227) (lf 47834058006599) (lf 1117020816129425608) (lf 15771861020)) (node (lf 4094009357) (lf 7449862223) (lf 1728691) (lf 126456722931776))) (node (node (lf 11074117765) (lf 1499317) (lf 778331) (lf 3162395)) (node (lf 46731190509573) (lf 12819292335) (lf 55531981545509) (lf 3228003)) (node (lf 810742502000967812) (lf 8486430125394151096454) (lf 15906480301) (lf 14362001443)) (node (lf 4228243495) (lf 53331750412305) (lf 17249018089) (lf 15436636262))) (node (node (lf 4899020807) (lf 12819325083) (lf 6510256157) (lf 3260711)) (node (lf 120407060603027) (lf 17248559281) (lf 56631493189671) (lf 3187075)) (node (lf 1035927981531652258) (lf 745551) (lf 17248936173) (lf 12080144436)) (node (lf 3288702993) (lf 15101206673) (lf 2089087) (lf 136352864600136))) (node (node (lf 112711552966797) (lf 33538661785629) (lf 69825364418639) (lf 3162431)) (node (lf 12751945870) (lf 55530236715013) (lf 57731273498697) (lf 15771762704)) (node (lf 483375) (lf 7315529805) (lf 679987) (lf 116560447045686)) (node (lf 3959873587) (lf 1744981) (lf 17249067233) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 139654620758136) (lf 1335443) (lf 1335443)) (lf 1098981675319574692) (lf 1843415) (lf 3293453)) (node (lf 114361021636750) (lf 11732696719620923899950) (lf 53332689952801) (lf 3178833)) (node (lf 3557138469) (lf 56629748359175) (lf 876643) (lf 12080930868)) (node (lf 11879686285) (lf 14027448519) (lf 16443547829) (lf 139650862661696))) (node (node (lf 1105927) (lf 16711688373) (lf 14967070875) (lf 3178785)) (node (lf 10182981046450943836164) (lf 9371810785588751548590) (lf 468429893160960036) (lf 3195245)) (node (lf 3154436103) (lf 44535120437257) (lf 69826438291503) (lf 15302156388)) (node (lf 11879702695) (lf 12396644407632502292496) (lf 1007675) (lf 1925315))) (node (node (lf 4899086345) (lf 1548349) (lf 696397) (lf 3195179)) (node (lf 2214830107) (lf 581699) (lf 468430992672604198) (lf 98965710602256)) (node (lf 3288653833) (lf 12175328519692063703106) (lf 15638077617) (lf 117659824472116)) (node (lf 106114751783057) (lf 6107603027) (lf 69827176546398) (lf 125358553464916))) (node (node (lf 9731956871) (lf 106115557187741) (lf 15101321435) (lf 3326271)) (node (lf 14899724430) (lf 97926681079912863791333380) (lf 7047274569) (lf 98966515908636)) (node (lf 1417379) (lf 15906513101) (lf 2007267) (lf 126456051843126)) (node (lf 12282405043) (lf 134154714497220) (lf 17248821441) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a410c31b0815 0xf7420648238b76 0xa941568188904b 0x209e2b785e2854b) (w 0x1042414c38500f1 0x15fc267482b8636 0x4f411544c98992 0x182c330817b0532)) (q (w 0x22a267c0130c12 0x15c4116482d8396 0x121c23f836e905f 0x20ce2bb840c9063) (w 0x195a41ac1f10459 0xaac0c446578d9e 0x12ac26d42a38546 0x10b421987c8906f))) (q (q (w 0x20ee21587e69073 0x1f3241cc8390fae 0x1f5a41ec4330862 0x20f4400883f885e) (w 0x2106215875c907b 0xf7420548438eb6 0x211e36c8694908b 0x1f72424c2bd0311)) (q (w 0x1f22425c7cd0856 0x212c426c42f0852 0x1f3421087ea9097 0x107c21787ca909f) (w 0x15cc25f484f909e 0x1e34215878e90a3 0x21562b785de90a7 0x10bc3c948578816)))) (q (q (q (w 0x10bc40148598f1a 0x10ac3bb485b8fb2 0xa4c2f1485d8eea 0x18e636c863890bf) (w 0x32a430c62d0191 0x7c410c48638c5a 0x1846308863290cb 0x1a6a319c13b0455)) (q (w 0x5ec1af86650d66 0x14942a7818890cf 0xe541cd885690d3 0x5ec30a86668737) (w 0x215e15780fe8ccf 0x18ba435c575097d 0x1b54358486d8daa 0x185431a462f8c5e))) (q (q (w 0x8a358c0c90c6b 0x6223e1c74d0f86 0xf741fe42b38566 0x21c62e085e290df) (w 0x5ea439c57707f9 0x35c22246658cca 0x122442b40d787e6 0x21d6092821a90af)) (q (w 0x1d7243bc1f1042d 0x8ec3bb48798482 0x21f6149822a90f7 0xe9443fc43f092d) (w 0x132a440c0ff01ee 0x17242cc4883860e 0x221e145822a910b 0x1b22444c4710815))))) (q (q (q (q (w 0x150c445c35f108e 0x223e08e8166911b 0x128a448c57110bd 0x1b543044893820a) (w 0x225e0098661112b 0x1a5a44cc3150681 0x22561af8013112a 0x5a244dc52b0ba9)) (q (w 0x16442f9489d8066 0x22860f88214913f 0x12f2451c6d50d2d 0xf7444448a58ada) (w 0x22a60f8822a914f 0xafa455c125097d 0x22b607f80f904ae 0x2ba309c6150c25))) (q (q (w 0x8142cc46158406 0x22c60928166915f 0xff2459c2931151 0x15c411548b58ae6) (w 0x49428284be916f 0x15a40d085609173 0x22ee15d85ea8343 0x62245ec1bf02a9)) (q (w 0x9bc16848bf8b8e 0x230e1cf85689183 0x4a462c50502d1 0x1312304c60b0c12) (w 0x34c07d460b8b36 0x23261798342918f 0x1d8a442c3ef1109 0x1b4a465c75b05e6)))) (q (q (q (w 0x225c0bd48cd8cce 0x1986330817a912f 0x12ea467c5750455 0x1a5c1af48d18ada) (w 0xa1c14081888d2f 0x23562fa881c91a7 0x123c222c0d50889 0x7bc10f48d78b8a)) (q (w 0x236e2b885e291b3 0x180e30286030025 0x11a4302c2bb0be5 0x22fe29488be91bb) (w 0x171446fc48f0be5 0x238e06a836e91c3 0x22f2447c88f0995 0xf7420748bd822e))) (q (q (w 0x150c14788cc91cb 0x23362ef85e30376 0x2312473c1f1045d 0x15dc11748c5824a) (w 0xc3c26548e9881e 0x23b6137889a91d7 0x18da477c0d101d9 0x7a404e46378dae)) (q (w 0x224e1de889291e3 0x17ca479c0d1015d 0x35407648f5856a 0x9ec05c821691ef) (w 0x23ee219833491f3 0x71447ec1c301fd 0x23fe028811702aa 0x144173842311f5)))))) (q (q (q (q (q (w 0x23ee11d88ff074a 0x96612d82590b31 0x1aba12dc1db05a1 0x23d2423c35f108e) (w 0x71404548f58b8e 0x55608b815491ff 0x238a480c4311005 0x20c407f80fb0752)) (q (w 0x15d425e483185ce 0xdfc2b148e38432 0x15cc26d437f8ad2 0x20404f4903881e) (w 0x241e03680ee920b 0xff2484c5530311 0x622428c2f310a2 0x133213fc27f050a))) (q (q (w 0x1b64342490b85da 0x24360d280ee8d0b 0x243e29e853f10cd 0x13a2488c57309bd) (w 0x14ec2704913895e 0x245e18a84f0922b 0x97248cc911081d 0x14ec273425d81a6)) (q (w 0x247606980ec9237 0x247e28384fd0fa1 0x17aa490c31b081d 0x151c2f449238b1a) (w 0x249e2d684f0924b 0x13a2309c6130025 0x17c1a349298b4e 0x24b618d84e09257)))) (q (q (q (w 0xaca497c08101fd 0x12ac26e42b38572 0x24c61eb80a08573 0x137a499c03701dd) (w 0x24de18d89358956 0x246a49cc8bf0bd5 0x12bc273491b862a 0x24f62dd85e09277)) (q (w 0x17c42f6854f117d 0x13c43db836e927f 0x17a4294858d0b8a 0xd7c45186869283) (w 0x212449f48a385fe 0x250e2d3854711ea 0x17c24a2c58d0999 0x20b22f7c5ef0b0a))) (q (q (w 0xe441445f1875e 0x20b602688fe9053 0x172a0abc11702ad 0xb9c19b45cb8a52) (w 0xcd61738334866f 0xc421fac2e907e9 0xb94189431185ca 0x56608b81588627)) (q (w 0x4da09cc1150271 0x146c2984137822a 0x536087814c8a63 0xf9a0fec11103f9) (w 0xb7418043e785c2 0xbfe16e82fe8603 0xca2192c2df0649 0xb7c193432985be))))) (q (q (q (q (w 0x151628e8544864f 0x150217ec2dd05f9 0x14742a145418a3a 0x12b628f84ac8a87) (w 0x220a096c10d0259 0x167447548838b3a 0x23fe27b893691d7 0x243a1cdc4770735)) (q (w 0x434267490f8a3a 0x183e3078012899f 0x4a303c6070025 0x19740bd40138c1a) (w 0x197632f817a8c1b 0x7f20bdc66302f5 0x19c40fe465f8cde 0x198e349835e83fb))) (q (q (w 0xd7a337c69506bd 0x1a6c1af46718d32 0xd7e34e835e8d27 0xf9a34ac6a707cd) (w 0x1adc25643e78d52 0x1a6e35d84ac8d33 0x12b234ec6b90959 0x1b5c33b44ad8d6a)) (q (w 0x1a9e36b86c68cef 0x198a306c6d70c19 0x1b5c25646638dae 0x192e36c864a895b) (w 0x181a354c6d90d7d 0x1b6432e46078db2 0x19be36c866e8cbb 0x1952312c6d50c49)))) (q (q (q (w 0x1b5434346558daa 0x1a3636a868c8d0f 0x1a5232fc6d50cbd 0x1b5434c46958daa) (w 0x1936367864c8d33 0x19b235ac6cf0d99 0x1b3c351466d8d9e 0x4e36780128d47)) (q (w 0x19c20bdc6cf02f5 0x1acc30f46718d9e 0x18a635986288c3f 0x1a22322c6b30c89) (w 0x1acc34746898d66 0x1a9635986a48d1f 0x1a4a307c6b30c1d 0x1a0433f46938d66))) (q (q (w 0x194634086508cff 0x196a31ec6810c79 0x1a0430c465b8d02 0x18ae340862a8c33) (w 0x8a323c6810c8d 0xba401146818f7e 0xb96172802285d3 0x8a359c7bd0045)) (q (w 0xb9c01142db85b6 0xbae175802285cf 0x8a1b1c3630045 0x1ecc011436b86d6) (w 0x1ae63d180228d6f 0x8a35dc7a70045 0x1f1c01146bf8f16 0x1b363d580228d8f))))))) (q (q (q (q (q (q (w 0x8a367c7730045 0x1ebc01146d58f6e 0x1b663ac80228daf 0x8a373c6e70045) (w 0x841b740238e0e 0x1c1e396836e8043 0xdba00cc01906dd 0x1d24383401d803a)) (q (w 0x1a063a4868086df 0xb6a359c7470d65 0x46c17542db8e56 0x1a6e089869a85d7) (w 0x12b234ec1130d39 0x44c34c44ad8226 0x1ade39f86b68d33 0x1aea35cc7310d71))) (q (q (w 0x1c9c35f46bb8e6a 0x1b1e3a886c68d7f 0x1b3a366c7390d99 0x1d0c36a46cf8e46) (w 0x1b5e39e86d68dab 0x1b9a36cc71f0db1 0x1bf401146dd8dba 0x1b9e09288e28047)) (q (w 0x85237ec1250981 0x1f3a383c12510d6 0x225a391c5070a06 0x48c393c1f503e6) (w 0x1f0a396c21b042e 0x206400c801d0042 0x1dce2d784ec8eb3 0x1e2e29983cb0ac1)))) (q (q (q (w 0x1e8e3ad831b0ec9 0x10441f2831d0c11 0xbb41ff47a7881a 0x7040e480988f57) (w 0xf841ef88948f5f 0x1ece439821687bf 0x1ede0a08147112d 0x1ef608e813b02cd)) (q (w 0x77e0f281df0311 0x21c20f2c14509b9 0x2a406747bf88da 0x1f1e0a282b88153) (w 0x59a435c20104b9 0x2ba438c10f021a 0xfc6068820307e2 0x8b2439c44706bd))) (q (q (w 0x12cc2bc489583f2 0xa6c0bb829e91c7 0xa9c15787868537 0x24de2bb822c853f) (w 0x137a4a3c07f01fd 0x50c1174949828a 0x6400e86c69297 0xabc16c494d903a)) (q (w 0x25460368098929f 0x254e28d85210ba9 0x91c14e817b0cf5 0xe1401c831292ab) (w 0x255e2d080ef07fe 0x17824acc1f70af1 0x253a4adc1b3036a 0x4740b4495d8bf2))))) (q (q (q (q (w 0x6c445b895a92bf 0x183433448b78366 0xc4260466983ba 0x1a7e331869e92c3) (w 0xc417e86130d15 0x47446c42fd85ba 0x258e28f84bc91b3 0x92e125865f0cc1)) (q (w 0x8aa4b2c57509bd 0x12ac2bc49678366 0x43c086816892d3 0x25b6288856492d7) (w 0x137a4b7c4b50af1 0x6c415c49718092 0x12ac25e4973836a 0x25de1cb84da92eb))) (q (q (w 0x11c4b849798722 0x25ee01884be92e3 0x25824bec5470ad1 0xdec2604961824e) (w 0x16c411a497f86f2 0x148428e85de9303 0x26162b685de9307 0x261e14785c30bc5)) (q (w 0x17ba4c4c37b0975 0xf542b2498b8a8e 0xcb4273498d8a22 0x26462a38511131f) (w 0x177a4c9c52f0981 0x265623984a3071e 0xb324b1c51b12c5 0x17344b74997851e)))) (q (q (q (w 0x234646885d492df 0xb924ccc3b50689 0x174c260499b8076 0x267e1fc8578933b) (w 0x1ada4d0c02f02d1 0x268e00c8021003a 0x266a4d2c5470be5 0x11cc2f1499b822a)) (q (w 0x146c28f84ba934f 0x26ae2e185e09353 0x26b604183c50139 0xb624d7c0cf049d) (w 0x17e4157893f03ce 0x1a4c36185309363 0x26d636985429367 0x265a4dbc01d02a9))) (q (q (w 0x754332499784ca 0xa5416749b9839e 0x152c0a784e89377 0x6400e86cc937b) (w 0xb324dfc7f30042 0x19ec15049c18542 0x10542c984e69387 0x2716288832d0a8e)) (q (w 0xb324e3c291059d 0x17ca4e4c265051a 0x16b44e249cb8b1a 0x27364c38866938b) (w 0x17ba448c8910459 0xa9449c49cf855e 0xa962fc81e703c2 0x150a49cc2f70685)))))) (q (q (q (q (q (w 0x7ac16c49d18da2 0x1f1c1c984de93a7 0x27560a284ab09f2 0x275e288854706fd) (w 0x27662fc8547054a 0x26a4edc28b104d 0x208a4eec083078a 0xbb41a149df8526)) (q (w 0x264e090899293c3 0x1a4a4f1c13f02d5 0x271a4f2c47308da 0x15c443e49e7839e) (w 0x27ae1da84a293d3 0x25324f6c1f70455 0x206a4a6c81d0042 0x124c3f449ef8bc2))) (q (q (w 0x27ce1d385f293e3 0x79e0f381e10311 0x149429485e91039 0x27de06a80e893eb) (w 0x552448c2931121 0x71e27684e7038e 0x27e6087811110f9 0x27ee08e814502cd)) (q (w 0x17aa4fec5bb0bbd 0x78c45f8189056a 0x1bc07749ff83d2 0x78c040809c9403) (w 0x27fe4ff8568813b 0x25da501c27305a1 0xbc44c449778632 0x281e18c8340940b)))) (q (q (q (w 0x8aa4bcc9790945 0x136a504c2910292 0x25e4505c38f0716 0x2836364854492f3) (w 0xb7c16e83410f41 0x28460ec82d0941f 0x284e2a3851109cd 0x13a24c8c5a91321)) (q (w 0x168c47dc4e711f6 0x285e13785d4942b 0x183450cc6bd0a61 0x3e40e4808a9437) (w 0x11a42054a1d81f6 0x169c2a382a4943f 0x2886299856a854b 0xbfa511c08101ed))) (q (q (w 0x282512c6030d06 0xfac1ff4a2780da 0x28ae48888209453 0x28b629a8131098d) (w 0x2082517c4af098d 0x4ec47f4a3187ba 0x142c25788fa9467 0xe6c1ce450b8b4a)) (q (w 0x43c088822a8737 0x28d62dd8578873b 0x1e9251bc145045d 0x22243e24a3988aa) (w 0x28f622a87ac9477 0x17ba51fc8890f59 0xf5c2534a418a9e 0x10a423187a49487))))) (q (q (q (q (w 0x1c12522c0d50e0a 0x29143d680d508ba 0x26962d389a4948b 0xb7c2a284e30f6a) (w 0x1b4c3e282e306aa 0x20437244e38cce 0x1cac0c581d90312 0x174416884e30f76)) (q (w 0x1c1406980ff093a 0x11a42bc85b908ba 0x103c20582250452 0x1ee439482e105be) (w 0xa4c148828b05c6 0xcac27341d9851a 0x291e2d3855109c7 0xaf4524c08901fd))) (q (q (w 0x1cc03a81890032 0x34412f82db01de 0x11a438282cd01a6 0x211422b849d0f8a) (w 0x1cac16f87a51112 0x292e0ec82e10f76 0x2492526c503097d 0x141c50749258b4e)) (q (w 0x293e24f842b0f42 0x28404183cf0031 0x76c37280670132 0x294616d81cd0f76) (w 0xb3413a870501a2 0x292c2058a4f059e 0x291417082df03b2 0x1e920ecc7890ee2)))) (q (q (q (w 0x1ea4522c4550836 0x293e0f180989497 0x15e2525ca4b0f59 0x7645254a5383e2) (w 0x16b44c741d98f5a 0xb8416f840e931f 0x295628383429497 0x1d5c3e281f11469)) (q (w 0x189c35183be94af 0x1c1aa8463017a 0x91410583530022 0x1e1a18a0f00be) (w 0x16cc16e82df0a0e 0xb7443787a10932 0x1ea421487a5085e 0x7660ec8a59883e))) (q (q (w 0x296e2a684850bdd 0x295616e82df14a9 0xb8c16e81251499 0x295602f8a54949b) (w 0x151c52ec4db0f69 0xabc2fc85ef0a76 0x102c44484690f8a 0x1eb43d487a10a0e)) (q (w 0xb7c214841b0856 0x295a52fc2e305c2 0x11a4253823d0bf6 0xb7c3d484350816) (w 0x295e17085b305c6 0x295c530c41f1479 0xce428383410766 0x297c3d282dd05be)))))))) (q (q (q (q (q (q (q (w 0x1e842178a3c94af 0x295e52f87a514ae 0x297e17182df1291 0x7660ec8a570ee1) (w 0x1eb2524c4871491 0x12242f74a399472 0x153424a85ee94c7 0x29962dc85788a9b)) (q (w 0xb32533c2930595 0x10b43e04a698526 0x13fc52f4a6b83b2 0x29ae5358a3894db) (w 0x136a537c1db059d 0x102c3d44a718a76 0xb8416f84690906 0x29d621887c094e7))) (q (q (w 0x1e820ecca6b03b2 0xb7c4534a6b94da 0x1eb2536c7a50f52 0x28fa536ca6d0862) (w 0xb8416f8a6d084e 0x151c50a44278f52 0xb8c16e88b8942b 0x1ec42a3850a9173)) (q (w 0x1d5c21987a11172 0x108c21387c50482 0x142e18384c4884f 0x1ed43b8843314d5) (w 0x11c44ef4427884e 0x67c12b88489173 0x1fc04d80ff013e 0x283c1d983bd0dca)))) (q (q (q (w 0x141c3d087bb0e56 0xb8416f840b08d2 0xb8416f8a3b0f42 0x7c413d821684af) (w 0x1e9421582569093 0x76452287a908aa 0x1eb20ecc4270f82 0x1a12bc1d9085e)) (q (w 0x1e9443782df0582 0x107c3d482dd0852 0x7643d682570f42 0x95c3d08507084e) (w 0x1e22003c4270f82 0x109c3e0800714ae 0x295c52c40078ee2 0x29ac3da41d98ee2))) (q (q (w 0xb4212bc5090a2a 0xb7c1a141018202 0xe8c2f74a3f85ba 0xb8451a43a38742) (w 0x7c447c4a5985c6 0x29b6149822c94d7 0x8520ecc1d914e9 0xa2c07d4a7584de)) (q (w 0x29e603780a094ef 0x76451e4a7b879e 0x29f608182cc947b 0xb7c205841b0f51) (w 0x29543724a7f85c2 0x295621387c100fe 0x11543d0842b0f49 0x7643d685071503))))) (q (q (q (q (w 0x13a2541c4270f82 0x151c0408a5502aa 0x1f1423480f90b4e 0x12bc3d488890816) (w 0xb8452f87b50836 0xef43728257000e 0xb7c16e87710682 0x7643d6842b0f42)) (q (w 0x58453b82ce84af 0x1e845078a3f093e 0x11a452b842b0f12 0x1dc425f800714fe) (w 0xb7417181d90f5a 0x28f43d282570f62 0x1e54184270f82 0x3220ecc28b0595))) (q (q (w 0x341aa847b0c5e 0x1c110835b0022 0xacc29a84c484af 0x151c2f485ef0afa) (w 0x16bc3dd872b0bee 0x102c23484af000e 0x1ea428482e105be 0x6221adc7ad083e)) (q (w 0x13a447a8535029e 0x10d42ce8547098a 0x16bc3dd872b0672 0x14242d984af000e) (w 0x1004540835b0932 0x1ea4205846906b6 0xd6c17082df148a 0x109e11d87c086b7)))) (q (q (q (w 0x1a1adc00706b6 0x34c144449f8476 0x1c14317c0ef01d6 0x10a43d2886f0172) (w 0xb8416f88890f5a 0x28e2372c75705ba 0x1b943d4841f0836 0x8e411b8137006e)) (q (w 0x1c26584c5034e 0x1b961ad87c5095e 0x1b942ce8a610f49 0x283c02f83be8ee3) (w 0x18c43518507147e 0x10bc3d0840f0192 0x1dc43d488a70f5a 0xb7c372859d0f4a))) (q (q (w 0x4400682e106aa 0x1f14003822106a6 0x142424f87c106b6 0x127e13782ca86b7) (w 0x15e43d481ef1301 0xa2c2ee85d90816 0x1c17182e105be 0x127c11b87568bb3)) (q (w 0x8e43c446a3800e 0x17640af80070d46 0x28fc26f84db0276 0x1a8e27d82e305be) (w 0x1ea420782570815 0xb8416f8499083e 0x1a8c22a82578f5a 0x136c0dc85448d47)))))) (q (q (q (q (q (w 0x32431886b509be 0xb841aa82df081e 0x8841718011001a 0x1ea444484fb000e) (w 0x1e94214841b0f5a 0x4617082df0d46 0x28e21aac5ab0c09 0x443d0842f0856)) (q (w 0x1c213835b0f6a 0x1d5c52687c08023 0xd6e00382370476 0x102a008c0110f62) (w 0x106c3d687a90936 0x1f042838a0f0852 0x1ec418387a10476 0x1c17082df06b6))) (q (q (w 0x12042f444278022 0x1ad632a814c8d47 0x8d42ec85af14b9 0x29640f782e305be) (w 0x59a2ecc28b000e 0x176409d804d14a2 0x3ec07f80d501a2 0x8e43c4828b14e6)) (q (w 0x296410880b90e0a 0x1d5c16e87ad07fa 0x109c3d28007046e 0x75450d45d985c2) (w 0x17542ec82cb039e 0x1ca452c85bb03e6 0x9bc1ad83530f72 0x8e43c482370eae)))) (q (q (q (w 0x1e9422a8257000e 0x69409b4257884e 0x139c2a38a3a86a7 0x10841a587ad0f52) (w 0x1ed42d784af085e 0x140c27e87a10f62 0x1f0412b84f30a0e 0xb8416f80110476)) (q (w 0x1a9432c4011800e 0x14d42634257877e 0x16ac15d823485c3 0x4ec29d889f06b7) (w 0xb32213c4df09b6 0x20cc11745d984de 0x6401086ba8d4b 0x21aa372c7e5003a))) (q (q (w 0x22fc4698705856a 0x1dc60f481e30312 0x225a3c4c06f01d5 0x2824117828d0146) (w 0x169c27347a18456 0x13ac2d683348f63 0x10dc1af47b589d2 0x16bc45747b986f6)) (q (w 0x151c2d384ee90d7 0xa5c14c8866913f 0x282601d8136915f 0x283e05980bb0c25) (w 0x7230ac3ed0c29 0x6221e0c3c1078e 0x184c3dc43c784a2 0x85410b85d5005e))))) (q (q (q (q (w 0x1c9e39382169473 0xa5c1c786671369 0x28ee2f185df0532 0xdec4b781951435) (w 0x31c4a54a1b8baa 0x28f6332860f1297 0x31c117804b081d 0x29161c58326947f)) (q (w 0x2936086811114e9 0x1042528c3dd0af1 0xc6c26f4a55862a 0x185a52bc113021e) (w 0xe4c03085450d4e 0x295c26e84df03b6 0x1592353c87102d2 0x53c4894a5787a2))) (q (q (w 0x29661eb809e9227 0x264242ac8550819 0x13f43534a5d895e 0x4340058005021e) (w 0x17ba005c1750226 0x1052353c53b08d2 0x29862f98a5f8b1e 0x2946089811114a1)) (q (w 0x29ce2dd84710bbd 0x11a42028a650be5 0x1752532c1130222 0x1b0c2b78a778a62) (w 0x1124349840b097e 0xed41dc833d067e 0xb0c2a38a650946 0x25ac4388741058e)))) (q (q (q (w 0x44c08685070016 0x8bc3a2872902e2 0xa2c4fc874f0222 0x9043a5810f073a) (w 0x1cca087c2370e42 0x1cbc215811388aa 0x2c3a0410f821e 0x27e43a7810f0b4e)) (q (w 0x8dc39082410e96 0x17dc4c58740821f 0x1d3c145800b0912 0x9043a589f9073a) (w 0x43c39d82370e42 0x1cec20d81128017 0x1cda087c00b0e6e 0x2e087800b083e))) (q (q (w 0x2e005823d0e49 0x1cba087c88b0a89 0xcd2089c7330856 0x77219ec4e9074e) (w 0x141c4b5887100be 0x5d40b882430e96 0x2fc313866d0e4a 0x293410c821504f6)) (q (w 0x43400780050226 0x16088800b0e3a 0x2944007c5d10429 0x2c38e810d0222) (w 0x163c1ff4005800a 0x4362d789128017 0xc42088c50f1429 0x115439d403b8076))))))) (q (q (q (q (q (q (w 0x1cdc20d841f0e66 0xb8c34e4005800a 0x5c617186988227 0x12b20bac2e30d35) (w 0x13d449a433f85c6 0xe9e0f5895c873b 0x1ee2256c5a511f5 0x13d44ba45a58a36)) (q (w 0x1a6e2d389d88d33 0x13ba34ec4f90f8d 0x1a6a275c4eb0b0e 0x140c40244ef86ce) (w 0x494432469b89fa 0x15c50788728e3b 0xd041a183b9076a 0x114c1af4721800a))) (q (q (w 0xc6418f8a0f088e 0x22aa229c0050e42 0x1c9627a87218956 0x91c0518971112d) (w 0x59c10c82150366 0x5140f888a9045e 0x63c10a4729800a 0x5140f8872902ce)) (q (w 0x1cbe4b981668e53 0x7c439480270431 0x13e40b48221000e 0x1ca609284ab028a) (w 0x15e2399c69d0a3a 0x894309873782ea 0x208c18e831b018a 0x884003840b081a)))) (q (q (q (w 0x2dc13e473b800a 0x4ac10c47418176 0x1d2e0028a248e8b 0xd123a7c5f71485) (w 0x51447f47b98766 0x91c124822a8f8f 0x201646784dc8493 0x136a438c1b50366)) (q (w 0x225e25588738636 0x102c1a083db0f55 0x22ae40489a28f57 0x233e33786af08f5) (w 0x184c47dc44d06bd 0x7e41174913800a 0x188c05e4935818a 0xd124b5c0050c06))) (q (q (w 0x211618b8845071a 0xefa4b9c18d0259 0x1924096497583ae 0x27662a985f29347) (w 0x169c27885251211 0x6401086dc9213 0x25aa4fcc6f7003a 0x129a50ac0c5018e)) (q (w 0x10ec1f34a258796 0x7240d483c687cf 0x3ec07c80eb01da 0x8ac02380ca8353) (w 0x11d42ef41c9845a 0x20bc2f043c78b82 0x290e34883268877 0x1423a847710cd))))) (q (q (q (q (w 0x15fc2c983fe949b 0x29461ba84a28aff 0x243a466c0051199 0x14396490f800a) (w 0x1ede00287b68e5b 0x4a301c0050c05 0x143034013800a 0xf7e00283de8c0f)) (q (w 0x1822309c0050c25 0x143074609800a 0x199600286648c1f 0x1982333c0050ccd) (w 0x143064661800a 0x1976002865c8c1b 0x1e9a0bdc00502f5 0x144e647a7800a))) (q (q (w 0x219e0028866939b 0x26e2125c0050495 0x1433449b9800a 0xbf600282fc8cd3) (w 0x28ea4aac00512a9 0x143d04a3b800a 0x22be00288ae8f43 0x28e2393c0050e4d)) (q (w 0x1450d4a39800a 0x283e0028a0e9437 0x219a002c0051479 0x106c3fa4a3d876a) (w 0x108c3ed4a65885a 0x2a0628a888294ff 0x137a541c60f0cc9 0x18243654a85863e)))) (q (q (q (w 0xe4c18e85430d97 0x29fa543c8211112 0x159253fc5b314ca 0x185a0cdc1a70336) (w 0x7436b46178c06 0x2a263ff80210032 0x26e2545c61306bd 0x2a3616682d1051a)) (q (w 0x2a3e1da83170681 0x3ba548c1250431 0x119a0d6c1ad0356 0x22a2355c6630d56) (w 0x22bc433893d0372 0x9e4134845f089a 0x11dc18b840a9527 0x21863038860952b))) (q (q (w 0x25aa4e1c17b1385 0x11ac34b4a978146 0x6d42a14a9988de 0x2a7615985f29537) (w 0x245a54fc2ef1515 0xf442b04aa18276 0x131a551c5230a4a 0x148c1b384c50076)) (q (w 0x4ec278403b8a4e 0x1674286850a954b 0x208a285c5270a46 0x13244044aa788e2) (w 0x59c08e81251553 0x13a4273813b0696 0xd2e29385230a4a 0x13a2555c05f02d9)))))) (q (q (q (q (q (w 0x4940b64aad8a12 0x13a402884e6955f 0x2ace29385251563 0x2ad634b868d064d) (w 0x8aa55bc3330829 0x51411544d589aa 0x2aee0a2816a9573 0x105255ec1f11571)) (q (w 0x167426245818b02 0x2afe2938523060e 0x182c263823f1411 0x148c0c0859b0a26) (w 0x115c38b423f8a4e 0xdb41b383691512 0x47448544578fca 0x149c291816d068e))) (q (q (w 0xc1c3ea805f077a 0x2a8c07784568c17 0x8e43c1403b8076 0x17c0b58457828a) (w 0xec28a890b8faa 0xda44fc81811052 0x1f5201dc36706da 0x133428a811d1556)) (q (w 0x148c01d8829898a 0xdb41b489f90a4e 0x734414403b86ce 0x7ac4fc85270a46) (w 0x20a61b3836d06d2 0xd0c18d8417137d 0x17c1b6836906ce 0x182c18387ff0faa)))) (q (q (q (w 0xb5401d882905da 0x7ac4fc81cd05ae 0x13f41b3836d06d2 0x2a2201dc23f1032) (w 0xd9c28a8aa308aa 0xb5c485836d06d2 0x13f401d859d0fca 0x7ac4fc823f1032)) (q (w 0xdb41b48367039a 0x1494531403b9012 0x182e11e8768847f 0x59a414c1451161) (w 0x13e40e6812508ae 0x17aa01dc60b0076 0x184c52144578b4e 0x242e33389b48c17))) (q (q (w 0x2aba4dac1250ed1 0x14243ea88ab00be 0xda41b384f30a22 0x15ec2634a4386da) (w 0x47409284e91012 0x17c0b5816d0276 0x27e429181cd0a0e 0x2044121881903d6)) (q (w 0xda41b685270076 0x1312551c52506ce 0x148c0c084c71412 0xd342b04a098a4e) (w 0x2a8c3ea852305ae 0x204429284eb0a4a 0x8e40aa42d78076 0x131c2bd834d9566))))) (q (q (q (q (w 0x59c08e81251012 0x6140e682d70276 0x149c01d88110a46 0x15ec1a684e885af) (w 0xb5c28188091412 0x90c40c820b030a 0x1494293803b1022 0xd3605987e485af)) (q (w 0x15e2551c3e50af1 0x290c4fc4aab82e2 0xda41b381cd03d6 0xb5c01d881106da) (w 0xb5e062840c8077 0x3fa521c05f02d5 0x13407f4ac1809e 0x8f401d87689587))) (q (q (w 0xb2c12f821e8077 0x149c29284ac958b 0x16642d087e4958f 0x149c29483db07ba) (w 0x2b2e23488ac9593 0x1e0c0aa89df009a 0x149c27384eb0b5e 0x15842fb881d0f36)) (q (w 0x7b4292852307ae 0x2b360c281810076 0xcd2567c04f1159 0x16b45678ad1885e) (w 0x2b4e1b481850b5e 0x2b461b4840115a1 0x2b4456ac41f0fe5 0x2b342528ad31566)))) (q (q (q (w 0x14941eb85610bee 0x6140c081ed0a46 0xbcc55444a58076 0x1da2554c52305da) (w 0xff40598acd846e 0xed41af83df0c26 0x2aa41a083b9088e 0x17408e841b0fca)) (q (w 0x141c0b5816700ae 0x1eec28c832d0faa 0x10ac3f243df862a 0xda43f98335114e) (w 0x20741ef8447862a 0x206425287ff039a 0x2acc0aa813b158e 0x149429384e9030a))) (q (q (w 0xcd4209860487bf 0x104e1b485250a52 0x1816292852911b9 0xd2c3b481ff1591) (w 0x1f9428588090a06 0x263c3f9840b07ba 0x104c30285250a4e 0x13a4559815507be)) (q (w 0x20640e685270a4a 0xd2e18a8185158e 0xafc24b8ac1088d 0x169c2d785ad103a) (w 0xdb41b481870696 0x12943ff803b030a 0x55424b8ac28697 0x1ec42d785ad057e))))))))) (q (q (q (q (q (q (q (q (w 0x61c29284e709d6 0x1294293836d06d2 0xd2e1a5803b030a 0xf7e11b8aaf0ed1) (w 0x106c209c4550fc9 0x2b32223c41f0ffe 0x2022252c167024a 0x218420743df87be)) (q (w 0x8542bb81f511bb 0x1eec11b876904de 0xe34545498f8442 0xd040518375086e) (w 0xbcc1fe840b081e 0x2abe3dd851907ba 0x17411b89b5131d 0xc5419a803f07be))) (q (q (w 0xec3cd81cd06d2 0xf7e3f988090faa 0xf7c278813b0949 0x149c29285af088e) (w 0x202428884f3039a 0x1a5a1efc34b0a12 0x18244b5844f08c2 0x2072252c7bb0a32)) (q (w 0x4ec11689090526 0x60449a80c503f2 0x263e29381870e92 0x12944dac26f0e0d) (w 0x2abc1fe8317131e 0x17402b82f307ba 0x263e22a87fe894b 0x1294561c7f3083e)))) (q (q (q (w 0x1e6c28887d509e6 0x142440483df0f06 0x2b12252c03b0696 0x15ec2c5881d0526) (w 0x49427889090ed2 0x5ac0b6813b023a 0x61c3a48525094a 0x1e6c27981cd0a4e)) (q (w 0x142440483df0f06 0x129601d81810696 0x15c02e8aaf1585 0x129418a82f30686) (w 0x14443ea85091012 0x29d2252c34b09e6 0x115a557c1f1024a 0x14a4533881d03b2))) (q (q (w 0x1e6c2ae81cd0a4a 0xec1a583df0f06 0x2b1607a80ec9587 0x14a42d384570bd2) (w 0x97c13a87170a4a 0x1e6c1a5855d1586 0x106c3f94ac38076 0x129c3ff8471158f)) (q (w 0x2074149882308d2 0x1e0c25287e51586 0xd2c2ae855f07be 0x8aa1a5c03b0f36) (w 0x9bc3b443df91b6 0x2b0e1488866894b 0x8c2564c5f70bd5 0x128c3ff4acd8812))))) (q (q (q (q (w 0x20742f984690912 0x14a41458293058a 0x66425e4ad18a4a 0x2afc3ea4ad38326) (w 0x2b5e27a84fb1012 0x149429485a90d45 0x2b66145849e8d47 0x20a256dc8271041)) (q (w 0x9043b4482989f2 0x73440488299052 0x282256ec34b1022 0x2b7656e859b0482) (w 0x2b7e0f981f50f6d 0x2b7656e823b0f05 0x131410c859f0ed1 0x202408e80a30156))) (q (q (w 0xbb41798aa90c12 0xd141a0805700ba 0x1a5c33786a1077e 0x2a54205845f08ea) (w 0x10a43f283dd11ca 0x149c29185190636 0x204427e87ff0f76 0x2aa63ff8ad50696)) (q (w 0x852570c59d098d 0x2aa43ea4ae38246 0x7b40468add1032 0x2aa60c281810076) (w 0x2b960a2896510f9 0x2b9e132827310cd 0x2aa63ff842f1551 0x7b41ea86010ac1)))) (q (q (q (w 0x149429181850302 0x2aa456e85d70932 0x7fc2524ae98076 0xb3c145898115d7) (w 0xec3cd81cd05a2 0x2bbe092880895db 0x7fc3b48a09042a 0xb144c081ef0b06)) (q (w 0x2bac3cd4af18516 0x8dc2524aeb8076 0x2bb457882cb094b 0x2bb601d879b039a) (w 0x7e4578c60710c5 0x21f402b805d15e7 0x5141498abb0462 0x1eec2008aed0f06))) (q (q (w 0x204427e8ae90faa 0x1e6c56e88190696 0x5b2576c1cd0076 0x8dc02e87690246) (w 0x25c43c187bb10c2 0x1044572857307ca 0x1fcc238831b1042 0x2aa457487d515da)) (q (w 0x73456e881909fa 0xd2c408803b0f36 0x1da45048aee9553 0x282611a82370b06) (w 0x7bc57582150ed1 0xaec5048235046e 0x2b76554881d0b56 0x14941eb85f70ac1)))))) (q (q (q (q (q (w 0x23fc40445618a46 0x15ec2d484c70fe6 0x218a574c5270a46 0x7e426f86070636) (w 0xa2c118822b0aea 0x1e0c1a588110f76 0x28ae18d8a2a90c7 0x11a451584930fe5)) (q (w 0x17457488630be6 0x59c0b5811d00ae 0x14a456e8783028a 0x204427e81cd0a4a) (w 0x2b76554881d0696 0x31c30bc61700c1 0x31c48c4ae98462 0x24d430b89198646))) (q (q (w 0x2343dd84210fe6 0xa43ea834b1022 0x16ac15d8a0895d7 0x59c0b58aeb0f06) (w 0x204427e8add039a 0x7b4554881d0696 0x2b7601d81850302 0x8dc0f78a750ed1)) (q (w 0x16ac15d8a09046a 0x1e6c56e81450f06 0x2aa440e834b1022 0x10b42094a098076) (w 0x15843ff8a091032 0x6040f68aa9103a 0x218a2b0c03b030a 0x51455d805700ba)))) (q (q (q (w 0x20440e682bb0f06 0x51451548638696 0x11a43f987831413 0x17ac2f785a90b56) (w 0x218c554c5250a52 0x1584279834b1022 0x2aec575816690c7 0x16ac56ec783028a)) (q (w 0x6140c081ed039a 0x2bae01d834b1022 0x2bac2f582bb15b9 0x14a40c081ed10c6) (w 0xec0e681850a4a 0x1584279834b1022 0x1e0a431c5610aba 0x87c11b81ef1572))) (q (q (w 0x97c13787690b3e 0xec3cd81cd0596 0x298a55cc34b1022 0x8aa56ec5250516) (w 0x2bae0a2896592ca 0x1e0a576c5770815 0x20440e6823b1052 0x158428988090696)) (q (w 0x108455c85169053 0xa4c0a28167023a 0x20442b084f3039a 0xec3cd88290696) (w 0x1e0a414c863103a 0x7341658829094a 0x1f92252c03b0f36 0x1f54176841b08a6))))) (q (q (q (q (w 0x4944048421099a 0x9bc10a8217023a 0x7fc3b4841f0ffe 0xa2c11a81ef0b06) (w 0x149c2918519094a 0x20442b084f30f76 0x16c401d879b0696 0x2182229c8290f06)) (q (w 0x208451583e5028e 0x10ac01287d51056 0x1c5c068807f0d02 0x11c408180fb01fe) (w 0xdb41b487ff092e 0x13cc22987f30f76 0x1e6c1a588110ac2 0x10a4431881d0076))) (q (q (w 0x73416882cb0516 0x2182252c03b0f36 0x11a425345b18166 0x10bc3ea831b0816) (w 0x157c2ae834b1022 0x114c3f983dd0ac2 0x7b425287e5131e 0x8840c2818104de)) (q (w 0xec3cd82370ed2 0x2b9456683de83db 0x2022252c1450526 0x1e0a2afc7d50a2a) (w 0x158427981ed094a 0xec3cd834b1022 0x114c3f98863103a 0x7b62fb86a28077)))) (q (q (q (w 0x55c026823301fd 0x15cc205846902b2 0x4ec0c2831b09be 0x20443ea84fb0076) (w 0x8ce2158ac70696 0x1f52229c6670da5 0xd2c40884fb085e 0x1fcc18d87d48ac3)) (q (w 0x2ae2351c41f085e 0xf74404840b0bba 0x1a8c3f9839d09c2 0x15840b3811d083e) (w 0x204401d813b039a 0x158611987e50696 0x4742fb8add1571 0x4ec0e684fd02ce))) (q (q (w 0x20442b0881d0076 0xe722b0c8090696 0xec09d85610d46 0x11543ff834b1022) (w 0x55a119c2330fca 0xd2c01d81850476 0x175201dc2331032 0x14942b142338b76)) (q (w 0x17f41a5c03b0a46 0x51445988d48ac3 0x8ec12087830ed2 0x149c29284ad1022) (w 0xd2e2b0879b0696 0x8522b0c449121d 0x15cc43945fd824a 0xbdc25f46a39042))))))) (q (q (q (q (q (q (w 0x2af43c14829824e 0x204411d82410ed2 0x20742f5828b0a1e 0x14a41a585b70b6a) (w 0x13c19b45b58a4a 0x143c55e8810866f 0x1e6c1a585b50526 0x1e0c12087690486)) (q (w 0x1fc340434b8476 0x16de0f982148b6b 0x11cc431c53d0bbd 0xf8c23a840a9167) (w 0x183435e48d58636 0x136626c8168931f 0x5b255cc60f1371 0xefa563c12103aa))) (q (q (w 0x81c479469f8d3e 0xbec25f420787da 0xc8c1ce4acd824e 0x142c404439d828e) (w 0x19840a1860895df 0x2b2615d8ac895eb 0x2bde2df82690ba9 0x16ac29285291591)) (q (w 0x2be6176886e9593 0x16ac29285291175 0x16ac30248bb903a 0x1992302c471103a) (w 0x1f5257dc295051e 0xa43044aef95de 0x24d40b3816b018e 0x2a6c0dc823115fb)))) (q (q (q (w 0x1a5c33786c90a86 0x1f9257fc7bb0a32 0x129457f845f0852 0x11d42dd85e1072e) (w 0x8dc3c1829313be 0x2c0611e8ad50f36 0x2bea581c07901dd 0x17c165816d023e)) (q (w 0x19c2da4b0583b6 0x34458286f714b2 0x2a5407680ef0d26 0x118c1ee844d0e2e) (w 0x10bc21487d50fca 0xdec01d87bb0a32 0x1da413785bb0baa 0x16bc11a45b59602))) (q (q (w 0xa242da879a94b3 0x1ffc5808181030e 0x2a2a2dac7ff15aa 0x11340598a95147e) (w 0x10a43ea87e507ba 0x7c43dd8519085e 0x175410a837b005e 0x1da40f885bb10ee)) (q (w 0x2c1611c87831602 0x1f941ee8a951525 0x146421784290faa 0x2c1458087690f76) (w 0x16d456a82390f06 0xc6c57545b58ffe 0x17a42d388111527 0x14942948add0912))))) (q (q (q (q (w 0x10bc3ea85f70f06 0x1ffc2da881d046e 0x17ec157823e95ab 0x2b241a58244847f) (w 0x1ffc2da881d15aa 0x16d440e87ff047e 0x8fc0f687f2847f 0x7b63ff85b5103a)) (q (w 0x8fe1a585071031 0xec291852514ad 0x1f540f684f30ffe 0x1bda0f6c1ed047e) (w 0xecc1ea84a3020a 0x344340423f83da 0x1c5c37b802500fe 0x41430388ad01f6))) (q (q (w 0x150c52886c90206 0x4f4444839315fe 0xf7c41385e50f7e 0x224414980c7018a) (w 0x8dc3c182bf094a 0x1eec0c381850582 0xdb41b48499092e 0x7b440e84710802)) (q (w 0x16d411e879a8b6b 0x3fc04b80ee8b6b 0xa2c38b823f07b2 0x1804411845d0ace) (w 0x61c29281810512 0x125c01d852306ce 0x10041b683690932 0x16d40f6881d08e2)))) (q (q (q (w 0x137204bc2c10696 0x142c1a643678ada 0x49408f8809000a 0x146443b8215005e) (w 0x24d21a6c1f10f76 0x47c4088005028a 0x21dc10a834d005e 0xd360f887bb0a32)) (q (w 0x1433080c50f4d 0xd34017811f0faa 0x1eec28c8877042a 0xa5c0f881ed08e2) (w 0x2b04275434d8532 0x15941ea808b105a 0xda40c285250a22 0x1f921ecc03b0a46))) (q (q (w 0x145455f88650e82 0x24d430788090246 0x1eec0a289190e66 0x20441ec80fe8a17) (w 0xda424c84970a16 0x19940f6840106da 0xa2c13c860d0ce6 0x16d43b4834d012e)) (q (w 0x207414b82990a32 0xf6602f834486db 0x150c2518317020e 0x7b423885191476) (w 0x1b4c1b687d51412 0x9e433286670c8a 0xd342dd8a7308ba 0x11c428c82970532)))))) (q (q (q (q (q (w 0x16d43b481ed103a 0x25fc404434d812e 0x2bfc54385090246 0xe4c27585110faa) (w 0x222440880c5062a 0x2af4116813b027a 0x22a441385e50f7e 0x8e43c181f1069a)) (q (w 0x207423887bb0a4a 0x1e6c2da876903da 0xc44304097812e 0x85410d81f51066) (w 0x20241ce81250e4a 0x159428885151022 0x1eec2918525047e 0x7b430282210076))) (q (q (w 0x21821a6c34b1032 0x7d45768833063a 0x494383821505ee 0x7b430282210f76) (w 0xf94571886086db 0x20ac51581470aee 0x181411087bb1042 0x2acc19a450b83da)) (q (w 0x142c408850909ce 0xd343ea836d1012 0x8dc3b4852704de 0x10041b485250b56) (w 0x22ec2fc879b012e 0x20421a6c0970bae 0x162c2d3821f13f6 0xd343c180970af6)))) (q (q (q (w 0x149411f896c86db 0x2422285c03b0a46 0x60409d822914aa 0x16d629381870e92) (w 0x4844048509098d 0x474014860f0cca 0x1a940b3816b018e 0x148c28c85b5126a)) (q (w 0xa3404b87bb0a4e 0x16d61a687830522 0x24d40b380290c2d 0x51448c8a2b1576) (w 0x1f942d085b51022 0x1eec08282c708aa 0xb1e0f6834d0f06 0xed42dac42b0fa9))) (q (q (w 0x29443f284490d26 0xb1c22a8a8d0946 0xd343c187bb0a32 0x12740f642c783da) (w 0x2a3422c86928c0b 0xb1c237846b0c0a 0xd343c187bb0a32 0x156c04f42c783da)) (q (w 0x13a419a804f0c0b 0x1d2429281811212 0xec2938369030e 0x60604b85a70802) (w 0x554559804d0c09 0x169c28581818302 0xd3404b803b030a 0x51451585b4830f))))) (q (q (q (q (w 0x11543f281871022 0xb1c16581db0dee 0xda61a6878303da 0x7b4285c49d0599) (w 0x13c40fb86328b6b 0xc5c40888670b4e 0x11243d583150636 0xecc11f87d508b2)) (q (w 0xda43f285670b42 0x7540e785b508aa 0x146429282c70596 0xec3dd85270a46) (w 0x7b41a68783012e 0x27c37b423f8ed2 0x219c07683b701e6 0xecc2348a510892))) (q (q (w 0xb141b68ad10be6 0x14a414582910586 0xec3dd85190a4a 0x7b41a68783012e) (w 0x1c5c139826504be 0x168420942c784ea 0x2b144fa436983da 0x1494294818708ae)) (q (w 0x2ba2209c0970bae 0x24d451581670052 0x104c40881451576 0x41416486f706da) (w 0x7b41a687830f76 0xb1c13a871704be 0x20442b989788827 0x159c1c581870816)))) (q (q (q (w 0xecc22488670dee 0x128c52881db039e 0x14642928413059e 0x7b401d87bb0a46) (w 0x61e163827304ca 0xec29185251319 0xd3401d81850302 0x8ac46c81668303)) (q (w 0xda40c08811028a 0xb2437b836d0bd2 0x25c2928529020a 0x97c0f6834d0f06) (w 0x6060c38469058e 0xb3c0e7845910cd 0x61c237846b0302 0x8fc1328273058e))) (q (q (w 0x7b43b487bb0a32 0x6160e989c68303 0x1da411e81810f35 0x61e06386088303) (w 0x6040e9c20b0489 0x157a11fc34d0696 0x204410a8aa9024a 0x257422b856304be)) (q (w 0x149429482af0bf2 0x6040f8803b0a46 0xee04b834d0f06 0x25e165815b1151) (w 0x246201dc03b047d 0x6ec26e414b8296 0x51c5424181836e 0xec22387f2847f)))))))) (q (q (q (q (q (q (q (w 0x22a40ad82148077 0x18c2163c1f10596 0x7b20e4c1c90026 0x41453741ed88aa) (w 0xda61378216869b 0x2ec304436d83e2 0x140c2838aee8827 0x7b43f28ad71022)) (q (w 0xec279834b1032 0x102c0248a968077 0x7b600883dd104a 0xd2e013812702d9) (w 0x5b2223cab5081d 0xc8c20745198066 0x5ac02088e48a47 0x562191c1470646))) (q (q (w 0xaec07f804d038a 0xbe44c4452586b6 0x5e40fe857885f3 0x10e42bc41798a42) (w 0x1496244852483fb 0x102c293c39313f9 0x12243a7452988ee 0x11dc54d89aa8abf)) (q (w 0x15b42f0456395f6 0x1b4c1af8a9b05f2 0x15d417c866e8b6b 0x170c2a1824f0d92) (w 0x18f433380cf1356 0x1752067c8cf0b6a 0x147454542f98a5e 0x16d60a2869d126a)))) (q (q (q (w 0x3541e983c10be1 0x215c07d84a70bde 0xf0601d84890bf6 0x5a40b681b10299) (w 0x18161c8866287a7 0xa72319c04b02d1 0x16fc53b429d8cf2 0x198c43386bd0ce7)) (q (w 0x16fc2ea4681889a 0x5ac0b7814c8def 0x1c5e1e98973025a 0x19ca392c0a9049d) (w 0x7fc292467384ca 0x7fe3b787930f3e 0x1c5a292c2930bc1 0x181c30786530c9e))) (q (q (w 0xd7c177860a8e83 0x10ec118851d0286 0x292c23a8293094a 0xbbe1ee840f0722) (w 0x10ee0b4897302d5 0x1d26015833b0e95 0x14843b4ca170f31 0xe4c43347838a36)) (q (w 0x1e6e16f89fd1306 0x1e9e4d88285127d 0x11d423b845f06bd 0x194c26d83d28f77) (w 0x6c4433865d072e 0x1e6a3dfc16902da 0x1e6e4fe88230376 0x1a3e193868f13a1))))) (q (q (q (q (w 0x1dba17cc27305f1 0x8dc3bd47d5846e 0x2ac4b483268fcb 0xd7c34b86130d1a) (w 0x1244fe85bb0726 0x102c1bc8011089a 0xff417982fb104a 0x6ec15c47f387ba)) (q (w 0x26e416582a10282 0x15e40ff85bf0ba2 0x1a4c33f86130156 0x1344255832106be) (w 0xbcc42d41ff8092 0x202611b87748fff 0x2502408c2f3085e 0x28942e282bd136e))) (q (q (w 0x151c24485e90bde 0x17dc21787d10b4e 0xc843ff88198076 0x314309835f0712) (w 0xde400888110442 0xf742058049062a 0x1ffe17982fb104a 0x1ffc408c42f1195)) (q (w 0x7fa3ffc44d0962 0x7fe02483210b6a 0x235c54483c9069d 0x14442a384e70b26) (w 0x2ad43fd83890b4e 0x1f34401870f03fe 0x113423187ff0ec2 0xde417680110fe6)))) (q (q (q (w 0x20942058049062a 0xf741fe82f305f6 0xd3e0fb866483ff 0x1d821e0c2af0781) (w 0x12c40ff823d1022 0x182a0ffc3dd07fa 0x2ac00981790b6a 0xd641ae851f0af2)) (q (w 0xbec17981ff0a42 0x1241fe83790022 0x5e641283dd0816 0x1a5c32486550e2d) (w 0x1cec38b41ff8cc6 0x16ec451833b0636 0xd661af865b0ca2 0xac01984d91569))) (q (q (w 0x27f41c9835905ea 0x89c21d435d889a 0x196c38b45b58af2 0x1cee19f81750c92) (w 0x1241bc801106b9 0xd7641283dd0816 0x1cec2bc843903fd 0x16d20ffc7410156)) (q (w 0x10e60ba864f0872 0x16d634b886d0191 0x227a3f9c6110191 0x1f3440187fb0a1a) (w 0x1f543aa47ff8ff2 0x6dc09681668fab 0x26e416582a102de 0x19442bc85bf0ba2)))))) (q (q (q (q (q (w 0x1a2c3448677067e 0xbfc19080ab0d06 0x1241bc88a30e96 0x219c13286808cef) (w 0x99437b4811889a 0x1aa4339865c903b 0xc841e986530ce7 0x5a40d881d51022)) (q (w 0xde4015803302da 0xcec18d81fe8d53 0x1f543548677062e 0x1134024837907ba) (w 0x51444e874a83ff 0x2a2a33bc7490636 0x216a448c2f5062e 0x5a409d87ff1032))) (q (q (w 0x1d2c55a80330712 0x3143a486771122 0xd7422681ff0442 0xc541fe83790022) (w 0x20941ee840b0092 0x8e43a941ff82f2 0x10e240cc23d06bb 0xbd444886130c1e)) (q (w 0x31433b874907ba 0xc9a21cc3790092 0x1a3417a803309b2 0x27f41c9869706b2) (w 0x20941ee840b0092 0x1bfc1e0875a86b3 0xf0611e87610eda 0x441ac88190872)))) (q (q (q (w 0x20941ee840b06f2 0x31440c4359889a 0x7fc23183590e92 0x1241fe83790022) (w 0x5e441283dd0816 0x5a4113878083ff 0x97c10f811d046e 0x167c28d88250baa)) (q (w 0xf7428f857903de 0x15e405587490a42 0x148428f8767100e 0xde4008817903fe) (w 0xf74205804907fa 0x5044334179904a 0x1ad433041ff8642 0x10e6015851886b3))) (q (q (w 0x2a2a0bcc45502f1 0x113e05b844f08c2 0x8a4230c0271341 0x1dbc231882303da) (w 0x13660bc8825046e 0x5b228cc0b710c1 0x75435ac027005e 0x117c226879b03da)) (q (w 0x5e426c898708c6 0x26e226cc3dd0816 0x12405186b50fe6 0xd1c42c474990c2) (w 0x17dc3c984a70766 0x122423181ed004e 0x1fce1fd87930f3e 0x22ee18b869f068d))))) (q (q (q (q (w 0x1e043bd842f0eea 0x76c22f844d046e 0x440f680270d6a 0x14641ee840b07f6) (w 0x102c02480a30022 0x216a28cc82507ba 0x206c22f844d1176 0x232e2af86e890b7)) (q (w 0x2366290851f0af1 0x227a465c42f1195 0x1fec3e6889f8a22 0x113446c88bb1196) (w 0x89c0a2885b08be 0x1ad40b481db0276 0x440f68027005e 0x102c18a882507f6))) (q (q (w 0x118c42dc51907ba 0x8f40bc84d90fe6 0x12443044d98416 0x150c2f348bb8816) (w 0x22ea465c3570b82 0x22ee008882507ba 0x86a4a0c1d10cc1 0x16c24b4c11f04d6)) (q (w 0x25b600885b18176 0x28c02480110e91 0x8841224749930e 0x5e43b387550e92) (w 0xf7420584d90b66 0x63c10d4749904a 0x17041af4979823e 0x26260c8816c8b83)))) (q (q (q (w 0x232a4c6c01110c1 0x133c4488177052e 0x47c369874b0cee 0x3144328613024a) (w 0x2094205804903e2 0x19de1ee83fd06f2 0x1d0601882f30e81 0x179c0a283930a85)) (q (w 0xa5c0fb85c30456 0x48c33b48cb82ee 0xc6c1e9467790ca 0x25430b49a18676) (w 0x65c4d5c16d012b 0x133a0c7c011031e 0x1dea0cbc1f1023e 0x118448944cf8472))) (q (q (w 0x117c1c9835d0452 0x28c3a4882313fa 0x136400881790ece 0x20941ee840b0092) (w 0x1134134879a86bb 0x47c45d81f5042e 0xff41bc840b0246 0x9e43cd44d987ba)) (q (w 0x86410d81f3089a 0xff41bc840b09b2 0x12400885b107ba 0x136641283dd0816) (w 0x208c13c82990cc1 0x1d2603f80528b63 0x232c0cb85b10429 0x2ec50786090da6))))))) (q (q (q (q (q (q (w 0x13640f880c50cee 0x102c024835d1306 0xd7600883dd104a 0x19840ff865507a5) (w 0x91c2f144d982d2 0x11541ae42478b86 0x151c25787b086bb 0x7404545b18a12)) (q (w 0x3fc1e183d70796 0x2242045c03b094e 0x48c092874b089a 0x1b9a33bc3790022) (w 0x194c4d0874b0ba6 0x1241fe83790c0e 0x86c41283dd0816 0x6c422684d88f37))) (q (q (w 0xac0b4816d12f2 0x19dc10c81f30f36 0x1241fe83790022 0x19de41283dd0816) (w 0xc6c3cdc6930225 0xc8419f48bb862e 0x22ec17f88a30d06 0x232e1bc85d10af2)) (q (w 0x232a4bcc2390f0d 0x49400883dd089a 0xc0fa8219042e 0xf7420583fd0cee) (w 0x1e0411c87828cef 0x8d233bc1790cee 0x25e43cf49a18b56 0x117c226869692f3)))) (q (q (q (w 0x75e0eb89409363 0x1e044a0c2390f31 0x6c430b8168936f 0x44304866103ae) (w 0x16de13485b68c2f 0x1d0618d833b0e81 0x7724e3c8190fa9 0x2540b549d18126)) (q (w 0x1edc30b8166812b 0x174c38349f58022 0x19da4fdc3fb0dfa 0xf74205804912da) (w 0xdd412b496d904a 0x1ad41a383d303b6 0x113c0f68027005e 0xc6c3a085190ece))) (q (q (w 0x263212bc011062e 0x10bc3ad444f8146 0x28c12b85190ec2 0xf7420580490cee) (w 0x25212bc96d104a 0x196c0a640958022 0x146618b831b06be 0x95e12b896d138d)) (q (w 0xde4448811303f9 0x236443283fd024a 0x7f618d83dd03e2 0x59c33bc13d0cc1) (w 0xff41bc874a8e83 0x28ee0a287a092db 0x292e05d812310c9 0xf7438e81fd12d9))))) (q (q (q (q (w 0x1d020feca4b0c1e 0x85413582611372 0x23644d8426183e2 0x182418b83dd03e2) (w 0x295606280c71496 0x27424d5c0111355 0x5dc12489ab02be 0x93414886608493)) (q (w 0x44c0ed85790596 0x47c5468a3b0212 0x2364008826104de 0x252126c64303e2) (w 0x15e403285bf0cee 0x29140898351072a 0x1a4430788d90c16 0x44304861d0c26))) (q (q (w 0xe5630489b084c3 0x16fc45481b30cc1 0x44c130857902b6 0x236408f83950642) (w 0x183c30483dd03e2 0x9821cac0b90022 0x9a413c861713ea 0x9340858395042a)) (q (w 0x183c1ee81f111b2 0x2e400886090c86 0x292c0fe8a5513f6 0x2e606380c50022) (w 0x7f63b3823d0f31 0x89411381bd0cc1 0x118c0f6426183ee 0xf7420580b902f2)))) (q (q (q (w 0x199a0f6c257104a 0x15e435085bf12ea 0x11340b8835f0cde 0xc5c1a383751362) (w 0x4f401886b50022 0x5a411388d9028a 0x5e40f6802f004e 0x95c412840b0172)) (q (w 0x157c3b6439587ba 0x76c42d86df0ffe 0x182e1ee840b062a 0x182c1e0c3c10fe5) (w 0x4ec35a80b7072a 0xbc0138169028a 0x102c05c817903da 0xf7412b835d104a))) (q (q (w 0x219c31e8724872b 0xc5c22688fb0ba6 0x157c3b0460b8322 0x76c42d86df0eda) (w 0x25fc2b6860b0782 0x23641ca8acd12c2 0x5a409e8229044e 0x9c01786b5016e)) (q (w 0x102c05c817903da 0x441ee8257104a 0x56205bc45506ba 0x151c4d080b9809a) (w 0x17b42f785910a9e 0xebc2f941798b56 0x5e407f41ed81fe 0x11431941798576)))))) (q (w 0x11c020816884af 0xd4a12bc257081e 0x9dc10d4353806e 0x7d4309435d823e) (w 0x1b9c10c82fb0b4a 0x1cac12507fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269650723988750433665028),(3,1491011),(5,138005085593796),(7,67623522287652),(8,67),(9,1805979735667294212),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(29,235),(69,9445746397715870761134),(74,141570758379520595152160500824996038361092),(75,2398355985748178935845),(78,114360954527884),(84,1270064574820999191),(91,544992735825420373),(92,126455515504783),(103,357262081580970544754882449199972910845343417863776088552142981529618),(107,1126021967331434643),(128,292766964349378577),(134,8781695141208258961583),(135,311994441502525245713119985710),(136,140204444541154),(137,222108194734179),(150,10773348927599370608644),(155,98967590576260),(156,125355869642884),(165,468430991934283783),(166,10847144912193109417990),(170,100067236438150),(171,126456052433063),(172,126455515504774),(184,218259904036963),(186,224307217989731),(188,140754602934455),(189,1806001728584532012),(192,468430992672546863),(194,292764215503224849),(195,119989097627488584571437060),(199,141570758379552783708949742042928088399876),(203,21103644531929143198848043130778861572),(205,1071984268623061157),(208,1153052362061512877),(212,1053964369468301466),(214,15906218141),(227,74357498236005667501949062),(228,212945636320753039272520499204),(233,136352328237109),(235,1783483730447704081),(236,105007723020336),(239,8633945523490613641361),(242,495453140528414775),(243,1053948428160475298),(246,9408965512753544028350),(254,7181172788),(255,17614360255194815450199068847160786983),(259,117110270566547),(281,8523710524),(287,468430992672628743),(291,69825297096763),(292,15266548998475092363562374597039946488175912425650958779858948),(293,262462330902642123870004674578),(294,36907332031728689684397142111556377257786103349252),(299,468422195505561607),(300,9076897086833086128283),(301,35738154696721),(302,9224227824150620029085),(304,8032106581893267862889342724923406),(319,8633945525139679756445),(333,1432213955031851062),(334,14462814842529937571886),(335,106115690905654),(337,1053948428495978658),(338,9408893446911222489250),(345,9408893424920318804130),(348,495453140528439334),(355,292768064666525749),(363,423386199232012307),(365,80273342496835),(368,9003056068993060544676),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(375,4549524901224533947156238233627032946141708292),(380,67076987822125),(382,25390246441303524251942918),(383,11953940561512800755716),(384,11953940565911115702276),(392,954875284611965060),(393,1026932878649892996),(401,3837386685927666352135),(402,12027664488512367419398),(403,12027736546106405347334),(404,12027736550504854511622),(410,963883583378350214),(411,1035941177416278159),(414,4990047236500344315685013342699654),(415,213861857525859),(421,468429889805131781),(422,53330676531217),(423,14905446623357811671084),(425,12080947341),(426,1148555359906676919),(428,262474118076966323544475885574),(429,140200014921894),(430,29140078272532),(431,15053020595190753755202),(433,923326993851793540),(435,554003234286264358),(436,35737685082132),(437,986377388634980484),(438,35737819324436),(439,119860593524899),(447,1153052362061488304),(458,17282012703808175329968718703562489862),(461,38387453479846891496267846),(462,544992186539368455),(465,1153061706366836926),(467,140200686092433),(483,69826371084375),(489,88859885123839427149365254),(492,468418346611163153),(495,572008833883758630),(499,14757823148216879308818),(504,118209647976595),(506,981902380739747986),(521,119989023840511190087385094),(531,5172623582532897940777641599320134),(540,57179235549189),(541,88255422205023813929861124),(546,1126021967331868829),(547,144296673057056456867193687902728659058694),(551,243207025671061508),(553,1652879341253935148),(555,9445881521099197178046),(560,57177154953221),(591,35738289086512),(594,4685941425714160476215),(598,1121527164670107874),(612,1062977070777794724),(615,123158255108150),(618,4095641109555126394930),(620,79328117625517378872391409611160008211382530025259014),(625,74357719601440902302261449),(629,1071984270166769830),(631,9408879921819226218658),(645,436901395019841596),(652,144294679154188313281223648958407906746374),(657,463918595878076423),(658,572024230267854903),(659,69825297244231),(660,69824827506767),(664,1639370194458083372),(672,1648386740300070958),(673,1648378493358686254),(674,1648386740299874350),(678,140754602811582),(687,17114603665),(688,314470321470447065917869735980),(689,549957119701172210641203032638279221911596),(703,15235457220),(704,1108020213407473862),(728,140203236565190),(730,2150158270771006118239627001348102),(731,3959857188),(736,123315119627687931564097602),(741,139654822838458),(748,35738289086496),(759,1153061708313116862),(760,131401304367238),(766,55529364168754),(769,1751936540138848260),(770,117571947095157761389420610),(771,1769950938648330244),(772,1787965337157812228),(774,1751958533056086060),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,117110136324243),(779,17614380493029811979157803170913107972),(780,3350793),(783,3318029),(786,3252501),(788,3318037),(789,3350805),(791,864790096045645964),(794,3350807),(795,3186971),(796,3219739),(802,3318049),(803,3350817),(805,3219749),(806,3285285),(808,3350821),(810,3252519),(811,3285287),(813,3350823),(814,1769972931565568044),(815,14646976032994075500562),(816,1783483730447679532),(817,14352044320389790793794),(818,1819512527466643500),(819,1842030525603495980),(820,32038895664264827462058000),(822,3285297),(823,14499618272979467206722),(824,14794766178158820032578),(825,118780872937282691381182508),(831,3350847),(832,2150183031687485842189616704503852),(834,3219781),(835,3252549),(836,3318085),(838,3252551),(839,33551454981417354465230854),(841,14942340130748496445506),(842,14647120165776485146642),(843,14610298737421724516418),(844,544994935452770340),(845,126459139006569),(846,60480052568119),(847,262472305868950137102397882384),(849,4058752127208505663561),(850,423386197419933718),(851,1153061705090981983),(852,1182081069603876864320427596672288325537677317),(853,262472305868963647901279993884),(856,1842001935952134150),(857,80273342496875),(858,57177826041861),(859,1026900988382969956),(860,900800198816596040),(861,954843394345042004),(863,864771401797632064),(867,1143994578694602878),(869,1652857348336697348),(870,963850593599782998),(871,819735405523927094),(874,1035908187637710950),(875,1008886589873487968),(876,810728206269186100),(878,657604719426961424),(882,981901280825409620),(891,7248248891),(894,486445941139210293),(898,9408965480865357799581),(899,468429891147628597),(907,48855051566222284086330009995278598148),(910,55529028624404),(912,468430992873914421),(913,125357748330601),(915,2150098844208105591415719610859524),(916,477438192128548917),(918,262463237818372264577114210310),(919,3837386693621697527844),(921,56631627276341),(923,15053092659383337893938),(925,2109623168774586130581885131210756),(928,980480551485424971743001673764),(930,454892702778163205),(932,108862792409223),(933,247610980104290664207699984388),(935,140202833854609),(940,1117012568181407864),(948,864758205913063477),(952,77077654891907956163715217),(953,8560329705973257527462),(961,12885778485),(964,112710479200401),(965,9445804950009323200717),(973,262474119626695511910847709250),(976,144296838723723621971026709771024144056324),(977,8486403092793753395252),(979,633902378211913122856238858397),(981,604179118308506206685010403398),(983,105015105691788),(984,9408911461862038323398),(985,382843355748802580),(986,589329584920792348176835461254),(987,262474420603587145679784525828),(988,941309501624598536),(989,123315119551120691188899906),(990,91820294733872),(991,79328117714731251028505786785693058755448728616763398),(993,1116972980930379896),(995,463926292795433015),(1002,105557411676212),(1010,123157449801782),(1026,4058752127206357917734),(1028,109963310071862),(1032,2150183031687485842189617040048172),(1036,12952453172),(1038,7248289851),(1040,463922444504809545),(1041,8523595838),(1042,51682885672982),(1043,69825297276990),(1044,468429893161000965),(1045,463922444504735766),(1046,113260906021007),(1047,67624126308374),(1048,8634089648575770771613),(1049,51682885394454),(1050,34088551882774),(1051,495453140528439366),(1052,8053751880),(1053,136352931709012),(1054,8053850184),(1055,136354542321736),(1056,110512998875188),(1057,98961684234292),(1058,3837314627233714348040),(1059,12950091770787864870978),(1060,30240126771220),(1061,6443139144),(1062,15100182600),(1063,6443155528),(1064,3837377677628094578708),(1065,105558754000960),(1066,572017632124526614),(1067,140202833617038),(1068,105559559307328),(1070,100061195862070),(1071,572024229194113079),(1072,2435213424755130548228),(1073,572024229798330447),(1074,30240126828564),(1075,262470492037476332793191841836),(1076,1148549309102653602),(1077,75566866777478066511241399),(1078,3252503),(1079,47834460618772),(1080,3837386668333064380454),(1081,4058752127208774099017),(1082,55529364168724),(1083,32989040254996),(1084,136903425425460),(1085,136903425425462),(1086,571992890495352870),(1087,9371954918370892693659),(1088,9371954913422083604622),(1089,8560320698775009566884),(1090,74357940935341591244529842),(1091,105007051849766),(1092,572010484829143110),(1093,13540387581146570522690),(1094,274854729019115366590001463342),(1095,604184865318429929676785188902),(1096,144294679154210597108698960016868626284550),(1097,436900845800923153),(1098,34088551628819),(1099,4058752127208975425609),(1100,896273505820680260),(1101,15905800252),(1102,468412296947892229),(1103,1148544912062988454),(1104,32989040255012),(1105,2150183033198643116711202311913476),(1106,554002134774620196),(1107,572010484829167686),(1108,34088551882790),(1109,1026940575633997924),(1110,9371945894127059976334),(1111,2576128490155799620174094440783916),(1112,468429890140897318),(1113,572024229798355023),(1114,54431530385428),(1115,69822679752751),(1116,572010484829003831),(1117,2150183035919168982243682177048642),(1118,100067437764742),(1119,1148555905367113890),(1120,35737685065760),(1121,9445804950007846592688),(1122,454903698095915016),(1123,122058542899357),(1124,3837377677628094857224),(1125,144296340750057510637967176005435393458180),(1126,314473646127153998484904353836),(1127,311992929976338370547801489474),(1128,486445941139210300),(1129,8633927506343123763357),(1130,572013783632502857),(1131,140202431103133),(1132,7181320242),(1133,69825297104947),(1134,215426352397799705313294729220),(1135,9408965512754617868478),(1136,1148553160883396798),(1137,4501496501875354673202),(1138,47834460635158),(1139,30240126844950),(1140,391851654179504150),(1141,8560320698775009263749),(1142,130300315705397),(1143,12617752723),(1144,936843839980814476),(1145,115460667580563),(1146,1148553160883421371),(1147,14698381469),(1148,46732801359901),(1149,15053020592441974685762),(1150,122057536102542),(1151,463926292795432998),(1152,139654687866976),(1153,4058752127208035762198),(1154,114361021882513),(1155,103365704130705),(1156,631419243840446821342454792354),(1157,33551602663459632861003820),(1158,103365704196253),(1159,314470321470415540720478142508),(1160,468430991665971238),(1161,262468980880201814504038776836),(1162,1076417492458979366),(1163,9076870067985174544455),(1164,3837386685925653004295),(1165,9076843046387409870919),(1166,12617998493),(1167,126457259958377),(1168,463918595878494230),(1169,9445881518900173889726),(1170,1153061709118496990),(1171,8781690634858913120422),(1172,9408911461862038323366),(1173,468418346611146769),(1174,4058752127208035786790),(1175,122058542801041),(1176,123706870472844),(1177,103365167259781),(1178,47832447107091),(1179,45633893752854),(1180,3837377671030823256069),(1181,9076870068535266418886),(1182,8523726910),(1183,77380661402821425928437922),(1184,12281798720),(1185,77380661348783180349800610),(1186,9261364533069014925476),(1187,122058542555271),(1188,468430992672604215),(1189,47832447205383),(1190,1144034165945630846),(1191,1153061705292939440),(1192,792728652710289550),(1193,876604),(1194,38085074315869460290191404),(1195,68916630976875148755771549),(1196,549493036112371767),(1197,69827176046639),(1198,140200686092464),(1199,90716688924680),(1200,486445941138825221),(1201,58830852235300),(1202,3837386676580274069542),(1203,247725470584791078),(1204,35737685041172),(1205,19949194611137382822494212),(1206,2028451434957481487536541967368196),(1207,490947890223923237),(1208,468430992672219143),(1209,10773348927599706152964),(1211,3837386691975651647561),(1212,139646432968758),(1213,3837377684772437008389),(1214,9445881511203122577584),(1215,57181383270436),(1216,968378385771675814),(1217,8523702366),(1218,69826371149918),(1219,69825297129531),(1220,490949537008222216),(1221,1153061707843354814),(1222,243207025469734916),(1223,1643872141999194156),(1224,1148544913740849353),(1225,57181383196717),(1226,572024229395554336),(1227,69823350923296),(1228,3837359659931050491912),(1229,108312969494662),(1230,468429891147636772),(1231,549493036313624597),(1233,14315123789751604518916),(1234,1148555359436914878),(1235,572024229395554366),(1236,58830852235332),(1238,113811265822860),(1239,5719941592802475300182913255178258),(1240,1783483732259881026),(1241,269902968788186869195566759980),(1242,468429891147669557),(1243,7181172790),(1244,1819512527936503857),(1245,571992890025566240),(1246,9076843046387410460847),(1247,981902380337037398),(1248,787367948547166693104191651872),(1249,38085074311363111413989420),(1250,1148544913472413897),(1251,4295409716),(1252,35738087776288),(1253,9408947493957323702462),(1254,21103644601263457654040081686669410348),(1255,1153061708313116865),(1257,1153027620231151761),(1258,56631627472951),(1259,9445881510651621875888),(1260,77078245480481981489201327),(1261,105011884048467),(1262,13892722828),(1263,69825297129527),(1264,887266306096152584),(1265,468400752679780359),(1266,122408425186410819356295234),(1267,35737819275296),(1268,572024777003687974),(1269,436900846203641888),(1270,34088820334630),(1271,1143981382944251966),(1272,1004420928631717972),(1273,77078245480477032680317118),(1275,120409140994188),(1276,981897982155816976),(1278,8523726942),(1279,5192928282312582782919344987062417),(1280,112712559599761),(1281,35737349496864),(1282,468429893161033801),(1283,3837386682078973206596),(1284,3837386689776091471927),(1285,468430992672694351),(1286,1765480330611507246),(1287,15089819494550180372486),(1288,292766964148076561),(1289,9408947490108965724358),(1290,215421516141055859897210675204),(1291,67077457584181),(1292,1747456585514975276),(1293,302089409145388850703717744677),(1294,999912377309855878),(1295,122601385640006),(1296,9445777926760882086064),(1297,104465349951633),(1298,140752589668557),(1299,936845491127427217),(1300,134155117174980),(1301,3837386689776091471910),(1302,9003056068993060610221),(1303,9003074085041173471396),(1304,463922444504834121),(1305,752157769398411337),(1306,69825565704242),(1307,56628540227606),(1308,20272877106370138091793196425368715270),(1310,17614238560735380151456110419145769004),(1311,391858251249369095),(1312,1153061707239112879),(1313,468414496642482193),(1315,9408884439714182586569),(1316,123708951216303),(1317,46732935602181),(1318,2576128491667288936085707345477676),(1319,96216999379084),(1320,53332622811168),(1321,549493036112338997),(1324,1040435979809603750),(1325,1153061707440578750),(1326,1148544913942175945),(1327,1130538761300140230),(1328,77078097870495646521802942),(1329,1153061708313141438),(1330,14295171158),(1331,571992890830938160),(1332,571992890830938144),(1333,46732935602205),(1334,571992890495352854),(1336,1076417492459208774),(1337,69826371133527),(1338,35737685082148),(1339,13429779179795774930988),(1340,936861434247356561),(1341,112711754293393),(1342,436884902144081949),(1343,16710811732),(1344,1031448573777617060),(1345,262463237744553761983627837444),(1348,1008926177124515936),(1349,262470492037476332790507159556),(1350,14905446628855973863456),(1351,3837359664329499680836),(1352,55528894382100),(1353,3837386685926861160503),(1354,572004986935435337),(1355,19949194611138482535448580),(1356,119687567288493311217205314),(1357,1648378493358686257),(1358,5172633493308538258687149508755618),(1359,17614096571487847391846150224063021060),(1360,9076870067985173766183),(1361,549493036447842323),(1362,9076870067985174806567),(1363,69825498636350),(1365,14647264289761727758386),(1366,9076870067985376362662),(1367,55529699729461),(1368,9076870068535266394247),(1370,2150187984958800258232302042628102),(1371,9076838537839242788999),(1372,262463238002862224959869075460),(1373,468430989786742792),(1374,56629010030645),(1377,17614096554156082120668585983862038572),(1379,468429890946179080),(1381,9371810780640143589471),(1382,468429893161099269),(1383,76774980796219570812993671),(1385,468429893160902701),(1388,105007722962992),(1389,4685936917166730846270),(1391,262474420603564631530274086916),(1392,8707908163813708046500),(1394,4685941425713019625527),(1395,262470492037476332793661726766),(1397,468430990793490487),(1400,3173137230899041058820),(1401,25994340339658275512434692),(1402,2150098843603716468584701136879620),(1403,7248240693),(1404,108307734503444),(1405,14905541226988472623148),(1406,982955826473932655269106728983),(1409,7527118353371979972740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d41e0c39111b9 0xff410c839505f6 0xe56092801107ba 0x51455e85dd09c1) (w 0x5142ed87368b4b 0x115a305c22f045a 0x180c50c46338a8e 0x7d410d812312d2)) (q (w 0x26e44f1463d842e 0x228c349886700ae 0x1af40e7860c8cef 0x104023853102d6) (w 0x18f433b8391081e 0x48c2b881f30baa 0x25a410d821712a6 0x224446e463d84de))) (q (q (w 0xf740fa874b136e 0x243c27046778022 0x5c4357814108f6 0x1b9e34b866f10ce) (w 0xbfc270815d0689 0x6f2392c68b02ea 0x138239bc16102ba 0xbfc341833f0282)) (q (w 0x199c14d8737068a 0xe5c23b87250cfe 0x15e4373838d0732 0x47c13485d11196) (w 0x19dc46c8219042e 0x10dc22f863d08aa 0xa6e1ee801107fa 0xd140b581d1077d)))) (q (q (q (w 0xc7402b86a1027e 0xcfe451866f10ce 0xbfc34486c314ed 0xe342078041068a) (w 0x8344a9833f0722 0x47c008857103e6 0x1a24089420d84ae 0x11c1a284e105fe)) (q (w 0x103c1c683970082 0x1744465833f0af2 0x83446c821704d2 0x115414d8257023e) (w 0x441fe843708be 0x13643df420d87ba 0x7cc13c81b1136e 0x86c0b4816d0aea))) (q (q (w 0x4091802b0432 0x10dc22f863d041a 0x8361ee801107fa 0x95c30483c11361) (w 0x4405980bb07ba 0x84410789530537 0x151c556433f841a 0x17b21e0c5a7095e)) (q (w 0x1dfa154c5ab0552 0xa7c15485ed0b4e 0xfec10644d990b2 0x324207463d816e) (w 0xd7c31886778722 0x441ee8a0f0026 0xd0a33fc0b30176 0x1a0239bc31d00ae))))) (q (q (q (q (w 0x11ea340c45f039e 0x1abc34082cb15f6 0x10dc22a86930cde 0x4244e0468188be) (w 0x19940bd86450cf6 0x14c40b886c08e97 0x1bdc3dfc5790d83 0x76c0e7874b0b7e)) (q (w 0x104023816b09c2 0xe441cb8477081e 0xf7446c80110d02 0x29da3f9c45f08aa) (w 0x1b0c357847b0b76 0x236400886930cde 0x117c21b845507ba 0x15e436085d488f7))) (q (q (w 0x1e4c2fc82a88d5f 0x17dc26c42a98ef6 0x138435785b90552 0x11dc207804712f2) (w 0x1fcc23d8391072e 0x47c109867f0e6e 0x115421b845f0536 0x83419f88d90c7a)) (q (w 0xf7423180b708d2 0x95c14d8394841b 0xf74106812512c6 0x184c392420d816e) (w 0x1b9c062838d072e 0x17444658579081e 0x115422f811f04d2 0xff44328437042e)))) (q (q (q (w 0x7c451f88d91496 0x514270429b87ba 0x22a40d980948553 0x47c0328005027a) (w 0x44301861b03e2 0x5d42bc85bf001e 0xd04126810b0552 0xe441c68399072e)) (q (w 0x11541fd845f1362 0x183c50788d908c6 0x2cc301863f0c12 0xf740f88a3f0536) (w 0x83405b8a4b0022 0x22c40d988a8801f 0x9e43078665027a 0x219410a80b304d2))) (q (q (w 0x236451f800f024a 0xf7410681f11496 0xcec38b400f8022 0x184c055840f1242) (w 0x195c1e9420d85fe 0x1d9c11b8780849b 0xbfc344864e8537 0x10402383450876)) (q (w 0x41c8838d081e 0x10ec023840e8677 0x228c327831d00ae 0xcee000833b0d26) (w 0x15e219fc2390ea9 0x142426243958bb6 0x1366062889488f7 0x103a1cac1f9072a)))))) (q (q (q (q (q (w 0xac0b48327044e 0x15e4309803305ea 0x11dc1ee8113072a 0xcc0158168864f) (w 0x1d922edc9350c26 0x186e3b1876d0782 0x50c20780450875 0x18f63258607018e)) (q (w 0x17ba325c5b30489 0x137c29d8575110e 0x184a32bc1450552 0x136417782310286) (w 0x4ec1e042ef8526 0x12bc23d467f926a 0x62601d818888f7 0x234a151c03b0545))) (q (q (w 0xec13f46c18076 0x1c5e01d883084ff 0xaca392c03b1285 0xec00c42b38076) (w 0x77e01d81de8033 0x8200ec03b0039 0xec0f340218076 0x1cde01d89fe83cf)) (q (w 0x1dc2152c03b0549 0xec0d447718076 0xee01d8a9c8353 0x1fce49a84610179) (w 0x10ea3ffc1950259 0x20c620780470082 0x1cfc3a883c10e85 0xe44418485b822e)))) (q (q (q (w 0x188c31386630c9a 0x2400080bd0536 0x28d446748318022 0x2941c88ab51176) (w 0x44227896b081e 0x19bc3088676910f 0xbc1e986530cb2 0x444438003004e)) (q (w 0x117c0fe86539062 0x3c1ee8463086e 0x1cda33bc455016e 0x151c28483d70bee) (w 0x1e7c3cb86e30b4e 0x262a39bc85b0f2a 0x1db43b282af0bf6 0x17c21a8737047a))) (q (q (w 0x1fea39bc339108a 0x117c46748878782 0x1782448c4370022 0x25ac11186b51536) (w 0x50c36883950af2 0x18ac3f9869302e2 0x16ec231845f1362 0x4400783dd0f76)) (q (w 0x2244111c0b7086e 0xe5633b8455016e 0x4ec42c823d0c35 0x3c2318a1508c2) (w 0xd0423b84550022 0xe44207838d07f6 0xf7433b80b7072a 0x19de2df8958872b))))) (q (q (q (q (w 0xe5600781fd0729 0x95c191864d12e5 0xf7405e896b0c4e 0x59a191c011001e) (w 0x271a326c11d039a 0x118c4b547f3801e 0x2464007801108c2 0x1fcc1ca8145126a)) (q (w 0x224600787d4872b 0x16cc20083f70e6d 0xe5c154800f08d2 0x10dc3cc88cf0722) (w 0x2dc008845508be 0x1cde22a88591122 0x176c3468145064d 0x1eec4d88693064f))) (q (q (w 0xcec39b84770b76 0x22441fe843708be 0x3c05b83dd0f32 0x1d822edc3950022) (w 0x8f42ed47378fca 0x216600c86d88fcb 0xf3403f80d501a2 0x17c36f885701f6)) (q (w 0x233c1c48845055e 0x1d8405b84690022 0x1d6c007876d0ece 0x1bfc2fd84a7085e) (w 0x117c3f287610eda 0x3c22a843708c6 0xf362ed80b708d2 0x26c4349833b064d)))) (q (q (q (w 0x4400783dd0f76 0x16ec05b847708ea 0x8f43b3432788be 0xf741fe8819064e) (w 0xf342ed8395001e 0x103c1c888ce872b 0x3c1ee8a97079b 0x2dc21b84550022)) (q (w 0x19cc31645db88be 0xe4420786738192 0x1ad40e781d51022 0x117c41885db0006) (w 0x3c05b83dd086e 0xa6c23183950022 0x28541e645db801e 0x1154008800f07ba))) (q (q (w 0x2dc21b84630bb6 0x2aac33047e588be 0x26e240cc2650ba2 0xb342df81090c8a) (w 0x89c11488190d5e 0x20441c8840f1123 0x73c0ea81db028a 0x117c3f286b508c2)) (q (w 0x4405b83dd08c6 0x176e2ed8455072a 0x4d4512874f1605 0x87c2fb87150262) (w 0x7bc2cf846304be 0x201c3fe881b12a6 0xf742ed876711b2 0x115405b8469001e))))))) (q (q (q (q (q (q (w 0x9cc50d81668bb7 0xa541478afb03b6 0x134c21d893d00c2 0x103c490857909ae) (w 0x20c41918a97014a 0x117c32984770d26 0x11d422a84630b76 0x186432883dd001e)) (q (w 0x2dc00885db0f76 0x7544084061872a 0x4403086b5039e 0x176c22f80b708ee) (w 0x186007829b072a 0x12942f0851d0445 0x11dc2dd80610526 0x1861ca80b70bb6))) (q (q (w 0x6dc111c109059d 0x4b417f816700be 0x73c32886470d12 0x1cec40c81750226) (w 0xc8e2e8857904e6 0xd1402f815f0445 0x191433d82ff0542 0x199c332817b0d16)) (q (w 0x2ac19184e10282 0xe341cb840f10c2 0x4419d88cf0722 0x1d2a111c27304ca) (w 0xbfa191c1cf03b6 0x1914344810900be 0x59c0b5812d0c9e 0x135c0db835889af)))) (q (q (q (w 0x16fc19182cb05a2 0x42416843238d5e 0xbfc1a2805f02be 0x1b1436186470d12) (w 0x13842b685d50a62 0x422191c32309b6 0x1a1432282ff07b2 0xb4415086790cfa)) (q (w 0x5cc0b781d50596 0x103c43080ab0646 0x233c1c8838d072e 0x3c11180110676) (w 0x115405b843707fa 0xf74030845f08c6 0x7543394223872a 0x1aa40b6840f039e))) (q (q (w 0xcec00180330056 0x18421b845f07fa 0x4405b800f072a 0x9cc37342ff87ba) (w 0x17c084432384ca 0x654168816d06b3 0xc8c34085d503aa 0x1a1c10685791176)) (q (w 0x228c328865b0c8e 0x11dc2dd87bb0d2e 0x3c19d82ff0446 0x2dc21b83fd0022) (w 0x18422f846308aa 0x3c14d839507ba 0x88e1488664841b 0x26e454682cf04e6))))) (q (q (q (q (w 0x44c02f86770212 0x18f430788450c82 0x3c19d846312da 0x103c06283970552) (w 0xff419388cf0722 0x18422f8455086e 0xf741ca80b70022 0x76c4484113841a)) (q (w 0x5b40b481cf03aa 0xaa408980330056 0x233c1c88397081e 0x115421b83fd064e) (w 0x8341ee845f08c6 0x4405b8061072a 0xa2c15e89ee80c3 0x624359808501fe))) (q (q (w 0x34410f8131026a 0x167c12f80ed01a6 0x201c4a9871503de 0x148428e876711b2) (w 0xf7423180610e8e 0x18605b8469001e 0x44e0b58041081d 0x1cba106cad304f9)) (q (w 0x28c1e641ff83fe 0x6e40db893c85ff 0x16ec4ad81670647 0x2b3425583d2864f) (w 0x2f40008027005e 0x7ec0ff86648677 0x12f42e6852f0af2 0x173447141ff8956)))) (q (q (q (w 0xe4409f8112872b 0x18a4331860d1372 0x4405e896b0c46 0x4fe21787748227) (w 0x1db40bcc5f702f1 0x3c39b813f046e 0xbcc22a80b708d2 0x25bc25d413f80c2)) (q (w 0x14621e9c4ab03fe 0x12ee0b382cb036e 0xcea17fc43705fd 0x18c219dc6250caa) (w 0x25ac0648027049a 0xb32126c01104ae 0x76c4b781090496 0x5dc132816b11a2))) (q (q (w 0x25ac08980470082 0x20dc126802f0242 0x26c41c88397081e 0xff417f833b0c86) (w 0x4400783dd027e 0x10dc22a806108be 0x2ad209fc0b70fe6 0x7fe004869303fe)) (q (w 0x2ac1ca8ae70ba9 0x16ec19381ff081e 0x2ac487844683ff 0x2bec2bc85e103f6) (w 0xbcc0ff8121096e 0x11dc34985bb07ba 0x2dc21b806108be 0x12ea0fdc0090022)))))) (q (q (q (q (q (w 0x14bc2e98a4d0ac6 0x1a4c36884c1064e 0x7fe21b8477156a 0x6e40b58359059d) (w 0x178413288671372 0x4844b78afb11a2 0x103c1e98ab503fe 0x7ec1fe80a3014a)) (q (w 0x16ec22a83dd0012 0x18422f84770d26 0x4fc3dd8647086e 0x2963f980b70022) (w 0x15e42ea82650cbd 0x182412b84b70972 0x29419d83fd05f6 0x4fc23b85bb0d2e))) (q (q (w 0x3c05b83dd086e 0x1fcc030845f0022 0x296007829b08c6 0x264c09fc8af119d) (w 0x5141c88ab505e6 0x31449a84d9081e 0x117c00883dd0012 0x10dc22a8061014a)) (q (w 0x185c13041fb816e 0x12cc29783950cee 0x9220ffc0110c12 0x17540c7827d00ca) (w 0x182433a866b0c3a 0x7fc25e856d0022 0xe641cb840f0216 0x190c4d88391071a)))) (q (q (q (w 0x441ee82570c12 0x1154052845f016e 0xbcc17d81fb001e 0x15c42ea418f80c2) (w 0x2540d9822b03ff 0xe341cc813d0216 0x26c43308065041a 0x182430e86430cea)) (q (w 0x115422f80b70022 0xbcc17d81fb001e 0x12dc33b84b90242 0xf740528061031e) (w 0x8c41c8813e80cb 0x1940638143081e 0x441ee818f0242 0x115403080a508be))) (q (q (w 0x33a032c0b7086e 0x117c00880b7027e 0x24a04ac061014a 0x19a432280938216) (w 0x24c0ee40cf8cca 0x18ec31b866d0c7e 0x8a4067824f0152 0xe441c68399081e)) (q (w 0xd2c230813d012a 0x12ac4b58027005a 0x173429785d30aea 0x3c26084bf04ae) (w 0x2dc21b84550022 0xf7403283fd03f6 0x188a016c061014a 0x285405e840f0c0a))))) (q (q (q (q (w 0x1941fe802d005e 0x2dc1ee843703f6 0x29422f8011001e 0x19630b8740805b) (w 0x1824259852f0cee 0x182403240938022 0x118c01640658022 0x24a016c00f03fa)) (q (w 0x192049c4b904ae 0x15b42ea826504e6 0x6f2032c257097a 0xe641cb813d0522) (w 0x183c4d886611372 0xbbc1e640a98c12 0x12dc33b80a9018e 0xbcc04980650242))) (q (q (w 0x117c00883dd05f6 0x11540168061014a 0x1960fd80b7086e 0x190431c89af0cb9) (w 0x103c11482cd0212 0x73c0ed80950722 0x12ac4b5834b08c2 0x3c25f82570aea)) (q (w 0x10dc22a802d0022 0xff40fd8463016e 0x173405283dd00ca 0x24e2e980610a5e) (w 0xbc4b781f70225 0x117c007852f0126 0x118c05b8437005a 0xf7403283fd03f6)))) (q (q (q (w 0x44a049c061014a 0x23444b0826504e6 0x7ec03283fd0126 0x2dc1ee843708c6) (w 0xb4030845f001e 0x1f4c21787fc801f 0x3c4d482f308aa 0x7436a400f80c2)) (q (w 0x28fa016c0190042 0xe341a0406183e2 0x7442c40658722 0x1041a240938042) (w 0x29615e8a40812b 0x17ca054c2bd0311 0x2de2c8820110d2 0x852067c0670079))) (q (q (w 0x199c0ba410b8ae2 0x4fe18e840e8227 0x63e2d382bd13b1 0x26209fc0c7027d) (w 0xac40c440998102 0x35407c41bd856e 0x7ee06881a883bb 0x7f624784951511)) (q (w 0x2a7a106c25f1135 0x7c0fd424985ea 0x92e0dd854283f7 0xb2a126c1950429) (w 0x129a13ec5e11536 0x231c0c4429b8786 0x256c16542b1837a 0xbee1ba834085df)))))))) (q (q (q (q (q (q (q (w 0x13a217fc33d09d9 0x22fc38243278a96 0x121c3ac433b8312 0xd2e2478758867b) (w 0x29321cac4691041 0x3543ac43998a5e 0xf4e1d98898879b 0x111e29983030991)) (q (w 0x29b21a5c4950695 0x11dc4ef44b383e2 0xbbe14a82ee896f 0x2a2a25cc53b09d5) (w 0xcc3d944bb863a 0x15ec2c384ca89af 0x17461468ac28ac7 0x176e22f844d10cd))) (q (q (w 0x181611781b712a9 0x231a30bc98f0a61 0xadc11a4619856a 0x18de06a80ea8c3b) (w 0x3ea25cc3150971 0xa4454143cd879a 0xcd42784639851a 0x88e14682228c77)) (q (w 0x165410283270311 0xc9e2d781bd046a 0x65a31ec3bd0689 0x31c29141978246) (w 0x16962d2840a8a47 0x22b2027c04f0669 0xeae2aa83ab075e 0xb622aac3bd1255)))) (q (q (q (w 0xb7412441df83be 0xd761ae872c8493 0x622321c13d12a9 0x140c3b1464f810a) (w 0x6400e86b88ca3 0x15244a646538042 0x78c48246558a8e 0x35403b87588cb7)) (q (w 0x138a32fc0ed01de 0x4ec25c44e38a92 0x19b62348a308cd7 0x293a054c2b50151) (w 0x142451742b58102 0xede1db84a28ce7 0x194a33ac23b0ef5 0x187233dc48f092a))) (q (q (w 0x154c086461d829e 0x154e0378386821b 0x187233ec11f0429 0x11041fa461d8b5e) (w 0x15c0b540ad815a 0x2140e5863a87eb 0x145422341cb8112 0x111e27c87208883)) (q (w 0x138a27cc5af1379 0x13f455d44e38a22 0xee2d5803a8c77 0x59a19dc6c10675) (w 0xb7445146818a06 0x1aa616f8ab48d0b 0x2da171c2e31175 0x15441d540b78b16))))) (q (q (q (q (w 0x7160e281ca8757 0x1e9a0e5c14910e1 0xc7428c46af855e 0x14664c188cc863b) (w 0xb8a27bc4f7112d 0x46405b42e38a3e 0x1abe2fc86ae816f 0x8d216fc2df0639)) (q (w 0xcf218ec5850b22 0x24bc158433d88fe 0x35407d46e7837a 0x1c860e183c08e0b) (w 0x129a21fc43f01d5 0x19ac2f244a7867a 0xf7e238888907be 0xd261a4837d0621))) (q (q (w 0x179639f84f50e85 0x46c3a885471251 0xfb4479472d822e 0x536021814c8e5f) (w 0x3fa39dc1cf1375 0x143444147418106 0xe8404f474b895e 0x1d3e04180ff0743)) (q (w 0x19923d3c1c10311 0x1992131c26304e2 0xc4a3d9c26704ee 0x7cc10b47bb86fa) (w 0x19ae33588548fcb 0xf7e238882707bd 0x31c117804b0821 0x1fce0ed816c8097)))) (q (q (q (w 0xdbc00e802105c9 0x15fa408c30f0612 0xbc425d481985da 0x1225dc347068a) (w 0x88400381f1023e 0x20c61f1840c800b 0x443018623017d 0x21140178214908b)) (q (w 0xb5e1f282d690b3 0x211422783e50819 0xa6409e88a890c3 0x13c41d7805290d3) (w 0x1fc04d48718662 0x182c0db86669123 0x31449a84d905ae 0x7c438e819707ca))) (q (q (w 0x252c43288770326 0x8e43c9419383e2 0x225605a860e8c17 0x17f23d9c7b30162) (w 0x2d43a2489783e2 0x86c0fa82fc816b 0x22660f88a3685fb 0x13c428883a50669)) (q (w 0x6c08b811b0e5a 0x228e2fe880a9137 0x282245dc5730815 0x21fc07f48c789fe) (w 0x21fe040874f01ee 0x232e092850502d9 0x24921ecc3bd07b1 0x1414414447d88fa)))))) (q (q (q (q (q (w 0x1536157854c9053 0xffa466c6a71205 0xdbc17448d38b12 0x141c48885a486df) (w 0xaca2d2c1450636 0xa5c33248dd8342 0x241612b860e91c7 0x7cc0fa80311372)) (q (w 0x17f4383821b0aee 0x2446281812512c6 0x2a3248cc2390f19 0x1fca131c9e704c6) (w 0x78c0c447f380be 0x5b40a681669253 0x51449a8844829b 0x21dc23081f11296))) (q (q (w 0xb5c422416d828a 0x394071821a925f 0x17f417e87069287 0x260c40d42fd824a) (w 0x9c40ea82d092b3 0x92e12585de84e3 0x1aa2413c56f104e 0x25ae205840d0092)) (q (w 0x21fa4b6c6030d05 0x20243ad41e383c6 0x39407188769013 0x216642c887681cb) (w 0x28320c3c0c5030d 0xc024b7c66f0372 0x25ce1a283410056 0x25d64b986871531)))) (q (q (q (w 0x21624bcc58d09e1 0x244168485983e2 0xa401584c08123 0x1e5c27a87948983) (w 0x1d9427d875a9307 0x26361f2898c931f 0x235a4c9c8211056 0x24dc49048d787d6)) (q (w 0x240c11484e0926f 0x13a402883349207 0x49c01a49a189ce 0x26a60a98234806b) (w 0x26ae39f85010e61 0xd0a4d7c0a31089 0xa5c2f149b7922e 0x4944b149bb8b86))) (q (q (w 0x13f426d4807900e 0x8e43b4876692c7 0x1e04290851b046e 0x96e082825a8ed3) (w 0x13f426e49bd84be 0x24ea4e0c51f0a3a 0xa40b3493b8a92 0x274609e8af4938f)) (q (w 0x1a5c4d884511089 0x22ea228c0110c12 0xae245dca0b071a 0x162c12e41498292) (w 0xbd41fe42b98b0a 0x276611c877685eb 0x1ec62a8832f0f61 0x12e64fe84b90815))))) (q (q (q (q (w 0xf024f1c1d51405 0x19f24f3c5b100a2 0x24bc430467d84f2 0x24be224835e90c3) (w 0x11dc12780df0d55 0x208c52688b908ea 0x3c3c849ef801e 0x15c447684c893eb)) (q (w 0x9bc10d8217023a 0x45c08d84ec91db 0x13b639c85ad065a 0x249e08d8117124d) (w 0x1b624fdc26f1141 0x7c00b801b155e 0x90435f823b0d9e 0x1d3400f80170036))) (q (q (w 0x10cc216831093ff 0x132c2638383002e 0x46c2cd81150a26 0xe0e3a689ff0e7e) (w 0x8d436782930e59 0x5c08c801f0516 0x144e08b85ad0036 0x13a429d893d0e59)) (q (w 0x144c08b811b0b5a 0x166e49e885a8a27 0xbfa289c5130e85 0xbfe08d81170036) (w 0xf7c4ffc4290e79 0xc442b189aa9407 0x1ed439a8361001e 0xa4c49e853b1406)))) (q (q (q (w 0x169c2d787510d9e 0x454289873905fe 0x1d0c35f811b022e 0xbfe00f801b002e) (w 0x208c289c47113fd 0x7c279800f0d76 0x87a2b1c01b002e 0x97c137871f0b42)) (q (w 0x5c35d81150232 0x102a3dac01b003e 0xbea4d5c3e3086e 0x1a4c4dc42fb86f2) (w 0x1eaa501c7470e56 0x1274250871f0b42 0x159c2fb873d1222 0x280c37b852b10b6))) (q (q (w 0x1aec16582cd039a 0x1cac17d800f0f6a 0x169c27883151356 0x45c08d87430d8e) (w 0x5c00f801b09e6 0xa341ad86ce8943 0x6c00b8119003e 0xa2c07f4911822e)) (q (w 0xe941cf83a90942 0x45c36385a709e2 0x7c00d87430236 0x1b3a250c389002e) (w 0x2836145829314b2 0x45c08c84a10ac6 0x1afc17f86b90e86 0x128600d8017003e))))))) (q (q (q (q (q (q (w 0xdec50181f713dd 0x11d416688b70322 0xa4c53385d508ee 0x1d4436785bb10be) (w 0xcd427885a70b5e 0x1ce400787b50942 0x1d1c395811b022e 0x6c00b87430d7e)) (q (w 0x128617f84f3003e 0x5c2b1c41b0d75 0x1cf245bc01b003e 0x128445b841f08aa) (w 0x11e642384788943 0xa2c14982350d9d 0x13942a38751127a 0x46417f84a10a76))) (q (q (w 0x5c00f86bf022e 0xe6211ac7430036 0xa3c14a85d506f6 0x1cb449e85bb13fa) (w 0x1aec3da874b0d6e 0x7c28884ed001e 0x1cac08a801b002e 0x7c50642ff8e8e)) (q (w 0x45c00d80170232 0xbfc281859a8733 0xe6439644a18e86 0x1afc17f84f30942) (w 0x1d0c00d8017003e 0x144427642ff846a 0xbfe29d82fe89cb 0x222a196c32d124d)))) (q (q (q (w 0xb2c2ea8a9b0a5a 0x11dc23a874b0d6e 0x3c41186bb0f6a 0x12843a3872b022a) (w 0x6c2dd87430732 0x12862798017003e 0x1b3c21783df0e79 0xe6425084e90b5e)) (q (w 0x45c00d8017003e 0x1d0c19687390236 0x169c28884e8865b 0x8d417f832d0d8e) (w 0x1afc08d81170e86 0x8d600d8017003e 0x1cd417fc4fd001d 0x2b82196c2350856))) (q (q (w 0x27321ccc11b022a 0x14bc29f853d0a26 0x14ac1cc86b709ee 0x16ec2ea89ab06f6) (w 0x1ed418d87470e56 0x6c27d800f0d76 0xd121efc017003e 0x7342b283b302be)) (q (w 0x25dc114882a8943 0x1b4c33c85450542 0xb2c48886670cba 0x1d1c295852f0942) (w 0x1b1c00787b50636 0x6e429d84ab07be 0x6c27d84f711fe 0x219a150c017003e))))) (q (q (q (q (w 0x16f420583970242 0x175437b84bd0ade 0x23fc50281b90542 0x1d1c39584ab09ee) (w 0x13ec00787b50636 0x21cc4b784de8543 0x15b42de82fb1416 0x14ac17685d50682)) (q (w 0x1cfc2ce83990996 0x46c08a83df0542 0x1aec18d87470e56 0x6c27d800f0f6a) (w 0x43a150c017003e 0x137c20581b9072e 0x16ec2de82fb10e6 0x1cac2ea856d0ade))) (q (q (w 0x43e27d831b0e8e 0x264c2ee835b0d8d 0x57c02e86cf0596 0x10c08b8119028a) (w 0x14ac26682ed0686 0x46c08a87b5021e 0x3c35d873f0b3a 0x1afc11a84fb0636)) (q (w 0x5c1c1832d0d72 0x27fa08bc01f0036 0x136c2b9840b0936 0x14ac26682ed0682) (w 0x46c08a87b5021e 0x3c35d873f0b3a 0x5c00f801b09f6 0x126c34f41198636)))) (q (q (q (w 0x15cc205805f1356 0x22ec08c811709be 0xbb41a0834306ee 0x1674087852b099a) (w 0x1cac08d81150e7e 0x1aec3da831b0e8e 0xcb435c84fb001e 0x7c35f8383046a)) (q (w 0x145a087c01b002e 0x1ae4150810f0962 0x5c00f86bf065a 0x8d426885b30036) (w 0x282c503410f8706 0x13ec4418730822f 0x46608d811509e6 0x5c00f85630d99))) (q (q (w 0x107c36642358036 0x6c00f80170543 0xdde0fb8866865b 0x8d422a832d0e79) (w 0x192a087c10f046b 0x2ec0e4432d8416 0x219a0e4c1f10166 0xebc53043838722)) (q (w 0xe6607f85a90752 0x1d321d7c0b30825 0x4642f243df8486 0x454540411989a2) (w 0x11744ff41158236 0x6c00b801f0046 0xaa40dd89548237 0x10ac35c831b0b4a)))))) (q (q (q (q (q (w 0x37455e867d02da 0x5c00f81190236 0x7c416087470036 0x43a08cc3f7021e) (w 0x46408dc74d0486 0xbfc1ef4119846a 0x43c11a81190e6a 0x5b611c86ce8233)) (q (w 0x6c00b801f0232 0x8f438f4119821e 0x261208cc10f0232 0x51415484dd0722) (w 0x124c20a42358a7a 0x104e03680e887bf 0x2432250c5a107fd 0x6b426684db8346))) (q (q (w 0x137e2d08a28835b 0x1f62276c223059d 0xcbc49d45138856 0x158e11c879e865f) (w 0x159a2cdc41b0fd1 0x64416845a586fa 0x12bc3b945e58332 0x19e636585448c97)) (q (w 0x200a365c1b71385 0x1fa422e86cf8852 0x1e41e2865a8def 0xd3437d472b86c2) (w 0x253407f806f0516 0x624042872b092e 0x34406a80d30d8e 0x3b40d288030ea2)))) (q (q (q (w 0xa22042c353043a 0x3bc12981a3043a 0x10a4160808501d6 0x73404c86fa810b) (w 0x68c168825b0312 0x3ac077825304be 0x21436780370ea2 0x1fa42cd86f70e36)) (q (w 0x62415a86fa8133 0x97c0d1880304b6 0x3ac077842904a6 0x166c04280370ea2) (w 0x40c36740858fd2 0x2643f480850e36 0x266302822c810b 0x11740d180ef0e35))) (q (q (w 0x200c11e8353026e 0x1362129c0850f3e 0x252c42289350c86 0x21940f882150cfa) (w 0x8e43b6878708ba 0x206c1298025047a 0x200c042879f023a 0x1fa4214859b0fee)) (q (w 0x94e1b98300810b 0x76c080c2750201 0x33e18780ce8513 0x220443f81bf0e91) (w 0x9d453442b580fe 0x166e2fb897c86e7 0x24a302c53b14c5 0x15c194437d86fa))))) (q (q (q (q (w 0x1b3e02f863a8c87 0x12b62d189230959 0x1aba056c0ad04b1 0x90c3b545a38926) (w 0x1cae29d89fc8def 0x22f239ac25f13a5 0x14627384e900a2 0x9642cc84430b95)) (q (w 0x27f448d840a84b3 0x11c421787608887 0xe4c14c868e8b33 0x102c4fe8823018e) (w 0x1d6c1ee8599104a 0xab42e285ea8b33 0x275c2a381550126 0x169c15289e7148e))) (q (q (w 0x1d4c2cc876d0c36 0x1d6c3b284af0472 0x140c328850709fa 0x1bdc38f800f09e6) (w 0x166620f8760855b 0x7ac3b286cf0dbd 0x1bdc38f81cd054a 0x1a3e22a85988b97)) (q (w 0x2ba367c3c91441 0x141c3ad46f78412 0xcbe2d6832e8e8f 0x20443a6c53308f5) (w 0x1d1e20c87468ea3 0x1d723b9c59d07fd 0x107c214875f001e 0x16c44f383348f6b)))) (q (q (q (w 0x220e29a847a908f 0xe1a45bc1f7049d 0xc1618288bd80ea 0x178a197c509065d) (w 0xe4c1a0424b8496 0x177e23983b50bbe 0xd041a380450651 0x156e2ad80a0921b)) (q (w 0x262a2d1c5a90b45 0xa4c1a649118bf2 0xe41c283109237 0x22ee1c588ba8623) (w 0x676128819d0f4d 0x92c12381bb08a5 0x16ec23a83c71046 0xcd41d289f2848f))) (q (q (w 0x1e3c13a870a84a3 0x131c0d5821e878f 0x1f620d5c59f0262 0x167c51644538a0e) (w 0x248e2d789a88f4f 0x1f6c3af88f90e19 0x1ed63da876a91f3 0x1d743b5800f0ebd)) (q (w 0xe5c21b888c924f 0xb2c2f185e1036a 0x16ec50b837b12a6 0xc1c441496f84de) (w 0x10c47448838b3a 0xdec44548e9808a 0x10dc2dd85d504fa 0x9f649e8823072e))))))))) (q (q (q (q (q (q (q (q (w 0x130617b84c1068d 0x1cb2445c577027d 0x13ec42d472d8a22 0x112451e49778a02) (w 0x17ca4c2ca510946 0x262e2dc856d14e2 0x17524c9c2fb121d 0x26a613982cb0322)) (q (w 0x10140fb84d50ced 0x208c49b84751326 0x135618d8221000e 0x177441083e31325) (w 0x1c18d84d5052e 0xbdc1a044d58442 0x1474349838f0a62 0x17741a8890a8bbb))) (q (q (w 0x147433386c50cca 0xe3c2608972926f 0x183c49b82fb0d26 0x208c14c86650d12) (w 0x147406384051326 0xf940078221000e 0xe3c04a8608880b 0xf8c1f288670bba)) (q (w 0x1b144fe84110816 0x19943338661149a 0x208c0dd89fc812b 0x15362fc854c8983) (w 0x24ea0fec48903f9 0x145436745dd8a12 0x1ed621887b48d9f 0xe62464c5011191)))) (q (q (q (w 0x14744854399892a 0x24de27e82a89217 0x72217ac0bb05e9 0xf442cd41c98022) (w 0x13cc57c88ec9277 0x68c07748ed801e 0x1d320d1c3530c5e 0x25644b543538606)) (q (w 0x6417385b092b3 0x25364a68021003a 0x11f24c9c0510ac9 0x24fa23ec5f70b8a) (w 0x13a2159c5ab0566 0x169c2c688bf037e 0x253428088aa93a7 0x6841e183cb0ca6))) (q (q (w 0x175c279854708fa 0x5fe48f817f0bee 0xaca329c9770e61 0x1c8445f42b38912) (w 0x151c49285ef0e46 0x194e2fb85d70ca6 0x247a390c3c30761 0x3c0bf84890ca6)) (q (w 0x1e6c2bc417f885e 0x6bc567465391b2 0x26a429d890b09d6 0x88426882930a4a) (w 0x141c3c6479b8b76 0x194c0fb879a91b3 0x14a422f846908ea 0x13cc1ee85bb0972))))) (q (q (q (q (w 0x88400384d1001e 0xab23cdc00f11b2 0x1e6c156c5ff047a 0x12e423a865303e2) (w 0x12c4268817f09e6 0xf7429485bb08be 0x12e6007842f0022 0x1f4c48980bb0559)) (q (w 0x14a422f803f0a0e 0x3c217801107ba 0x236456589de8f37 0x1340a889350f36) (w 0x8840bf84b90276 0x592026c00f085e 0xcc01589b9044e 0x244c46c869311ca))) (q (q (w 0x141c15687d30d52 0x194c0f881f703f2 0x44026886f089a 0x117c258803f09a2) (w 0x3c21785290b76 0x141c404402b87ba 0x1dd41538922809b 0x7bc47688d90a0e)) (q (w 0x21bc16e844d0ca6 0x16ec22f84b109a2 0x3c02683dd0a52 0x83c4a9835e854f) (w 0x5d4125857908ea 0xa9c0088a0f0da6 0x117c294802b009a 0xfc26883dd0b76)))) (q (q (q (w 0x114c007842f0962 0x1c8c0bf842f001e 0x2392015c42f001e 0x1a5c35486090156) (w 0xd7c23a824a854f 0x1c8c00742ad8da6 0x141c00742dd885e 0x13e40c582b088a7)) (q (w 0x294c11987750a62 0x1af438480bd041e 0x118c234886f0aea 0x1a1432986630c56) (w 0x14a422f82ad12b2 0x1cc43ec844d0b76 0x13cc1ee84530fa6 0x1344217817f001e))) (q (q (w 0x3416e84af0962 0x1ae2006c0010012 0xa9c384802503f6 0x25ac329846308d2) (w 0x11342dd852908be 0x4422987d30fb2 0x10bc0bf83dd001a 0xb74258802b09a2)) (q (w 0xae2e082ac801b 0x3c217800d123d 0x8cc0ca88a0801b 0x111c3fd417f84f2) (w 0x14dc1c342a78ff2 0x343c842ad80ee 0x59a16ec79d0f1e 0xd244c9445392ce)))))) (q (q (q (q (q (w 0x12bc2d684e7026a 0x167c284847b0ce6 0x12e61c885268693 0xe361c7838d13f9) (w 0xe3e0db81bb09c1 0x94e1a282530685 0x922270c48f0e09 0x71a124c47508ee)) (q (w 0x151c25641c7866a 0x123c2f644ad8bea 0x10447445278b8a 0x22843d988648a6f) (w 0x198e2fc897c8b83 0xd2342c4950569 0x2b4c119403580c6 0x11c426040638a5e))) (q (q (w 0x1aa615789108983 0x151456d82290191 0x19c434986310da2 0x6e43d588bb0772) (w 0xf8c1f2897110e6 0x20842088a2b0ae6 0xc6c3ae87570ece 0x14f442f85b48193)) (q (w 0x15bc18d84fb05f6 0x1d921dcc3e507c6 0x13de29d854709ee 0xdd61788375068d) (w 0x5a22dac3171331 0x20a409384a9154a 0x7a449446318a0a 0x17a62be85e88ce3)))) (q (q (q (w 0x10b4398c4550eb9 0x1d823cdc4310ec2 0x11bc4f547b388aa 0x1a4c368824a9013) (w 0x21be2ce86728da3 0x1d7246cc06d11e1 0x1e6c3b5800d0852 0x16663b085990ebe)) (q (w 0x8ca472c75d08aa 0xd4425c82c5012a 0x1d9c17c890b130a 0x130453985bb0eae) (w 0x141c23889871046 0x14c21a8c79b0ed6 0x1b14162823308b2 0x208c2608667130a))) (q (q (w 0x19ca474c471130e 0x9cc119852b0346 0xd443b1859d11d2 0x117437f842b0eb6) (w 0x106c3af82390eaa 0x1d5c3b3859911ca 0x24e21a8c76d09a2 0x10ac493459980ba)) (q (w 0x1d563cd876b0a06 0x163c1ed8a1f0be5 0x23a63da876091cb 0x166402e83150c61) (w 0x13c42ca835a8b33 0xdf401e46318b5e 0x1b64033874f0142 0x68c37f820711ae))))) (q (q (q (q (w 0x18ba0d1c6ff06a2 0x1b6403381a303d2 0x290a0d1c6ff040e 0x54c0d186df03b6) (w 0x102a0d1c2c10276 0x11a401f8411131a 0x18c42f98251062a 0x166422e81a3063a)) (q (w 0x16bc11087550eb6 0x249c2a388e90ebe 0xd443cd876b0a06 0x1e2c04941a3867e) (w 0xdf62a3847d0bee 0x220c0c488bf10d5 0x143408684af0b3a 0xc543b088e50e62))) (q (q (w 0x291c2a385b106fa 0xd442d7871f0a1a 0x68c3b184af0ebe 0x14d40cd84c686fb) (w 0x53c128839f117e 0x279c28485b1108e 0x1c7c25785af0782 0x134493859d06a2)) (q (w 0x1e6c110876b06fa 0xd442a381a30ec6 0x17bc2fb87b2809b 0x151c026841b0eba) (w 0x1341a8849306a2 0xd6a026c3510576 0x1a3c493419b82b2 0x1dac27e879b07ee)))) (q (q (q (w 0x68e02687650f36 0x1e6c3b5898f0f69 0x68c3ae8425009a 0x222402383b886a3) (w 0x263c3d1882b1456 0x1343b288410eb6 0x1d7c23887670eae 0x1dac0d1875d0836)) (q (w 0x1d7c23889fd0f36 0xdf60d1875d0836 0xee61be83510ec1 0x16741ad8a330ec5) (w 0x109602687650b06 0x324176849b0681 0x263c3d1842507fe 0x1343b288410eb6))) (q (q (w 0x106c3af83b90eda 0x1e6c3b581a30eba 0xee645d835e8193 0x109a064c0c90ec1) (w 0x10a406444258b56 0x2452064c1a30eba 0x11a41ad83550276 0xc6c1be88210eda)) (q (w 0x163c026876509f6 0xfa43af83db0b2e 0x1d840d1875d0192 0x210c3cd876b06a2) (w 0x1d72026c33f0346 0xa4430640c98f66 0x17416b896c8347 0x16d423789730a6e))))))) (q (q (q (q (q (q (w 0x14ec49b433f862e 0x211c2f787650f46 0x1d4c234854d055e 0x1d7c3cd876b009a) (w 0x16c43d143518bf2 0x15344234355862a 0x15cc4a4876506fb 0xce41a883550816)) (q (w 0x1d7c3b6804d0ea6 0x210a1a8c7630836 0x21021a8c35107ee 0x16941ff435587ee) (w 0x253c12f85d50a56 0x15f42c785b90bf2 0xabc29384570126 0x172c2fc80c90a9a))) (q (q (w 0x169c02687530eb6 0x1d6c27b87c70eca 0x106c3af835106aa 0x1db402687530192) (w 0x916026879b048a 0x10442028063067d 0x2a5418b83b50ae6 0xd543ad8a09111a)) (q (w 0x29cc22489bb08b2 0x106c3af84710982 0x1d4c3ab8767048a 0x1343cd876b0ec2) (w 0x2692122c0c907ee 0x24c0e185c5091e 0x1db430d8a4702aa 0x12bc28184f3009a)))) (q (q (q (w 0x4dc00a859d06a6 0x13f43b288830e96 0x91432885070eb6 0x136064879b0ed6) (w 0x11c42c483db0885 0x12bc3af804d0ee6 0x1d1c3b2875b060e 0x13cc27e85070ca2)) (q (w 0x1dac3b080c9048a 0x14cc2b2404d8f36 0x1d74006875e8127 0x1e6c3b58429083e) (w 0xea419b404d809a 0x91609e84528193 0xa6a11ec23d0099 0x1934367429b890a))) (q (q (w 0x27a42f043078882 0x1e9a19bc293028a 0x93a19fc4af0a12 0xd462e181f7052e) (w 0x21821a9c88b1295 0x1a1435b404b8096 0x35406881891156 0x1cfc07b80ff01a6)) (q (w 0x20321aac06f00da 0x2a43ca877d1172 0xf6e39f82a3037a 0xfa623f84871155) (w 0x1016248848d1155 0x704029839f013d 0x34c07b40538386 0x39c511827e8383))))) (q (q (q (q (w 0x10141f4835481cf 0x1bda1aac06700de 0x22ac0c486b7087a 0x20c040807f01e6) (w 0x19c037806d0e7e 0x109c1ed8354884f 0x1fb41f487f900da 0x3fc1aac06f080a)) (q (w 0xf6e39f806d0546 0x1adc2e4820904b9 0x1fc455818904fe 0xa8c1ed80830102) (w 0x19c037806d0e7e 0x1adc2e480d68413 0x20403f88ab0312 0x1bc036873f0106))) (q (q (w 0xd5407f835500ce 0x1cfc029818881af 0x14c0c188ac80a7 0x14e39f80a9037a) (w 0x1bc02981dd1155 0x1b406b820906aa 0x1adc06880f880a7 0x14e1aa806700a6)) (q (w 0x1adc1f98255015d 0x1fc07888ab0312 0x35c02980830102 0x1cfc036806f00ce) (w 0x35e155827e80a7 0x25aa07cc2370099 0x11120c1c4710a52 0x116445741dd88fe)))) (q (q (q (w 0x17ca104c17f1046 0xeb407b423792f2 0x7d4551425581f6 0x1fdc00687e88557) (w 0x1c34006870a86ab 0x26fc00686e487b7 0x1fbc00687e087d3 0x159c299851687e7)) (q (w 0x65410d44058ad2 0x10f613c8233084f 0x7840f3827f1239 0x115422e870a83c3) (w 0x111622c85608887 0x285a229c0510ad1 0x9cc333447f8ae2 0x11fe23f821689ef))) (q (q (w 0x115a286c2f31369 0x44608885470b1a 0x19d228bc6c101dd 0x11543bb45618862) (w 0x158621685610b07 0x15822ccc5b71571 0xc5c04a423b8476 0x115448045198a32)) (q (w 0x1696120804c8ac3 0x15862b0842d0fd1 0x3ba2e1c46b1061 0x11c0e445c980ee) (w 0x7260f8822d0456 0x158414984310f25 0xa2c08845cb8476 0x172c2fa82430b96)))))) (q (q (q (q (q (w 0x9bc2d241118486 0x904163804c8b97 0x90c3c9823b0222 0x44612187930b96) (w 0x4422e5c26f058d 0x10b43c784550862 0x17d622a878e8223 0x172a088c2430221)) (q (w 0x252c31c461b8526 0x7c41108007058e 0xa4c25685608c63 0x143c088823b0516) (w 0x143e4528a16895b 0x12b412085cb0099 0x2422088c23b0222 0xaf407e423b82a2))) (q (q (w 0x1b0420940fd8102 0x90606880fd0676 0x3f4074806d0675 0xdbe00c836e81d3) (w 0x1b0414382810475 0x67c03d423b8036 0x11e203dc09f0136 0xeec1af409b872e)) (q (w 0x104e09e890a8777 0x71a1b7c01d06dd 0x2a220e3c4af002a 0x9342ea448d891a) (w 0x38c10b424d84f2 0x38e13a81f106e6 0x27a0d1c28d0345 0xa0c02643738ce2)))) (q (q (q (w 0x7ae0f58a788507 0x7b2250c4a10099 0x79c4ae41ed892a 0x158624a8740895b) (w 0x1e2005c57d0015 0xd9447b8637050a 0xed424d86d080f3 0x9bc0858a16850b)) (q (w 0xed6288893a86cb 0x932101c2030099 0x15f44a2424d8aee 0x18e62ce87508b97) (w 0xb4450b818d0215 0x8f2085c26b0bca 0xa1c026418d84f6 0x4be097804c84d7))) (q (q (w 0x13210fc21f0099 0x167c02642878b42 0x806100804c8b3f 0x132140c2810099) (w 0x4d402641318262 0x4de1058136826b 0x13210ec21d0099 0xfc402645a18d82)) (q (w 0x17964ab804c87e3 0x13230ac6150099 0x2dc026464d8ee2 0xcee19d804c816f) (w 0x132317c20b0c5d 0x6ac02644df89be 0x82e10588f88357 0x1321a4c3490099))))) (q (q (q (q (w 0x904026433f867e 0x3a6074804c8483 0x13211dc23b0099 0x26c411404d8a2e) (w 0x1bb204dc5bb0bc2 0x17c1fd87270e6a 0xd141a0805d00ae 0x17fc21787cb0a0e)) (q (w 0x12e43ed87a90fe2 0x8f40bf85db071a 0x1fc41458299052e 0x26c3ed87790f52) (w 0x1fc424c844d08be 0xd1228bc7db0f52 0x8f2328c38d0972 0xa9416c46859152))) (q (q (w 0x1ce40a287ef055e 0x145c1aa85fb0ef2 0x1a163bc868504be 0x27440ba83f90ced) (w 0x19f444b81430c26 0x2af443b80bb0166 0x1a1411e81f11152 0x1f6c3bc87a90fe2)) (q (w 0x51415287ee87f3 0x171c12e46778e72 0x19dc11781ef03ce 0x118c1ed828305b2) (w 0x17ec3ed87790e72 0xfe4145851706aa 0x283c0ba899e83cf 0x27440a181450b7e)))) (q (q (q (w 0x2cc33e8897045e 0x79c0f888770176 0x1f6c3bc87a90fe2 0xb6433b877883cf) (w 0xfe414581e704be 0x79e28b83550bf6 0x79c11781f10479 0x9fc0ef41e78ef2)) (q (w 0x17bc05286190be2 0x1ce401f848910ae 0x6bc045403f8bf6 0x21dc4aa84890e0a) (w 0x19f43f882c10166 0x8f40f382250416 0xd542fd83f90516 0x22e3ed87790a2e))) (q (q (w 0xfc0458a4b15e1 0x79c112823d0416 0x145c1aa83f90516 0xfe3ed87a90ef2) (w 0x22e05d84d70435 0xd120efc43708f1 0xfa0f3c16b1542 0xa5c0cb403f8472)) (q (w 0x1684483833a8417 0x804140821e844b 0x9fe13284f684bb 0x3a607480fd0b41) (w 0x3f64e883f50c1d 0x1a4c53e827115f5 0x19ac20842718206 0xc6c4b242818d4a)))))))) (q (q (q (q (q (q (q (w 0xfd60a284fd0f92 0x8ca1fcc8af1279 0x47c13c81670322 0xf6e1ed87188323) (w 0x267223cc11f1311 0x145426244d785e6 0x14c227bc3030a66 0x14c650b851786f6)) (q (w 0x1fd22e3c9e51309 0xa4c0e445f18862 0x19ae0f4862e8bf7 0x29fa33bca7b00de) (w 0x1fd42f887eb08aa 0x6e40dd88a88be3 0x80e101872e8d0b 0x32a067c135019d))) (q (q (w 0x21f4118804903f2 0x21b40a284fd15d6 0x1a3e14986611216 0x16dc57b81250a2d) (w 0x225c3f6451782e6 0x26fc12f837f0a12 0xa942a3848f12ba 0xabc2fc87391222)) (q (w 0x1ee420246a58a9a 0x14ec4df83070f96 0x12432b82a9091e 0x11840518af10082) (w 0x1ea412f82d510ee 0x239c2a685b30bf2 0x13f439987ed028a 0x17c411e86a50fde)))) (q (q (q (w 0x2124270870c85ab 0x2bc422080a3137e 0x16402a811d0f96 0x73431d816700be) (w 0xb541d3895d0dda 0x13f447387330fda 0x1ea435287ef028a 0x8f415785f10a9a)) (q (w 0xb5411c877885ab 0x9ec38042d58f22 0xfb41f5836e874f 0x149c2ab88de86df) (w 0x10162c389ca87d7 0x215223fc26f08fd 0x17dc52d455788e2 0x1b062dd85188d4b))) (q (q (w 0x87a367c0450c25 0x26b2135c26b025e 0x2842368c64d00ce 0x1a142f046d984fe) (w 0x1b7e17680648d0b 0x6c64ad81b106cd 0x2bec332853f1279 0x22a4023883486cf)) (q (w 0xd1c1c588c8808f 0xca400480bc8717 0x264d886250d1a 0xca2047c08f0121) (w 0x23c46480090002 0x1a34350890d077e 0x2622689b10cde 0xb63ac81110059))))) (q (q (q (q (w 0x88400380fd0cc9 0xffa047c291051a 0xa64342409186de 0x1a7c3438972817b) (w 0x11dc1cd40fd8d2e 0x1f92194c38d0a7a 0x1b3a1cdc26507f6 0xefe1a38341004e)) (q (w 0x238a342c29312dd 0x1de234fc29902fe 0x1a863bd8777001a 0x12d4228852302e1) (w 0x228450b844d0d2e 0x9bc2dd845f14a6 0x12dc05980bb07ba 0x1de225ac26f10ee))) (q (q (w 0xb543fb452381f2 0x1b9608c87428d9f 0x196c3268a270675 0x1bfe281800e8def) (w 0x1eaa38fc72d0dc9 0x231a1c6c477071a 0x10ac3ba472d88e2 0x2bdc10981928e5f)) (q (w 0x19cc401852b0466 0xc5418d87fb0b62 0x4743fe8221000e 0x1fea0c9c1250ff2) (w 0x200c48885f90cae 0x23c145820b0f26 0x94c0ae81611152 0x11a406286030d06)))) (q (q (q (w 0x16740c9840b081e 0x1c09181250ff2 0x141c3ee87fd0442 0x84e0f8867d1296) (w 0x51451b8461030d 0x230a398c221000e 0x16c42a38847054a 0x119a39ac5090bf2)) (q (w 0x1ab400782fb1356 0x2572233c7fd0cce 0x1bf2356c73d054a 0x15e40ba87398a5a) (w 0x92c015840306f2 0x200c23385bb062e 0x1b4c39887fb0d5a 0x1704333825f0cc2))) (q (q (w 0x91445085b70f26 0x8840038a7510ca 0x19f44a585070ffa 0x1cd4401402b83e2) (w 0x22a4047820b0f26 0x94c3fd815d02c2 0x180c0c986831292 0x1fe42b983e50b3a)) (q (w 0xac09181250426 0x3c3ee894b0cfa 0x1ff411080070802 0x141c19c81f10e7a) (w 0x5d624986a88057 0xdfc33183a31511 0x17ac2e2873d054a 0x17e42a385a7055e)))))) (q (q (q (q (q (w 0x1dec015823c8327 0x64c28887cd0472 0x44440081750fd6 0x84e092850e8327) (w 0x242a1bfc4910919 0x100e29283a3872e 0x26ba233c57111b6 0x1246023848d805e)) (q (w 0x34375450f906a 0x3da331c6ed0df2 0xc5c1c6468380fe 0x25418d86c0871b) (w 0x3408d4095930e 0x107c36684290d76 0x115436b46ad85ca 0x8a360c6bb0d5a))) (q (q (w 0x17f412f80ef031a 0x13940f88313070a 0x43c372823d02da 0x1b720b6c6b705ca) (w 0x1ae418985551402 0x1c1c13d802304be 0x1adc28186ad0dae 0x90c3e1823d05da)) (q (w 0x91a011c2e5021e 0xce438f81830a52 0x66429685730046 0x49438386fd097e) (w 0x8f412187c30a06 0xbb43598119021e 0x1adc35686d705ca 0x11244e6402382da)))) (q (q (q (w 0x141c35c416d932a 0x46c01182e5022a 0x115435d411b85ca 0x6320ccc6d7031b) (w 0x46e35686d70236 0xd7c32980a7077d 0x11642248285041e 0x16ec2ef852b0466)) (q (w 0x1b9411e885b10de 0x1acc2588119021e 0x1ae44cd82ed05b6 0x1ab436b86c1022a) (w 0x29e08d82e50046 0xd04260868d0c85 0xa144338697068e 0x14ac57b84590892))) (q (q (w 0x21bc2dd843d0bbe 0x43c372823d10b6 0xb6c35980a70232 0x12c408d899b05da) (w 0xb9436081150d72 0x8e35686d70046 0xdfa053c5a907bd 0x17dc14d41158906)) (q (w 0x83e1b086388237 0xdca0f5c3cf03d5 0x146c30b4247802e 0xa6e2e283ea850b) (w 0x22320a4c53f0291 0x146c4d942e58a3a 0x39e06b80e68683 0x6c2120c01f0481))))) (q (q (q (q (w 0x162447241b1836a 0xbbe2dd82ee86e7 0xe2a1bfc0170da1 0xc84194438b8a02) (w 0x1609180048653 0xdd21dfc4fb09a9 0x4457843758a02 0xfae0fb868e87bf)) (q (w 0x10f613c84790465 0x132c26281a7026d 0x11e62d38a12834f 0x1edc10a85cf0555) (w 0x106c36688ff15be 0x20a434c85b70a5e 0x1ae435982db024a 0x117442242db8956))) (q (q (w 0x13163b986b68907 0xffc2ce82db0d6d 0x46417480230856 0xb6e4f2824a8233) (w 0x1356283842b0d71 0x1b5a272c41b0d99 0x10a401882570906 0x1c1c10d857703ea)) (q (w 0x120e1fb81250bfa 0x43c13782e9098a 0x139426a80230d7e 0x142408c86d4898b) (w 0xbac011859d034e 0x185e0e181548b9f 0xa9427882d90472 0x1b1c32a85f90b4e)))) (q (q (q (w 0xdac1b182e705d6 0x2a542b984bc85cf 0x1304539890b0ba6 0x151c44d89ce85d7) (w 0x1b1c17385f90b4e 0x1b5421586b905d6 0x16dc12f82790232 0x135421486d70906)) (q (w 0x49426284e50802 0x2ae208cc5cf0d6e 0xba425042e780ae 0x8c08c823d021e) (w 0xa82087c18d0047 0x1aec08786d7001a 0x10b40cc40238046 0x8e01187c30862))) (q (q (w 0x86c2ba85d30979 0x1674266410f8432 0xbf42bb82568233 0x6e4233418d842a) (w 0xbe4116823103ee 0x6662dd82930a4a 0x9aa10cc287043d 0x22c2135c5910afa)) (q (w 0xa8628288c505ce 0x8400e80190045 0x14cc18484c88033 0x69401b8136803b) (w 0x1dd2010c4cd070e 0xb9e3bc877f1056 0x3b2174c2330fed 0x15408442eb84be))))))) (q (w 0x34c327802285fb 0xc2607d80ff01a2 0x5141b6867d0f41 0x1eb417a813f03e2) (w 0xf7408887fb0ffa 0x1e4c21687dd0b4a 0x19d421987cd0486 0xd8e28b80f8827f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262469584605147276133123006482),(3,1491011),(4,407812804434596416462790026567486316165688770876797551263218026119189),(5,16846069956),(6,123703179010133),(7,66527433515093),(8,67),(9,1805979735667294212),(12,14631420108),(14,1044961021927202980),(16,604186074244249550909808869429),(17,9798992004),(21,67704310442878469377810485),(22,981897982155620454),(26,44531186570352089894741195944605319173),(29,77078245444448234050519202),(31,8301998720050741059670),(35,34088551882759),(37,232759024621528839717965176836),(38,783715406141554740),(39,963883583378350223),(40,74357719601440902302056625),(41,1026907036435193956),(48,391858251249393671),(49,572014334059495469),(50,468426593351049284),(60,986394431803490436),(61,7674764354758795968644),(66,139649050722388),(69,46733271146501),(71,17614380495507808194471269580350308356),(72,1098995420892856516),(73,8781695140107338227888),(74,1416245700833052646165527557803553399899537452),(75,2398355985748178935845),(76,311992928795593608199726792726),(77,314468810054886610900305330238),(78,114360954527884),(82,140754602934447),(83,140202162667718),(84,140200551743650),(86,74357940935338842264133787),(90,454892702778236933),(91,9408839381174766108724),(92,126455515504783),(94,572024226576769071),(100,126457260597391),(103,8449568138800999211060),(107,869299744127860893),(113,571992890495377437),(114,30240126803997),(115,7121294481852439077005),(116,77077212084470798561189940),(124,1499188),(126,1182081069604059418390190195560087866774667280),(128,35737349365777),(133,35737685041184),(134,9408884439714383716527),(135,468429890140798996),(136,2040039),(137,32040297805993102333558828),(138,122609976574048),(139,3837386691974577856580),(140,8707894651364685938852),(141,17114603727),(150,10773348927599370608644),(151,95118829854772),(152,125905692565556),(154,125905155432500),(155,94569074032693),(156,125355869642884),(159,136904230830167),(164,4685941425715099918383),(165,468430991934283783),(166,88859885123839427954982948),(170,100067236438150),(171,126456052433063),(172,126455515504774),(182,172883715272948066173715475661048672256032),(184,218259904036963),(186,140203236450497),(188,140202833854647),(189,1806001728584532012),(191,69822679785517),(192,468430992672546863),(193,2576128493783278118354723858382920),(194,292764215503224849),(195,14647106643980540108804),(196,102266259734690),(198,2109620688964945342841769637093412),(199,1148555359436914863),(200,572014330837835814),(201,1148544913606451296),(203,2576128482901506738140630264987654),(204,4685932417413917630486),(205,9408875406123427283078),(206,105016045478050),(208,1153052362061512877),(209,14352044306644888641580),(211,73753035317191153525227573),(212,122056663605402),(213,8560320698772660527156),(214,9003042556542897725597),(216,572014334193311791),(222,105015642783906),(224,104466155282574),(226,74357461319992925010387087),(227,4990047236500454996152754202132613),(228,3173222820734921252885),(229,468430989786751023),(233,136352328237109),(235,1783483730447704081),(236,105007723020336),(238,1126023616599310493),(239,32040076422539074198929474),(240,106114751676573),(241,9371954913421479501969),(242,495453140528414775),(243,4990062091780815244786373967085576),(245,112712895144081),(246,1148555360443424958),(253,14899454099),(254,140202699489376),(255,7248248883),(256,12550823988),(257,117108525654068),(259,117110270566547),(260,2576128492272010163367046256451637),(261,2576128482901691205581367360503814),(262,15906349178),(263,1040457422635442381),(265,486445941139185717),(268,959370086669647924),(270,12684927028),(271,1098981675118133300),(273,14905446628856175190060),(274,9408623192998012919860),(281,8523710524),(282,572014334193557559),(283,631423777755140872551546732710),(285,631419243840446822990715346996),(286,1581108),(287,468430992672628743),(288,9408839363030676545588),(290,468404601172123684),(291,936850986806395013),(292,2576128491667288976621953020477446),(293,13503588686185123004494),(294,67075779764269),(296,631424986976031819071848169606),(297,802216581217963555740656402436),(298,13893091482),(299,468422195505561607),(300,76775866442615785679896731),(301,53330676514833),(302,1098981124422737972),(304,8032106581893267862889342724923406),(305,14905446628855638130717),(309,1130498624762978356),(312,21103644608691097889752363336064270365),(318,38387305941911552959955004),(319,1842030526073380910),(320,70126220505419381507285014),(321,106115556941876),(322,4021840609816753848364),(323,16443416628),(324,4362313745),(333,1148553160816287934),(334,14462814842529937571886),(335,106115690905654),(336,17614319648279299544715391237986861060),(337,106115691282594),(338,1148544911525945506),(339,8486529217773179535413),(340,495453140528185399),(341,549493036447866899),(342,936861435589664925),(344,8191178623127905386653),(345,9445881507351610359970),(346,76775054650748760080130183),(348,1112493574183149725),(355,292768064666525749),(362,140202094542912),(363,51682885427219),(365,67299590962999948704284397254835011650),(366,9150598488138068787264),(367,2150158273491089243907087965470759),(368,9003056068993060544676),(369,30226798351064124178899015),(370,33551455035463848864268334),(371,69521130735124712574599190),(372,1144031960344739900),(373,10537353277),(375,69823350931503),(378,382851053202612229),(380,67076987822125),(381,57179772624966),(382,10625756950164750278663),(383,66527366406229),(384,11953940565911115702276),(386,8707800064226833440901),(387,9445764402767389851686),(388,8191210147225114222724),(392,116561655931021),(393,1026932878649892996),(398,138001461469350),(401,8523210791),(402,12027664488512367419398),(403,8560329682332012560546),(404,69825901289551),(406,105565331071029),(407,127008962699471),(410,963883583378350214),(411,572017632728326199),(413,9408623198495906701364),(414,1117016417612955768),(415,127008962355252),(416,32946918338680239438708780),(420,589330793846625478553500041268),(421,1148554259388268664),(422,53330676531217),(423,14905446623357811671084),(424,571990141984759834),(425,47833655205895),(426,9371959417022582866041),(428,10625756972155318534153),(429,140200014921894),(430,262463237818372264576107577350),(431,15053020595190753755202),(433,24429125691),(434,59377990410276),(435,122106193731510458584088620),(436,35737685082132),(438,35737819324436),(439,117112150016204),(441,9408911450314413629510),(442,544991085417013256),(443,2150158270771006118240178636439596),(446,9408879935014238224577),(447,9408771809036131672116),(449,2150170653798176453410861072367660),(453,36573732668494825799581704),(454,73752333881482113045880905),(455,468430990793498671),(458,1004359347591594057),(460,140202162643134),(461,382843905840209973),(462,544992186539368455),(464,1004416528169443470),(465,4095636603756207259692),(467,819740898182479925),(469,1076487318427664566),(471,14647097636781151133702),(474,1148544913673625776),(475,436900846203306001),(476,8275485593014081778220100504617026),(477,1010191111911868859714204352529),(479,314473344080171035315707240492),(480,140203236565158),(483,954868684588482621),(486,74961592098329422049026168),(489,941361730507317316),(492,468427692459999249),(493,9150598488138068492316),(495,387322213545590788),(499,14757823148216879308818),(500,68010121097625910757654649),(501,172883549220882921580418994887790216724524),(504,118208037281844),(505,8486515701484524347494),(506,524947027412557952449688092727),(508,2576138398512259912545276376047660),(513,2576168107864461350941290377101356),(514,1148548762098712766),(521,33551454981409656810078247),(530,631416522429119516040705622086),(531,490925348289355796),(540,57179235549189),(541,88255422205023813929861124),(542,572014330837835784),(543,122610244624524),(544,125907840344228),(545,14228357217),(546,38387490413872932180148268),(547,56631627382837),(551,243207025671061508),(552,32039412254148289580023812),(553,633899657833716141650653872310),(555,9445881521099197178046),(560,57177154953221),(572,1148544913740734662),(573,1099008066954502340),(574,140203236532443),(575,59377990410260),(582,3099219652964123844614),(584,207992666979528472166406479893),(591,35738289086512),(592,117112082825268),(594,4685941425714160476215),(595,9445849982155896750200),(598,1148524020469547170),(601,571992890495377430),(602,314468809722822688579541983285),(603,572004986733994039),(604,8523472967),(605,1182081069770091215976833608105109136569597956),(608,69825498636335),(615,123158255108150),(619,3837377677628094783524),(620,47832917008403),(621,11611185309),(623,120410819035188),(624,140202430939293),(625,1108012517094449353),(629,1071984270166769830),(630,122105418783585388640698400),(631,9408879921819226218658),(635,1099004218328064201),(636,1044962122311065775),(645,436901395019841596),(646,3837377677628094816309),(647,25389729855899471700000789),(649,139652271947848),(651,24428109877),(652,778599035955807762952635420869437931649118533343051628588),(657,117653515976756),(658,572024230267854903),(659,1153061708849963198),(660,69824827506767),(664,13429779179795036676140),(667,47832446869511),(672,1648386740300070958),(673,1648378493358686254),(674,1648386740299874350),(678,17114456257),(681,8707800064226497896593),(682,468427692459982865),(683,572017632325853206),(685,1157553209151201420),(687,17114603665),(688,140201625632913),(689,139650258681920),(703,15235457220),(704,1108020213407473862),(705,116560447152182),(716,2150098845719262879440406780624900),(717,9408884439714115485872),(719,16443547700),(720,851275997957562420),(721,1148536115432800413),(722,2039860),(728,140203236565190),(730,3837359664329499680776),(731,3959857188),(736,262463237633904823839481896966),(737,53332421566486),(739,551278538056528997677131735270465764425760),(740,112712559730845),(741,1130533264211607716),(744,2150158270771006118245676999958572),(748,35738289086496),(749,32039670517597262464794668),(750,1108012517295775942),(751,38387896246746154290192452),(754,68916630976875148755574836),(756,9445881518900643741918),(759,1153061708313116862),(760,14362280022),(762,116561118240832),(765,38386567995586860485615637),(766,55529364168754),(769,1751936540138848260),(770,1153061707440439407),(771,1769950938648330244),(772,1787965337157812228),(773,123157584019520),(774,1751958533056086060),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,117108324327476),(779,105015575634054),(780,140202632241309),(781,69823350890549),(782,127005875388591),(783,3318029),(786,3252501),(788,3318037),(789,3350805),(791,864785696992362549),(792,2150150839201171146859929835552772),(793,1153061709118496958),(794,3350807),(795,14698127500),(797,544992183452041224),(798,3837359656632313847816),(802,3318049),(803,3350817),(805,8560329707622524969126),(806,9408636703796895031348),(808,572014332582895624),(809,2474706541639984282934696663859250),(811,77380661294670157846200375),(813,13960077457),(814,1769972931565568044),(815,9150512905448880054392),(816,1783483730447679532),(817,9150598488138068394000),(818,1819512527466643500),(819,1842030525603495980),(820,32038895664264827462058000),(821,7084346947759907110965),(822,1004359347591618633),(823,14499618272979467206722),(824,102266460979345),(825,1099008066954502308),(827,923343487264497717),(828,311994440469399473598249353220),(829,1148540514217820232),(830,3557179437),(831,9408879935005714210835),(832,544991083470569508),(833,104463940591751),(834,4685932398172464144437),(835,3252549),(836,3318085),(839,172883549220882921580418994889439752601644),(841,14942340130748496445506),(842,14647120165776485146642),(843,14610298737421724516418),(845,126459139006569),(846,60480052568119),(847,14905541226988338339893),(848,7896161326732369723446),(849,4058752127208505663561),(850,140202833731774),(851,1153061705090981983),(852,140203236507841),(853,262472305868963647901279993884),(855,9408947485158948487325),(856,1842001935952134150),(858,57177826041861),(869,38085074311363111413973031),(871,117656200593472),(876,123616576058098727105331217),(879,887266307572621385),(883,8191178622027722629265),(891,9408776315385343516724),(895,66527232188501),(898,122060489080989),(899,468429891147628597),(907,1013422079700615325),(910,55529028624404),(912,8781663611061588770958),(913,125357748330601),(914,9445881510652762488994),(915,2150098844208105591415719610859524),(916,477438192128548917),(917,16040058974),(918,4685936918815998287927),(919,117110202761270),(921,56631627276341),(922,77077544427636639535734946),(923,123151745204276),(924,468429891751673909),(925,69823350824992),(930,454892702778163205),(932,108862792409223),(934,1099005318041018564),(935,113812205600913),(940,1117012568181407864),(948,876598),(961,12885778485),(964,112710479200401),(965,9445804950009323200717),(976,144296838723723621971026709771024144056324),(983,105015105691788),(984,9408884439714182652111),(989,1026935627428962436),(990,91820294733872),(991,302090316577803481804960055340),(993,1116972980930379896),(995,463926292795433015),(1002,105557411676212),(1010,32989308690452),(1017,468414497783316497),(1023,10773389486384832880644),(1026,4058752127206357917734),(1027,125351507066933),(1028,436896997912944672),(1032,1031444175731146949),(1036,15235457093),(1038,7248289851),(1040,463922444504809545),(1041,8523595838),(1042,51682885672982),(1043,13503588675189469765710),(1044,55531914469381),(1045,463922444504735766),(1046,113260906021007),(1047,67624126308374),(1049,51682885394454),(1050,34088551882774),(1051,495453140528439366),(1052,8053751880),(1053,136352931709012),(1054,8053850184),(1055,136354542321736),(1058,3099179116718851145732),(1059,9408879935014238273736),(1060,30240126771220),(1061,6443139144),(1062,15100182600),(1063,6443155528),(1064,3837377677628094578708),(1065,105558754000960),(1068,25389656068923176257732614),(1070,100061195862070),(1071,572024229194113079),(1072,28412966872730374338822148),(1073,572024229798330447),(1074,30240126828564),(1075,262470492037476332793191841836),(1076,69822679785519),(1079,1062976521022120100),(1080,9076838540037728813191),(1081,4058752127208774099017),(1082,55529364168724),(1083,32989040254996),(1084,136903425425460),(1085,136903425425462),(1086,571992890495352870),(1087,76775054650748760147484817),(1088,9371954913422083604622),(1090,74357940935341591244529842),(1091,9408870925062982385760),(1092,572010484829143110),(1095,604184865318429929676785188902),(1096,114358941220999),(1097,436900845800923153),(1098,122406174444905658178486278),(1099,55529364185141),(1100,56628540252182),(1102,468412296947892229),(1103,1148544912062988454),(1104,32989040255012),(1105,9150611947249702707250),(1107,572010484829167686),(1108,34088551882790),(1110,9371945894127059976334),(1111,2576128490155799620174094440783916),(1112,468429890140897318),(1113,572024229798355023),(1114,54431530385428),(1115,4501284810151336271898),(1116,572010484829003831),(1117,468430991934496847),(1118,8707800064226497896581),(1119,1148555905367113890),(1120,35737685065760),(1122,454903698095915016),(1123,463922444504735799),(1125,454903698095996936),(1126,5192928265382676990855906528378902),(1127,311992929976338370547801489474),(1128,486445941139210300),(1129,135806062338244),(1130,572013783632502857),(1131,140202431127709),(1132,936843840786145422),(1133,69825297104947),(1134,633902377916810261919564226722),(1136,1148553160883396798),(1139,30240126844950),(1141,8560320698775009263749),(1143,12617752723),(1145,115460667580563),(1146,1148553160883421371),(1147,14698381469),(1149,15053020592441974685762),(1150,122057536102542),(1151,463926292795432998),(1153,33249297426088228964261943),(1154,1002762867102570803308039127044),(1155,103365704130705),(1157,4095636594410358423596),(1159,314470321470415540720478142508),(1160,1148544913472233662),(1163,9076870067985174544455),(1164,109963444289600),(1165,572010483352526865),(1166,12617998493),(1167,126457259958377),(1168,463918595878494230),(1169,1040435979809603719),(1170,1153061709118496990),(1173,468418346611146769),(1174,4058752127208035786790),(1175,15053020599039044452418),(1176,123706870472844),(1177,103365167259781),(1178,47832447107091),(1182,8523726910),(1183,77380661402821425928437922),(1184,12281798720),(1185,29139474325533),(1187,122058542555271),(1189,47832447205383),(1191,1153061705292939440),(1192,792728652710289550),(1196,5151984607508616071993987365961800),(1197,69827176046639),(1198,140200686092464),(1199,90716688924680),(1200,486445941138825221),(1201,544996034964373574),(1204,35737685041172),(1207,4685932398172464201781),(1208,468430992672219143),(1209,802216581217963559589350285382),(1210,1182081069604079713180101155827970467391127618),(1213,3837377684772437008389),(1215,57181383270436),(1216,968378385771675814),(1217,8486529200182671515712),(1218,2150175606767148711559750597574688),(1219,69825297129531),(1221,631423777164660360175984369734),(1224,1148544913740849353),(1226,572024229395554336),(1227,69823350923296),(1232,609138438975003871660595593416),(1233,14315123789751604518916),(1234,1148555359436914878),(1235,572024229395554366),(1236,67074571878445),(1237,6107619398),(1243,4990062091780815524022745003753480),(1244,1819512527936503857),(1245,69825297080375),(1246,103910358917137),(1248,66527634972710),(1249,38085074311363111413989420),(1250,1148544913472413897),(1251,468400752075808773),(1252,35738087776288),(1256,262463237744594294381683556356),(1257,631425288912419899384035377314),(1258,56631627472951),(1260,116561185243190),(1261,105011884048467),(1262,13892722828),(1263,69825297129527),(1264,887266306096152584),(1265,4362444832),(1266,122408425186410819356295234),(1267,140203236565127),(1269,436900846203641888),(1270,34088820334630),(1272,1004420928631717972),(1274,7896071221203576725568),(1275,120409140994188),(1276,981897982155816976),(1277,35737819324452),(1278,8523726942),(1280,112712559599761),(1285,468430992672694351),(1291,67077457584181),(1294,999912377309855878),(1298,140752589668557),(1299,936845491127427217),(1301,3837386689776091471910),(1307,56628540227606),(1308,20272877106370138091793196425368715270),(1312,1153061707239112879),(1315,9408884439714182586569),(1316,123708951216303),(1318,2576128491667288936085707345477676),(1321,549493036112338997),(1326,1148544913942175945),(1327,1130538761300140230),(1328,77078097870495646521802942),(1329,1153061708313141438),(1330,14295171158),(1333,46732935602205),(1337,69826371133527),(1338,35737685082148),(1341,112711754293393),(1343,16710811732),(1345,262463237744553761983627837444),(1348,1008926177124515936),(1351,3837359664329499680836),(1352,55528894382100),(1353,3837386685926861160503),(1363,69825498636350),(1368,9076870068535266394247),(1371,9076838537839242788999),(1373,468430989786742792),(1374,56629010030645),(1379,468429890946179080),(1382,468429893161099269),(1388,105007722962992),(1391,262474420603564631530274086916),(1394,4685941425713019625527),(1397,468430990793490487),(1401,25994340339658275512434692),(1403,7248240693),(1406,982955826473932655269106728983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe407e81010d55 0x1b0c1b183671372 0xc6c46a82fb0d26 0x1eb4194800f0b76) (w 0x212c252877b0ffa 0x40609f8801001e 0x1743e643638c16 0x82c215860f02d2)) (q (w 0x52c55e89350d3e 0x8f41b1877b028a 0x3c3ee81010f26 0x4fc40087fd0f5a) (w 0x40609f880109fa 0x82e258818b0509 0xd8e2ce830f08f5 0x25641b3c4690561))) (q (q (w 0x113428385290e1e 0x1f7400783dd08c6 0x175c39e820b06c6 0xdec29582ef051e) (w 0x18742dd826f142e 0x3e411c879312de 0x1fec09f88010f5a 0x62c1b3420b8202)) (q (w 0xa14294870f12b2 0xf74231844d0a0e 0xa3c2eb873d001e 0x285c1bd82ef12de) (w 0x8e43c985bb04de 0x200408087ad01f2 0x9640574363827e 0xd8c3ee859d07da)))) (q (q (q (w 0x12c4257820b0046 0xa2c49185af0bae 0x8e43c9861d12de 0x4043fd87ad01f2) (w 0x293404a818c815f 0x140c09282f9001e 0x16ec1378a1706f6 0x7bc33e8284812b)) (q (w 0xdec04a87f9015e 0x25bc50b828f05de 0x3e411c879304de 0x20042dd87fd0f5a) (w 0x28e204ac101027e 0x26ec14b826909b2 0x1dea057c1f10b76 0x4fc40080950056))) (q (q (w 0x82e3ee842b0f9a 0x5aa12cc29304f9 0x141c02f81db0826 0x14241e2845286c7) (w 0x6bc4564367895e 0x2a24041890b06d7 0x23dc1b186ef1402 0x97c13a82650e1e)) (q (w 0x26a4234847704b2 0x1e4c149885f0a4a 0x10ac3e6820b047a 0x175c3fe87ad0fba) (w 0x2543bd81010b76 0x1c3a105c13f1002 0x62412f8275123a 0x199c0d581af05de))))) (q (q (q (q (w 0x194c1af81ef03ee 0xa4c42f89a908ea 0x1cf43d6823d0f26 0x1fec25784b10ffa) (w 0x13cc2dd845f0202 0x82c1ee8529001e 0x4fc40080950ef6 0x294c05781128357)) (q (w 0x6ac0bf80bd00c2 0x12c410583dd0a52 0x4042dd87fd0f5a 0x2182030c0950ef6) (w 0x4944b0897f149a 0x140c119827b0e3a 0x5fc3fe85bb017a 0x1dec03087f90f5a))) (q (q (w 0x2be09f8801012a 0x16ec2968a4d0495 0x2ba089c6670da6 0x1ff408985db1296) (w 0x7c40bf80610ff2 0x4043d685bb017a 0x25ea057c0950ef6 0x61c28187450256)) (q (w 0x11dc25c85730822 0x1ff433080af0a52 0x7c40bf80610ff2 0x1dec3d685bb017a) (w 0x2be09f8801012a 0x11dc26c80471471 0x2bc4dd829704d2 0x16ec3fe87ad03e2)))) (q (q (q (w 0xb92057c0950ef6 0x14940bb881d0a5a 0xbbc48540bd8b76 0xa4c2dd89a90a4a) (w 0x16ec4d4890a8227 0x21c544412b88ee 0x62403980770046 0x3bc07680d501a6)) (q (w 0x22b40bbc73d11de 0x9d4387812b035e 0x11dc05e811304be 0x217c292846908ea) (w 0x2bc11e87930526 0x2543bd80610ff2 0x1eb42eb85bb0202 0x1f7437f87f880c3))) (q (q (w 0x7bc10f82190b3e 0x4fc400813d0456 0x4f434087f8812b 0xcec08e8131039e) (w 0x200c39e8291012a 0x4fc40081af00c2 0x2be0e782ca812b 0xa4404a870f04ea)) (q (w 0x1cda04ac0f90ef6 0xa4405740bd8442 0x25412f80bd0ef6 0x2be14882c6812b) (w 0x110452388e11511 0x1fec3e684af0a8e 0x141c08e87f9017b 0x594279850309fa)))))) (q (q (q (q (q (w 0x141c05e410182d6 0xa6c40840bd89fa 0x44e2ce84cb098e 0x12a425784dd0ff5) (w 0x17c37785610226 0x3c3ee842b0f9a 0x200c09f8801017a 0x191c17e40bd80c2)) (q (w 0x14c435e86c50c06 0x250c2b881f5004e 0x2f408e82150436 0x40446087ad0ff2) (w 0x1e4c13782cb0516 0x4fc40080611006 0x4ae28188b0817b 0x1f3449685090ff5))) (q (q (w 0x13cc00787dd0856 0x6ec09587f9017a 0x16ac0e782cb036e 0x25413780af0ef6) (w 0x200c09f88010f26 0x200a04ac16f00c2 0x254057c0610326 0x1f3427d892c817b)) (q (w 0x1fec09f88010856 0x4ac17f87dc8257 0x6dc09f88010ff6 0x18440181930376) (w 0x22a4267412b812a 0x8f405e87fb0282 0x219204ac12b012a 0xa72019c0330062)))) (q (q (q (w 0x9a400240bd8cba 0x1f92095c86510ee 0xac3e6413184d2 0x1f7411c877b0856) (w 0x1fec11e84fd001e 0xae09f8801015e 0x2be2ac855d0bd5 0x4ec544831d03d9)) (q (w 0x76c387816b11ae 0x141c2d5828900be 0x1fc2ca819a82cb 0x3fc08988470102) (w 0x10ac2d581fd0ac2 0x10040b286ef003a 0x184401802b0f26 0x4fc400842b0f9a))) (q (q (w 0xaec401401d803a 0x1b7c467411380c2 0x12a4295837b0232 0x10dc4c58425142e) (w 0x1fec18d882108d2 0x1ff43d6801d0a12 0x200c2d5802b0f26 0x10ac3e6850700c2)) (q (w 0x211200ec13f1002 0x75408586b51286 0x16dc0fa837b050a 0x47412b8a7506ca) (w 0x1f342838113003a 0x1e4c04a84b10856 0xac0e987dd1002 0x14bc541401d827e))))) (q (q (q (q (w 0x95c2db81f505ee 0x17f438382131096 0x1ff43d68503024a 0xac3c9826f012a) (w 0x1fe2085c13f1002 0x25ca00ec10b003a 0x1fec48f8a0b0642 0x21bc34986890f9a)) (q (w 0x14ac1bd86c30856 0x285c298811d0ff2 0xf8c53a867d0bfa 0x742bb856f0ae6) (w 0x9bc3fe87ad0fba 0x4fc400802b0f26 0x47c10887be803b 0x62c45f803a8217))) (q (q (w 0x16dc3bd8285029e 0x1cf42e6810b13f6 0x270c165410b8ff6 0x207408f8163000a) (w 0x102c234810b06ca 0xf042d8831508be 0x13f43fc87fb0a8e 0x3c1ee80b30a06)) (q (w 0x200c3fe826f003a 0xac3c9809500c2 0x238200ec13f1002 0x5542718a890386) (w 0x3e425789e709ee 0x167c2d385470782 0x141c3fc87fb0f9a 0x184401850309fa)))) (q (q (q (w 0x189a085c13f1002 0xd4c009c0c30026 0x1dec089c93508c2 0x1eb41e080f90276) (w 0x10ac3e680611006 0x74085800f0fba 0x44a08cc13f1002 0x4643fd8737028a)) (q (w 0x1f743d6842b0f9a 0x4fc400810b001e 0x118433c4113803a 0x51434e89d5126a) (w 0x1843d6839d0e6e 0x42c09f8801012a 0x46608987f9003a 0x14dc1188ac70445))) (q (q (w 0x188c3148603018e 0x245a061c9350186 0x11a4207828b080a 0xb5c1f280c509b2) (w 0x30c09d81430026 0xd0c3e640138b4e 0x13c427483150a22 0x9c09d84bf0952)) (q (w 0x9e09384610062 0x151c01380130e6d 0x1fe408c87fb0b4e 0x74085800f0226) (w 0x18440187fd0f5a 0x4fc400802b0f26 0x2744414884a8027 0x8bc11682f9051a))))))) (q (q (q (q (q (q (w 0x15dc2b7857307ca 0xac3c987fd0f5a 0x7609f8801001e 0x15d411188290c1d) (w 0xd4c49a822f0462 0x13c417c87cd0276 0x1eb42c685b908f2 0x169c01587930ffa)) (q (w 0x30e03088030a8e 0x274444f88290f99 0x15d40fb813b05f2 0x13641168231105e) (w 0x11a406189a50516 0x74207840d062a 0x18440187fd0f5a 0x1cdc085802b0f26))) (q (q (w 0x17425489b6803b 0x169c425882905ee 0x17442540c38a8e 0x49c061813b02d2) (w 0x23c130822a8187 0x27b2089c1670242 0x4660ea89b90446 0x5ac089805f00f9)) (q (w 0x183c3fe884b0232 0x1eb430386210c12 0x99413989d080fb 0x16fc06f824e8227) (w 0xb2c0ed89b90212 0x8a41138113059a 0x1b4c31f854100fa 0x30c30986030c1e)))) (q (q (q (w 0x1fec00e80c5018e 0x18440187fd0f5a 0x3c0158793012a 0x1cdc09f88010216) (w 0x743e3884a803b 0x4fc400810b001e 0x194205401d8e6e 0x119434b8301062e)) (q (w 0xb442b785bd0212 0x4b43ff82730baa 0x46421d816700be 0x1824345863f0c92) (w 0x1eb430986030c1e 0x10ac3e683530ffa 0x200449a800f0fba 0x1960158793027e))) (q (q (w 0xc5418d85b10ff5 0x4ec4af84ca80fb 0x30e1e084af0a12 0x1fec0a2889d00c9) (w 0xa1c1a182ed0186 0x10ac3e6807d0e6e 0x2004085800f0fba 0x200c00e87f9027e)) (q (w 0x514443407d80c2 0x17403280df8276 0x1fe421587cd00fa 0x3c3ee8737003a) (w 0x200c09f88010216 0xdec142401d80c2 0x25a423f8131024a 0x4c00e826f0436))))) (q (q (q (q (w 0x4e0158793012a 0x20dc4fe81810705 0x16ec255890f0bc2 0x14bc09484bc803b) (w 0x1e4c0ba87fa8057 0x15433440659006 0x2c44e888b102d2 0x91413b82670b82)) (q (w 0x2d444b81251522 0x1cf42d1405583e2 0x29ac20d87dc80fb 0x133c11e807d0e1e) (w 0x195c23488c680fb 0x51440240958636 0x17c0ed863a816b 0x42e2bd85e88213))) (q (q (w 0x274a090c5090f15 0x151c2cd81298342 0x4cc18685ca825b 0x6c011413f8a72) (w 0x1e3a00bc01f002e 0x4c3f5401b93ea 0x1ddc0078778803f 0x58e53d80188287)) (q (w 0x5961cc84e10031 0x17dc35285270031 0xa2c302890282d3 0x4c4142847e82df) (w 0x13842b0801882eb 0x64e23183da8303 0xf2c00c419b8b66 0x24942c6812d0f62)))) (q (q (q (w 0x68623e85f70902 0x2fc28781a30c45 0x297c2f641ab805e 0x2af432b828b062a) (w 0xebc39341b78b52 0x59c08e825c83fb 0x70e09d81c30312 0x87a105c933043d)) (q (w 0x80444242118b02 0x7c412285c08403 0x252c422812a844f 0x354074424f83e2) (w 0x271c0b54261891e 0x9de1148afc84cf 0x2e2144c9470045 0x165c2f9835b0a9e))) (q (q (w 0x32205cc5a90b1e 0x29e05c80a70842 0x2e63e68a5d0ff1 0x13f428385030ff6) (w 0x22fc09f80228193 0x26944f38509021a 0x29e24980a6821b 0xc743fc813b1161)) (q (w 0x34405389a5021a 0x5c07f80fb02ca 0x124c231870f0516 0x1f32086c4550ef6) (w 0x13f428387fb138a 0x7c22a8493021a 0x13dc00c410d88aa 0xa6e22a8736827f)))))) (q (q (q (q (q (w 0x8e43cb410d821a 0xb1e11e876e853b 0x268a17ec23d0f29 0x29ec0c042ff8346) (w 0x28c117430d8c9a 0x7943fd431783f2 0x15b42f989a50a76 0x117c14241e58b72)) (q (w 0xa417f43218baa 0x14c406f810102ce 0x68c35e828b0ff2 0xd641c541018ffa) (w 0x10144c887cd05e6 0x118c4ea87fb0a8e 0x88400382d10bb6 0x68c31f8291051a))) (q (q (w 0x124c0f281010ffa 0x43414584550b52 0xe2c0ae831685a3 0xbcc26b83e107fa) (w 0x10144c887cd011e 0x1ff44ea87fb0a8e 0x16a424981e50202 0xb4408684550516)) (q (w 0xa3411080070bb6 0x11543f587fd0522 0x1ad445a408f821a 0x4040478439159a) (w 0x124c2d4828b03ca 0x32422a810d0fd6 0x115400984550fd6 0x65406f8166811f)))) (q (q (q (w 0x79417c85d50ff2 0x3c3f585a90926 0x297400f40c984e6 0x1fec080c7cd0ff2) (w 0x57627e85070a06 0x1f43c980c9011d 0x11540ae800f0fd6 0x62047c28b021a)) (q (w 0x17b42e280c9944a 0x1a942fb84810b52 0x5a2086c08f0516 0x17dc1458489144a) (w 0x4343bc85ab011e 0x4a2086c08f001a 0x151c31983b50a22 0xb52094c3d10bee))) (q (q (w 0x6560068169883e 0xa43d0836d05fd 0x1a740b380450aea 0x18ec0a2865709ba) (w 0x298c29d854707e6 0xa2c20f87f10912 0x65411080070bee 0x116047800d021a)) (q (w 0x15f42c685c5027d 0x6842f6869b123e 0x17dc00b85a90902 0x1f2a086c4f30d4a) (w 0x141c08683f30252 0x24fa086c01709fa 0x4a62fb85a90902 0x1140c585f70565))))) (q (q (q (q (w 0xa2c047800d021a 0xcec0cd413f802e 0xfcc0a28167023e 0x1a8424480a50e4a) (w 0x1140c58129027e 0x126400685f7021a 0x11600b828b011e 0x1dec1a6830d0dc1)) (q (w 0x9bc13a80f90e02 0x23e02280170596 0x23c052c4550f25 0x23c22a807c811f) (w 0x14ec18a8a60811f 0x4a62d480b515d6 0x59c26b80df0ff1 0x4fe08e821e81bf))) (q (q (w 0x16444c887cd01be 0x151c4d284050afa 0x97c22a81290ff6 0x23c02282cb04de) (w 0x115403240df8926 0x23c06f85d70252 0x1f43c9408f808a 0x23e249808e81bf)) (q (w 0x5f6054817d0449 0x1c043bd834d0dc2 0xb2c137827501f2 0xaec3b7419b802e) (w 0x1140cd85d7053e 0x279c30b419b811e 0x47410842b38782 0x8ac0b3831503de)))) (q (q (q (w 0xec2108c14515d6 0x8c00c83b30666 0x1dc03980d51256 0x3bc07681770dde) (w 0x1f3417983f1044a 0x5c05482bd138a 0x1fec15987f90a8e 0x9bc13a870f0422)) (q (w 0x1142d482cb04be 0x1154047819b0442 0x115406f408f8926 0x602047c08f01bf) (w 0x5de3268a7b02fa 0x40c376870d04de 0x1fac16782cb069a 0x11400b808f05aa))) (q (q (w 0x7c433e408f801e 0x66e20f808e82fb 0x127c0cd80f90d41 0xb460478499008a) (w 0x14ec2a380b507e5 0x59c0f7813e85ab 0xfa209fc1450456 0x4fc1f9847d0236)) (q (w 0x127c2fb8a250216 0x66c16a82cb04be 0x1224022808f05a2 0x1160478195011e) (w 0x23e27e84550ff5 0x572085c2b30ef9 0x576022813f88aa 0x43427e82bb0efd)))))))) (q (q (q (q (q (q (q (w 0x6560ae8045001a 0x42c3e583d111b9 0x5c0ca85470342 0x17dc281850709e6) (w 0x574022800d021a 0xfcc20e891e8217 0x6560ae804509fa 0x6540d082b30fd9)) (q (w 0x34086810b0442 0x114279850302ba 0x29c07f4045802e 0xc641a140a78926) (w 0x16dc1bd834102c2 0x440ea881d0736 0x15b411f410b889a 0x42c330832103fa))) (q (q (w 0x22c00881d5039e 0x117c0ba410b84de 0x57621087cc821b 0x12c422a87fb0216) (w 0x37c14d80450ed2 0x6561fd821a8217 0x1fe413782a7024a 0x42c22a877b01f2)) (q (w 0x11543f540df81be 0x23e047800f01be 0xb0c190849303c9 0x7542d4828b051a) (w 0x7dc2ed40df8f26 0x2d4575822b0726 0x1ff4110800701be 0x1e4c0ea81cb028a)))) (q (q (q (w 0x27542268692816b 0x1e4c08c80b508be 0x1fec3f5807d028a 0x11400784550ffa) (w 0x4fc0478221000e 0x1c7416181c8811f 0x15c2cc40b5912e 0x2cc1fd834302c2)) (q (w 0xc54137808b021a 0x12c42d880f90172 0x7540e787fd0f5a 0x22e26885d700ca) (w 0x9bc09281950e0d 0x22c3fc80f90173 0x13442eb8065008a 0x3c22a87eb011e))) (q (q (w 0x2d406f80968117 0x73c03e89fb04de 0x13442eb8065008a 0x1dec00787eb011e) (w 0x269203ec4550116 0x14cc00c85c50916 0x151c19782b30692 0x4641c58692816b)) (q (w 0x37e179815b02c2 0x15c18b83df045d 0x9c004838b02be 0x135c25f88510aea) (w 0x3c26882f301be 0x113422f87fd0f5a 0x151c2d3815d08c6 0x13442eb8065008a))))) (q (q (q (q (w 0x1f405a87f90ef6 0x23c00787eb0116 0x1154080400988aa 0x23c00485070a06) (w 0x198a013c41f0013 0x1140ed85b30abe 0x340b480270012 0xaec05340098012)) (q (w 0x29ea013c0090eee 0x42437580458ce2 0x18640b284210f92 0x19600480170516) (w 0x18442d081190421 0x1240fc80cb057a 0x22a457582310456 0x1f8c00b80650252))) (q (q (w 0x110c0a285a90802 0x242eb89f10012 0x243f087dd004e 0xf3c33880a0804f) (w 0x60430c86e700ee 0x9bc12d86eb00cb 0x243ee8443002e 0x1ddc03ec0f90576)) (q (w 0x814022408b8012 0x274448815906b6 0x1bac00c83cf00de 0x9bc12d848f092a) (w 0x1ddc0458443002e 0x1ddc07c80090fba 0x6ac1b640458012 0x18ea045c9fb02fa)))) (q (q (q (w 0xa2437581db00b2 0x9601280fb01a2 0x289a02cc11909d9 0xb3c37581cd07aa) (w 0xa2c05483f5069a 0x278c02c860f004a 0x24d43d287e3002e 0x96004814b028a)) (q (w 0x2542047c37f02c5 0x23c14480a901e2 0x193412080e904c2 0x22c01281050dd6) (w 0x1f8c00b844301ba 0x1143f08145126a 0x2401387db0fba 0x112445d8692804b))) (q (q (w 0x5144f184a300b2 0x41437b86ea80b3 0x110c22e808b00b2 0x643e483710792) (w 0x11a42478495118e 0x1140a28935004a 0x5c3f080270fb6 0x243ee87a50fc6)) (q (w 0x9e092818c804b 0x1102022c3390869 0x9c3ef83c10f7a 0xdc43ed80450f92) (w 0x1140e68a7a808b 0x1bac24982bb0302 0x110c2d9826f04b6 0x1ddc03e87dd004a)))))) (q (q (q (q (q (w 0x243bb80f90012 0x1af42dc8530808b 0x25c14581a3134a 0x27ec137817d024a) (w 0x9400487e30926 0x19fc3184059808a 0x5f409281230fbe 0x1643ed89fb04de)) (q (w 0x11401280090fc6 0x2041ec86ea80b3 0xccc011826b117e 0x3fc2c78415062a) (w 0x1f2400b87dd134a 0x169c1f88009138a 0xd3411286ea80fb 0x110c03e828b057a))) (q (q (w 0x5c02c80250fb6 0x1f6c4f880090fba 0xeda012c0090bae 0x9dc2e1869308de) (w 0x99414882230cc2 0x76c12d834d08b2 0x1baa03ec10513c6 0x94221807d02ee)) (q (w 0x1e943f1801700b2 0x9602280090fba 0x92022c55f0dd5 0x1ddc012848902f2) (w 0x107c01240598012 0xc6c21787c88103 0x122432b80810fb6 0x16401285f70012)))) (q (q (q (w 0x49c089816a8103 0x76c3f9805f0596 0x1f8c21787c9008a 0x17dc531828b0f4a) (w 0x1f7c20f87db09b2 0x151c531828b0566 0x16411080810fc2 0x9601285f70012)) (q (w 0x110c15d86770301 0x9bc12d86eb0582 0x24a022c00901f2 0x6fc47080190792) (w 0x13cc02282b302aa 0x279c1e085470b4e 0x140c3ef85b10656 0x13f43f085070f92))) (q (q (w 0x62022c009004a 0x151c2fb847d0242 0x16402287dc80b3 0x1f243ef85b10656) (w 0x13f428385030fc2 0x1e3a012c009004a 0x11600480250472 0x6da040c305026d)) (q (w 0x13f42fc823d13e2 0x24012878f0bae 0x47417081888117 0x15ec2c3822701b6) (w 0x149c3858a4101f6 0x153400c84e1091e 0xa2c3ef83070a2a 0x5c11e8abd0e52))))) (q (q (q (q (w 0x1e3c2fc87a50fc6 0x51427e8009004a 0x1f6c04a814b0f92 0x13f402287770116) (w 0x943c785f90fc2 0x1aa43c740458012 0x1142498009004a 0x225c39a87de8117)) (q (w 0x253c00c825f09de 0x5c15285f90a9a 0xabc22b85c5047a 0x151c012878f0bf2) (w 0x1ddc004808b008a 0x943c782390012 0x1a244b940098012 0x11620d8008804b))) (q (q (w 0x22e0b9834115ed 0x1c8a047c62b0d15 0x62049c91f041e 0x14943b44095878a) (w 0x1b8a04bc5210a3a 0x15b44b1409d8472 0x29e459853d0632 0x74a05ac2390e05)) (q (w 0x34c12a40db8582 0x9bc43a853081bb 0x1fa414a86670d8a 0x25a422a87e3008a) (w 0x236c24e85d881bf 0xda42b881f301be 0x37e02284550fd2 0x3a633e85fd0509)))) (q (q (q (w 0x64423082a10509 0x7bc0fa89810276 0x9bc145828f01d2 0x208a078c5bb142e) (w 0x116417780f10a16 0x1f8c00880df04de 0x11422a87e90f92 0x3c64ec878e81bf)) (q (w 0xd0434483010bbd 0x16dc2fe86c30246 0x7cc57b82690a2e 0x112422c85bb02e6) (w 0x1ddc06f80f081f7 0x6d448540df88aa 0x1f9c2008a6481e3 0x20615680808203))) (q (q (w 0x100422a8a7f0201 0xc0c04084408203 0x46c2fb80c88103 0x108c20f88008193) (w 0x11543f041018202 0x42e22a87e88213 0x43629983cf0aa5 0x34447780e701d5)) (q (w 0xeb41d040d1802e 0x44e53287e681cf 0x46613482790cc1 0xa8a08dc0170311) (w 0x5c45f4121802e 0x4de00b85a08253 0xa9209fc01709dd 0x5c326414b802e))))))) (q (q (q (q (q (q (w 0x57600b81a882b7 0x1aba01dc0170075 0x5c0de415f802e 0x58e00b833a82c3) (w 0xc9a0b2c0170561 0x5c3734169802e 0x2a600b80a882e7 0x274a0bbc0170339)) (q (w 0x5c3384189802e 0x65600b81e0831b 0x13206bc01701ad 0x5c256404d802e) (w 0x67600b86f68337 0x4b20d0c0170611 0x5c0e1412d802e 0x5e00b80648347))) (q (q (w 0x27da032c8971015 0xaec00b41a980da 0x5040d8816a8357 0xee094803a8363) (w 0x1de03b8539070d 0x6d61e28083013d 0x6de1b083c3094d 0x6f62ff8a250799)) (q (w 0x29220dfc4630fcd 0xea402741c3856e 0x20c03d41c99102 0x8e444c878480f7) (w 0xb4c48341cb9026 0x11c4354881e83c3 0x19f448541e588d2 0xa5c2ab84110726)))) (q (q (q (w 0x7ce0f888230532 0x7cc40f837d1145 0x7c451b881303ca 0x4043fa82390f0a) (w 0x81627f8a2a83fb 0x4043fa81e50395 0x4fc1a58910841f 0x13440f9881f055e)) (q (w 0x1fd411c81cb0f0a 0x1e7410781fd0202 0x72e4638812827f 0xd1420382e30af1) (w 0x17c44b85bb03e2 0x29ca0f9c3bd0892 0xe242f1829905ca 0x4043fa84710f82))) (q (q (w 0x234c0e341fd8b76 0x20420e3c59d061e 0x16740e381a700f2 0x202c0fe8079895e) (w 0x11640f984f30a0a 0x117438c8449011a 0x231c40984550fce 0x1e143eb881f08e2)) (q (w 0x23608087f50472 0x204403f80d501ed 0x7f40e381a70046 0x207c22a87e70b3a) (w 0x142425787850202 0x78409040f79026 0x1e1407b8064834f 0x117438c80d1034e))))) (q (q (q (q (w 0x23437c844908b2 0x1e143eb881f0e5a 0x23608087f50472 0x204c29d84ff0551) (w 0x11a40f284090bde 0x4043fa82af0bf2 0x4041be806481a3 0x1e1404680d10396)) (q (w 0x4043fa87d70472 0x20ea032c79d027e 0x196032808d88aa 0x3144dd80050429) (w 0x1d40d0400583e2 0xe2424b865f0eb2 0x205c3e0828b115e 0x116441180ef103e))) (q (q (w 0x23dc13c84710892 0x126412f827b0e32 0x1e1408087f5103e 0x346032879d0472) (w 0x219c2f981af0251 0x3de2d383890aa2 0xabc0cd82b902bd 0x52c0e5413f88d2)) (q (w 0x8e43c2813f12ba 0x1f5c068827b0e32 0x97c3ce81010fea 0x11543f3406580ca) (w 0x196046806481a3 0x192046c19512b9 0x4043fa881f1172 0x112c4048270827f)))) (q (q (q (w 0x52e136810308b6 0x52a0a9c1530e91 0x1f5c40f88170f82 0x52e03281010fea) (w 0xc540e489db0815 0x29ec0da875882bf 0x19c0cdc6370cd6 0x1c6410381530046)) (q (w 0x4fc3c2815f0df2 0x11c40a587d71126 0x126440f80650582 0x54e06881010fea) (w 0x66a0afc2b703c5 0x7020cdc0650582 0x1f0c0b0811b00fe 0x57c0cd806700da))) (q (q (w 0xc6c45387e7040e 0x224c37c81531026 0x4fc3c2881f08e2 0x126408087f50fae) (w 0x4fe0a5871900ca 0x4fc22a83391071 0x1c603880a0827f 0x66a06dc0db00c9)) (q (w 0x96c37c818100de 0x1c6406d826f0576 0x196032813f08ba 0x1de45e80770341) (w 0x200206dc0d502b9 0x1d6209fc0650852 0x179a06dc33d01b6 0xf2c29985670a76)))))) (q (q (q (q (q (w 0x228c0a5c0651002 0x289423485bb052e 0x205c25a879d0bfe 0x200408087f50f82) (w 0x5aa0a9c1f100ca 0x52c2b5822909e6 0x19440083cb0a66 0x52c465880a8297)) (q (w 0x17c2dd815303ae 0x28942348825030e 0x205c25a879d0bfe 0x1fd41ee82f50f82) (w 0x52e03288010202 0x97c17580f505b1 0x65406d8a250296 0x17fc2318719036e))) (q (q (w 0x4043fa84b50f3a 0x19440087c1102e 0x36c0f586f881eb 0x1c642ff81b701ea) (w 0x1e74032880108c6 0x205c08087f5096a 0x1e143eb881f0f82 0x6f206dc13f0fce)) (q (w 0x1c6424482af0a9a 0x200409f87e708c6 0x2aea06dc0db00ca 0x76c40980f589fe) (w 0x32437c847d00be 0x74a064c4890abe 0x10a40df40db81b6 0x52e38c80651002)))) (q (q (q (w 0x1cc09989e10079 0xc6c07f80870046 0x121c0b281fb00be 0x1e74286880b0386) (w 0x194400814b0472 0x13fc09f87e701b6 0x4043fa87d71026 0x1e7413781db03b2)) (q (w 0x1da099c0db0472 0x1d641e5853313c2 0x1f5c27f831b0e0a 0x19440081010fea) (w 0x19b43f340778296 0x4043fa87d7027e 0x17c099807682a7 0x76c2868ad91016))) (q (q (w 0x54c06d82390f3a 0x1f5c27f813f0fce 0x7a449840779026 0xe54099c17300da) (w 0x52c09f87e707ba 0x204c08087f501b6 0x200403b86f90fae 0x5dc077407780ca)) (q (w 0x14d42b28717033e 0x16bc0a585090bba 0x20041e1836101b6 0x59403b854900ca) (w 0x1dc28484af09f2 0x192a09fc0db0296 0xa2c07f804f105a 0x202c284813f0596))))) (q (q (q (q (w 0x17c03b826f1196 0x40437c81db0fae 0x13e06d82390f3a 0x1424257872b1341) (w 0x11a424388cb1016 0x1f5c02f80770b5e 0x1e7408086f903b6 0x207c03288010472)) (q (w 0x2362027c04f01b6 0x1e24317807781e6 0x8e4099833d00de 0x13c1eb814b01b6) (w 0x5e2027c0651002 0x13c06d806f8912 0x2002027c0651002 0x13e0278065085e))) (q (q (w 0x218a032c2430f1d 0x225411140db88ee 0x22a4148817d06ba 0x25d2079c14504de) (w 0x3cc42c41338936 0x314063885881e7 0x13c2168064827f 0x8b42e185d080cb)) (q (w 0x44421687e08297 0x9bc0794153809e 0x576216804e81e7 0x3143f1801101e5) (w 0x7c40328a37018e 0x13c0ae887b02a6 0x19622a81010be2 0x4040328431003d)))) (q (q (q (w 0x2334415404f809e 0x7fc10b40658636 0x1fa422a880281e7 0x1e1a080c04f0012) (w 0xfe20a9c779008a 0x2654125854308da 0x209a0aec5bb08b2 0x57e34a83e706ae)) (q (w 0x59613c852f0465 0x16ec4ad832302d5 0x147453987fc82ef 0x1e7c022879082f3) (w 0x1fac0228802832b 0x1fc4022881a8337 0x9e421380f2833f 0x27944f5869281e7))) (q (q (w 0xb6a0d0c45b0896 0x18f41a384b905e2 0x6820d3c3bd0b76 0x140428c41a18206) (w 0x6d62dd8285149a 0xa5c2db84910459 0x17ec24641b783e2 0x38c1b688a1008e)) (q (w 0x38e13782930966 0xfe2015c4ab0055 0xc6c17d8329077e 0x6f602784fb11aa) (w 0xc6c41582fb0265 0x6fe02784fb001e 0x7062dd824d1111 0x15c31181770c19))))))))) (q (q (q (q (q (q (q (q (w 0x7d40188845017e 0x16dc10a821b0e0e 0x5de0278507024a 0x574083805f034d) (w 0x197433286410d92 0x16dc22e801110d2 0x69e0278507024a 0x3ee027850701f5)) (q (w 0x16d4320805f020d 0x3ec4c2890b0cba 0x130422e847114e6 0x13c283800f0022) (w 0xa3c1bd81b48387 0x71e13e823305de 0x3c26080fb0cc9 0x219a0e5c04f0a0e))) (q (q (w 0x3f4045805f0362 0x6c6027850705f6 0x6c409285b70039 0xca417d86930396) (w 0x13c283800f11aa 0x26ac1dc401d8636 0xc6c027800f12e6 0x11640d8c6670d16)) (q (w 0x72e02785070022 0x4cc24681471455 0x4c42db845908ba 0x13c283800f0022) (w 0x1a9c10241338636 0x22ec0124147925a 0x26ac28b83410d86 0x141c0078af705f6)))) (q (q (q (w 0x3f2012c31b009e 0xac21e81c100be 0x235419482fb003a 0xc6c0278507001e) (w 0x73c1c782ca803b 0x9417d81b08057 0x9618d804f0a0e 0x23fc2fe82f715bd)) (q (w 0x2602012c025088e 0x11543e440fd82c2 0x1f2c02287d88363 0x1c6c022870c83a7) (w 0x76600487e883af 0x1e420f0c459125d 0x3cc0ba403f807e 0x84c1bd802681e7))) (q (q (w 0x5d6137804f0a06 0x140c092897f004d 0x140c05c4027809e 0x4b449240b9809e) (w 0x17dc02c83c3090a 0x854246821680b3 0x854017804a825b 0xd1a017c1f1042e)) (q (w 0x2fa025c3bd00b6 0x40208253011e 0x39435540018146 0x146c1bd847708ea) (w 0x441198823059a 0x13a02dc29304de 0x88406f408f865a 0x13c20d8421011e))))) (q (q (q (q (w 0x28c13787928147 0x26c1478320817f 0x2e4226823306f6 0x1da417780110b76) (w 0x100408087dd0442 0x7bc09d80fc81bf 0x47c0ea821502ce 0x23c05f80df0316)) (q (w 0x107c05187930836 0x10840d8884e8147 0x2fe28384010836 0x782051c04f0146) (w 0x29c07d87e30cce 0x440d8810908aa 0x21a4027817d0842 0xa5c11a85da814f))) (q (q (w 0x1f743fe87fb157a 0x21a420f841b014e 0x402053c17d0022 0x29e053841f0836) (w 0x1dea06fc41f0ef5 0x39620f841b0b06 0xde418040a7814e 0x57c08380030aaa)) (q (w 0x1914364857902ba 0x19740bd868702e2 0x3ec0d386610cca 0x29c26884010022) (w 0x1f8c43481b103e2 0x5f405182c108aa 0x106c085845d0b76 0xe02780450842)))) (q (q (q (w 0x77a07ec41f0fb9 0x44411893d072e 0x17c0f586ee8203 0x57432888fa82bb) (w 0xdc408082970cce 0x5f405184010022 0x1c3c21087cd0ffa 0x114401886908c6)) (q (w 0x6a450e4101809e 0x1c1455b812101ae 0x16b400c83ef01aa 0x135c44b40d7822a) (w 0x35c19787f9024a 0x10843e6870f0202 0x106c00180fd08c6 0x39420f80a3014e))) (q (q (w 0x13c05f80a30472 0x28e214801e8007 0x14a402486b103c1 0x15dc0fa88331112) (w 0x8cc22c828f01d2 0x442608aa708e2 0x95c422404984de 0x86c2bb81f505ee)) (q (w 0x29e09285fd0e0e 0x2fe008865103c1 0x17c08384590b8d 0x19943338645017e) (w 0x2fe22e801101f6 0x2fa06bc1b70261 0x10ac3e5886902fa 0x2fe00187f107ee)))))) (q (q (q (q (q (w 0x7c441a80470259 0xc05f86ce808f 0x12e410440bf8582 0x118411485c30822) (w 0xb5c330812b0c12 0x2a9c238817901ae 0x5f4008886908ba 0x3960f8894b0932)) (q (w 0x23444c825f027d 0x10ac1be87090fa2 0x1f3a07ec3f70006 0x144c07e81018856) (w 0x7344ae851281fb 0x46404c81870d6a 0x225c38e824504be 0x7c400880fd024a))) (q (q (w 0xb0405f80e502fa 0x19a207ec45d07ee 0x4ac01986b50096 0x46404c80c5030e) (w 0x5f40f8801104d2 0x11bc22c808a8097 0x11c01785c3017a 0x5f4008804b027e)) (q (w 0x20240f0404781ca 0x18fc0b5805f020e 0x48c30986030366 0x4f412289351152) (w 0x7c44a58011008e 0x225c122804a808f 0x11a025c1f1024a 0x39407e804b08ba)))) (q (q (q (w 0x11e1fb82c1017e 0x1f4c439837d101d 0x147c40d88070856 0x2fc07280470a3a) (w 0x11e05183f70006 0x19441a383bb0cd1 0xf8c019805d0d6a 0xaac2bc812b049e)) (q (w 0x35c330866702e2 0x6f42dd886903e2 0x23a019c01102fa 0xb7a023c003008e) (w 0x70c0e081910892 0x12e2608011003a 0xb0400f84590e5e 0x11c3bc8781011e))) (q (q (w 0x72a045c4290006 0x6e409985770cfa 0xb9c4108099840a 0x7c3bc87810d46) (w 0xc1be877f0e5e 0x1df4215808b0f0e 0x19f205ec047011e 0x14ec0e588730aea)) (q (w 0x1942f781410266 0x2f4234829f028e 0x1cbc215837d0efe 0x17e43bc87810efa) (w 0x7c047808b0f0e 0xe9a032c003008e 0x9c05ec25f011a 0x1e1c3bc808f07ee))))) (q (q (q (q (w 0x19400180470116 0x2f422e80a6804f 0xfdc00f8065004e 0x1e1c0018779011e) (w 0x9e21480470116 0x7c023c4550fb5 0x1fa2032c003004e 0x7c032800f01ca)) (q (w 0xc01381430012 0x38c01f4065809e 0x2403283550286 0x22e001804f004e) (w 0x2c40cb80e106a1 0xcc424827b044e 0x7c44a58011109a 0x22c007805b0fc6))) (q (q (w 0x126400483550286 0x13c013800300ca 0x92c02e86508067 0x13c00785bb10c2) (w 0x29341788738811f 0x1974364884d011e 0x1ccc38e80550b6e 0x16c3f18033024a)) (q (w 0x5f4045800f1296 0x19424c835510d2 0x50c0f880090022 0x9e0278003004e) (w 0x96a019c2390f21 0x15c422405584de 0x75421e81f50d6a 0x1164079828501d2)))) (q (q (q (w 0x44177823301f6 0x2044086405784de 0xaec2b088d70302 0x12c402b87f700b7) (w 0x1bb421587cb07ee 0x9c001870d00aa 0x4ec1ad87f680ab 0x7d429782a102ee)) (q (w 0x84c2db82f703de 0x1fb409287070bfa 0xfdc21587cb00aa 0xc3f880270022) (w 0xcc001804704de 0xce001801f004e 0x45c0a640558852 0x183c2288659109e))) (q (q (w 0x2ec1fd85750086 0x75421e81910166 0xc8407980e9023e 0x16ec05c82e90442) (w 0x117c177809b051e 0x443ed826f089a 0x126411c87910fe2 0x240198355004e)) (q (w 0xce001804f00aa 0x10e00180a308ba 0xcc02184630fb5 0x37408d40338006) (w 0x20c1e288d902c2 0x23dc50080188087 0x584341802280ab 0x35431b806d00ce))))))) (q (q (q (q (q (q (w 0x15fc0d64057840e 0x19624b881102e6 0x14cc01083810c5d 0x20444fc857f035a) (w 0x16c40ac40218b3a 0xc7404380890752 0x8424a81ed01fe 0x1bc415d88d70b56)) (q (w 0x1bec21586e9014e 0x9bc12d800f0db6 0x884001801f0092 0xcc1608783004e) (w 0x16740324021809e 0x196c021405780ae 0x10e0018057078a 0x75435a8001089d))) (q (q (w 0xac22c802501e6 0x9c110831b037e 0xcc008826f001e 0x236401d4001809e) (w 0xf140a783a50752 0x151c42383c10b62 0x9c02d8042804b 0x5d4080402b8042)) (q (w 0xee0278033001e 0xf3c317807701d5 0xaec0298181002e 0xac01d80a7101a) (w 0x7c024826f001e 0x1e0c01382210006 0x8402780330582 0xaec2b08846802f)))) (q (q (q (w 0x10ac38480010e26 0x5c38d80210962 0x884001801f0092 0xcc1608783004e) (w 0x3c05381748003 0x86137804f0066 0x8400b80010e21 0x246401340018852)) (q (w 0x116402540178856 0x8601980270442 0xa72015c563004d 0xbb41a280c30636) (w 0x9c2aa83bd00be 0x9c015809d0066 0xec0bc80208077 0x16740008033002e))) (q (q (w 0xaa01dc003003e 0x264351402b8042 0x12e019882b1042 0xc01580250539) (w 0x2504258804b004e 0x6ac021402b804e 0xec00b802b08d2 0xc00f8001004e)) (q (w 0x8e442940178856 0x13c019800f004e 0x18f40e882de8057 0xbc422488cb118a) (w 0x1b8c3ca855500be 0xcc40380270442 0x10e11c80268077 0xee000802b0076))))) (q (q (q (q (w 0x280448381610301 0x84053879f04be 0x201c00780270f2a 0xec015804f0066) (w 0x4001801f002e 0x401380b50086 0xc00f845d0852 0x12400f40018852)) (q (w 0x1fa401382210006 0x3c00087e30012 0x213200bc04f0066 0x5c0278033001e) (w 0x64409d81688043 0xfcc0e385090316 0xc0088021003a 0x243f4826f0fc6))) (q (q (w 0x3c0008017004e 0x241200bc04f0066 0x1994018857703ea 0x1c1c2fe810f0b6e) (w 0x1f8c008812502ca 0x243f4826f05de 0x13c019800f0002 0x7400b87de803b)) (q (w 0x13c019800f0002 0x9c11c801a802f 0x13c00080170006 0x5e21587ca8003) (w 0x13c00085070006 0xe2402a8078803b 0xbc429890b04be 0x1dd4342817d01ae)))) (q (q (q (w 0x13f427980030022 0x1304539891f07ee 0x7422e870908e2 0x13c00085070856) (w 0x16bc0e484e68043 0x208c29d828b0042 0xc2eb847114e6 0x12bc00e849909e6)) (q (w 0x4027842b123e 0x1dd409f88e68043 0x96c38486e9004a 0x214c09d826f08ba) (w 0x84289837d0782 0xfdc001842b123e 0x13c0008507003a 0x742158722803b))) (q (q (w 0xc051804f0002 0x427e8108803b 0x11a010c04f003a 0x202012c003003a) (w 0x35400c85330792 0xebc12f870b01da 0x4ac33080050712 0xb5c4dd82811216)) (q (w 0x11c453981f11296 0x160c0bf886908ba 0x13f4279801102f2 0x13c00e84990002) (w 0x2408580250042 0x2132002c04f003a 0xd5430d803f001a 0xc002801f0d42)))))) (q (q (q (q (q (w 0x7400480010a0e 0x60c00f4005809e 0xf74006844d08be 0x1f2c3e487d30fb2) (w 0x2400084fd0a0e 0x86001804f003a 0x1fb40068455003d 0x140c00280278fbe)) (q (w 0xc027801d0002 0x261c07440058042 0x8e4429826f142e 0x139c18a88890aee) (w 0x12bc2d784590a76 0x16ec23884c114e6 0x141c27987e90fc2 0x24002800109fa))) (q (q (w 0x1154012804f003a 0x14217801e800b 0x7401380210006 0x13c00180010a06) (w 0x181a001c5a50003 0x1a3c31681d504ce 0xc7c0fb80ab0196 0x2b9429f887d0462)) (q (w 0x4419b853d028a 0x3e2002c2930a0e 0x3e43c2401d8002 0x9600082008043) (w 0x154347808306d5 0x1413e825f04ca 0x26a42eb8221000e 0x1bb4013c2930b76)))) (q (q (q (w 0xd3423484730e1a 0x1f2c49e882308ba 0xa4c20d85f10fe2 0x106c3c8402b8856) (w 0x1faa015c02b005f 0xae015841b0852 0xae2018c0010405 0x7340c684eb0346)) (q (w 0xeac1b380e70662 0x142419f859f00aa 0xf4c27540338002 0x11241c682e48077) (w 0x27f4463829908b2 0x1e744298507154e 0xfdc2cf84711172 0xfe0008221000e))) (q (q (w 0x59c0f7811d0431 0x3c4485813d10fa 0x9f44d4825f04ca 0x1c49e851d094a) (w 0x414985bb0442 0xfc21480608087 0xae000823d0056 0x56c0ce8a7b0129)) (q (w 0x1fdc376803f91ae 0xbfa024c0010836 0x76c3f982730872 0x1241a6825b0aaa) (w 0x67c258845d03ae 0x74c283823d032a 0x66a024c0010856 0xfa024c0490852))))) (q (q (q (q (w 0xc544d5403f8002 0xcfc2d8867b01ee 0x9941458459108e 0xd3448f809304e6) (w 0xfc374807d04b6 0x1c2446b87d30802 0x1e34110800708ba 0x144c000823d0856)) (q (w 0x19ba025c02b0092 0x13e2a286c908b2 0x11bc2358aeb0522 0x231c18d89c1125a) (w 0x141c1108007028a 0x1f401f86f280a7 0x1c4078713102a 0xbb406140578442))) (q (q (w 0x1f402f85551036 0x141c11080070b3e 0x54401d405b8002 0xc42a580230ad2) (w 0x132c0c6811b05da 0x180437d88eb04ba 0x8f41fb859f010a 0x4284833f095e)) (q (w 0x175413f81e08077 0x6240d785650a56 0xe7c12881550b72 0xacc2d385470712) (w 0x211c2d883c113ce 0x4284833f000e 0xee01d871a80c3 0x18438a803f0de9)))) (q (q (q (w 0x14c02b805b0076 0x1004215822108ba 0xee28380490932 0x11ac575838f009d) (w 0x231c18d892d08de 0x141c1108007028a 0x12842618218809f 0x159429585d504be)) (q (w 0xdcc05b85b90312 0xc541d2839f04a2 0x279c15985a70a8e 0xcfc28488470b62) (w 0x1e643cf804f0f2e 0x10ac11e82210076 0x12c00080490802 0x10a4009403b8056))) (q (q (w 0xee01580490076 0x12602f81db01e9 0x1be401f845d0e31 0x8f43ce881f0092) (w 0xea407f40498002 0x16c41598847074a 0x1f5c11080491026 0x10ac200801f103e)) (q (w 0xac01d8a650852 0x8b409e834e8057 0x100c4ef403b8462 0x12e2dd873b132e) (w 0x148a01dc18b0075 0x13e015841b0002 0x22b409b803302ad 0x8f403f82b50e92)))))))) (q (q (q (q (q (w 0xce000842b0392 0x8a02dc001019d 0xc4370805b0066 0x11c4300828b1126) (w 0x141c11e85d7154e 0x100400f845d0e02 0xac027872f058e 0x141c1ec40338002)) (q (w 0x1b8418d83d880b7 0x1e1c030803f0efe 0x1c043c085070066 0xb1c200801f08ba) (w 0xac027872f0856 0xce00e84290002 0x82027c45d0e11 0xc00080330056))) (q (q (w 0x1f2400287e08043 0x8422a87e90fc6 0x26a424e804a8057 0x16ec149803393be) (w 0x84015810b09a2 0x108406880210b06 0x18d4348402b8042 0x7e44b883250196)) (q (w 0x21f4118853d09a6 0x51419b800515ca 0x98a030c0970526 0x342032c1030342) (w 0xae010802b0012 0xae0158021008d 0x411e80210be9 0x411e8790808f)))) (q (q (q (w 0xae015804680db 0x42c01088b90b05 0xae01580210012 0x11c015802101a1) (w 0x401088788057 0xae001802a808f 0x13f4252841f0fb5 0x8411e878f03b2)) (q (w 0x8401587dd0002 0x4f4188888e80ef 0x9cc078890b01de 0x208c1cb825f04ca) (w 0xce4283893d04fa 0x1f8c003859f1096 0x8f43c781d90526 0xac3f08509095e))) (q (q (w 0x9f203cc0010042 0x1dc1498079078e 0x1e3c02387e703b2 0x1c01087e3047a) (w 0x409740478002 0x1e6000821e80ef 0xa1a040c0010181 0x42cf40898002)) (q (w 0x23e00081348117 0x21e2049c0010439 0x409b40958002 0x27600085e48133) (w 0x1f52051c0010c29 0x40b140a78002 0x2c600084a08157 0xd22059c00109bd))))) (q (q (w 0x419f40b58002 0x136000804c816f 0xa0a05cc0010475 0x412e40bb8002) (w 0x2fe000823c817b 0x9aa060c0010431 0x417e40c38002 0x33e00082c68197)) (q (w 0x66a000c0010415 0x163e687fd000a 0x108400280031001 0xac00f80130f26) (w 0x5817e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1098981675118076037),(1,249),(2,1031447472184811575),(3,1491011),(4,17114497145),(5,16846069956),(6,123703179010133),(7,66527433515093),(8,67),(9,15033172055),(11,117662039064648),(12,14631420108),(13,7896161332229927927872),(14,183),(15,15034138720),(16,1876181),(17,9798992004),(18,9076897086833690337467),(19,20280476303226758189836305842960033380414987444279),(21,15369420897),(22,981897982155620454),(23,117110873964608),(24,14295474323),(25,38387896237738954095837239),(26,44531186570352089894741195944605319173),(29,14905748392571130273814),(31,140202028015761),(33,64379985835895921016578103),(34,17114521721),(35,125906295881783),(36,614082639434563090514969174071),(37,4685932397622037151776),(38,11678228620),(39,109961632555080),(40,74357719601440902302056625),(41,311997463706425347988792025143),(42,113262315413649),(43,38219625344054234886583251414427295772),(44,1148545463832322273),(45,544988886125297681),(48,38387859353261305875669047),(49,572014334059495469),(50,314468810091703526858204569629),(54,14362001472),(55,17114603703),(56,936861434247487633),(59,11611185285),(60,134153036513444),(61,7674777891946695368836),(62,262474723978870798392637186065),(64,1243039678521843730),(66,139649050722388),(68,2007253),(69,2007269),(70,140200686092445),(71,15369281669),(72,1098995420892856516),(73,1548453),(74,16711843924),(75,8523702337),(76,12685000861),(77,314468810054886610900305330238),(78,8412674679794329682077),(81,14295449747),(82,123158187909184),(83,12885426230),(84,17114325164),(85,140199410892957),(86,74357940935338842264133787),(87,9408965512754282086577),(88,14295908548),(89,14698586308),(90,71939794170730649237487798),(91,15504023725),(92,77077544414117043822108807),(93,12953559197),(94,134152969289885),(95,193),(96,117110606282916),(97,138000320405637),(100,77078171598869061580628023),(101,15301640256),(103,12214337590),(109,572024229798273103),(111,118209714585654),(120,4095636594410358448172),(128,125358620573768),(136,2040039),(137,136347495612500),(141,12483674284),(148,140204578291884),(156,125355869642884),(161,7896161326732369788982),(164,4685941425715099918383),(165,144295842228689577749279474077870430978070),(169,819724409534857270),(170,100067236438150),(182,172883715272948066173715475661048672256032),(183,5192928275960777912479512619638839),(188,123153826013271),(194,292764215503224849),(195,14647106643980540108804),(198,12483698833),(199,1148555359436914863),(201,9150598488138068492373),(204,4685932417413917630486),(205,1008875593884500054),(218,11602018589779279333436335587578429974671150923820),(226,74357461319992925010387087),(236,116556689252436),(238,1126023616599310493),(240,1837526928593633346),(243,4990062091780815244786373967085576),(253,14899454099),(262,15906349178),(281,8523710524),(283,631423777755140872551546732710),(291,936850986806395013),(292,2576128491667288976621953020477446),(300,38387305941911552959938615),(301,53330676514833),(318,38387305941911552959955004),(363,51682885427219),(366,9150598488138068787264),(370,33551455035463848864268334),(380,67076987822125),(381,57179772624966),(393,1026932878649892996),(407,127008962699471),(410,963883583378350214),(411,572017632728326199),(422,53330676531217),(426,9371959417022582866041),(439,117112150016204),(441,9408911450314413629510),(442,544991085417013256),(443,2150158270771006118240178636439596),(454,73752333881482113045880905),(465,4095636603756207259692),(501,172883549220882921580418994887790216724524),(514,1148548762098712766),(543,122610244624524),(546,38387490413872932180148268),(552,32039412254148289580023812),(560,57177154953221),(594,4685941425714160476215),(603,572004986733994039),(605,1182081069770091215976833608105109136569597956),(608,69825498636335),(621,11611185309),(629,1071984270166769830),(658,572024230267854903),(682,468427692459982865),(685,1157553209151201420),(703,15235457220),(730,3837359664329499680776),(737,53332421566486),(740,112712559730845),(750,1108012517295775942),(760,14362280022),(783,3318029),(786,3252501),(813,13960077457),(815,9150512905448880054392),(816,1783483730447679532),(818,1819512527466643500),(825,1099008066954502308),(832,544991083470569508),(841,14942340130748496445506),(843,14610298737421724516418),(848,7896161326732369723446),(869,38085074311363111413973031),(871,117656200593472),(876,123616576058098727105331217),(912,8781663611061588770958),(913,125357748330601),(919,117110202761270),(934,1099005318041018564),(935,113812205600913),(983,105015105691788),(989,1026935627428962436),(995,463926292795433015),(1036,15235457093),(1038,7248289851),(1041,8523595838),(1052,8053751880),(1054,8053850184),(1055,136354542321736),(1061,6443139144),(1070,100061195862070),(1075,262470492037476332793191841836),(1080,9076838540037728813191),(1086,571992890495352870),(1087,76775054650748760147484817),(1096,114358941220999),(1097,436900845800923153),(1115,4501284810151336271898),(1116,572010484829003831),(1128,486445941139210300),(1131,140202431127709),(1136,1148553160883396798),(1145,115460667580563),(1146,1148553160883421371),(1150,122057536102542),(1157,4095636594410358423596),(1165,572010483352526865),(1168,463918595878494230),(1170,1153061709118496990),(1178,47832447107091),(1182,8523726910),(1217,8486529200182671515712),(1219,69825297129531),(1232,609138438975003871660595593416),(1234,1148555359436914878),(1235,572024229395554366),(1236,67074571878445),(1246,103910358917137),(1248,66527634972710),(1252,35738087776288),(1262,13892722828),(1263,69825297129527),(1265,4362444832),(1278,8523726942),(1341,112711754293393),(1351,3837359664329499680836),(1353,3837386685926861160503),(1368,9076870068535266394247),(1379,468429890946179080),(1394,4685941425713019625527),(1401,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x14f443e89a907d5 0x16ec14983370a7e 0x2704006835505ba 0x3460a285b30012) (w 0xff422f846108a1 0x31c062840b0492 0x248440b84ff0636 0x514218883d01b6)) (q (w 0x31e2f885bb07ba 0x17dc0b784ff1525 0x20f440f84ff0636 0x17c401580c70862) (w 0x107c01080bf01a2 0x2b92002c047000a 0x46a063c4ff0636 0x644858025035e))) (q (q (w 0x2d42958533103a 0x277c4d4853b072e 0x66c14985bb127a 0xcbc2d688010f26) (w 0x44425780b7017e 0x22c3fd801f0026 0x7e002802b0042 0x24f413282730745)) (q (w 0x552012c27d1046 0x13a45588025035e 0x1c49e853b0a3a 0x35620f801e816b) (w 0x97c0b3811d00f1 0x9413e81cf027a 0x10bc00f40d78526 0x2d42c580d681b7)))) (q (q (q (w 0xa4c06d87cb0a0e 0xb743f884af0a12 0x3406a87ef06aa 0x8404585b30012) (w 0x11c002801f000e 0x23cc01140b5817e 0x1c8206ac58b0b12 0x121c2a480870662)) (q (w 0x24e04980ee81af 0x14cc3a683850ce6 0xc409808b005a 0xb62c2858903ba) (w 0x23c339820d00f1 0x162c01680d701aa 0x16440f85bb0116 0xb600188130a12))) (q (q (w 0x46c04c80ad01d9 0x8404589a10a96 0x16628480b7095e 0x13a41d488fd02a9) (w 0x152424385dd01ae 0x12bc217802d00b2 0x107c00188130a12 0x11c20f80210326)) (q (w 0x2d400f8003000a 0x1401580de800b 0x1a840018784803f 0xac0028021003e) (w 0x7e0ec87e6800b 0x1fda010c19b1001 0x82015c7f50012 0x74002402d8026))))) (q (q (q (q (w 0x1842dd8032800b 0x1ddc14987df0a06 0xce089841b000a 0x24f44d38469004d) (w 0x1c3414985bb13be 0x1bb421587cb00ca 0x1f6c2f887f11236 0x9e00380330ef2)) (q (w 0x9e013802f0f1d 0x9c3ee841b0fd5 0xbe22a8027803a 0xa4c226845f0135) (w 0x1c017877b0ffa 0x294013402f804e 0xc05f801d005e 0xbe0318444804f))) (q (q (w 0x260c41189fd052e 0x1c01384710f3a 0x1425584d10442 0x27f4147802e8067) (w 0x11c427a84ab1046 0x11e00e8784805f 0x16619c88b90e5d 0x116426089e302d9)) (q (w 0x1dd2030c4710b76 0xbc17c81b500b2 0x74162877d0466 0x208c4c3845900c2) (w 0x11c445c81790982 0x1400885bb004e 0x17417b8034805f 0x18940c3861f0102)))) (q (q (q (w 0x31400886610cca 0x11e45c8046806b 0x1e32017c027005e 0xcc172842b071a) (w 0x6ec22484590112 0x140c23889fd1046 0x44017879d0f2a 0xbc0538005004e)) (q (w 0x1df42818142805f 0x9c20088b9003a 0xce0138047000a 0x1e543ce85030035) (w 0xbc019801b800a 0x2fc00180270802 0xbc0098026805f 0x9e001880a8027))) (q (q (w 0x4a017c01d0ef9 0x143f68033883e 0x16627e84a4808f 0x1c8c02184771045) (w 0x1f7c06582930856 0x140238013001a 0x140138005005e 0x5241f5887c804f)) (q (w 0x24f41cb851d028a 0x140c17c82931046 0x302017c0270b76 0x59c43e811d03de) (w 0x94164825f027a 0xbe4017804b04fa 0x16ec281893d0a3a 0xbe01380110526)))))) (q (q (q (q (q (w 0xbc00e84170ef1 0x104579402f8026 0x5ac0b3887d0052 0x940cc81cf027a) (w 0x44009829301a2 0x9c28180970582 0xa601780330fb6 0xa4020c01d0d41)) (q (w 0xbc00984990066 0xa401985f08053 0x4c20f806c8053 0xc3ce40298052) (w 0x10a4009402f817e 0x1a5c17d884a8067 0x4f43408127030e 0x11d413280f10812))) (q (q (w 0x14940cc802508ee 0x16414989df04b2 0xbe4009800d0932 0x9c01485030b76) (w 0x4401987e30082 0x4c00684010932 0x2fc381400d8052 0x9e05f8798804b)) (q (w 0x100401980bf0035 0x4e2006c00d0052 0x3bc00080c1034a 0x20fa000c0050112) (w 0x8a00dc013001a 0x46c039865f01ae 0x7ec07680ef01a6 0x11d417281af0132)))) (q (q (q (w 0x4c2f1852508d2 0x117c25b87190526 0x6c06388130b76 0xcc3f380bf0f3a) (w 0x343e080290f0a 0x3401987e708c6 0x165c000400d803a 0xc0064001813a)) (q (w 0x4e03a803c801b 0x11240f086d910cd 0x1e7a00dc9c9030a 0x10ac3f44029817e) (w 0x7a019c00d0fb2 0x40200fc00d012a 0x10643eb4041800a 0x1ba200bc017008a))) (q (q (w 0x1f4c03e4043807e 0x10a023c42b0f1a 0x20e428180470856 0x7c0208011002e) (w 0xa2c01d80a8802f 0xb4215804e8077 0xcc00b800d003e 0x23200bc00d005a)) (q (w 0x2fc00b40338176 0x10a400e800310ba 0x26402a4017803e 0x242020c87f0e9e) (w 0x196c03383c50f76 0x29ec02082bf0f5e 0x2f4002818d0112 0x117403e871b0df6))))) (q (q (q (q (w 0x22419c841b0fee 0x141440187c51036 0x341608787101a 0xa40068085000a) (w 0xa600b801d001a 0x41422c83910035 0xfc376805b1126 0x54c3f8845d0e1a)) (q (w 0x6e00680450022 0xc4c01c843f1349 0x641b780b10b8a 0x20640f34039800a) (w 0x17c1de81db0aaa 0x16fc14688b68083 0x6bc29780cd006a 0x97c04c88d101d6))) (q (q (w 0xffc04e82ed070a 0xdc419c87230112 0xc5405c4035800a 0x165c2c9837300f2) (w 0xd601a80188087 0x11e24a808701fd 0x6bc29783770295 0x97c04c88d1151e)) (q (w 0x2741b885c305da 0x11c00c803507fe 0x235c008845d0086 0xce439185a70082) (w 0x1401880230112 0x8ac09d8870806b 0x17240f785950032 0xaf4054809900f2)))) (q (q (q (w 0xc401180350516 0xc62d388d70112 0x2aa009c30b0025 0x101406180ff038a) (w 0x169c01c8495134a 0x2a4039804c806b 0xc40098035057a 0xce42d9802d008a)) (q (w 0x136c09c4013801a 0xdc0494031800a 0x1bc437a80130062 0x15c2d385470082) (w 0xb422e83390e46 0xfc00680050b66 0x15fc05780508027 0x1fc1c2809f0016))) (q (q (w 0xf3c2a385a71122 0x6341c280a08017 0xfb405180d907fe 0xf3c044800b0046) (w 0x151c2d388e10032 0x7a41e780708017 0xc4c05980188047 0x1400580a90046)) (q (w 0xd841e2807a8017 0x1ac01e400b8016 0x156c27540238616 0x2a40c6815500d2) (w 0x238447a818f124a 0xcd400c848f0b8a 0x6600a85470b4e 0x125404188f5048d))))))) (q (q (q (q (w 0x2c0118019078a 0x13aa011c5470b4e 0x2840aa8129015e 0xcd400c83cf0cb6) (w 0x2a400a85470b4e 0x2c01b807713ba 0x1f436d800b8046 0x14c00987150e26)) (q (w 0x117419c8723008a 0x442d9802d0036 0x1400680170052 0x5ac13286ca8023) (w 0x76c12d834d158e 0x1c0401f86e100be 0x117400887810efa 0xce42d98723005a))) (q (q (w 0x140068029002e 0x26f400280008023 0xfc00186f9005a 0x1be2000c00d0672) (w 0x12412d88130016 0xb43c2871904ea 0x3419c80030836 0xa400b80110002)) (q (w 0x11a411b4001803a 0xec49a82d70276 0x1a5c34984bb030e 0x16d422482f7062a) (w 0xef42aa805b06ea 0x169c2a386e300be 0x14140198797007e 0x1406580270f8e)))) (q (q (q (w 0x2c22e80248017 0x16cc022802d0d9e 0xbc00680cf000e 0x1e0008029002e) (w 0x1c11080bf014d 0x7a000c01f0002 0xfdc000c0010852 0x2e22a8000800f)) (q (w 0x2034281800f0042 0x140068001103e 0x3c20f802a8023 0x34406881f0a06) (w 0x440038001000a 0x2400588008003 0x20fa002c0070002 0x400280070012))) (q (w 0x2c064879c8017 0x1400080090f0a 0x4002806f000e 0xbf0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h44 h46 h58 h59 h62 h64 h76 h79 h92 h108 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 Z1268 121),Z2170,(R Z3313 u126 126)⟩,⟨(R u79 Z334 79),Z1532,Z2414,Z3613⟩,⟨Z791,Z1737,Z2661,Z3945⟩,⟨(R u85 Z1064 85),(R u101 Z1935 101),(R u121 Z2933 121),Z4059⟩⟩,⟨⟨(R u65 Z32 65),Z1341,(R u108 (R u76 Z2258 76) 108),Z3384⟩,⟨(R (R Z405 u68 68) u80 80),(R Z1579 u15 15),(R u46 Z2450 46),Z3690⟩,⟨(R u20 Z896 20),Z1782,(R u37 (R u21 Z2720 21) 37),Z3985⟩,⟨(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z2982 121),Z4079⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u76 Z1436 76) 92),(R u101 Z2320 101),Z3470⟩,⟨(R Z482 u12 12),Z1606,(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨(R u20 Z943 20),(R (R Z1839 u44 44) u164 164),(R Z2828 u56 56),Z4003⟩,⟨(R u85 Z1157 85),Z2042,(R u57 Z3117 57),Z4097⟩⟩,⟨⟨(R Z163 u12 12),Z1501,(R u46 Z2347 46),Z3521⟩,⟨(R u46 Z678 46),(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u59 59) u179 179),Z3902⟩,⟨(R u20 Z1001 20),(R u101 Z1889 101),(R u120 Z2906 120),Z4041⟩,⟨(R u120 Z1217 120),(R u57 Z2074 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4143,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 Z1280 121),Z2188,Z3321⟩,⟨(R u79 Z346 79),(R Z1548 u126 126),(R u79 Z2418 79),Z3639⟩,⟨(R (R Z799 u12 12) u15 15),Z1755,(R u120 Z2674 120),Z3949⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1958,(R u121 Z2937 121),Z4065⟩⟩,⟨⟨(R u1 Z38 1),Z1358,(R u108 (R u76 Z2262 76) 108),Z3418⟩,⟨(R u1 Z417 1),Z1586,Z2488,Z3703⟩,⟨Z901,Z1791,(R u101 (R u85 Z2746 85) 101),Z3989⟩,⟨(R u85 Z1110 85),(R u101 Z1997 101),(R u121 Z3037 121),Z4083⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1452 21),(R u62 (R u46 Z2332 46) 62),Z3488⟩,⟨(R (R Z533 u12 12) u15 15),Z1620,Z2590,Z3820⟩,⟨Z954,Z1845,(R u120 Z2838 120),Z4008⟩,⟨(R u85 Z1169 85),(R u120 Z2049 120),(R u121 Z3150 121),Z4103⟩⟩,⟨⟨Z285,(R u62 Z1507 62),Z2382,Z3545⟩,⟨(R (R Z718 u74 74) u80 80),(R u101 (R u65 Z1703 65) 101),Z2642,Z3906⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2910 120),Z4045⟩,⟨(R u120 Z1224 120),(R u121 Z2093 121),Z3258,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4149,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1296,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨Z372,Z1558,(R u79 Z2426 79),Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),Z1760,(R u120 Z2679 120),Z3953⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R u121 Z2941 121),Z4069⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 (R u76 Z2268 76) 108),Z3427⟩,⟨Z465,(R u79 Z1591 79),Z2541,Z3753⟩,⟨Z927,Z1810,(R Z2776 u56 56),Z3994⟩,⟨(R u21 Z1130 21),Z2009,(R u121 Z3041 121),Z4087⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R u62 (R u46 Z2339 46) 62),Z3496⟩,⟨(R u79 Z645 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z3824⟩,⟨Z981,(R u37 Z1873 37),Z2849,Z4016⟩,⟨(R u20 Z1188 20),(R u120 Z2054 120),(R u62 (R u46 Z3168 46) 62),Z4107⟩⟩,⟨⟨Z289,Z1514,Z2388,Z3559⟩,⟨(R u79 Z764 79),Z1724,Z2646,Z3910⟩,⟨(R u21 Z1045 21),Z1905,(R u57 Z2925 57),Z4051⟩,⟨(R u57 Z1239 57),(R u121 Z2106 121),Z3262,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4157,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2251 108),Z3359⟩,⟨(R (R Z400 u68 68) u80 80),Z1571,Z2435,Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),Z1771,Z2700,Z3958⟩,⟨(R u21 Z1085 21),(R u37 Z1973 37),(R u121 Z2945 121),Z4073⟩⟩,⟨⟨(R u65 Z68 65),(R u92 (R u76 Z1426 76) 92),(R u46 (R u37 Z2284 37) 46),Z3443⟩,⟨Z478,Z1597,Z2560,Z3773⟩,⟨(R Z932 u84 84),Z1818,Z2798,Z3998⟩,⟨(R u21 Z1142 21),Z2022,Z3105,Z4091⟩⟩,⟨⟨(R u20 Z153 20),(R u85 Z1490 85),(R u62 (R u46 Z2343 46) 62),Z3505⟩,⟨(R u79 Z656 79),(R Z1656 u80 80),Z2613,Z3868⟩,⟨(R Z985 u84 84),(R u37 Z1880 37),(R u120 Z2892 120),Z4037⟩,⟨Z1196,Z2059,Z3226,Z4113⟩⟩,⟨⟨(R Z296 u69 69),(R u62 Z1518 62),(R Z2404 u15 15),Z3608⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1729,(R u20 Z2651 20),Z3915⟩,⟨(R u21 Z1057 21),(R u46 (R u37 Z1910 37) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4055⟩,⟨(R u57 Z1251 57),(R u46 Z2124 46),(R u120 Z3299 120),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1271 121),Z2181,Z3317⟩,⟨(R u79 Z335 79),Z1538,(R u79 Z2415 79),Z3632⟩,⟨Z793,Z1750,(R u20 Z2662 20),Z3946⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z2934 121),Z4060⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1352,(R u108 (R u76 Z2259 76) 108),Z3412⟩,⟨(R u1 Z408 1),(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3692⟩,⟨(R u20 Z897 20),Z1785,(R u101 (R u85 Z2736 85) 101),Z3986⟩,⟨(R u85 Z1107 85),(R u101 Z1987 101),(R u121 Z3026 121),Z4080⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u76 Z1439 76) 92),(R u101 Z2322 101),Z3471⟩,⟨(R Z483 u12 12),Z1608,Z2586,Z3816⟩,⟨(R u20 Z944 20),(R (R Z1842 u44 44) u164 164),(R Z2829 u56 56),Z4004⟩,⟨(R u85 Z1166 85),(R u120 Z2045 120),(R u57 Z3118 57),Z4098⟩⟩,⟨⟨(R Z271 u5 5),Z1503,(R u62 (R u46 Z2348 46) 62),Z3522⟩,⟨(R u46 Z684 46),(R u37 (R u1 Z1678 1) 37),(R (R Z2620 u59 59) u179 179),Z3903⟩,⟨(R u20 Z1002 20),(R u101 Z1890 101),(R u120 Z2907 120),Z4042⟩,⟨(R u120 Z1218 120),(R u57 Z2076 57),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4145,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R Z349 u69 69),Z1553,Z2420,Z3641⟩,⟨(R (R Z800 u12 12) u15 15),Z1756,Z2675,Z3950⟩,⟨Z1076,(R u37 Z1959 37),(R u121 Z2938 121),Z4066⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 (R u76 Z2264 76) 108),Z3420⟩,⟨(R u1 Z420 1),(R u79 Z1587 79),(R u57 Z2490 57),Z3742⟩,⟨Z903,Z1797,Z2753,Z3991⟩,⟨(R u85 Z1111 85),(R u101 Z1998 101),(R u121 Z3038 121),Z4084⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1458 21),(R u46 Z2333 46),Z3489⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2591,Z3821⟩,⟨Z956,(R u108 Z1846 108),(R u120 Z2839 120),Z4011⟩,⟨(R u85 Z1171 85),(R u120 Z2051 120),(R Z3155 u126 126),Z4104⟩⟩,⟨⟨Z286,Z1511,Z2383,Z3547⟩,⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R u101 (R u65 Z1704 65) 101),Z2643,Z3907⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2911 120),Z4047⟩,⟨(R u120 Z1228 120),(R u121 Z2096 121),Z3259,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1305,(R u108 Z2201 108),Z3327⟩,⟨(R Z375 u136 136),Z1560,(R u79 Z2427 79),Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),Z1761,(R u120 Z2684 120),Z3954⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R u121 Z2942 121),Z4070⟩⟩,⟨⟨(R u1 Z45 1),(R u92 Z1372 92),(R u108 (R u76 Z2269 76) 108),Z3428⟩,⟨Z469,Z1592,Z2547,Z3756⟩,⟨Z928,Z1811,(R u120 Z2791 120),Z3995⟩,⟨(R u21 Z1131 21),Z2011,Z3052,Z4088⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),(R u85 Z1481 85),(R u46 Z2340 46),Z3500⟩,⟨(R u79 Z647 79),(R u92 Z1633 92),Z2606,Z3825⟩,⟨Z982,(R u37 Z1874 37),Z2850,Z4034⟩,⟨Z1190,Z2055,(R u62 (R u46 Z3178 46) 62),Z4108⟩⟩,⟨⟨Z290,(R u62 Z1515 62),Z2390,Z3598⟩,⟨(R u79 Z765 79),Z1726,Z2647,Z3911⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),(R u57 Z2926 57),Z4052⟩,⟨(R u57 Z1242 57),(R u121 Z2109 121),Z3263,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 (R u76 Z2253 76) 108),Z3372⟩,⟨(R (R Z401 u68 68) u80 80),(R Z1576 u15 15),(R u46 Z2437 46),Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),Z1773,(R u37 (R u21 Z2710 21) 37),Z3960⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),(R u121 Z2974 121),Z4074⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u76 Z1430 76) 92),(R u37 Z2287 37),Z3446⟩,⟨Z479,(R u79 Z1598 79),(R (R Z2562 u58 58) u178 178),Z3774⟩,⟨Z936,Z1822,Z2806,Z3999⟩,⟨(R u21 Z1144 21),Z2024,(R u62 (R u57 Z3106 57) 62),Z4092⟩⟩,⟨⟨Z154,(R u85 Z1493 85),(R u46 Z2344 46),Z3506⟩,⟨(R u79 Z660 79),Z1659,(R (R Z2615 u59 59) u179 179),Z3896⟩,⟨(R u20 Z990 20),(R u37 Z1882 37),(R u120 Z2902 120),Z4038⟩,⟨(R u20 Z1199 20),Z2064,Z3227,Z4114⟩⟩,⟨⟨(R Z298 u69 69),(R u62 Z1519 62),(R Z2406 u15 15),Z3610⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1732,Z2655,Z3917⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u46 (R u37 Z1913 37) 46),(R u121 Z2930 121),Z4056⟩,⟨(R u57 Z1254 57),(R u46 Z2135 46),Z3300,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4141,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1274 121),Z2183,Z3318⟩,⟨(R u79 Z343 79),Z1540,Z2416,Z3633⟩,⟨Z797,Z1751,(R u20 Z2663 20),Z3947⟩,⟨(R u85 Z1068 85),(R u101 Z1938 101),(R u121 Z2935 121),Z4062⟩⟩,⟨⟨Z35,Z1353,(R u108 Z2260 108),Z3415⟩,⟨(R u1 Z414 1),Z1583,(R u108 Z2467 108),Z3694⟩,⟨(R u20 Z898 20),Z1787,(R u101 (R u85 Z2742 85) 101),Z3987⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z3027 121),Z4081⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R Z1442 u84 84) 92),(R Z2325 u110 110),Z3473⟩,⟨Z528,Z1609,Z2588,Z3817⟩,⟨(R u20 Z945 20),(R (R Z1843 u44 44) u164 164),(R Z2830 u56 56),Z4005⟩,⟨(R u85 Z1167 85),(R u120 Z2047 120),(R u121 Z3143 121),Z4101⟩⟩,⟨⟨(R Z272 u5 5),(R u62 Z1504 62),(R u62 (R u46 Z2349 46) 62),Z3524⟩,⟨(R u46 Z687 46),(R u101 (R u65 Z1692 65) 101),Z2625,Z3904⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2908 120),Z4043⟩,⟨Z1222,(R u57 Z2080 57),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨Z353,Z1554,(R u79 Z2421 79),Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2676,Z3951⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z2939 121),Z4067⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 (R u76 Z2265 76) 108),Z3424⟩,⟨(R u65 Z450 65),Z1588,Z2511,Z3749⟩,⟨Z908,Z1799,(R u62 Z2770 62),Z3992⟩,⟨(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z3039 121),Z4085⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1462 21),(R u62 (R u46 Z2335 46) 62),Z3493⟩,⟨Z618,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2592,Z3822⟩,⟨Z962,(R u108 Z1849 108),(R u120 Z2840 120),Z4012⟩,⟨Z1182,Z2052,(R u62 (R u46 Z3166 46) 62),Z4105⟩⟩,⟨⟨Z287,Z1512,Z2385,Z3548⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z1712,Z2644,Z3908⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u101 Z1901 101),(R u57 Z2923 57),Z4049⟩,⟨(R Z1229 u84 84),(R u121 Z2100 121),Z3260,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2222 u75 75),Z3328⟩,⟨(R Z377 u136 136),Z1562,(R u79 Z2428 79),Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u120 Z2685 120),Z3955⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),(R u121 Z2943 121),Z4071⟩⟩,⟨⟨(R Z61 u130 130),(R Z1393 u75 75),(R u108 Z2270 108),Z3430⟩,⟨Z476,(R u79 Z1595 79),Z2548,Z3765⟩,⟨Z929,Z1813,(R u120 Z2792 120),Z3996⟩,⟨(R u21 Z1133 21),Z2016,(R u92 Z3087 92),Z4089⟩⟩,⟨⟨(R u20 Z147 20),(R u85 Z1484 85),(R u62 (R u46 Z2341 46) 62),Z3501⟩,⟨(R u79 Z648 79),(R u92 Z1643 92),Z2607,Z3854⟩,⟨(R Z983 u84 84),(R u37 Z1878 37),Z2851,Z4035⟩,⟨(R u20 Z1193 20),(R u120 Z2056 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4109⟩⟩,⟨⟨Z291,(R u62 Z1516 62),Z2394,Z3601⟩,⟨(R u79 Z766 79),Z1727,Z2649,Z3912⟩,⟨(R u21 Z1049 21),(R u46 (R u37 Z1907 37) 46),(R u57 Z2927 57),Z4053⟩,⟨(R u57 Z1245 57),Z2112,(R u120 Z3295 120),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4161,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1325 92),(R u108 Z2254 108),Z3375⟩,⟨(R Z403 u80 80),(R Z1577 u15 15),(R u46 Z2439 46),Z3670⟩,⟨Z883,Z1774,(R u37 (R u21 Z2716 21) 37),Z3983⟩,⟨(R u85 Z1104 85),(R Z1983 u167 167),(R u121 Z2980 121),Z4076⟩⟩,⟨⟨(R (R Z87 u68 68) u74 74),(R u92 (R u76 Z1432 76) 92),(R u101 Z2313 101),Z3449⟩,⟨(R Z480 u12 12),(R u79 Z1599 79),(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨(R u20 Z941 20),Z1825,Z2823,Z4000⟩,⟨(R Z1154 u151 151),Z2029,(R u62 (R u57 Z3111 57) 62),Z4093⟩⟩,⟨⟨(R u20 Z157 20),Z1496,(R u62 (R u46 Z2345 46) 62),Z3517⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u59 59) u179 179),Z3899⟩,⟨(R u20 Z992 20),(R u37 Z1885 37),(R u120 Z2903 120),Z4039⟩,⟨(R Z1206 u56 56),(R u57 Z2067 57),Z3231,Z4115⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1521,Z2411,Z3611⟩,⟨(R (R u79 Z774 79) u80 80),Z1734,(R u20 Z2656 20),Z3942⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),(R u121 Z2931 121),Z4057⟩,⟨Z1256,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3308 120),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4142,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1277 121),Z2185,Z3319⟩,⟨(R u79 Z344 79),Z1543,(R u79 Z2417 79),Z3635⟩,⟨(R (R Z798 u12 12) u15 15),Z1752,(R u20 Z2667 20),Z3948⟩,⟨(R u85 Z1073 85),(R Z1957 u110 110),(R u121 Z2936 121),Z4064⟩⟩,⟨⟨(R u1 Z37 1),Z1355,(R u108 Z2261 108),Z3417⟩,⟨(R u1 Z415 1),(R u79 Z1585 79),(R (R Z2485 u80 80) u110 110),Z3701⟩,⟨(R u20 Z899 20),Z1788,(R u101 (R u85 Z2745 85) 101),Z3988⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z3036 121),Z4082⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1449 21),(R u46 Z2330 46),Z3475⟩,⟨Z532,Z1614,Z2589,Z3818⟩,⟨(R u20 Z946 20),(R (R Z1844 u44 44) u164 164),(R u120 Z2837 120),Z4007⟩,⟨(R u85 Z1168 85),Z2048,(R u121 Z3144 121),Z4102⟩⟩,⟨⟨Z284,Z1506,(R u46 Z2351 46),Z3525⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),Z2641,Z3905⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2909 120),Z4044⟩,⟨(R u120 Z1223 120),Z2086,(R (R Z3237 u59 59) u191 191),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4148,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1294,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨Z371,Z1557,(R u79 Z2424 79),Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R u120 Z2678 120),Z3952⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),(R u121 Z2940 121),Z4068⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 (R u76 Z2267 76) 108),Z3425⟩,⟨(R (R Z455 u74 74) u75 75),(R u79 Z1589 79),(R u121 Z2516 121),Z3752⟩,⟨Z926,Z1808,(R u62 Z2771 62),Z3993⟩,⟨Z1129,(R u101 Z2000 101),(R u121 Z3040 121),Z4086⟩⟩,⟨⟨(R u65 Z127 65),(R Z1470 u157 157),(R u46 Z2336 46),Z3495⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2593,Z3823⟩,⟨Z980,(R Z1867 u68 68),(R u120 Z2841 120),Z4015⟩,⟨(R u20 Z1187 20),(R u120 Z2053 120),(R u62 Z3167 62),Z4106⟩⟩,⟨⟨Z288,(R u62 Z1513 62),Z2387,Z3557⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z1723,Z2645,Z3909⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4050⟩,⟨Z1235,(R u121 Z2102 121),Z3261,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2250 108),Z3351⟩,⟨Z383,Z1566,Z2429,Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),Z1770,(R Z2697 u84 84),Z3956⟩,⟨(R u21 Z1084 21),(R u37 Z1972 37),(R u121 Z2944 121),Z4072⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u76 Z1423 76) 92),(R u46 (R u37 Z2278 37) 46),Z3441⟩,⟨Z477,(R u79 Z1596 79),Z2551,Z3769⟩,⟨(R Z930 u84 84),Z1814,(R u120 Z2795 120),Z3997⟩,⟨(R u21 Z1140 21),Z2020,(R u92 Z3096 92),Z4090⟩⟩,⟨⟨(R u20 Z151 20),(R u85 Z1487 85),(R u46 Z2342 46),Z3503⟩,⟨Z651,(R u92 Z1650 92),Z2610,Z3866⟩,⟨(R Z984 u84 84),(R u37 Z1879 37),(R u120 Z2887 120),Z4036⟩,⟨(R u20 Z1194 20),(R u120 Z2057 120),Z3211,Z4111⟩⟩,⟨⟨Z293,Z1517,Z2399,Z3606⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1728,Z2650,Z3913⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),(R u57 Z2928 57),Z4054⟩,⟨(R u57 Z1248 57),Z2117,(R u120 Z3298 120),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1339 u74 74),(R u108 (R u76 Z2256 76) 108),Z3378⟩,⟨(R (R Z404 u68 68) u80 80),(R Z1578 u15 15),Z2444,Z3689⟩,⟨(R u20 Z894 20),Z1775,(R u37 (R u21 Z2719 21) 37),Z3984⟩,⟨(R u85 Z1105 85),(R u101 Z1985 101),(R u121 Z2981 121),Z4078⟩⟩,⟨⟨Z88,(R u92 Z1433 92),(R u101 Z2317 101),Z3469⟩,⟨(R Z481 u12 12),Z1601,(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨(R u20 Z942 20),Z1831,Z2824,Z4002⟩,⟨(R u85 Z1156 85),(R Z2035 u56 56),(R u62 (R u57 Z3112 57) 62),Z4094⟩⟩,⟨⟨(R u20 Z160 20),Z1500,(R u62 (R u46 Z2346 46) 62),Z3519⟩,⟨(R u46 Z675 46),(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u59 59) u179 179),Z3901⟩,⟨(R u20 Z995 20),(R u37 (R Z1888 u5 5) 37),(R u120 Z2904 120),Z4040⟩,⟨Z1216,(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4116⟩⟩,⟨⟨(R u79 Z331 79),Z1529,(R u79 Z2412 79),Z3612⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1735,(R u20 Z2657 20),Z3944⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),(R u121 Z2932 121),Z4058⟩,⟨(R u121 Z1265 121),(R (R Z2168 u74 74) u110 110),(R u120 Z3310 120),Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
