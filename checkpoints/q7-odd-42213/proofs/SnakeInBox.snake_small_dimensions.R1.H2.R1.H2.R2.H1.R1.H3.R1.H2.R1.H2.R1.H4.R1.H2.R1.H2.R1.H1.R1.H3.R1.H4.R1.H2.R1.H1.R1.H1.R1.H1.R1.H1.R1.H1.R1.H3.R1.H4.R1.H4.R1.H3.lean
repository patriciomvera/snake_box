import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (lf 55528088969221) (lf 1613893) (lf 136905372803303)) (node (node (lf 9739988966106397196292) (lf 15771959336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925293) (lf 7315628109) (lf 132506789224625)) (node (node (lf 29138736029701) (lf 136353804124246) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849681) (lf 50583239802948) (lf 3162371)) (node (lf 1794203) (lf 104466222637210) (lf 16980353237) (lf 3211583))) (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 12027736546106338197510) (lf 876643)) (node (node (lf 11342651529) (lf 16912908340) (lf 11342651529) (lf 11342651529)) (lf 15906218149) (lf 7449731143) (lf 2040037)) (node (node (lf 12147925125) (lf 15772467302) (lf 12147925125) (lf 12147925125)) (lf 8855301943827363070096) (lf 118761685827734) (lf 3293453)) (node (lf 10403111055) (lf 16980123837) (lf 14967070935) (lf 3162443))) (node (node (node (lf 13221601413) (lf 12885426211) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 14564237449) (lf 132507057627309)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 62128917192781) (lf 1007675)) (node (lf 118207768879239) (lf 12416508055) (lf 136904298930329) (lf 3326241)) (node (lf 1297089471455625232) (lf 1581121) (lf 9445746397716005191840) (lf 3244381))) (node (node (node (lf 10134560903) (lf 1925283) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 2064579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 123709085556881) (lf 67077592039486)) (node (lf 17593863946248) (lf 106115288703145) (lf 1567305453124927572) (lf 3309867)) (node (lf 15100813457) (lf 141300197695665) (lf 61029808365639) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 88253503491431971867082756) (lf 11953940561512599404548) (lf 15638257833)) (node (node (lf 92919001325703) (lf 105565196386356) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 10182836929063844724740) (lf 15033262176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 106114751766673) (lf 990910679573102740) (lf 3252619)) (node (lf 12684845197) (lf 1423172670715281452) (lf 6510338139) (lf 3350935))) (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253730) (lf 14430036103) (lf 1941613)) (node (node (lf 11611021453) (lf 117660629778496) (lf 11611021453) (lf 11611021453)) (lf 8707709976289488437388) (lf 14966989007) (lf 2072789)) (node (node (lf 1237015) (lf 16107044971) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 15101272279) (lf 3227925)) (node (lf 14966513807) (lf 9298023808194401697964) (lf 53332690051153) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 1597603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26391030841352) (lf 972891882010476680) (lf 9298226494919463764140)) (node (node (lf 2951695242168969052168) (lf 15302418532) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11745419407) (lf 12396644407632502292496) (lf 141304224653533)) (node (lf 14429642899) (lf 12349390998) (lf 6376104027) (lf 3309861)) (node (lf 1581217) (lf 35738221944865) (lf 6913040483) (lf 3211615))) (node (node (node (lf 11208417415) (lf 2064419) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 1695939) (lf 1974385)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 16174948497) (lf 141304224686305)) (node (lf 119309428007061) (lf 136902151184553) (lf 123709890978005) (lf 3309873)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 60480052543558) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 131951059927056) (lf 548883) (lf 548883)) (lf 99517145063557) (lf 14295801989) (lf 16712081641)) (node (node (lf 92918464454789) (lf 117659824472116) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 14832738445) (lf 1007715)) (node (node (lf 117108257235091) (lf 16913268832) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 51682885648454) (lf 3326211)) (node (lf 990895282853200020) (lf 139101174472891) (lf 6376087639) (lf 3260741))) (node (node (node (lf 2483200005) (lf 15771828248) (lf 2483200005) (lf 2483200005)) (lf 15503532199) (lf 8486466157489704943750) (lf 13429734148749317144652)) (node (node (lf 13758734477) (lf 12885778496) (lf 13758734477) (lf 13758734477)) (lf 3288719375) (lf 13893165199) (lf 1745077)) (node (node (lf 1252047976952643590) (lf 2064491) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 32988906012708) (lf 14564384921) (lf 3277079)) (node (lf 999903581619568790) (lf 1432179870104240174) (lf 53332622934096) (lf 3244369))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 97318121824393) (lf 1044953874766004360) (lf 62129856897071)) (node (node (lf 114910844559501) (lf 1925187) (lf 114910844559501) (lf 114910844559501)) (lf 16040452239) (lf 14027448465) (lf 8255299679)) (node (lf 14429642887) (lf 12416622745) (lf 8255168603) (lf 3227943)) (node (lf 15100813465) (lf 35738289045536) (lf 55531981545509) (lf 3342687))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 876589) (lf 1925339) (lf 62129722499121)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 5704933395) (lf 141303956250817)) (node (lf 7969822186296669536392) (lf 1531963) (lf 16980353243) (lf 3227955)) (node (lf 811043) (lf 9445602263833815416992) (lf 131407277777063) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (lf 8412490009117514285188) (lf 56630687948871) (lf 9150666052579048063144)) (node (node (lf 11342520453) (lf 12080472116) (lf 11342520453) (lf 11342520453)) (lf 3984766962290204639244) (lf 5436465223) (lf 811059)) (node (node (lf 12147957909) (lf 131956697071716) (lf 12147957909) (lf 12147957909)) (lf 8855301943827497320616) (lf 122610110881991) (lf 3227913)) (node (lf 14966595739) (lf 12953559221) (lf 15101321435) (lf 3211591))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 15638143175) (lf 139104396091621)) (node (node (lf 11745239183) (lf 16913006656) (lf 11745239183) (lf 11745239183)) (lf 4228243471) (lf 1712209) (lf 17249018041)) (node (node (lf 10268893319) (lf 16913465464) (lf 10268893319) (lf 10268893319)) (lf 12685090997) (lf 16711885013) (lf 3244315)) (node (lf 35736342700049) (lf 1581247) (lf 141302345490641) (lf 3227987))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 128104984289445) (lf 876621) (lf 7449927727)) (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 15101206733) (lf 8188182622)) (node (lf 18143619768329) (lf 16711688377) (lf 122060556427418) (lf 3162411)) (node (lf 10805780625) (lf 106115557171377) (lf 55531914428452) (lf 3195245))) (node (node (node (lf 13745036271621) (lf 123156577386536) (lf 13745036271621) (lf 13745036271621)) (lf 876603) (lf 6241787981) (lf 62129655382064)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 1744981) (lf 1157563659344281792)) (node (lf 155037179535378) (lf 4228341787) (lf 139103322218701) (lf 3277117)) (node (lf 29140078370853) (lf 680003) (lf 1071984270166769830) (lf 92368640737296))))) (node (node (node (node (node (lf 155653) (lf 116557896908816) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 55531042086981) (lf 16175145191)) (node (node (lf 9740061023700435124228) (lf 131952670539816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433763) (lf 6241755149) (lf 141303419117745)) (node (node (lf 46730922074117) (lf 16913186902) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 50583239802900) (lf 3187075)) (node (lf 14698373275) (lf 1548349) (lf 16980353229) (lf 3277119))) (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 14430101703) (lf 1007723)) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 7449862223) (lf 2040021)) (node (node (lf 14295408773) (lf 131956831289446) (lf 14295408773) (lf 14295408773)) (lf 3959857203) (lf 122060220711062) (lf 3162383)) (node (lf 14966546583) (lf 12685058221) (lf 14967038159) (lf 3195211))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (lf 216195324652584968) (lf 15638143185) (lf 139104127590605)) (node (node (lf 1771031555610981269512) (lf 15033172035) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702671) (lf 53331750395921) (lf 17249050861)) (node (lf 14429659287) (lf 104465954029718) (lf 16711884953) (lf 3178789)) (node (lf 1297089473536073744) (lf 35738356260913) (lf 9445746397716005126304) (lf 3277149))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 1695949) (lf 1080995317913796814)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 132505178579089) (lf 141304224751857)) (node (lf 17593863929864) (lf 106115288703129) (lf 1567305453124927564) (lf 3326251)) (node (lf 15101075617) (lf 141300197695649) (lf 61029808365607) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 126453501706256) (lf 286727) (lf 286727)) (lf 88255274378863047984037892) (lf 14295867589) (lf 16175145189)) (node (node (lf 10268778631) (lf 12080144436) (lf 10268778631) (lf 10268778631)) (lf 1417261) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 10182981059645083369476) (lf 15772418144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 132504104607917) (lf 1761367) (lf 3260675)) (node (lf 14832328845) (lf 1423171021246464044) (lf 53332690001999) (lf 3178821))) (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 10847144907794593103878) (lf 15503777927) (lf 62129722662989)) (node (node (lf 13758505101) (lf 123158187999296) (lf 13758505101) (lf 13758505101)) (lf 1433647) (lf 16040730831) (lf 2072757)) (node (node (lf 47830433718291) (lf 16108052592) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 136904298930391) (lf 3326229)) (node (lf 14966841487) (lf 1564735) (lf 53332690051105) (lf 3342667))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (lf 26391030824968) (lf 1044949476048404616) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 15435874371) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452263) (lf 12396716465226540220432) (lf 16980484317)) (node (lf 1237127) (lf 12752044182) (lf 6241869907) (lf 3326245)) (node (lf 1843361) (lf 35738289143856) (lf 106993846205060452603936802) (lf 3244383))) (node (node (node (lf 13355901063) (lf 2064547) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 1794255) (lf 62129856946257)) (node (node (lf 3422740499) (lf 14227955796) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 132506252353681) (lf 141304224686273)) (node (lf 6789122479188201341064) (lf 136902151184537) (lf 139103322218715) (lf 3326257)) (node (lf 303139) (lf 9445602264933595545760) (lf 60480052543526) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106503696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 15369543813) (lf 136905372803241)) (node (node (lf 9731907717) (lf 123157382692916) (lf 9731907717) (lf 9731907717)) (lf 4094009381) (lf 15906480269) (lf 1007699)) (node (node (lf 12147925139) (lf 126459138850916) (lf 12147925139) (lf 12147925139)) (lf 132503030800529) (lf 51682885648406) (lf 3350935)) (node (lf 990895282853200012) (lf 12685107381) (lf 6376054863) (lf 3293509))) (node (node (node (lf 4630683653) (lf 131951596797976) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 14564253893) (lf 13429734148749317144620)) (node (node (lf 918828891648401540) (lf 15772155968) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 16040845519) (lf 1135043460841767092)) (node (node (lf 10268893331) (lf 2064619) (lf 10268893331) (lf 10268893331)) (lf 32988906012692) (lf 136903762043033) (lf 3293463)) (node (lf 999903581619568782) (lf 12953575611) (lf 53332622934048) (lf 3293521))) (node (node (node (lf 4764803079) (lf 15033172003) (lf 4764803079) (lf 4764803079)) (lf 128104984289447) (lf 647245) (lf 7584211023)) (node (node (lf 97317584773257) (lf 1597547) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 132506252353743) (lf 8255299647)) (node (lf 1253401) (lf 16711622837) (lf 4501428942933745877018) (lf 3260711)) (node (lf 12953329809) (lf 35738154827808) (lf 59930162274341) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 13087604776) (lf 13745036271623) (lf 13745036271623)) (lf 385059) (lf 1053962173398220994) (lf 62129789829200)) (node (node (lf 10403094675) (lf 16913170516) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 6107619411) (lf 141303956119745)) (node (lf 7969822190145161576584) (lf 4228358203) (lf 123709890928845) (lf 3277107)) (node (lf 1351843) (lf 1597507) (lf 130857454854342) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 56630687883271) (lf 1925227)) (node (node (lf 92919001391241) (lf 15772057652) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 6376005711) (lf 679987)) (node (node (lf 14295441557) (lf 136354743648356) (lf 14295441557) (lf 14295441557)) (lf 8855234388183685070992) (lf 122060287959238) (lf 3293449)) (node (lf 14966595735) (lf 139101174472885) (lf 123710025162959) (lf 3227975))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 14564253833) (lf 132507057823949)) (node (node (lf 13892722831) (lf 14227767363) (lf 13892722831) (lf 13892722831)) (lf 7449600047) (lf 62128917192783) (lf 16711884985)) (node (lf 1253527) (lf 846777897163456660) (lf 14564368537) (lf 3326235)) (node (lf 53328528744465) (lf 12953575599) (lf 141302345490593) (lf 3277139))) (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 745551) (lf 7449731119)) (node (node (lf 7674638247921714299016) (lf 16643981379) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 16174948557) (lf 8188182590)) (node (lf 18143619751945) (lf 12416524441) (lf 1810525) (lf 3195179)) (node (lf 12953329817) (lf 106115557105825) (lf 59380406452260) (lf 3244397))) (node (node (node (lf 22541129293829) (lf 125355600674856) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318609442) (lf 7315529805) (lf 141303419363537)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 51132995624981) (lf 1157563659344150720)) (node (lf 155037179789339) (lf 8254906427) (lf 15101305037) (lf 3309885)) (node (lf 55528357437477) (lf 811075) (lf 130857387475110) (lf 98965710602256))))) (node (node (node (node (node (lf 286725) (lf 117657408552976) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 55531042021381) (lf 132506789404841)) (node (node (lf 84122371432583) (lf 136350717116456) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 125359358771296) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 46734747664404) (lf 3195139)) (node (lf 10403094669) (lf 35738222026805) (lf 1826911) (lf 3309887))) (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 56628003266567) (lf 15503843527) (lf 1941739)) (node (node (lf 1207006484530044932) (lf 13087801408) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 15906349229) (lf 7449731087) (lf 2039989)) (node (node (lf 14295670933) (lf 136354877866086) (lf 14295670933) (lf 14295670933)) (lf 3557187603) (lf 123709622509781) (lf 3178773)) (node (lf 12819062927) (lf 16980091061) (lf 1008928926708973774) (lf 3244363))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 26391030841380) (lf 15638143113) (lf 139104127393965)) (node (node (lf 2951623176328392572936) (lf 15033983072) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040468655) (lf 62127843418129) (lf 17249050845)) (node (lf 1237139) (lf 12752191654) (lf 9150593986187843240088) (lf 3227941)) (node (lf 1319065) (lf 35738356260897) (lf 9445746397715736690848) (lf 3293533))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 1679555) (lf 1080995317913600174)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 16175079633) (lf 141304224751841)) (node (lf 101715094462601) (lf 101716973658265) (lf 1567303803656110156) (lf 3178801)) (node (lf 123705863905425) (lf 141300197630113) (lf 56631493189671) (lf 3244399)))) (node (node (node (node (lf 548871) (lf 9664552976) (lf 548871) (lf 548871)) (lf 88255274414894044026257412) (lf 15369609413) (lf 16712016101)) (node (node (lf 11342520455) (lf 13087703092) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 10268876947) (lf 131956428636256) (lf 10268876947) (lf 10268876947)) (lf 132503030833297) (lf 52232641470535) (lf 3293443)) (node (lf 846764701211852940) (lf 106115557187765) (lf 6510338135) (lf 3195205))) (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (lf 11745435815) (lf 127008023109831) (lf 62129722662957)) (node (node (lf 11610988677) (lf 125357211287616) (lf 11610988677) (lf 11610988677)) (lf 3288719399) (lf 14966972615) (lf 1876181)) (node (node (lf 47830433718279) (lf 16643981419) (lf 47830433718279) (lf 47830433718279)) (lf 29140480991253) (lf 123709622509721) (lf 3162391)) (node (lf 855771900466610318) (lf 4362592315) (lf 53332689952801) (lf 3178833))) (node (node (node (lf 1006706695) (lf 14228414548) (lf 1006706695) (lf 1006706695)) (lf 97318121824421) (lf 1044953874094915720) (lf 7584211047)) (node (node (lf 79724190736521) (lf 15436636262) (lf 79724190736521) (lf 79724190736521)) (lf 12819226767) (lf 15101206735) (lf 16980484285)) (node (lf 14429642887) (lf 12953526453) (lf 8255152219) (lf 3162407)) (node (lf 10805780625) (lf 35738289143840) (lf 1876069) (lf 3293535))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (lf 368675) (lf 1925327) (lf 62129856946225)) (node (node (lf 5570224147) (lf 15772319828) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 5839167571) (lf 141304224555201)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 15101305051) (lf 3162419)) (node (lf 319523) (lf 9445602264933595480224) (lf 56631426072614) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 16912613392) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 16175145129)) (node (node (lf 92919001325701) (lf 125356405981236) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 14295408787) (lf 15301697636) (lf 14295408787) (lf 14295408787)) (lf 132504104607889) (lf 47834259308566) (lf 3178761)) (node (lf 990895282450497676) (lf 16980091067) (lf 12913153249393756520526) (lf 3342661))) (node (node (node (lf 4630814725) (lf 136349643374616) (lf 4630814725) (lf 4630814725)) (lf 15503581351) (lf 14564335815) (lf 13429734148749316948012)) (node (node (lf 1216014783430656015) (lf 131954281152576) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4228243495) (lf 16040714383) (lf 2039929)) (node (node (lf 10268893331) (lf 136355548954736) (lf 10268893331) (lf 10268893331)) (lf 29140413874196) (lf 15101272277) (lf 3326231)) (node (lf 999903581619536014) (lf 12953575611) (lf 53332622835744) (lf 3342673))) (node (node (node (lf 1543626759) (lf 15033720928) (lf 1543626759) (lf 1543626759)) (lf 101716168335497) (lf 630851) (lf 7584210991)) (node (node (lf 114910844690577) (lf 1925315) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622121) (lf 123709085573265) (lf 8255168575)) (node (lf 18143619768341) (lf 12953526441) (lf 14967087323) (lf 3309863)) (node (lf 15100813457) (lf 106115691389105) (lf 59380406698052) (lf 3342691))) (node (node (node (lf 22541129293831) (lf 116559507521576) (lf 22541129293831) (lf 22541129293831)) (lf 483375) (lf 1679437) (lf 62129789829168)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 5839151123) (lf 141303419248833)) (node (lf 7969822190145161560200) (lf 4094124083) (lf 139103322218709) (lf 3309875)) (node (lf 1368227) (lf 565315) (lf 130857454854310) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 98966247473176) (lf 1597575) (lf 1597575)) (lf 8412526040113556504708) (lf 12027736550504854511682) (lf 893035)) (node (node (lf 10268844169) (lf 131953475846196) (lf 10268844169) (lf 10268844169)) (lf 15906250925) (lf 7449747535) (lf 67076786634802)) (node (node (lf 99516071190661) (lf 16913301604) (lf 99516071190661) (lf 99516071190661)) (lf 8855301943827497320592) (lf 999917878962077846) (lf 3326217)) (node (lf 14966595727) (lf 12953559213) (lf 15101321431) (lf 3293511))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 15637995657) (lf 139104396091597)) (node (node (lf 11745222791) (lf 14228676692) (lf 11745222791) (lf 11745222791)) (lf 4058562945784431820814) (lf 53331750412305) (lf 1153058409375531192)) (node (lf 14429659287) (lf 12819308711) (lf 16711950553) (lf 3277089)) (node (lf 53330676293657) (lf 1564859) (lf 9445746397716005191888) (lf 3178845))) (node (node (node (lf 4765048839) (lf 876579) (lf 4765048839) (lf 4765048839)) (lf 128105521225897) (lf 876623) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850316) (lf 16644595832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 14027432081) (lf 8188051518)) (node (lf 17593863946260) (lf 16711622825) (lf 53332555817045) (lf 3244331)) (node (lf 15100813465) (lf 141300197728433) (lf 1062977070777794724) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 6241755205) (lf 141303419363505)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783057) (lf 46734814781461) (lf 1157563658807279808)) (node (lf 1269907) (lf 4501284810151336230938) (lf 16980386013) (lf 3326269)) (node (lf 29139809902597) (lf 1614019) (lf 15638257893) (lf 105562780467216))))) (node (node (node (node (node (lf 548869) (lf 123154966773776) (lf 548869) (lf 548869)) (lf 55528894275589) (lf 11953868503918561476612) (lf 16712016103)) (node (node (lf 9731907719) (lf 16912810024) (lf 9731907719) (lf 9731907719)) (lf 1925307) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 46732801122309) (lf 126458870415456) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833321) (lf 50583239688212) (lf 3227907)) (node (lf 14832328853) (lf 35738221977645) (lf 53332690034775) (lf 3326271))) (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 10846892702916925472774) (lf 15503909063) (lf 1958123)) (node (node (lf 9731940485) (lf 116561118134336) (lf 9731940485) (lf 9731940485)) (lf 15906218125) (lf 14027448519) (lf 2072805)) (node (node (lf 7822230218758660702340) (lf 16913317990) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11289668610479358230546) (lf 14564384981) (lf 3195157)) (node (lf 14966546575) (lf 16980091053) (lf 1843297) (lf 3260747))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 22542538801160) (lf 1044953874766020804) (lf 8855504637150434525356)) (node (node (lf 2951695233922430500872) (lf 15301640259) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12819226791) (lf 62128917192721) (lf 17249050813)) (node (lf 14429642899) (lf 12752191638) (lf 1794139) (lf 3260709)) (node (lf 1319057) (lf 35738356162593) (lf 9445746396616225063072) (lf 3342685))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 1925325) (lf 1076488969238724782)) (node (node (lf 5570207763) (lf 125358553464916) (lf 5570207763) (lf 5570207763)) (lf 35737416605713) (lf 15101206673) (lf 141304224751809)) (node (lf 101715094446217) (lf 106115288604825) (lf 1567305453124878412) (lf 3211569)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 61029808136231) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 15771762704) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 13758931077) (lf 15638241449)) (node (node (lf 84122371432581) (lf 116560312827956) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 13758931085) (lf 9445818463007429755056)) (node (node (lf 99516071190675) (lf 136354475212896) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 52232641372183) (lf 3318163)) (node (lf 990879889287708812) (lf 12953559227) (lf 6510338127) (lf 3227973))) (node (node (node (lf 4630618117) (lf 10201423896) (lf 4630618117) (lf 4630618117)) (lf 11342766215) (lf 127008023044231) (lf 62129722466349)) (node (node (lf 13758472325) (lf 126456722931776) (lf 13758472325) (lf 13758472325)) (lf 4228259887) (lf 16040714439) (lf 1876149)) (node (node (lf 1252013892092182534) (lf 16644923512) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 33538661720085) (lf 16711885015) (lf 3211543)) (node (lf 999887088542466190) (lf 4362592303) (lf 53332555735073) (lf 3211601))) (node (node (node (lf 1543577607) (lf 14362001443) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 1044953874766020744) (lf 62129856897103)) (node (node (lf 97316511015053) (lf 876611) (lf 97316511015053) (lf 97316511015053)) (lf 16040583343) (lf 16174948559) (lf 1153060608667254972)) (node (lf 1761431) (lf 12416622761) (lf 6376087635) (lf 3211559)) (node (lf 12953329817) (lf 292768064666468384) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 105564391079976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 1794243) (lf 62129856716849)) (node (node (lf 3025491222364862709779) (lf 131955623329876) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695639569) (lf 6107603027) (lf 141303956250849)) (node (lf 7969822190145161576596) (lf 9150449853405299277976) (lf 14832853205) (lf 3195187)) (node (lf 417827) (lf 9445602264933327044768) (lf 60480052314150) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10200834072) (lf 1335429) (lf 1335429)) (lf 8412526040113757855906) (lf 1630279) (lf 16712016041)) (node (node (lf 10268778629) (lf 126455917625396) (lf 10268778629) (lf 10268778629)) (lf 7315365933) (lf 1695823) (lf 811091)) (node (node (lf 10268876933) (lf 15772450916) (lf 10268876933) (lf 10268876933)) (lf 7084346957107568115856) (lf 51682885550102) (lf 3211529)) (node (lf 990895282853150860) (lf 106115557138605) (lf 123710025195735) (lf 3162439))) (node (node (node (lf 9463472261) (lf 16912678936) (lf 9463472261) (lf 9463472261)) (lf 15503515783) (lf 15638077639) (lf 13429720636300764741676)) (node (node (lf 9731956871) (lf 136352327729216) (lf 9731956871) (lf 9731956871)) (lf 7449468967) (lf 8781650092566125265038) (lf 17249018073)) (node (node (lf 118207768879251) (lf 16913399920) (lf 118207768879251) (lf 118207768879251)) (lf 32988905898004) (lf 123709622493337) (lf 3195163)) (node (lf 1318945) (lf 12953575599) (lf 53332488618016) (lf 3162451))) (node (node (node (lf 2617368583) (lf 15301640227) (lf 2617368583) (lf 2617368583)) (lf 128105521160359) (lf 745549) (lf 7449927759)) (node (node (lf 6493974569610265067656) (lf 16107044931) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 132505178595473) (lf 7449862207)) (node (lf 13745439023113) (lf 12953526425) (lf 14967070875) (lf 3326247)) (node (lf 15101075617) (lf 141300197744825) (lf 59380406698020) (lf 3178861))) (node (node (node (lf 22541666164743) (lf 117659019165736) (lf 22541666164743) (lf 22541666164743)) (lf 876591) (lf 5436448837) (lf 62129789599792)) (node (node (lf 84672462880915) (lf 125358687682646) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 1157563659344281824)) (node (lf 155035032051730) (lf 4228341811) (lf 15101305045) (lf 3178813)) (node (lf 1351717) (lf 581699) (lf 127558852591782) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 12027664488512300269574) (lf 909419)) (node (node (lf 11342585993) (lf 136351522422836) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 6375989319) (lf 2072825)) (node (node (lf 117110136316053) (lf 15435915366) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497287824) (lf 122060287959190) (lf 3178765)) (node (lf 14966841505) (lf 139101174472877) (lf 15101321423) (lf 3342663))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 14564335813) (lf 139104396091565)) (node (node (lf 927837190414786694) (lf 14362001475) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702695) (lf 62127843434513) (lf 1007707)) (node (lf 10268893319) (lf 12819308695) (lf 15101272217) (lf 3293473)) (node (lf 53330676293649) (lf 1564847) (lf 8302034753247350751392) (lf 3195229))) (node (node (node (lf 2582715319200744800263) (lf 1335403) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 6789194545579406164104) (lf 876635) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 2064451) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688721) (lf 132506252353741) (lf 7382745150)) (node (lf 13745371906056) (lf 16711622809) (lf 53332555767885) (lf 3260715)) (node (lf 12953329809) (lf 106115288670369) (lf 1892455) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 11275165736) (lf 22541666230281) (lf 22541666230281)) (lf 1417379) (lf 7315497029) (lf 141303419314353)) (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 51132995510293) (lf 1157561459784024256)) (node (lf 1532059) (lf 12819341499) (lf 14832804045) (lf 3162431)) (node (lf 55528894308389) (lf 1630403) (lf 128108608659625) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ee20c858b0a21 0x48410983a30675 0x484108833a927b 0x25062768512927f) (w 0x112a4a1c6930db9 0x1ac420a49458c12 0x41419949478d5e 0x95412883e69293)) (q (w 0x252e32686da84ab 0x25362cf859908e5 0x140a4a7c69b0a25 0x4e4011495189da) (w 0x108c28e49538266 0x1f9c3a949558b36 0x228431c88948ea7 0x18e44734957913a))) (q (q (w 0x24e24acc8ef11e6 0x2576352895b8d56 0x1b9e37386e51155 0x1b9c48886f31171) (w 0x24440eb88b88dcf 0x25860e8817292bf 0x258e1b2836310dd 0xeee1da83bb0511)) (q (w 0x17a24b2c1cf02e5 0x14fc48749678b92 0x14f441449698a86 0x1e8a4b5c969106a) (w 0xd9c4b2496d8fe2 0x14fc29d88e492df 0x14fc29888f492e3 0x21e44b788aa92e7)))) (q (q (q (w 0x1af24b7c17303a2 0x183c45649758c2e 0x14ec453497790de 0xd5c1ad886e92f3) (w 0x206c1aa881e92f7 0x8c42fb497d92f6 0x21bc457842712ff 0x109c2fb49819152)) (q (w 0x260430488ae9307 0x109c290498190de 0x261e2ce851e930b 0x14124c4c6930db1) (w 0x14fc455498b89da 0x263e214851c931b 0x4ba39bc7f10e6d 0x7140d649918e5e))) (q (q (w 0x26560e2816a9327 0x14224cbc3030511 0x76c0b549998816 0x26760e281ae9337) (w 0x1b624cfc4e50b8d 0x1a7c45049a18d2a 0x18e436749a38d4a 0x1c3e3878732934b)) (q (w 0x1a7c399c6a911e1 0x22241b3886c934f 0x1aa4447496392c6 0x1ea24d5c6ab1353) (w 0x9ec23087610f9e 0x1aac34f889e935b 0x26c62148022935f 0x1d8a4d9c3ab068d))))) (q (q (q (q (w 0x14823b1c27b0e26 0x8bc1a149b58852 0x17624dcc3b9136f 0x7140b649bb8d32) (w 0x26fe32686de937b 0x27061a8835b10d9 0x12162268485089d 0x4bc39ac7130e69)) (q (w 0x271614d82889387 0x237643388dd0045 0x1b3a4e3c35b10fd 0x272e2c189c98c7a) (w 0x273629885431201 0x22224e7c22d0685 0x26c24e8c89303ce 0x7d413249b187fe))) (q (q (w 0x18a436749d383e6 0x275e2ce851c93ab 0x1b724ecc6bf0db9 0x185443249db8d2a) (w 0x1a6c28249dd93a6 0x1d863b0827a93bf 0x2786304823304cd 0x1a124f1c4af0ccd)) (q (w 0x8c41a449e5891a 0x2144460895293cf 0x7d41a44953827a 0x27ae1d083f093d3) (w 0x7fc19b49ed83b6 0x27c604e816c93df 0x5d24f9c1ff0661 0x155c2d249f5822e)))) (q (q (q (w 0x27e62c6851093ef 0x1f8a4fdc69b0665 0x27f632e846112da 0x1c1a4ffc1c70369) (w 0x4c3ae8a018fda 0x28160ff82449407 0x11840098a010f49 0x281e23e85b09403)) (q (w 0x16da504c7ed0f49 0x15c42ac4a0b837e 0x283e0c08558941b 0xa22506c1811419) (w 0x12521cac395074e 0x7fc2ec4a11808a 0x1c4638987109427 0x118438f87ef0f41))) (q (q (w 0x1a5c2ea4713814a 0x13b44fc471f8a02 0x13b420b89f8942b 0x28660ff85da942f) (w 0x1924346829d0d09 0xe741dd46498d0a 0x72450dc3f107de 0xeec1c783ea943b)) (q (w 0x131c2da4a1f8512 0x1c2438380129443 0x1c2634d85028e0f 0x288e16382bf07d1) (w 0x91a384c7090669 0x5fc0d84a25843e 0x28a603f8160944f 0x572515c7630fd5)))))) (q (q (q (q (q (w 0xeac36d4a2d8252 0x28c60bf8192945f 0x1c22501ca0304f5 0x1a541994a33820a) (w 0x1d763ae827a946b 0xa223d2c7a508c1 0xe4c1444a37871a 0xbb450243938746)) (q (w 0x28ee4ef83349473 0xcd251ec1c701c1 0x1c040094a3f820a 0xee41f347018e06) (w 0x109c50b89028e07 0x29060948516942f 0x290e0f581ef147d 0x1fc4522c7810761))) (q (q (w 0x16d2523c4610f46 0x1a7c50b4a498976 0x292e2c685b2942f 0xaec32e83ad1455) (w 0x16d2515c6d90dba 0xbbc0654a4d8972 0x293e0dd807f098e 0x58a35cc6b9068d)) (q (w 0x285c4794a518202 0x7fc1234a178d3e 0x29560be819094a7 0x21da52bc30d01b9) (w 0x5f407b4a598b1a 0x285a52ec11514b7 0x23c06c4a178d46 0x29860be81ac94bf)))) (q (q (q (w 0x1f22531c5430d79 0x297a3e4c46112da 0xb2405f496d814e 0x2996050817494bf) (w 0xf4a533c1290a29 0xe5c51b4a6985d6 0xe3c1ce8288872f 0x28de32a86d8873b)) (q (w 0x16fa535c35f14c5 0x10042844a6d8b3a 0xd7c09d834694df 0xcd434c85d694e3) (w 0x29d634b85e894e7 0x2e406f4a778a2a 0x29ee32686d894f3 0x148253ec5970a35))) (q (q (w 0x24cc1cb4a7f8292 0x17242f54a818736 0x1e363f8878c9507 0x2a16035806d0691) (w 0x26b2543c4af0cc9 0x16f2544c6570cb2 0xb1c11c4a8b8ab6 0x2a3e0318172951b)) (q (w 0xd241a38a851519 0x17a2546c1430a42 0xbfc50f4a918c9a 0x19d250fca1b0616) (w 0x1a442f44a938c9a 0x2a5e26c85c6952b 0x18444954a998af2 0x223444d894c9537))))) (q (q (q (q (w 0xfc418583ba929b 0x16742e24a9d87d6 0x2a860a189e8953f 0x15b42e04a8d951a) (w 0x18444774aa38b2e 0x2a9e04b89f4954b 0x5ba554c1290691 0xeea555c1730072)) (q (w 0x2ab61f583f10612 0x1252557c2350689 0x5fc1c04ab18802 0x1496292851e9567) (w 0x23a255ac17f0321 0x271255bc8ef0c9a 0x1942fb42c18582 0x1c463888012938b))) (q (q (w 0xd2255cc2ff072d 0x8dc1a44abb80c6 0xfbc1db8396957b 0x2e40da439787e2) (w 0x2b0605b80de957f 0x2b0e1a382c70691 0xd0a562c42b089d 0x1b7c563c21f0756)) (q (w 0xbb417588109593 0x2b3615f83429597 0x20ca567c5c90bd9 0x12da568c7f305de) (w 0xbbc4774ad38176 0x180c2274ad59006 0x19c06b4ad789ca 0xeec1f74ad980c6)))) (q (q (q (w 0xe441444adb83ae 0x2b341f74add873e 0xee41a14acd876e 0x2b5e2158ad695bf) (w 0x10242308a090f1d 0xe5c55c8a9c9413 0xfc14f8218872f 0x8660338a5e807f)) (q (w 0x199a01fc1f3007d 0x189c33146678c4e 0x10c61ff84308cc7 0x251a20ac3fd0829) (w 0x14a44aa494787fa 0x8e60fa823892ab 0x191a332c6270cc9 0x7cc10a46478c4a))) (q (q (w 0x86e0f9821a842b 0x85a10ec1f30439 0x189c4f1421783e6 0xb060f982c093c7) (w 0x18c252fc627150d 0x187431b46318c3a 0x18d630e86348c6f 0x89a319c61d0c65)) (q (w 0x7b4115422783da 0x8a60f682288457 0x13da193c1ef064d 0xfd420444f787f2) (w 0x107e1fb841e8813 0x108220ec3f70839 0x7ac104442187ee 0x101e1fa84068413))))))) (q (q (q (q (q (q (w 0x172a32ec61f0cb9 0x7ac10545cb8c42 0x8360f5820c8417 0x27824dcc14b1371) (w 0x7644b649e1811a 0x2a1e29789b492db 0x2a2255cc1d31559 0x1c340094a898c3e)) (q (w 0x1c1638280128e1b 0x9ea009c70b0025 0x1d6c13d470b8eb2 0x9ee3af827a8eb3) (w 0xc9a3adc771064d 0x1dbc193475f8ee6 0x1dc63ba83268edf 0x1182193c76d064d))) (q (q (w 0x1e8c230476d8f42 0x1dd63d384608ee7 0x11823d0c7a908c1 0x1ee427b44618f56) (w 0x1e9e3dd84f68f47 0x172a27bc7b709ed 0x1f4c2e547a98faa 0x1dfe3f7877e8b97)) (q (w 0x1cb2391c7ef0e45 0x1fbc3a6472d8fde 0x1e5e3f787968e9b 0x1c2a3d5c7ef0fc1) (w 0x1fbc193470b8fde 0x1db63f7876c864f 0x172a27bc7ef09ed 0x1fc439345cb8fde)))) (q (q (q (w 0x1ede3f887be8e4f 0x1c123dcc7f10fb1 0x1fc43ac47058fe2 0x1dbe3f8876e8eb3) (w 0x1c623b9c7f10ee5 0x1fb439447198fda 0x1d163f687448e53 0x1e3a3a8c7ed0ea1)) (q (w 0x1fb43cd478f8fda 0x1d6e3f6875a8f37 0x1d1a3d1c7ed0f45 0x1f9c3c847478fce) (w 0x4e3f380128f23 0x1dd213dc7e704f5 0x1f3c38d47758fce 0x1c863e787208e37))) (q (q (w 0x1e4a39fc7cf0e7d 0x1f3c3ce47938f9e 0x1ece3e787b28f3b 0x1f323ddc7cf0f89) (w 0x1f3c38647bf8f9e 0x1e863e787a08e1b 0x1d2a3c3c7890f0d 0x1e2439d474b8f12)) (q (w 0x1d5e3c487568e77 0x1caa38ec7890e39 0x1e243be472b8f12 0x1d063c487408efb) (w 0x8a3b5c7890ed5 0x11a4011478991aa 0xff61fe802288d3 0x8a3e2c8d30045))))) (q (q (q (q (w 0xffc01143f387e6 0x1196232802287ff 0x8a237c46f0045 0x232401147cd90e6) (w 0x1f4e45e80228f9f 0x8a3eac8a50045 0x236401147d991c2 0x1f9e46080228fc3)) (q (w 0x8a3f6c8cd0045 0x231401147ef9046 0x208e44680228fe3 0x11ca011c8010045) (w 0x212423940218042 0x6600c84729003 0x200200ec01d08e5 0x21843c4447390c2))) (q (q (w 0x1f1642f87c48f13 0x26e21f9c84707e5 0x7c43d4480186aa 0x172e0f885ca8f53) (w 0x1f3a3e6c83b0f99 0x21343e947cf90b2 0x1f5642187d48fa7 0x1f823ecc86b0fb1)) (q (w 0x21443f347e190ca 0x1fb642d87ec8fcf 0x1fc23f7c8190fdd 0x20fc41147f190aa) (w 0x8e3fb80229047 0xcc23fbc1ff14e5 0x280a424c1ff1376 0x7f4439c3250646)))) (q (q (q (w 0x2372446c3370666 0x24bc00c801d0042 0x13942098450914b 0x4d446e48bd8c16) (w 0x2b2454148c1827e 0xa6c10e48c58c9a 0x8cc30489e104ca 0x139430a844e9193)) (q (w 0xa4423f89ac919b 0x234e2eb85d90c3a 0x235644e864d112d 0x16f246cc2f107a1) (w 0x8c42fa48e189a6 0xbbc03f824a9373 0x27861db83ee9377 0x29ce5568add05fa))) (q (q (w 0x2b260a88ad90691 0xf4a56cc78b080d 0xfc0cb4ae185da 0x13bc500403f8676) (w 0x13042db4ae389e2 0x2b9e0fb85d895cb 0x280a574c9df0665 0x912501c2210446)) (q (w 0xbf41444aeb843e 0x2a41444aed8612 0x2bc621385fa95df 0x11824ecc58913b1) (w 0x1f4a579c4bb0982 0x1afc36c4af58226 0x19ca57ccaf315ef 0x162457b4afb8c56)))))) (q (q (q (q (q (w 0x1c2c3bb838a95ef 0x19d257fc1fb15fb 0x912580c61d0c3e 0x2832581c1ed03d6) (w 0x51c07b4a0d8b42 0x204a582c11302fa 0x2c1e433892f15da 0x2c2609880130e61)) (q (w 0x92408180fd00b2 0x2c2e581816302c2 0x18da586c34d07cd 0xd1a587c7a10fba) (w 0x2c4e0a78b118772 0x6dc5164b15869a 0x2c662ae8500962f 0x2c6e2ae85890b65))) (q (q (w 0x2c762e8822b0489 0x19da58fc55b13a9 0x1c41254b218c96 0x2b962af8ae49647) (w 0x17542eb8201080d 0x1db43de8564964b 0x1ff2594c549164f 0x16844524b2b838e)) (q (w 0x17245484b2d8b46 0x7401087d4965f 0x174c33c4b318032 0x1b042af89ac9667) (w 0x1b7c36e85b10ca6 0x69c06e4b3593b2 0x29c04980e0966f 0x2b060438ac09673)))) (q (q (q (w 0xec259dc55b0a05 0x2cfe3c38b3d8d82 0x24c00c84d101c1 0xd341a34b41814e) (w 0x2c361dc8b0c9687 0x7ac0f885d710ad 0x2d1e293851e968b 0x263a5a4c64d0ce5)) (q (w 0x2c5445c4b4b829a 0x16d25a6c6ab05da 0x2bcc23086770946 0x84c0244b4f9602) (w 0xa2407c8401014e 0x5fc28185010fb2 0x6c457180b70172 0x1c403e8077036a))) (q (q (w 0x2c2c582814f038e 0x161426384bb102a 0x21ac58185b30b6e 0x172411542139266) (w 0x18b40fd82450bae 0x2c2c1c5807704d6 0x15745a787570efa 0x2c0457283290426)) (q (w 0xf4c1e883ab06e6 0x237c48e88b9037a 0x1aac5a68b1511e6 0x5344da42138d62) (w 0x176c03e8406936b 0x168c28e4b0b8496 0x1c42088450969b 0x1aac1098902969f))))) (q (q (q (q (w 0x2ce456088dc8427 0x194411085ea96a3 0x51c0a688dc96a7 0xabc15986da96ab) (w 0xfe41fa850096af 0xabc15986de96b3 0x2c1456087d496b7 0x22d43fe84e91672)) (q (w 0x6dc1698b5d962a 0x1c025afc1bb037a 0x58412381ed00b2 0x1fc08180fd0ba6) (w 0x13bc26585030a02 0x1f5c3ee876d0f66 0x16cc23d849b0c6a 0x2d8630e8b590b6e))) (q (q (w 0x13a459c8ac10fb1 0x2d7c5b04b63960a 0x2a41dd4b5f8522 0x6f40db8b5c96c3) (w 0x187c36d4b5d8376 0x1641234b658c46 0x20525b3c07702c2 0x2d8e0db81bb16c6)) (q (w 0x132c3d78b1b0ee5 0x126c58a88b905d6 0x24c45b185b70b66 0x1c7c20186ab126e) (w 0x2d64169821316be 0x18d43dc876696bf 0xa4423d8b6385ea 0x1db43eb863496d3)))) (q (q (q (w 0x2db61488b6b8c3a 0x1a442e4865d0db1 0x9bc14688d316df 0x1dcc3b387e305ea) (w 0xbd4385876496e3 0x2dd601985da96e7 0x2d76169821316b9 0x132c5bbc76d0f59)) (q (w 0x2dee213851a96f3 0x1e525bec2910c69 0xfd401984070e22 0x2e06019816296ff) (w 0x4c4310873508c1 0x175a5c1cb670bae 0x1d6c3ae4b858c42 0x197436d4b8786ee))) (q (q (w 0x16140a78b469713 0x1f625c6c8f31717 0x2e325c7c1510292 0x2d7c5ae85b30d56) (w 0x2d7e1ba869c96bb 0x91a5c6c75b0d39 0x132a5c8c1ed03d6 0x16c2f64b938f66)) (q (w 0xacc1568a82972b 0x1f40818162972f 0x2e6e2e485d69733 0x140c283840315c5) (w 0x2a0419d4b9d96b2 0x17a25cfc34d13d2 0x2e8e24f8ba18946 0x2e525c0c07d1701)))))))) (q (q (q (q (q (q (q (w 0xcc2ec4b9580b2 0x11dc2034ba58402 0x2ea623d8b7c974f 0x1f6c3ca8ba70bb6) (w 0x2d125d5c7070e22 0x1752139c27316d2 0x8045ba4bad8b92 0x2ebe35588b896eb)) (q (w 0x1aac4984b9f973e 0x4a407c8b9e9763 0x42a5cfc16102c6 0x1d9c39387730abe) (w 0x58c15580e505ea 0x8045d88b9f02c2 0xca40fb828d0482 0x9bc2408b6a8217))) (q (q (w 0x176a393c8d30bae 0x15925d9c47d0902 0x1dd438387c301fa 0xec436d4bb58f4a) (w 0xbd432e826f176f 0x1e0c3b587e916ae 0x1dd423087a10d22 0x2db45cd85d70c42)) (q (w 0x15242d5810b1766 0x1bac451410b8b1e 0x1c4a5dcc8df11ae 0x2c2402a80c50906) (w 0x1c4e07282011762 0x1c4c5d98b6d1705 0x5840b18b9101ca 0x163c085807f05c6)))) (q (q (q (w 0x42e2d585a90a92 0x13ec2a580e709ed 0x17c07e87008e27 0x116c25284a10aca) (w 0x1a742e4865d08a6 0x12963d5815f0e26 0xd1c5c1c34d175d 0xeac1bb84a50252)) (q (w 0x1b043db86dd0db2 0xbd45b987670eca 0x90411e82011762 0x12965ad81eb051a) (w 0xd2a5b1c29116c5 0x3bc3824bbb829e 0xbd45b9876706f2 0x3bc2ae817a86f3))) (q (q (w 0x1cdc3c68705080e 0xde413783b10f02 0x1dc0ad8159168a 0x2eec10f824700fa) (w 0x1a5c31086dd0756 0x175c2ed86990d22 0x6ec2528bb316c6 0x19721bccb5b0426)) (q (w 0x2e1c24e869d0b92 0x1eac38986dd0db2 0x58c3b286c101ca 0x2ec417a8b7302c2) (w 0x2d6c194828d0482 0x15743c68ba685eb 0x127432e8b710fc6 0x1a443108b810db2))))) (q (q (q (q (w 0xbd45cd85d70bb6 0x11e45ad8b6904e6 0x2e0c56142738b6a 0x1fc0b08129173e) (w 0x1b74348872685eb 0x87c1a583ab13b2 0x4a417a81f7048e 0x1fc25e81611722)) (q (w 0x2d6c1bc85b504e6 0x84c5dc8b5d0216 0x2c9427f85d4894b 0x2d742d583788e27) (w 0x11545b185d486f3 0x2d6c1bc83f507f6 0x2d7410981bb0b56 0x1c9e31f83ba86f3))) (q (q (w 0x2dd42ed84ff1755 0x1f5c39681308f1b 0x2d9c3c68ba90f57 0x3945c882f503ee) (w 0x9cc03f816102c6 0x2d74109810b0b6a 0xe6c4ea410b86f2 0xfec46f88a30baa)) (q (w 0x156c252810b07ea 0x12045b6410b96ba 0xeb43f18b8884e7 0x1a4431089ad0ee6) (w 0xbd65d985d71736 0x18745be87630fbd 0x188c30f86d886f3 0x1e3634886d8894b)))) (q (q (q (w 0xde413983ad13b1 0x2e6c3488a2a964b 0x28ae2528b250bae 0xeb434883790bad) (w 0x28ac24e86df0db2 0x17243894a2b88f2 0xeb436086db0cba 0x1e944d687e30f1e)) (q (w 0x1ac447947138ee6 0x58c389855f164b 0x163c13982f50482 0xb8416a81bd0a92) (w 0x1b7217ac8691262 0x1e32389c3ad0d82 0xde44d685d5093a 0x23cc58d84ff0e26))) (q (q (w 0x28ac12081630d62 0x21a417a85b508f2 0x2d7410986ab1262 0x42c17082d5037a) (w 0x2df43d5816085eb 0x11542ec85d50482 0x3400883f507f6 0x84c08581bd05ea)) (q (w 0x461cc833a801b 0x12042ea410b869a 0x115621385f285eb 0x1b623c6c5c91729) (w 0x1eae2c785b5093a 0x1a72515c61d1709 0x11c1fe4b5d8b9e 0x2d8e355891c808f)))))) (q (q (q (q (q (w 0x3b4281400d801a 0x743e74b6981fa 0x2bf25b8c0190042 0xf441e983731606) (w 0x8ac3ab879496eb 0x2ecc5b38b9b1616 0x2dd40fd8297048a 0x1f41254b0b87a6)) (q (w 0x149c4c24b758402 0x2c2c1d783d09703 0x1dca585c3291762 0x2d9c115874f0f56) (w 0x9145cd85d70d22 0x2c0c57e81fb052e 0x2ec42ae855f06e6 0x1aac46f4b678652))) (q (q (w 0x13a4301844a9707 0x2e0c1d78b66970b 0x3458583d307a2 0x3e40fb80109617) (w 0x2c963558b248023 0x2a025b3c1f70495 0x3825c4c39b10d6 0x13a418a83e716c2)) (q (w 0x21ac499881503be 0x1fc1a686ab126e 0x42a5b0c39900e2 0x2d9e0b180f916ce) (w 0x341098baf16c2 0x6f45d74b0b9616 0x2e7e1d586dc96c3 0x2c2c5b0cb1516c1)))) (q (q (q (w 0x11e0f980469617 0x1ec2598c8b31661 0x2e7426580fd0e0e 0x2e9e5ac807700fe) (w 0x1c7e23b847b0e3d 0x9241b982b515fd 0x2e9c1e983d10496 0x1c7c24d89311172)) (q (w 0x2c0c5cc85b70b66 0x3410983290d56 0x42a57fcb251616 0x2e9a085c1f701f2) (w 0x1c7c24d8b671762 0x2c0c5cc85b70b66 0x2c94585800d0426 0x163c36e400d95fe))) (q (q (w 0x365b0800c8427 0x37257fc6c10db5 0x12da585c0bb09ae 0x2ec26b865f085a) (w 0x87c1a54b618b46 0x2e9e01083fe96cf 0x2d8a5d5c79b0f49 0x1c9c347400d801a)) (q (w 0xb843b0472787da 0x8d42fa4bb985aa 0x1aac4814bbd8cc2 0x6400e87e6977f) (w 0x37a5e0c8fd0042 0x345df4bc383be 0x2d460e38b50801b 0x16d25dfc7131359))))) (q (q (q (q (w 0x15c44524bc596f2 0x7dc5124bc78b06 0x13a40e98726944b 0x2dea393c6eb062a) (w 0x109c2274b7b8a4e 0x133c26d88a49793 0x2f3605380dc9797 0x1e825e7c49b0b65)) (q (w 0x1e925e8c58f0b12 0x17e25e9c58f0b12 0x2c625eac65f084a 0x168c5984b1989de) (w 0x87c1244bd78b42 0x3625edc34517b3 0x130c2db4bdd8342 0xc2c17f82888987))) (q (q (w 0x108c2148ba68617 0x2f7e18080dc974f 0x24ac010801d0fc1 0x2f8e23b85d497c3) (w 0x2f9626e840f08a1 0x2f9e21185a30a35 0x121624284150899 0x2fa62748093089d)) (q (w 0x113a5f2c09317c9 0x111a5f5c08709d2 0x111a01ec44f007a 0x1e6c20f4bed882a) (w 0x11225f7c58f17a6 0x2e406e4bf1882a 0xefc5574bf38602 0x2fde255866497eb)))) (q (q (q (w 0x16d25cbcb9707a1 0x17420f4ba39746 0x10243c987dc97f3 0x2f3e5e785b697f7) (w 0x2ff624e84990bd1 0x29c3ea4ba39746 0x2ffe06f80e1016e 0xd12600c2e707a5)) (q (w 0x40c2834c03845a 0x1cc40974c05880a 0x1bc435e4c078026 0x302e09483429813) (w 0x167c606c4cd0b89 0x6bc16680be981f 0x4740ba4c118362 0xc2c4f04c13812e))) (q (q (w 0x305654e839115ba 0x261a60bc14302dd 0x271260cc52d027a 0x1bac60a49c580c6) (w 0x306e0a18520982b 0x16da60ec4c70cf1 0x1840ba4c1f898e 0x12e42254c2182de)) (q (w 0x1c043c584089847 0x195436089ac984b 0x144436f86dd0942 0x43408b87cc984f) (w 0x30ae50b85f29853 0x5aa616c3bf14e1 0x1f32617c117011e 0x1f32618c1450296))))))) (q (q (q (q (q (q (w 0x1a411c4c338226 0x30de10f8342986b 0xe3e1c78aed1439 0x1b6261cc1050a05) (w 0xe3c55c4c3b8ca6 0x2ae658a8a58871f 0x1a3a61ec5750d9d 0x7a45394c3f89ca)) (q (w 0x31060a8852094e7 0x30ca621c2f10ced 0x68c0c74c338242 0x13942e2419b8336) (w 0x140a622c5290347 0x1452623c5490a9e 0xfe41fb898b02ae 0x4142824c4987ea))) (q (q (w 0x31361fa83f91897 0x3134627cb831115 0x31162ce8c4498a3 0x22ea4fac09513e9) (w 0x7742e04c538a0a 0x315e16881b498ab 0x16f262cc9f9117d 0x142262dc4e50a52)) (q (w 0x175262ec1230822 0x170a62fc3fb07ea 0x17ca630c6e909d6 0xfdc4fc4c63884a) (w 0x13342df4c6587f2 0x1452634c59b18cf 0x17d2635c3f907ee 0x641f94c6d849a)))) (q (q (q (w 0x25c0b64c6f8042 0xfec1fa8a1298e3 0x316662c88c298e7 0x5c263ac3a10d9d) (w 0x145445f4c778142 0x31ee56788ca98f3 0x18f45f6c03d17d9 0x30fe61f84e50a52)) (q (w 0x45c0cb803702d9 0x147c2568520806f 0x31fe0e689f098fb 0xf424c3c52b130d) (w 0x31cc4384c8185d6 0x321604581729907 0x2a42643c1cb0b81 0x2882548c3fb07ee))) (q (q (w 0x319445f4c898376 0x3236045816c9917 0x323e37681e70b81 0x32462ce85291695) (w 0x3e4282811b1175 0x325626c85be9927 0x31ba64bc4e50b85 0x22f2637c8d1003a)) (q (w 0x167c2df4c99812e 0x165c2cd8c6e9937 0x327e050844e993b 0x16fa650c4270bf1) (w 0x1562651c57b0396 0xbb433b4ca58ada 0x138c05580e0994f 0x32ae04584689953))))) (q (q (q (q (w 0x1132656c42b0be5 0x2e9c6378a7f1956 0x3da655c8d1108e 0x26d42ab83f3021a) (w 0x3de0a18cab0a3e 0x147c1a3819f02e5 0xd2a655c143033f 0x236411c8caf8756)) (q (w 0x228c10a81bf04fa 0x32ac1ab835106b6 0x235c3ff88c30bba 0x13642448429084e) (w 0x114422684db09ba 0xd2a07bc0f70286 0x6fc1e883ab17b2 0x3064461448985d6))) (q (q (w 0x2a341ab88a30912 0x27443887ff130a 0x50c07b80710142 0x136464e851e81ef) (w 0x30660df88d88913 0x2f9426d87ff11ae 0x32ae2d0851e993b 0x32ac6378caf1939)) (q (w 0xd5c45185ed043e 0x109c46583fb07ee 0x113425384891186 0x12260a1809708a2) (w 0x25c244811702e1 0x314a07bc14301ee 0x296c1f9411f823e 0x59c0b280970116)))) (q (q (q (w 0x1226272845082cb 0x145407c81291379 0xfd41fc83f70a0a 0x26f435688ba937b) (w 0x59607b88bf02ca 0x26f646180f71915 0x299e1fc83f714cd 0x3dc45f816512c2)) (q (w 0x324c0b740f7937a 0xfe44de83f503a2 0x3e408f416582ca 0xfca08fc3f507f2) (w 0x5940308135012e 0x8c4132406181ee 0x59609f8c8481ef 0x232a4dec1dd02dd))) (q (q (w 0x17f430588d71522 0x50c63c406180c2 0xfe41fb8c538252 0x31e60ee88c298df) (w 0x170a645c1bf07a5 0x14c445f4c938972 0x230a64ec06118ca 0x1860308c9d0a7e)) (q (w 0x305264ec6e91349 0x8c463d4cb186ae 0xd6c641888a98f7 0x2846414cb386a2) (w 0x313e6398c4e9907 0xfdc6278c7b10e1 0x32cc0a18349043e 0x1844638c65117e)))))) (q (q (q (q (q (w 0x18464188c6989f 0x31e66278c7898f7 0xd6c63c8c7b02e5 0x1844638c7310e2) (w 0x31ca63cc14318e7 0x14fc63c88bf14ce 0x2b0a533cc4f1186 0x7dc19d839318de)) (q (w 0x2344423811f0bb2 0x18446383fb07ea 0x186533888b06a2 0xf2a032c0651835) (w 0x237a08fc3ab05a6 0x11040b54a678d52 0x314c0e2806102de 0xfe41fb850501f2))) (q (q (w 0x18653388bb07ea 0x14fc220c0a102e5 0x313e0ee816a94cf 0x231a030ccb300c1) (w 0x18646f80610d4e 0x235a629c7510455 0x14d462c4c6f9522 0x31661fc83f70a4e)) (q (w 0x31460308c511041 0x31466288c591175 0x111c01e848d0829 0x6401087d298b3) (w 0x1f4a639c8ed003a 0x199263cc10d022e 0x106450a4c7b858a 0x265e17b89969907)))) (q (q (q (w 0xe5433082fb0d0d 0x13b428a4cb38d9e 0x12042a48460996b 0x17b415b8226996f) (w 0xd744ba4cb98bd2 0x2b4e2688ad29977 0xdcc13d87790711 0x5642da4cbd8576)) (q (w 0xe8437586ce997f 0x3fc08387109983 0x7401087ee9987 0x72662c8310032) (w 0xa22663c4cd09b2 0x645f0437f86fe 0x4ec1a14be19256 0x86610c83571993))) (q (q (w 0x332e2bf856f17c1 0xe6021803904bd 0x5d2439c8730665 0x5aa666c0a10a76) (w 0xd46034ccf813a 0x13fc1998337064a 0x33462ff897e980f 0x2502669c4990841)) (q (w 0xedc6014cd58b1a 0x29c61d58a7099af 0x21a266cc2ed1605 0x53c1a44cdb8d56) (w 0x18d43dc871699bb 0x2d142ec847f0102 0x7ac005800510ae 0x144a002c26d03e2))))) (q (q (q (q (w 0x77c1f3426d9312 0x132c3d987e890af 0x11e436c87ab0cba 0x16340de85b50b66) (w 0x337e03f8162968b 0x2e42670c06502e5 0x185c5314ce380e2 0x339e0e783ea99cb)) (q (w 0x1fd2674c71d0101 0x12e427485b5037e 0x33ae25a86648feb 0x29ea3d3c7750f4d) (w 0x2240b54ced8b0a 0x91c41c4cef827e 0x336c521883c99e3 0x267e29f899e9487))) (q (q (w 0x33d63748cf383ba 0x9b24eac38313a9 0x1db43298593025e 0x11f42b187bd0e5a) (w 0x2c28185050a9a 0x169c42e8845001e 0x205c2be8cf510c6 0x7c40f7869d1486)) (q (w 0x191a005c86909da 0x1a9c007c493054e 0xcc41c186cf032e 0x336c41e81eb03de) (w 0x1cb629f8a6483e3 0x210466c883906b6 0x2c07c81f10dda 0x7742be8cf510c6)))) (q (q (q (w 0x2e521881710d2 0x2840f8c13b02d5 0x2176050816a908b 0x7c2532c071048d) (w 0x7c6422883919c6 0x10424786a70829 0x1004280855b032e 0xbac002404189f2)) (q (w 0x112c3058b911606 0x163428887f5082e 0x3364431885309da 0xd5c420804114ca) (w 0xcc41c1886903da 0x336c41e81f103d6 0x290c40b800b09da 0x7c41ad883903de))) (q (q (w 0xcd2002ca43102e 0x336c41e81eb03de 0x71400280f90017 0x1de2002ca43102e) (w 0x7be1c484090f22 0x339a0f8c0f914dd 0xbe453c477986ce 0x212c35488688f23)) (q (w 0x12a42e34005800a 0x20e635f869c8feb 0x16ca420c4790ac9 0x212a422c58d037a) (w 0x1a4c4fc484b8d52 0x19e2429c7ab0932 0xf4a431c48108f2 0x14bc35e4a43837a))))))))) (q (q (q (q (q (q (q (q (w 0x4de09b898494cb 0x5bc038835b19e1 0x2c07c81ed02da 0x14c409d81c503d6) (w 0x212a002c005109e 0x336c41e800b020a 0x1a3a002c005102e 0x27b2005c63d09be)) (q (w 0x14c44c241eb85a6 0x16002886883db 0x31da26fc3a11395 0x184410481786b6) (w 0x1ea61fd87a880c3 0x2ea22e5c3fb0b95 0x313403048218ce2 0x4de2988136907b))) (q (q (w 0x18226fc6eb09bd 0x14a4634484b9892 0x21a629f8c98909f 0x33ba537c61d196d) (w 0xd341cb4b0386b6 0x232600a88c8872f 0x29ca587c61d161d 0x6e46404a738dda)) (q (w 0x2ea60e38bfe9723 0x32ca5ffc6e9187d 0x9f41904c3f8c0a 0x234464431f863e) (w 0x1c7e23c871e8643 0x121622680450909 0x2326442809f1025 0x31262ae855f08c1)))) (q (q (q (w 0x65a509c5c91425 0x3136367800f801e 0x91a634c2070669 0x309263bc22300ee) (w 0xc343474c25800a 0x28dc4394c998c7e 0xcdc19982050d2a 0x19543b04a37800a)) (q (w 0xc9419186d90e1a 0x18b42e983350d2a 0x245c5b84cb3800a 0x32de095851296e3) (w 0x15dc66cc1e30b8d 0x336e37a84e50a6a 0x338e044822f04c9 0x144409584191401))) (q (q (w 0x1752500c0051282 0x1c940844ce78c56 0x2172392c0050e02 0xa34106436586ca) (w 0x4e409987f099df 0x175414a863499e3 0x170267bc6970bb2 0xd541a147f58fea)) (q (w 0x153c2d84cf98772 0xadc33b4cfb8a96 0x1a4c61d4cfd855a 0x33fe08287f69877) (w 0x19cc33b8291161d 0x1c1c03b820a9a03 0x3002681c0050e8a 0xa8c1bf4c018372))))) (q (q (q (q (w 0x26740c78191059a 0x18b44d642a38362 0x142ec85d708fe 0xdfe2138a7c859b) (w 0x267600a808717e1 0x29f635f85910db1 0x10825f8c1d5035d 0x164c4d64d058f3e)) (q (w 0x2522683c0050b22 0x135400c49498646 0x11e42d94d0989c2 0x145444d0b8b6a) (w 0x2cd60028b349513 0x280a446c0051119 0x144694a03800a 0x1c06002870091a7))) (q (q (w 0x1c12009c0050025 0x145714705800a 0x1c46002871095c7 0x1c32383c0050e0d) (w 0x143b0470d800a 0x1d8e00287628ec3 0x1c2a3aec0050eb9 0x143ac470b800a)) (q (w 0x9ee002827a8eb3 0x2c225cec0051739 0x145df4b09800a 0x26b600289ac977f) (w 0x2ee25c3c005170d 0x145b94bb9800a 0x2bf60028afc96e7 0x2dfa5dac0051769)))) (q (q (q (w 0x141bc4b7f800a 0x309e0028c2686f3 0x301a65ec0051979 0x144394c07800a) (w 0x160028cc290e7 0x99a661c14f130d 0x2372686c089045e 0x23da687c10d022e)) (q (w 0x17f422a4d118d5a 0x2de417389ac9a27 0x345e2da8d0b1a2b 0x346611885ff0be9) (w 0x284c2eb847f0c69 0x1a2268dc1ff0b92 0x1c5214dc2a10536 0x1c5604182a18e02))) (q (q (w 0x3476105870d0e91 0x347e3ae8751044d 0x16ca690c5930dbd 0x1b7a691c5870aba) (w 0x743f84d258b1a 0x349e48580210032 0x34a631e84db0d09 0x34ae2c185711989)) (q (w 0x147a696c6990bd5 0x6640cb4d2f8292 0x7fc19a4195832a 0x99c01d82608333) (w 0x2b0e1a88ac29a63 0xcc419980311a39 0xa9414e83ec9a67 0x304e1b18c12854b)))))) (q (q (q (q (q (w 0x27c24c8c7051321 0x39439249f18a62 0x162c2c387a48e4b 0x34de159865c9a6b) (w 0x1af269cc35d068d 0x8c42fd4d3b8c0e 0x3d4059818c9a7b 0x5d40b78789013a)) (q (w 0x4144188aa71842 0x3d6233828101f2 0x189431384e50d09 0x156c36789329a7f) (w 0x15dc2e04d418c4a 0x93421985dc9a87 0x189431385f50be6 0x7fc2ee89169a8b))) (q (q (w 0x87c219824503ee 0x189431385f50be6 0x189c12c8c6c9a8f 0x31b63138cac84b3) (w 0x1082656c1191061 0x5ba6a4c7a50f36 0x4fc3c44d4b821a 0x7fc3844d4d826a)) (q (w 0x1a9c2ad8b711a9f 0x11c423684670d9e 0x4140af4d518c4a 0x355610f83449aa7) (w 0x245c6abc6a71265 0x356e0a587889ab3 0x11ec5bbcb770991 0x19dc53e858d0b26)))) (q (q (q (w 0x186c3268a9304da 0x19411c4d5d91a2 0x25942ef82850686 0x357e298813d0772) (w 0x35860ff8d550489 0x357c662800d1136 0x22042e683b905a6 0x119c23684711782)) (q (w 0x105c5974d5f9ab2 0x24ac30c844f1ac7 0x1fc407831509ce 0x173444085df00e2) (w 0x359635a85291ab2 0x14b40f3814302e5 0x2f6c0388d651062 0xee41698d5f1216))) (q (q (w 0x11b42388bc11102 0x4146a84bdb88ce 0x30f435588ed1136 0xd3444d4c3d8c4a) (w 0x359412581ff1aa3 0x357e6ac888105a6 0x2cbc33b84171845 0xc5449586190c9a)) (q (w 0x92c038807f101e 0x226c0ff8a130802 0xb4c6af8d27001a 0x2f0444085cd0bbe) (w 0x1ad4233846d08e2 0x20c2611cbdb1ab2 0x2f6e5ed8c2306ae 0x308e1a28c35068d))))) (q (q (q (q (w 0x91410f814f0685 0x35641dc82d303fe 0x11b42388bc11102 0x2f6c497835908ce) (w 0x2f6c49786a51136 0x2d0c61a834497b7 0x177c1dc8285186b 0xc546ae892a9abf)) (q (w 0x2204169807f101e 0x4ec4184d6597b6 0x87c1a181291aca 0xee416982450496) (w 0x226c4408d5903fe 0x55c4a84d5f9abe 0x1b3c6b288ed0ab6 0xd5c66289330d52))) (q (q (w 0x119c16981ff0496 0x2204312847108da 0x357c1ec83e117b6 0xf666af8d511ab2) (w 0x131c33b4bdb86aa 0x2dc46aa8a829aa3 0x11c423683b90d4e 0x24cc3268bdb08ce)) (q (w 0xf661ec83111256 0x13b447685751265 0x171c2e285850a22 0xc6c27381e917b7) (w 0x17d42f98231082e 0x23f414282811a7e 0xf64490862708aa 0x226c5028b709aab)))) (q (q (q (w 0x4a44768b430d5a 0x105c4408517142a 0x17d42f9821f0462 0x11c4236846705a6) (w 0x115447e83b90b1a 0x357e1ec89210c4e 0x11b42388d551a4e 0x4a45a14d5588ce)) (q (w 0x23b46a38cb51136 0x242c11885351102 0x115447e8d5f0bea 0x189c1dc82d3082e) (w 0x35542f983d91242 0x351e31383d91242 0x2bc2682c7111a09 0x2bc61ec89210c4e))) (q (q (w 0x29061a584171481 0x4a44a04d558bf6 0x1ac45a188ed1abf 0x355410f8a051136) (w 0x18242fe888116e2 0x11c4236846705a6 0xee41ec89210b1a 0x281444d4d558c4e)) (q (w 0x22042fe8b71001a 0x2f04578821f04a6 0x11b423382d31aaa 0x2bc61ec892108e2) (w 0x226c6aac6ab1265 0x2dc46b3ca051acb 0x94c44085fd1ad3 0x11b423382d3043e))))))) (q (q (q (q (q (q (w 0x35ae1ec892108e2 0x10e421b8bdb11f9 0xc6c0f48417084e 0x2bc448582850502) (w 0xf644908d6b0bf6 0xf6449086030c4e 0x119c2368471198a 0x24846a386091a8e)) (q (w 0xf841a241e987b2 0x2bc60f4831b8772 0x2d0c07881210f11 0x2dc4502889b0676) (w 0x220412281f70bfa 0x2bc410f8253046e 0x24841f083dd05a6 0x11c40f483b907b2))) (q (q (w 0x24ca1eec46708da 0x4a41a34b718d52 0x1ab44768cb517b7 0x17cc20b845511fa) (w 0x2bc410f8d690c4e 0x7a41f082d31102 0xf6449083dd0772 0x7a6233846d08e2)) (q (w 0x7a44dcc6271371 0x7a61ec892107ba 0x96631282590bb9 0x5d41f283db1a81) (w 0x1004282850101f2 0xd9c0508d4504b2 0x24840f486ad11da 0x13b4476425987b2)))) (q (q (q (w 0x1154356825911fa 0x9661ec89210c4e 0x33340948cb511d9 0x87402181cf02d6) (w 0xa042fc8265082e 0x23f405083670652 0x964118862708aa 0x9661ec892103d2)) (q (w 0x4a40a18cb511f9 0x23b420b8357068e 0x281448b86ad0be6 0x17d43138881043e) (w 0xee431382d304b2 0x9660f483d91242 0x7a21edc5fd122d 0x28141ed43dd86ae))) (q (q (w 0xee41ee8cc887b7 0x45c0b543dd83d2 0x2bc66a6834687cb 0x22041ee821f07b5) (w 0x9641ec892105a6 0xf762ad85b687b7 0x248412c860907b5 0x4ec5a1425987b2)) (q (w 0x96444d81e90772 0x43c08e878883d3 0x1a60348a8e84b3 0xc621ecc357182d) (w 0xa1414086030c12 0x13ac34243db83d2 0x189c615890b0dde 0x1ac44764a8f8c4a))))) (q (q (q (q (w 0x17ca60bc51109da 0x1ba44994ccd8c4e 0x189c6a2c4eb0d0a 0xa0418b83190c4a) (w 0x20c26a3c1e9050a 0x23b41d7853b168a 0x27e450a86931286 0x109c20b88fd0b1a)) (q (w 0x242c33480c10bbe 0xa0418b83191a8e 0x353614281e91166 0x11602280f307fd) (w 0x6c26b4c4271999 0x31fc0b98045067a 0x27409d81cd08a2 0xffc5a788ec808b))) (q (q (w 0x4a40a28cb502c2 0xdba19ec41710c2 0xf441d58347182e 0x11441881bd067a) (w 0x105c45982d310c2 0xc6418b84e90b1a 0x169414281e90502 0x17d46368d6911fa)) (q (w 0x242c238846d0c4e 0xc5c18c8a8f1a8e 0x35340f482850502 0x4341ff4045999a) (w 0xcf60ec816d022e 0x112547c9910a29 0x163447e404587b6 0x1141ed89b8969f)))) (q (q (q (w 0xf6e3138d3c808b 0x28429f813b12c1 0x24ac189880e982f 0x3572636c64d037e) (w 0x1b7c34885e90a1e 0xc4c495864d1296 0x11449082d3101e 0x33261ad8cc8999b)) (q (w 0x11449082d31ab9 0x1a0c33c892a9a7b 0x84a6a3c2d30972 0x7a44598ba3078a) (w 0x2a0a6a6c0451242 0x2b8c5b58651044a 0x13bc468861b135a 0x1c2c1d7894a844b))) (q (q (w 0x158c37487bd1256 0x1b3c1128d4d1216 0x1a4c277855b0902 0xcbc10385050a0e) (w 0x189430d85d90baa 0xe0c02289210b92 0x23b44998385070e 0x8960f488b316e2)) (q (w 0xc74273809f08a1 0x15f429486cf0dd2 0x7a431282850502 0xb342ae87089a9b) (w 0x65c327865101f2 0x35406886770ba6 0x27c22884b91a8e 0xa14140892b063a)))))) (q (q (q (q (q (w 0x7a416988d10c36 0x100402289210b92 0x105c54485e881a3 0x203c22381bf1636) (w 0x1b3c06883130d06 0x7a445988d10c4a 0x100402289210b92 0x12e450540d18806)) (q (w 0x189c1898685101e 0x3560f488b30c4a 0xc7404f8d630899 0x156c36280d51256) (w 0x2484142828101a2 0x34620081e9008a 0x5741e88129195d 0x14c44188105037a))) (q (q (w 0x10046a6890b01a2 0x2dc449988ed044a 0xb4c1c18387070a 0x355c48b81e91166) (w 0x282e294851e8d07 0xf2c6a6c3ab1775 0x7a445982d30d06 0x414516834a8d07)) (q (w 0xeac5b883c511da 0x2a0c3168d1e9abb 0x34f43268a93025a 0x6e440783131256) (w 0x33244188d5d07a6 0xb4c30d83ad075e 0x24840f488b30476 0x33326aec3ab008a)))) (q (q (q (w 0x1b3c374831d0182 0xf2c1c189330afa 0x189414282811aba 0x358e0f488b305a6) (w 0xb4c1e881bf1999 0x358c48581e91166 0x245c34188fd1aba 0x47c45946839aae)) (q (w 0xd3c1a2411f83d2 0x47e341889b023e 0x356a6aec6af122d 0xd3c1a4893f028a) (w 0x1a0c08f83831136 0xa4c14b85d6823f 0xe141c387628d07 0x358e34f89329ab7))) (q (q (w 0x274227492f925e 0xc8c1928a029ad3 0x4641a8816e9ad7 0x35be388879e9adb) (w 0x2fa453f8beb07f9 0x53c28f4be9888e 0x35c6294859d17d7 0x262c08289471135)) (q (w 0x251e200846711da 0x18943138d451215 0xa141408319062e 0x280a6a2c1e9023e) (w 0x186c4fc8acf09ea 0x52c0374d7391a2 0x1d726bac087016e 0x280c3838a830cb2))))) (q (q (q (q (w 0x35d420d878901c6 0x7ec1008d73082e 0x104448b85c90bb2 0xc5c468861b0d5a) (w 0x163438982850502 0x47c02289211102 0x10040f488b31a8a 0x1041d2889a9ae7)) (q (w 0x3e462481c7000a 0x320c4c585010836 0x35cc47684ed142a 0x1bec468861b0802) (w 0xc6418b84e90d0a 0x189c31282850502 0x47c02289210b4e 0x1060f48d451ac6))) (q (q (w 0x111c04e86a90a89 0x13a434286fb0896 0xa141408319062e 0x47c2d386270c4a) (w 0x1040f48d451ac6 0xeac4ff404191fa 0x1ac4fc80b71286 0x163402084170862)) (q (w 0x11c423688fd0b4a 0x47c1428281062e 0x35142d381e9008a 0x2fa421487888083) (w 0x27c4298810d022e 0xeac1e881bd1062 0x21840a781c70696 0x13a46a288b305a6)))) (q (q (q (w 0xa0408f8319062e 0x106020828503d2 0x245a035c5311ad1 0xa84040411f83fe) (w 0x27fe0de83d08543 0x1e2250ac58711f9 0x19a454d4be9821a 0x7a414282810632)) (q (w 0x2a6e02086170082 0x20c26a2c14f0a45 0x14a4298890b037a 0x22cc16983d11ad3) (w 0x10f419e4d7383d2 0x6f441889b50a42 0x53c6b98a9f1216 0x1a0433f831710c2))) (q (q (w 0x10414282810632 0x22cc16983d1036e 0x3e44f8468183d2 0x35343404d738666) (w 0x1a0412e8cdc8d03 0x280c12246818082 0x35de12e836e99bb 0x6f44408c3d1215)) (q (w 0x6e41c18ccd1266 0xd141d583d10796 0x23f416988311aee 0x22cc54d8d550d02) (w 0x2a6e020867f03d2 0x100c4ec8c830ed9 0x346c509890b0fae 0x1b3c44089170afa)))))))) (q (q (q (q (q (q (q (w 0x24cc476825d0d4e 0xe0c1c38b710692 0x186c1d583cb0276 0x23f416988d10c4a) (w 0x24846aa889b0d02 0x19a40f488b3008a 0xd2c54d80410cfe 0x264254dca9b0276)) (q (w 0xeac6054d1b81fe 0x30412e8ccd1a7a 0x2a6c495831d0632 0x7a402082850502) (w 0x8e2020c68111fa 0x3102128c06304a2 0x976293823900da 0x233418b899d0471))) (q (q (w 0xa042e68acf082e 0x87c49081e908ce 0xa14022804104a2 0x3d218ec4e516e2) (w 0x141444d83a90b76 0x1a5c1278d5d1a5e 0x17b411c84310f12 0x1ba4200841700da)) (q (w 0x22f469f8489089e 0x139418e89170c16 0x7a423682870502 0xa140208251043e) (w 0x2dc447680451242 0x94c12685dc80db 0x1be4545850081eb 0x29ec35384010b0a)))) (q (q (q (w 0x1a4434b84b901ea 0x2a0c2f58677122e 0x1b449583190c9a 0xb4c31282850502) (w 0x248435a8041043e 0x7a45b888ed008a 0x15f437486ce80db 0x18941e983831266)) (q (w 0x6e40f488b305a6 0x203c036853f1062 0x2a0c326892b0626 0x22cc020821f1ab2) (w 0x3d6022892103d2 0xb4c10f8d671101 0x1772126c04101ea 0x93448b860b128e))) (q (q (w 0x2dc4312852911fa 0x54140831900da 0x7dc02282850472 0x10410f8881048a) (w 0x560f480f505a6 0x1b400a853f1061 0x89448b40159216 0x350406a406d9aae)) (q (w 0xb4c33c8d471256 0x26b206ac4b9002a 0x234430d8b6b0ca2 0x16c46b48a1481eb) (w 0x35407a855d0b6e 0x100c068844b0972 0x1a0c1c2806d0802 0x23b414282510706))))) (q (q (q (q (w 0x105c54184a10b92 0x7a44598015159e 0x87c0228921122e 0xca435a86b30082) (w 0xf4a036cb711aae 0x2a0c169806d18da 0x87c0f488b3002a 0x355c48b80451242)) (q (w 0x281444082530082 0x245c020821f05a6 0x16ca00acd651aae 0x32b2020cc490dae) (w 0x544974045837a 0x1b608289ee802b 0x1d52068c2b51359 0x18ac4d640d58e1a))) (q (q (w 0x2aac5f441e98c5a 0x147447e422582de 0x16d409485850b1a 0x203c03f81bb02c2) (w 0x10dc22184e91102 0x1a2c25c86870c2a 0x242c00a86250c4e 0x1a2c272892b049b)) (q (w 0x24ac00a86250c4e 0xd3461a424f9062 0x38c05b878884a3 0x163c32b86d8850f) (w 0xea65ab8b72863b 0x22cc12786eb1265 0x1c2c3eb424f9256 0x119e3868bb8886f)))) (q (q (q (w 0x16ee0fd82e10495 0x17243c6850f1971 0x37c14387108ca3 0x2344038807d00ee) (w 0x2ee41244287802a 0x234430d870d1406 0x16ec3c680e5174a 0x1a062e4816102c6)) (q (w 0x57a359c14514b9 0x176245ec12b01fa 0x2b3a497c201080a 0x11824a3c2230836) (w 0x2ce4143499d8b26 0x203c26587b5038e 0x16d4685868100fe 0x17245d1858d0e26))) (q (q (w 0x180c490860b122e 0x189431380150d12 0x1c1a265c1bd1256 0x28fc3d2815d01d6) (w 0x186c5cc8b1b020a 0x2dc4476468191a2 0x2e6c63b847f0d02 0x3444d81ff1426)) (q (w 0x24842e48ba30996 0x1a243058603122e 0x220400a86250c4e 0x1ba4485824f037a) (w 0x132e418892b1266 0x15c01684831769 0x324065824902c6 0x15242c782eb00fe)))))) (q (q (q (q (q (w 0x13a42db85b5101e 0x234430d84cb0972 0x242c12781bd1102 0x20c449589330dd2) (w 0x15e272868a805b 0x543128627005a 0x24ac016824d1256 0x1e346ae402d9062)) (q (w 0x414081889b176a 0x23b42af88d10c36 0x24cc0b081630d52 0x32e31384551242) (w 0x10245a3850511d9 0x3b40948cb90b92 0x1e6c383815d083e 0x2f4c5da87510f1e))) (q (q (w 0x16142a488d10c36 0x9362c688fd0b1e 0x23b43568bad122d 0x9342af847d0902) (w 0x2484065807900e6 0x163c2c688fd08aa 0x16dc2da880f0a92 0x185434484b909d2)) (q (w 0x8ec00a86250c4e 0x24cc374890b037a 0x185434340cb9256 0x24ac127802d0196) (w 0x20c400a86250c4e 0x32e0828ae8805b 0x1d64126c3ad15fd 0x126411084c90f5e)))) (q (q (q (w 0x245c5978a830c5a 0x2a4c33b847b0d4e 0x2204176861b0c9a 0x93e41881b9005a) (w 0x4b4124805d1969 0x1e942308707050e 0x19e2265c8d10c36 0x2e3250ac62b0e3e)) (q (w 0x8ac0ff85cf0012 0x2a2e3a882490496 0x8ac28285d30489 0x13bc545807702b6) (w 0x1aa447644ef8ea2 0x26b435f84ef1517 0x18ac32a86530eba 0x186c33c86770c5a))) (q (q (w 0x20c438982ed11a2 0xadc3b144ef805a 0x1afc2dd82490db2 0x1ebc3da8773050e) (w 0x2ce4468861b0992 0x242c27381b7002a 0x1ebe38981b9101e 0x1442536c52914d9)) (q (w 0x2a2a54dc4991876 0x13bc54d87af0e3e 0x29b447e802d05da 0x15f40dc880f09ce) (w 0x13be48581b71062 0x118426582871179 0x23b450a88d10c36 0x164c2c885bf0a6a))))) (q (q (q (q (w 0x245c5ba84ef0b0a 0x93c53688fd0d4e 0xbb400a84e71672 0x203c0db802d1102) (w 0x242c418857d0372 0x2bf41b78d60849f 0xf046b1861b0d56 0x132e016888105da)) (q (w 0x1aac26583871135 0xeac1d786a7122e 0x93c1e983d106e6 0x24cc016888105da) (w 0x1bb41d08c3c849f 0x242c12788b31266 0x70a127c8311102 0x2c32265c4610e82))) (q (q (w 0x56c12544ef8732 0x29163ac8a448f5f 0x126c5c6c6530ced 0x2fa627385be974b) (w 0x1aac44d4c0b8a6a 0x16dc3b18af2986b 0xa5c6a083ad075e 0x1bfc1e88b1b0706)) (q (w 0x186c1e081bd07a6 0x20c42d3866911a2 0x226a61dcd63005a 0x15744d686ab1292) (w 0x186c32a866b0b62 0x18ac316883111a2 0x174c3d74c3d805a 0x16bc34985010a06)))) (q (q (q (w 0x30f23d7c6770db2 0x20c401687af0ca6 0x226c4a489ac987b 0x163433b800d0caa) (w 0x30f42d685890b1e 0x186c2e6862d0c56 0x30f6016883111a2 0x30f4620c6a7122d)) (q (w 0x31b615a8248987b 0x1b0459c89ad050e 0x203c36c86df03be 0x12e425d866b15e6) (w 0x234430d85b51442 0x2c6c61d88b3002a 0xb4315862d1062 0x34036889a850f))) (q (q (w 0x20c42e682870b1a 0x30f64998c3d1882 0x19543358cbd1669 0xb4468861b0f5e) (w 0x20c461e82971876 0x30ee0828d4e8f5f 0x16ac2c6800d1136 0x1ebe2e688310f5e)) (q (w 0x7fc0b180770d01 0x1634006889b020a 0x18ac3d782870b1e 0x310401688310b9a) (w 0x1b0452242879266 0x234430d8b350db2 0x2522340c24f005a 0x3457f889b06e6))))))) (q (q (q (q (q (q (w 0x16242c7858d135a 0x173431588d10c36 0x30d23d7c02d1062 0x16ac2838c3d820a) (w 0x32f624085b6995b 0x1ebc680847f195a 0x19c434085890b1e 0xbb416c82e50cda)) (q (w 0x20c412788d1050e 0x2a2c499802d1102 0x33fc6b2424f9266 0x2a2c41889331882) (w 0x93e440824f1266 0xa1e095812d0e21 0x26e2338c07d0e0d 0x1ebe49086818c12))) (q (q (w 0xb433b89b98c9a 0x105c1ed4cad849e 0x333628883db9242 0xb435f84f314f6) (w 0x186c5bb4d3d849e 0x2a4c3d74b7791a2 0x2a6c5bb8d3f88f6 0x93c01681b9195a)) (q (w 0x245a5bbc8311a7a 0x26b4490862b1a32 0x19dc14b864d0ca6 0x234430d86270cf2) (w 0x30d26a3c24f005a 0x34fc4d64c35870e 0xf4c6a38a9b186a 0x234430d8d3d16ee)))) (q (q (q (w 0xeb41d7824f005a 0x250c3268ccc96ef 0x2ddc127802d0dbe 0x4a41aa8b1096ef) (w 0x22cc35488ed1282 0x24cc1278b771a7b 0x29c27380e096ef 0x5f405b87890122)) (q (w 0x6e40d881b5101e 0x53c1278015036e 0x18da048c8310b3a 0x19345498a8308f6) (w 0x353410f82311242 0x30d43b187df195a 0xb430d809107a6 0xeb41d78933049e))) (q (q (w 0xe841f440918756 0x34fe127801506aa 0xeac04888b30dda 0x167450540919266) (w 0x156c1c186ce9a8f 0x355e6b888fc9a9b 0x17aa5bbc90b16ee 0x9b4348812d1a3e)) (q (w 0x1ebc6acc64d14f6 0x8ec016861b075a 0x33323d7c831049e 0x186c38989431ab2) (w 0x20c4127823b005a 0xb417482dd0f5e 0x1ebe499824f1a7a 0x340a666c34f068d))))) (q (q (q (q (w 0xac0278325146e 0x5740b18333066e 0x234430d81050196 0x1494476802d1062) (w 0x53c2ce8ccd1136 0xf1c1e183ad0eba 0xba4127861b0756 0x1b7a51bc02d05ba)) (q (w 0xb44dcc24f1372 0xeac69f4a37946e 0xa3c4d64ccd8dda 0x1b04199865308fa) (w 0x1b7c28285030d7e 0x33344a186dd13b6 0x226c476810516b6 0x28dc4598d550d52))) (q (q (w 0x186c5bb87af11fa 0x242c016883111a2 0x1a0412747af9266 0x19dc1488672946f) (w 0x347c113875715e6 0x17ac2f482b500ba 0x193434886bf0d82 0x186c51b892114f6)) (q (w 0x1ebc127823b11a2 0x30d41e947af805a 0x157c4d64b7785d2 0xb43d789b89a07) (w 0x1dd43e185628f5f 0x186c2c985910f87 0x26e623e87af11a2 0x254269ec5930f85)))) (q (q (q (w 0x20c461e898b1372 0x14d42df49b99266 0x24cc4dc8a8a9a7f 0x356623e87c29373) (w 0x2441e38ccd1165 0xf2406540919266 0x11e4240847d0cf2 0xba416e8760999b)) (q (w 0x1db43298ba515fe 0x33342b187bd0f76 0x311c01688d10c36 0x1aac44d8c3d0f5e) (w 0x26b2666c9331062 0x19543298cad08ee 0x1b6c61a83c9070a 0x141c34d86930666))) (q (q (w 0x1aac44d8ccd0a06 0x311c01688d10c36 0x24cc0488c3d0f5e 0x27aa048c90b1062) (w 0x24445986ed06aa 0x24cc1278015036e 0x161450540919216 0x30f40ae81290f5e)) (q (w 0x23f404888311266 0x24cc545890b1372 0xb744a487608123 0x2ddc33b8bd10706) (w 0x186c2d4855f1a82 0x20c40de87af11a2 0xb43348d630dfe 0x2b8a4dcc5a70782)))))) (q (q (q (q (q (w 0x141c38484c1006a 0x19344dc85b70a06 0x2484468861b0b1e 0x58c02787af146e) (w 0x1aac44d810502ba 0xb6418802d037a 0x16341aa8b1311f9 0xb445987af049e)) (q (w 0x1eba016c0911266 0x2e2c3d7424f969e 0x24401688ed049e 0x24627385c2805b) (w 0x93e1d5814f068d 0x1d82292c14f0a49 0x5ba3d7c3af075a 0xd4429f816504b2))) (q (q (w 0x9660e8813b005a 0xb2418ca951295 0xd441a3425984b2 0x27ae3c68cb49373) (w 0xb2505c53f02dd 0x28e46204a378a7e 0xb2545c34b043e 0x2a2c44d4b4f821a)) (q (w 0x45c0164a8b9166 0x47e353811e96ef 0xb41ad8a8b1101 0x189c37480569517) (w 0x2a2a02bc0150c4a 0x24cc02b892b0756 0x29ba545c90b04b2 0x276c38886db0946)))) (q (q (q (w 0xcd42028695064a 0x3e43fb89511316 0x1c40288a3702da 0x245c50281ff0496) (w 0x2a2c5b888ed0d4e 0x220402b892b05da 0x22cc01688d106b6 0x24cc48582591136)) (q (w 0xb451b822480af 0xb409d8056844b 0x89451b816480af 0xb402b813b005a) (w 0x355c48581cb1216 0x2d3c3c440579216 0x9662508460844b 0x262e376857d18e9))) (q (q (w 0x2aac0b780690449 0x28dc09d802d0686 0xb41ab81e70772 0x203a02bc90b00ae) (w 0x12e427485b5037e 0x896344806980ae 0x85a485c11906c9 0x31fc21f80490d4e)) (q (w 0x1e245bb80a71672 0x203c0be809d016e 0xb400a8281037e 0x35341e9404980ae) (w 0x85e02b86250b66 0x1260da80490361 0x23b461384c11669 0xf2c32a8b71070e))))) (q (q (w 0x186c4a186df13b2 0xa0602b858d11a2 0xeac4998049042d 0x19a417686ff0502) (w 0x11c423685a70b4a 0xf046aa889b0a16 0x220402b858d1ac6 0xc9401982a08093)) (w 0xf1c19883370496 0x54c46881bf078a 0x10bc057005a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,77380587593332632860598448),(6,8412530502476195242009),(7,72544293960510362747142292),(8,869295895299268629),(9,1805979735667294212),(10,1925297),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(22,1925272),(27,66498889919009148279898245),(28,6789194545579406041221),(30,1044953874766020741),(31,564567155771016743521914978452),(32,8275497973018716158378332622676000),(34,8670784948096169680929),(35,108312969494662),(36,71030590729026641758707777),(43,1925216),(48,548888),(50,972895727280791687),(52,1085496716839075905),(53,8560257638483614703761),(54,3726625141846561857561),(72,9445746397716004733073),(101,382843355748802585),(104,2150158270771006118244577152696359),(106,1328598175166021636),(122,4766641112493892923193313353744428),(123,8560329682881567031432),(133,106115019087893),(143,1139539901898104869),(155,127008022667411),(178,972878685320454279),(202,1004423675800354956),(204,454892702778335252),(205,1004423673317326988),(207,7969961814927749595272),(209,9445818456959444779168),(244,2292182188181463838263381710028846),(245,9445872482560236527665),(246,127008022667414),(247,247610979993587679021211418628),(248,990910679572062229),(260,10773132750418941878276),(261,10773348923201055662084),(262,10773348927599370608644),(265,67076719501374),(266,810742502202318980),(267,4766537112230933029309874279030790),(268,7600927857560291246223),(269,1026919682362613892),(270,1026919682631049348),(274,596759038729742039195774074945),(275,1324083581899038726),(276,1324114368627277863),(277,1324114368627269638),(284,1035923583082487942),(294,7382507579),(295,14429913151),(296,8486371573100229017768),(298,58337681405923517195878537),(300,123314529255307582965866562),(302,8486470664935945076903),(310,60479448473622),(313,33853944758301934177763377),(317,1806001728584532012),(323,15089828501747556081668),(333,8892402627796626940069),(336,19948161548430509430849540),(337,4746633559128831132590811559149716),(338,9445800424966601416864),(352,1053947328648847525),(358,18777495625973433720823837405930176548),(378,454917444675936324),(389,8892384591956164354210),(397,141300197630118),(398,67077122302031),(399,1080969475564830864),(400,8523422683936004055175),(403,1751932144374407186),(414,534850247008244319655849689222),(434,6678482550991082406036),(444,33853944681723146380099628),(447,1040455223679320279),(455,9445786914167316562065),(457,1053946228801650850),(458,1139539361270186146),(459,77380144839928223009882272),(462,1053948428361777314),(468,302091223419580002583980638224),(477,1053948428495978658),(492,7969961819876021706900),(493,129203958497351),(494,121502545084448),(498,6789122479188201242757),(505,80273342496835),(510,887298196832829572),(511,896305396087570564),(515,1459212463857246212),(516,1459221259950268420),(522,1026937276964839556),(526,1468229559387799623),(527,1468220762757849094),(528,1468229558850871302),(536,1035945575865442438),(539,1643872141999194156),(544,7969822195093433688214),(554,130857454854359),(560,15053020595190753755202),(562,923326993851793540),(563,2150098845719447346883892655210500),(564,932334193106534532),(567,986377388634980484),(569,119860593524899),(578,70126110225840184721842312),(580,8892375602351109079176),(594,876638),(609,436899746557460497),(613,2150173129678328833665704248221712),(623,139104395829441),(631,106115020226720),(635,14351972260597132320786),(658,123709958054101),(733,454899299512557576),(741,213861857525859),(792,1639371844329701452),(793,1639371844329701420),(794,1639371844329504812),(795,1639370194458083372),(803,1080994217999302828),(804,5192920853161189796119410466488524),(808,88859848225870223514075159),(814,13503521126143398363182),(817,131957436235982),(818,131957436039342),(819,131407076245678),(824,119988322751631005075972102),(832,15772475561),(833,55531914371117),(857,1745043),(860,141303955832982),(883,141303955062848),(896,1751936540138848260),(897,869298094524989600),(898,1769950938648330244),(899,1787965337157812228),(900,414377898519330836),(901,1751958533056086060),(902,1823994134176776196),(903,3318039),(904,1842008532686258180),(905,6308765755),(906,19948751844240868136501252),(908,3252489),(909,3318025),(910,3350793),(911,55531042119757),(912,3318029),(913,3186959),(914,19949194593124084025966596),(915,626470506293155368231842889873),(916,3252501),(917,3350805),(918,8301863588420205617300),(921,139104864895060),(922,3350807),(923,3219739),(925,3350811),(927,3318049),(928,3350817),(930,3252517),(931,3285285),(933,3350821),(934,3186983),(936,3252519),(937,3285287),(939,3350823),(940,1769972931565568044),(941,1787960941393371154),(942,1783483730447679532),(943,1801471740275482642),(944,1819512527466643500),(945,1842030525603495980),(949,3350833),(950,14352044320389790793794),(951,1769946542883889170),(952,1819486138784964626),(953,14499618272979467206722),(954,14794766178158820032578),(956,9445602264933595422873),(958,3350845),(959,3187007),(963,3350847),(964,129202415255684),(966,56631627014151),(967,3252549),(968,7674633757517434462344),(969,3318085),(971,3187015),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,14647120165776485146642),(978,14610298737421724516418),(979,2150158273189152981948456065581074),(980,224307217989731),(981,67076719501344),(983,1819512527936544812),(985,3318097),(987,3219805),(988,3219821),(989,3318109),(991,3318111),(993,32040076413534073967444034),(994,80273342496875),(996,12950091770787864870978),(998,756685010740740136),(999,1026900988382969956),(1001,954843394345042004),(1002,864771401797632064),(1004,138548264091780),(1008,1080944183911415920),(1011,963850593599782998),(1014,1035908187637710950),(1015,684627416702812184),(1016,1008886589873487968),(1018,9445746396616225054880),(1019,486444288650321940),(1024,12953395335),(1035,972870438513459348),(1040,200118431785009),(1041,810728206269186100),(1048,508967237945180222),(1052,53882177339442),(1054,5704802357),(1056,1567303803656110161),(1058,436899747228819481),(1060,454900949786730537),(1061,47834460610569),(1063,1013430876867518624),(1065,436896998047211552),(1067,7121298999747529801873),(1070,6789163015433339715732),(1073,62128648724528),(1076,1085493419378417797),(1081,2150098844208105591415719610859524),(1094,2150098844208105591415721020260358),(1106,1117012568181407864),(1118,391859898503290888),(1120,1116976830361927800),(1122,6789077421198540578910),(1124,1116968032187777040),(1126,8892344072204706979976),(1129,2048766033420227578026672261546020),(1130,1080990366486618164),(1132,508942496181780497),(1134,1116972980930379896),(1136,77380144799411771899838671),(1157,815244452025278614),(1175,454917444138770437),(1181,463924093772251215),(1182,101167217877125),(1183,846777897163497605),(1184,51682885672982),(1185,6308913214),(1186,8523332619641111781512),(1187,463926292795170823),(1188,382838957635182617),(1189,67077793439806),(1190,1013432525396541492),(1191,51682885394454),(1192,50583374045204),(1193,84122774044758),(1194,123709488226454),(1195,1067452075250319412),(1196,1067469667436363860),(1197,16644481144),(1198,1482872),(1199,138549270413376),(1200,8302007711854148894856),(1201,833250047998459944),(1202,7969862735735947444360),(1203,60480052568134),(1204,119307280253024),(1205,119305065463832),(1206,936832844864536709),(1207,534845713204365852970920181800),(1208,119307280056404),(1209,119307280056406),(1210,1153058408301527209),(1211,1049444273005002792),(1212,977386682524008512),(1213,101715093749800),(1214,101709120864280),(1215,127558852591785),(1216,864747209320038440),(1217,127558852731046),(1218,127008090284182),(1219,136904298913942),(1220,7382745171),(1221,139104060448961),(1222,977386682524106816),(1223,999917878961684615),(1224,2435078316766309433348),(1225,855768601864618126),(1226,828746454143238280),(1227,8633945523490613698722),(1228,990910679573176468),(1229,7121271958906030162056),(1230,123314344738327250707513410),(1231,9445818456959310102681),(1232,7382745139),(1233,2039860),(1234,9445872508951536042172),(1235,16979525716),(1236,139100301197364),(1237,16979230772),(1238,262470492037476332793191841836),(1239,16979525684),(1240,968383332164452484),(1241,12349259839),(1242,14497276039),(1243,855785095612776583),(1244,104465752596630),(1245,508929300297359377),(1246,8302007711854148894868),(1247,62129319952446),(1248,101715093651496),(1249,1841985443277717510),(1250,127558852092039),(1251,101715094102056),(1252,9445872508950931939516),(1253,1153060609002676412),(1254,119307280253014),(1255,855785096015585430),(1256,6641553030194527731764),(1257,1044936279962443912),(1258,1153060607592603709),(1259,1013428677844189334),(1260,6510305342),(1261,6308741171),(1262,828755251108577392),(1263,46733808001044),(1264,9445602261634255282336),(1265,131407076188334),(1266,77380144857964063808397509),(1267,127005942423702),(1268,12349366422),(1269,3800484190580992688135),(1270,9445872482560236716185),(1271,454896551270359060),(1272,7932820611758193541265),(1273,454896551270432809),(1274,7969822195093433688197),(1275,1008928926440472731),(1276,53332153090118),(1277,45633759518740),(1278,2271904730338006202848682145497134),(1279,436884902143983641),(1280,1182079707477549035912689670677829907248103428),(1281,2150190453584585897409895756611588),(1282,454892702644117542),(1283,436900846270783557),(1284,262473514794756239832709087236),(1285,8301863583471933505684),(1286,16980336855),(1287,14899970267),(1288,71334740861516985945653381),(1289,463926291520200745),(1290,508962288934953008),(1291,136904701436001),(1292,486444289657053225),(1293,77379886400858658216100000),(1294,9445786914167316676770),(1295,77380144839928223211208864),(1296,508960090515308561),(1297,9445602263833815408807),(1298,91820294217736),(1299,999903583431557270),(1300,184665178586136593),(1301,7181475876),(1302,83015275585556),(1303,12818792558),(1304,990895284665188492),(1305,414377898519330841),(1306,67623992074260),(1308,4169419059958408093734),(1309,382843355278901268),(1310,936845489248239752),(1311,382835108740366361),(1312,896320790592208983),(1313,436884902009765913),(1314,3910998008641085620268),(1315,2150158270771006118245127244169262),(1316,508960090515693600),(1317,53332488675360),(1318,114905475432480),(1319,4169401032363879833612),(1320,238708374114467845),(1321,454892702174330888),(1322,990895282853150867),(1323,72845455256526777146785932),(1324,963862685744357416),(1325,10067542163),(1326,14295416979),(1327,131957435981998),(1328,855771900198150286),(1329,1153058409375269017),(1330,1153058409375523000),(1331,8301863588420205617302),(1332,292766963879641105),(1333,140754200363161),(1334,1013430876867526816),(1335,15053034108739421585474),(1336,16711360575),(1337,76473192180267822750122129),(1338,60480052420678),(1339,495452589698629654),(1340,7674638264415596716168),(1341,67077793439838),(1342,7382720599),(1343,118761685827731),(1344,869298644079460514),(1345,60480052568102),(1346,13356171399),(1347,136903627292807),(1348,33551491928950896100589612),(1350,8486475169635755163801),(1351,215426352397799688820620312580),(1352,7584145475),(1353,62129655570480),(1354,67627347927110),(1355,9445746396616225038496),(1356,9445872500154570481824),(1357,508958440778506319),(1358,633898146528692006746722680992),(1359,9445746394417134698656),(1360,118209849352345),(1361,9445746396066469306528),(1362,1121524414547886164),(1363,972878685320454277),(1364,12349390871),(1365,7969822190145161576581),(1366,633896029395852146902847193233),(1367,127006345199791),(1368,8707854109071897624645),(1369,12752224443),(1370,990895284665188500),(1371,1080990368634101844),(1372,7121258456349928054824),(1373,101165137207431),(1374,127005942268039),(1375,8191210148874247389329),(1376,936845490254913671),(1377,99517547618454),(1378,8560329700476370092167),(1379,101165136601127),(1380,64986551998826948334813319),(1381,1080943079768596521),(1382,9445602261634188050582),(1383,56631627399206),(1384,8855121781692070961176),(1385,1071978770998018193),(1386,8855391997672062066729),(1387,8892371098751481217159),(1388,1747442840008957956),(1389,633896030576466285619334971554),(1390,9335106449725394895010),(1391,106115221471382),(1392,508942496047636512),(1393,262468981064678267941168398340),(1394,508960089911697440),(1395,90716488089668),(1396,382843355748802580),(1397,91812442480676),(1398,8633945523490613641361),(1399,8633913991695145509005),(1400,1058450378385989764),(1401,123314603042287727034376258),(1402,7822234720708013883476),(1403,7382769755),(1404,1010193228270035548701096288322),(1405,508967237811044429),(1406,3910984495093021786156),(1407,7382483003),(1408,7584178224),(1409,761196308224704647),(1410,14429888659),(1411,9150454357554480742416),(1412,3173137230899041058820),(1413,8892262985418631422092),(1414,869298094323663008),(1415,32946918338680239438708780),(1416,12953518230),(1417,14429987000),(1418,14429986997),(1419,88520819679252),(1420,53332421550148),(1421,53332421550112),(1422,5963280993770635033587318106955782),(1423,1153060605445120093),(1424,131399223476272),(1425,75319768064036),(1426,1482836),(1427,32039965719555534293139522),(1428,32040039520042628013457474),(1429,105563921317904),(1430,1117015317564457080),(1431,62129320009798),(1432,981897982156210240),(1433,4169419068205819101221),(1435,67405289081771745413832844),(1436,936845490254913669),(1437,121501739794452),(1438,1432212305764409390),(1439,1842039871855124526),(1440,70730204146703035830247557),(1441,106115624247446),(1442,2474731301045491177275390465089552),(1443,122060220833942),(1444,62129655570512),(1445,122060287959175),(1446,972895730905170070),(1448,9150521906049252991096),(1449,508963389318750249),(1450,1117010915222388856),(1451,8187682863),(1452,6174711875),(1453,6308634671),(1454,4501496501875354517541),(1455,549493036112388155),(1456,1085494518219399313),(1457,15302303844),(1458,876606),(1459,12751912999),(1460,414377896640176147),(1461,33853944744784538091667500),(1462,33853944744784538091667505),(1463,110620845020329074924044334),(1464,1925333),(1465,277330607695589446404865884176),(1466,454889953395154949),(1467,15771803781),(1468,277330608654923736974124138512),(1469,127008492937429),(1470,1639371844329504817),(1471,3099395315889445421062),(1472,127008023158934),(1473,1482819),(1474,8892371083906732138632),(1475,32038858743756181790359570),(1476,106115557138606),(1478,62127776325680),(1479,138552894742660),(1480,292768063391211537),(1481,14942367147398458343440),(1482,56631425687559),(1483,3800484178484821090336),(1484,382828510462550021),(1485,59380540940324),(1486,262473817100029646078455365636),(1487,12818792542),(1488,463924644064911430),(1489,463924644199129120),(1490,62128782958640),(1491,70730204196258027511496836),(1492,62871226962398830050476096),(1493,12064648055249806393410),(1494,59380540940356),(1495,12886384704),(1496,1482859),(1497,55531578957860),(1498,17614157431096058850378155918396276740),(1499,11732678730511248998446),(1500,14905446628855839596585),(1501,14429962406),(1502,132506722295983),(1503,2150168177918171692144604718940204),(1504,981902380337037398),(1505,7674714826158011170952),(1506,18611342116595589996608210193122328592),(1507,1139547059999326328),(1508,8560329700476840444040),(1509,1117025213370474616),(1510,7674638256168252850309),(1511,53332488609824),(1512,14942340134597927993410),(1513,14610298741271156064322),(1514,1085495069048955046),(1515,1004420928095387712),(1516,91812442480648),(1517,12752191511),(1518,62870046276205269243494536),(1519,72845455265533976401526924),(1520,1080983771162443888),(1521,486444291670548557),(1522,1044953874564259973),(1523,14497276111),(1524,8302034753247350358161),(1525,14899937495),(1526,70126110225840185393381574),(1527,262472608284894998395076755462),(1528,8302034716959037333646),(1529,8892267488468502978700),(1530,15503655087),(1531,131957436063918),(1532,1468220762757849127),(1533,1643868844672458756),(1534,56631426162767),(1535,5132046386948918436925387528782000),(1536,292766964148019217),(1537,104465954103465),(1538,454914145603756037),(1539,1886474563802689492889026456379398),(1540,9187564043775398912184),(1541,8302034753247149031569),(1542,9445746397715736682656),(1543,1153045214162182304),(1544,67102983767830900373586054),(1545,7969862734087149789317),(1546,76473450475217251330179232),(1547,123707407540377),(1548,508960088569397265),(1549,118761685827737),(1550,508966138030718993),(1551,508960090381090833),(1552,7969822190145161560199),(1553,1035932380249309352),(1554,30225949706249592599789572),(1556,756688860038086696),(1557,1121527164670107745),(1558,16711540889),(1559,6789122479188201316485),(1560,92369111253032),(1561,815243901531111464),(1563,104465953898535),(1564,414377900465627161),(1565,3726656680787848798233),(1567,5192923329041194579903115133526178),(1569,508967236401635345),(1570,1153054010859249824),(1571,52232909922324),(1572,123314344747336099095494722),(1573,382851052867067929),(1574,633901773527669423098173849748),(1575,8301863579623441465480),(1576,1777731),(1577,1787985130246430726),(1578,9445746397716005191833),(1579,8818543570815791923350),(1580,71637415128356456358346950),(1581,9445818456959444811991),(1582,120960776315013),(1583,7248584771),(1584,76473450434700800018350225),(1585,130857454854351),(1586,6510272579),(1587,8302034753247350743200),(1588,454892702778163205),(1589,5839020054),(1590,283753167957860360),(1591,16106971203),(1592,7969714099905612644485),(1593,981901280825409620),(1595,463893304023654407),(1596,954847243642388564),(1597,131957436039345),(1598,118761685901462),(1599,972861642219094161),(1600,292768063391268881),(1601,463924093772275791),(1602,7969822190145161576583),(1603,1153045214564942040),(1604,508960090515251217),(1605,436884902009765905),(1606,7969714099905612644487),(1607,76472860125378542650794137),(1608,15101255815),(1609,9445746397716004733009),(1610,8302034753247350726816),(1611,9445818456959444811936),(1612,77380587593332631719485585),(1613,8302025743848535875744),(1614,9335137994716412084412),(1615,8560262142083242205337),(1616,1071984270166909094),(1617,1013431976446263501),(1618,123709958086810),(1619,508967236401635369),(1620,8892253978219376681096),(1621,120411020517526),(1623,11141300287),(1624,76473450475217249853767833),(1625,153825742729892265251529057576965141217284),(1626,47834460635158),(1627,423386199231766547),(1628,10847149439983603220486),(1629,140754200232105),(1630,490945691066671136),(1631,3579091732646768861193),(1632,1139543212715376833),(1633,16711950551),(1634,981897982155882520),(1635,1053966022494265479),(1636,104464947396761),(1637,1080985420899663984),(1639,6789122479188201341073),(1640,127008962560169),(1641,1468229559052197894),(1642,53332153114646),(1643,106115221545129),(1644,9445746396616225063105),(1645,132506252386497),(1646,17614360195764927819169330527440355332),(1647,184665178586120209),(1648,65289927187891973176606855),(1649,8560118005452407775367),(1650,1153058406153920665),(1651,508962289807368260),(1652,15089544747482167164932),(1653,131957435777167),(1654,122603734704231),(1655,10773348927599706152964),(1656,1008890439305035872),(1657,1153054010859290777),(1658,1139543211977179289),(1659,13429734144349726933060),(1660,106114214838422),(1661,53332421533776),(1662,62127776063527),(1663,3984951630216428855321),(1664,279807698028289527123580387394),(1665,17614238568165740802326436309092384812),(1666,30830486412040401280090116),(1667,262472003526792244406432153644),(1668,8634089656273022886021),(1669,53332622811168),(1670,8560118009301034016903),(1671,1116976830227726456),(1672,117662039179350),(1673,130857387729111),(1674,152464114477142015958780054190553332850734),(1675,1248986026960085592082140470194289306891567136),(1676,130857387729065),(1677,210469755910001258964296187908),(1678,247607956756593339174915981316),(1679,32038674249289998237229062),(1680,60478978646078),(1681,436899197473169440),(1682,60479649800254),(1683,1008926177124515936),(1684,9445872508952140120269),(1685,1139532215585275928),(1686,60480052158502),(1687,122060287959187),(1688,8560118009301034123397),(1689,2028404386586195586886435954900998),(1690,119687567288493311217205314),(1691,13503521126143398363185),(1692,136901949726870),(1693,1153058409308422328),(1694,262472306053471627632829890626),(1695,8302034753247149424800),(1697,9445746397715736731808),(1698,14899929286),(1699,15101255830),(1700,262474119257666047147430658054),(1701,7969822190145161576595),(1703,3726656680787848798228),(1704,508967237542346769),(1705,382835107062530056),(1706,1925301),(1708,32040076413534073967386690),(1709,15089914069593136472110),(1711,83019436843093),(1713,2040043),(1714,1925172),(1717,2150190453584401461496005454520324),(1718,972877036053012630),(1719,1472713363241877508),(1720,1843415),(1721,532362579570877409591460012082),(1722,108862792409223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c4768b1b16d5 0xa0602b88d116e2 0xa041e982e106f1 0x1c4c1d782171746) (w 0x2e6c23f89470b92 0x182c48b8a1303fe 0x1a434486031242 0x189431380150b1a)) (q (w 0x3d210bc0571256 0x276449d8331070e 0x85c4a189db0dbe 0x7fc5098b9b08fe) (w 0x180c3058921122e 0x189431380690d12 0x15c2c68713002a 0x22046aa889b1256))) (q (q (w 0x126016813b0092 0x124034c1c50059 0x85e34885ea8093 0x2484140c64d14f6) (w 0x16346648681043e 0x27e221fc02d00ae 0xeac4a189bf07b6 0xf6e02b858d087e)) (q (w 0x189431386150449 0x16341ed892b002a 0x2bc2024c04900ae 0x4ec0da8219185e) (w 0x73c23683570772 0x1ddc1c44219805a 0x169410c42258e16 0x142c238846d0b4e)))) (q (q (q (w 0x12602488b300ae 0xf921edc3a10ded 0xaec2f5443f812a 0x2c143c44471856a) (w 0x5ac4078063011e 0xb40db81bf008a 0xd241d583cd00ae 0xb40a18351068e)) (q (w 0xb2022c04911fa 0x169602488fd1ae6 0x248451c8d13122d 0x1a541a58a7b043e) (w 0xb40a186270b4a 0x6dc1d5804911fa 0xbb41e981bf101e 0x1696022889b00ae))) (q (q (w 0xd1a340cb670489 0x169444088d186b6 0x12447e802d0286 0x1bea2d2c92b0756) (w 0x189431386870d4e 0x15c2d38d63002a 0x16940ff89170c16 0x22cc44080451136)) (q (w 0x16d46858b928c4b 0xf1c1758bb90f56 0x189419886810d2a 0xb40a1861b0e26) (w 0x19a41d5804911fa 0x11444d80570b4a 0x50c46888811166 0xeac02488fd005a))))) (q (q (q (q (w 0x50c4ed8d728b4b 0x6dc02488fd005a 0x15c1e681bf101e 0x22cc022889b0b4a) (w 0x50c1ab8346808b 0x11402488fd005a 0x50c1a345a58756 0x1896298816e8c37)) (q (w 0x24cc4ed811f0661 0x355444d88810b4a 0xd9c08b8af0823f 0x266a2d2c3b9005a) (w 0xb41b38af1012a 0x11408f85a50772 0x12447e802d0286 0x6fc4f8880e808b))) (q (q (w 0x47e02b802d036e 0xb42d2c5311369 0xb45bb810d0f12 0x17a45d180f48c4f) (w 0x24840ff85c91736 0x14840f68917082e 0x16cc685855d0d4e 0x23f40168531023e)) (q (w 0x24cc1c283870092 0x15c0228b7111da 0x12447e86271aca 0x12447e814f1102) (w 0x189c47e40579166 0x14c440b40f58092 0x12447e80f5005a 0xb40a1805701eb)))) (q (q (q (w 0x1c0a02bc04911fa 0xb400a83570392 0x5602b80450706 0x1102022c4b90891) (w 0x45c63f40578a62 0x14c45a58789017e 0x23f4016846d050a 0x5f400a85850092)) (q (w 0xeac03481b1036a 0x203a034c0150b0a 0x45c19e811f1902 0x2d2c28e8789012e) (w 0xb443085311a5e 0x542c2804911fa 0x47e0df8c80817f 0x22cc4408069017d))) (q (q (w 0x1a42c2821880d3 0x23f409e80f5002a 0x19da00ac02d0092 0x334c210802d8942) (w 0x4ac09687050f32 0x12627689410a22 0x34f2034c7bd0ac5 0x1fbc1768049188e)) (q (w 0x4840898c330f8a 0x1014281847d07ea 0x2fe27680f90a0a 0x3d603b812d02bd) (w 0x14c10cc05d0491 0x177c05f42858842 0xa1c1428514817f 0xcf63b984610f32)))))) (q (q (q (q (q (w 0x1f3a236cc47174a 0x2fe05f81210226 0x17ea313c1b911b1 0x2fe05f842b046e) (w 0xeac5c880b71021 0x10ac11b834b00de 0x20cc09081130fc2 0x12205fc0bf1106)) (q (w 0x126276851107ee 0x1c4428a879f0509 0x17ea340c07702ae 0xf440aa8515082e) (w 0x92410f834b0756 0x1e2442586808f13 0x2dd407e8049174a 0x203e17685df09da))) (q (q (w 0x144440bc05b0e49 0x218603084ed1282 0x19d438f862d1a0d 0xeb41d786d70cee) (w 0x39465a48819602 0x1cac3cd8109050a 0x164403084610f4a 0x1cae5808861174a)) (q (w 0x1cac01382010495 0xbb44078a150403 0x1f32395c5df0652 0x139c59c880f94b6) (w 0x72c38887f90096 0x164444084610c4e 0x2e9450a887f10e2 0xe02440c8790092)))) (q (q (q (w 0xa240be889b877a 0x2e43e688b38726 0x2a400a883b016e 0x7840708b3901be) (w 0xbc4468c7f909ce 0x40c07e888111b3 0x177c395881b10f2 0x1245d286808e57)) (q (w 0xbb408180fd0f12 0x1cac463887b1056 0x122395c5df09da 0x141423e83f508da) (w 0x11b658084ed0a06 0x29f434e86551639 0x1dcc3ab80eb0d7e 0xa143cc879f0e0a))) (q (q (w 0xb2476c05b07ea 0x144458088ed1536 0x140c23e8941005b 0x23f62768505080a) (w 0xbb45808ba50f85 0x311c282847d07ea 0xbb447e84ed0a06 0x2e946a4851491fb)) (q (w 0x124004812b188e 0x140c23e83f51102 0x21fc2768505080a 0x23f440d887911b2) (w 0x220601a824a8093 0x20ac176846d00fa 0x1cac282804910f6 0x1452024c5df09da))))) (q (q (q (q (w 0x55c3408941093e 0x40c2ef84ed0f12 0x22cc3f0468181fa 0x5443280b70172) (w 0x38459c80df0152 0x1cae56584e703c2 0x158a340c8d70d02 0x22ce142878988b6)) (q (w 0xa1c46cc79f0f8e 0x235c2ef89410a22 0x13b4281850508fa 0x311c2c9833c922f) (w 0x24a446b85df122e 0x13b4281850508fa 0x1a0428284050e56 0x243444189191066))) (q (q (w 0x12605f84ed0092 0x145402e8d6f19a5 0x3f40aa824918d6 0x2fe276815b0206) (w 0xca405f82011055 0x2fe23d82ed07a2 0x2fc35588fd1239 0x177c17686770cea)) (q (w 0x21e431388d0817f 0xd2c1d580bf1036 0x2bbc07040bf8c96 0x6e440883bd09ce) (w 0x80600a8865036e 0x139c0f08ceb01bd 0xeac10083d11596 0x220c419834b059e)))) (q (q (q (w 0x1242f880bf121a 0x1d8205fc6030bfa 0x1c3415a83730526 0xf441e982490496) (w 0x8060aa8157025a 0x56c106829307a5 0x14022f8c249048a 0x106c28a4681984a)) (q (w 0x32d2395c2870e22 0x88c20d8249009e 0x1e4c3d78d2091a3 0x23f61fa84091412) (w 0x1dc41bb83750795 0x140453785d4922f 0x127c2a887a50806 0x13b410089410a2a))) (q (q (w 0x1a7431180fd0206 0x1cac3868707122e 0x234407e810309da 0xdcc57e48d18b92) (w 0x8841e883d31243 0x212c56781550b76 0x23441fb88cf18d6 0x1a0c3bd838a91a3)) (q (w 0xf441e9870d06e6 0x24ae2e481550f1a 0xbd620182f50a01 0x188c13c875f0d39) (w 0x18a41d286ce8ebf 0x2d6462f88df0ab6 0x11842c887129267 0x2a0c30f86570ec2))))))) (q (q (q (q (q (q (w 0x1f7c5be8b9b047a 0xb54170872b0e1a 0x1ba4499423d928e 0x40c11e88c311be) (w 0x13b42e482f501fa 0x266e2a6869c9267 0x1c343e389170ac6 0x8fc54149f18e56)) (q (w 0x1db450ac61f1456 0x311c24f85630f7a 0x4ac45e89410a2a 0x11f41fa832913e2) (w 0x13b428284050a06 0x2e824f8c9470b92 0x2a2251bca010832 0x2a2e541824503f6))) (q (q (w 0x27aa577c6ab124d 0x6e404149eb8836 0x2c76355888695e3 0x311c24f8b6d1735) (w 0x22f44a085150482 0x11f41fa823d0256 0x13b428284050a06 0x1d7c51b87a4966b)) (q (w 0x28de27680130e0e 0x119a4f8c9f115dd 0x2504095812d0e26 0x249a233c91f0b0a) (w 0x241c0ea846718c2 0xbac59a89231016 0xfd42ad89f105da 0x13b428284050a06)))) (q (q (q (w 0x27c63e3856288cf 0x14542888287188e 0x140c282847d07ea 0x13942a24b4b89da) (w 0x2d2a5a7c44d0896 0x13e435a8b4f082e 0x141420081530a16 0x2d2a5b6c60309da)) (q (w 0xa1c3cf87c71166 0xfd45b6807102be 0x13b4281850508fa 0x13b428284050bbe) (w 0x311c24f833c9167 0x24a446c82871282 0x11f41fa8b4b08da 0x22cc27685030a0a))) (q (q (w 0x177c2768505080a 0x158c22d8420867b 0xa1c3cf87c71167 0x2d3c038815f025a) (w 0x2d2c0a9850b082e 0xfd420084f90d6a 0x1414202850308fa 0x236630185df09da)) (q (w 0x1e7c3e388b31695 0xfd40af812d050e 0x13b4281850508fa 0x37c1688a5e96db) (w 0x12605f80490896 0x754024807116d9 0x2364565890d09ce 0x177c19e82d305da))))) (q (q (q (q (w 0x10042e6815308ce 0x1262768505080a 0x1a0c34885c91689 0xf4c1b9838b04d6) (w 0x144205fc1bd13fe 0x28ac69a85b519a6 0x11f405f8b350482 0x1c1c0b1807f0a06)) (q (w 0x1c343bd82870f3e 0x57409683f50256 0x13b42828405037a 0xcf649d8c48817f) (w 0x2fc1768b0108da 0x140c0de815d050e 0x13b4282840507ea 0x28ac11f8a8a817f))) (q (q (w 0x1e5c3b6842104f2 0x11f41fa8069093e 0x2fc27685050a06 0x2eaa034c077188e) (w 0x2cd412084211456 0x11f41fa866900d2 0x311c27685050a06 0x3522233c077093e)) (q (w 0x1a41768b351252 0x311c24f807708ce 0x4a44a0851502be 0xfd419480bf0092) (w 0x13b4282850308fa 0x1a638e80828093 0x2672024c0491639 0x23440244467850e)))) (q (q (q (w 0x12433489330652 0xbb446b823c88db 0x172417a846d11a2 0x3f4081832909da) (w 0x1dc10c446d8092 0x86614387110a2a 0x250428a849f0509 0x9dc10048d989da)) (q (w 0x924382874f0456 0x1e7c46c8157025a 0x3f408184ed0432 0x24ce62885be91b3) (w 0x156c27285850396 0xfdc5ac88c30a22 0x1d72565c8d909da 0x1444210845d0e26))) (q (q (w 0x34dc57f445d89da 0x2d163d78593166b 0x18843af4b6d8eba 0x1fac22e8b6d16e3) (w 0x1c1c38680130f3e 0x40c19484ed0e22 0xb54170866901fa 0x1f9459a875c88bb)) (q (w 0xbd434886da8fcb 0x1fae3f584611a6e 0x1f8c34c82f50ee5 0x2bfc360865d06fa) (w 0x1fac39d876302f2 0xf1c1e4859116ca 0x250428a8161093e 0x13b422e812d00ee)))))) (q (q (q (q (q (w 0xb54170866901fa 0x161449941799596 0x14442ad84e503c2 0xfdc5ac88c30ffe) (w 0x13b456582eb02f2 0x8043898bb882f3 0x2ee41768b4486fb 0xbb4355893688bb)) (q (w 0x124236817911b2 0xf4c15a89208e77 0xbb42dd824907a2 0x31ac46b884b02aa) (w 0x11b40bc873b119e 0x8f20bcc0490652 0x172446882f505da 0x3f408184ed18ca))) (q (q (w 0x12642ae87a4847b 0x16d42888d0b0b66 0x1c7c2db446d89da 0x162c69a873b9892) (w 0x1c1c0098b7108da 0x6f4276812d050e 0x162c03b8d048fd7 0x1fac4a0851502c2)) (q (w 0x8f45c181bd09da 0x3f4081832902f2 0x1402024cb1d0092 0x127c68241798806) (w 0x2f6211ec0fd0206 0x2c341dc834305a6 0x1ffe45c834d0732 0x325c4e5859f1661)))) (q (q (q (w 0x7243ff484b916a 0x55c3ffc6ab1172 0x5645ad8c6c91a3 0x24862da86c10762) (w 0x2d0a499c3770ee1 0x2cd645c8acb8772 0x91c12582ad0455 0x4a43558b34968b)) (q (w 0x2dde0248b6d9282 0x127c2d58a150995 0x22f428a815d00fe 0x140c6238a370256) (w 0x251c5bb80490652 0x13b42e482f5125e 0x3f42c88a368997 0x251c49782f50996))) (q (q (w 0x2ddc19484ed0b92 0x1ef424f876c8997 0x11f462385631696 0x22f627685030a0a) (w 0x5744a3c2871891 0x13b428185ab0b16 0x1c4403b815e942b 0x242104a37850e)) (q (w 0xa1c51b87990a2a 0x24c42c984610ee6 0x311c23e84050d56 0x2df627685030a0a) (w 0x14545c1c05d048d 0x2d125c5c12d00ee 0x1c1428a874f02ae 0x40c2768b8b047a))))) (q (q (q (q (w 0x1245d74b9381fa 0x2df40858b929743 0x42e5bb84cb1742 0xd3428280110bb1) (w 0x42c1fa83fb1146 0x2b2a008c04909da 0x4458e40498252 0x15f464b8c4c8023)) (q (w 0x1f0a085c1e30dda 0x1b7a1fdc8b114fa 0xfec62486d9167e 0xd412382210bce) (w 0x4ac20c8c250056 0x11f428883f7025a 0x22c427685030a0a 0x9bc3b843fb9282))) (q (q (w 0x4ac612426f841a 0x1444265c3f7025a 0x87c2fb4b7788fa 0xac01a82470bfa) (w 0x144420b88af16ee 0x14141fd88ad09da 0xfee4a084ed0a06 0x92c2f383c70dbd)) (q (w 0xac01a8b99048e 0x1d725bec3f7184a 0x92c156875105c2 0xac01a8247168a) (w 0x4b4252871316ee 0x2df623e8b7c9727 0x1d543db879d1165 0x2e645a281bd0e9e)))) (q (q (q (w 0x2df45bb802b006a 0x140c282847d07f6 0x4b409584ed0a22 0x1abc45643fb9282) (w 0x924135822a8f6f 0x22ce5a28cef041a 0x4ac096870d06f9 0x4c5b887b706fb)) (q (w 0x4419483fb0206 0xfdc4a0812d0256 0x2b7a1fdc4ed0a22 0x91c10f87b7869a) (w 0x2ddc015803516fb 0x250409485030a0a 0xfec1e088d109da 0xfee00889410252))) (q (q (w 0x234609583f51849 0x2e8645885930ed9 0xf1c2c98b650ed9 0x16ac2b187bd1742) (w 0x2bfc2f1869c96cb 0xfd45b245e386ea 0x2e6401580350496 0x311c07a847d11a2)) (q (w 0x13b428180110a0a 0xac01a8b7d07f6 0x3d4008812911a2 0x13b4281850508fa) (w 0x182c339892896cb 0x139c3d8844b0992 0x2454484880d0f1e 0x2824204861d0c3e)))))))) (q (q (q (q (q (q (q (w 0x1c403e807f0b56 0x57c0ae8417093e 0xfd423e8b650a2a 0x140c2828c470802) (w 0x1ec61fd801109da 0xeb436085e30799 0x8046778bb9048e 0x4c5b88155175e)) (q (w 0x1c343a488b309da 0x55c07e87050e9e 0x4409687b10206 0xf043ff45e38652) (w 0x1ec40ab81290bc6 0x178c35788c68bc7 0x33bc5c545e38022 0x1ffe3a582190e22))) (q (q (w 0x1d1c009820d1715 0x1b6a463c27116e2 0x2d9612386c10bce 0x1d246778bb9078e) (w 0xa4c36a83ca96fb 0x245c2f2820d0d3a 0x1d245be82490496 0x83624f870d1a0a)) (q (w 0xf1c17687450fc9 0xa1414682d519de 0x584106841b1716 0x1ffc3cf8515093e) (w 0x17845af420d918e 0x1ebc3608aff079a 0x1a72142c2e11772 0x17c448b86d50bca)))) (q (q (q (w 0x34143a4828507a2 0x83403b815b0e1a 0x3f463588c7175e 0x127c19480110206) (w 0xfec27685e30a2a 0x42c48e420d8f62 0x16141cc86af120a 0x33bc124428581f2)) (q (w 0x163414245e3848e 0x441fd87b1041a 0xa1623e8c24841b 0x83400886af10f5) (w 0x8360158c248023 0x57c24f802b1411 0xac0b143fb8a2a 0x140c50a85ab0be3))) (q (q (w 0x6b23d8c4ed0a0a 0x311c1fd47ff82fe 0x140c282847d1282 0x164450448c789da) (w 0xc8c3418388922f 0x285644481ff066e 0x1dc453e85e71409 0x285422f87131772)) (q (w 0x153468285c90d3a 0x1c343bd856308b6 0x141423e812d07ee 0xfdc51b87c70a06) (w 0x250409584ed0a22 0x140c282894116ee 0xa3c1124a1589da 0x222451f83370646))))) (q (q (q (q (w 0x179c36f4b5f9162 0x2d7c28883c71726 0x13b428285031282 0x1a545cf4b5f855a) (w 0x91c5af824a96fb 0x101401580351732 0x28562768505142a 0x40c44c837d1111)) (q (w 0xfdc4a08a15020a 0xdf600884ed0a22 0x325c185859f08e5 0x1dc444e837109be) (w 0x1724169869d1526 0x262c68283ed0c52 0x116c2a3854d0742 0xfdc38684ed0ac6))) (q (q (w 0x1bb40eb83b90ab6 0x1f1c00a88931142 0x2504095812d050e 0x140c23e851107ee) (w 0xe221b8c4ed0a0a 0x28fc19b82970646 0xf041b88cff03fe 0xfdc095870d0ef6)) (q (w 0x13b44a0812d0a22 0x140c282894116ee 0x2a4c4ab437189da 0x2ca4abc6291166) (w 0x313418a830b002e 0x5fc24989570b9a 0xfb40c8819705a6 0x15f44c583a1054a)))) (q (q (q (w 0x72444988a10dda 0xec24abc0150772 0x55c4ab4a158576 0x1d241b880f9020a) (w 0x4ac382870d0e9e 0x14441fb8941025a 0xe841f6437189da 0x224c45083b90dda)) (q (w 0x117c2b14957836e 0x1dec38587bb08bf 0xc8c14783890eee 0xf044ab8a3f066e) (w 0x179c5a2495785a6 0x2e2e20c89ac96bf 0x91c12582ad12ad 0x140c282847d006a))) (q (q (w 0xdc4081807d1732 0xdc600884ed06fa 0x14141fa88991179 0x28dc4ce437d89da) (w 0x7fc51f861d064a 0x11f41fa8c4719fe 0xdf427685030a0a 0x226446883fa86fb)) (q (w 0x2d2a45ec3f501ea 0xc9434e48d18a1e 0x231c10686230c42 0xdf445e88d102be) (w 0x11f41fa8c4701ea 0xdf627685030a0a 0xdc2233c89908cd 0x1f921bec01106fa)))))) (q (q (q (q (q (w 0xbd416a82ed0b92 0x164c3d784670402 0x1c3438385bb0b22 0x3f4276812d02ae) (w 0x80608288991116 0x8643f182e108b9 0x11843b987a10e56 0x8662c888991116)) (q (w 0x1fec44e81b718c1 0x1dc17582ed02c2 0xbd42e4823d11b2 0x80428a849f0432) (w 0x161427688a10afa 0x414449888b01fa 0x86638687708403 0x2284085c3a10215))) (q (q (w 0x16142e682011112 0x806082889301f2 0x8f644a86a71141 0x441be81050402) (w 0x226469e420186e2 0x11f41b88c47000e 0x13b408185050a06 0x341a1bec2010022)) (q (w 0xee41a5445d9162 0xf24147845d0fcb 0xdf451f83370646 0x91c125821f055a) (w 0x57c23e80350252 0x1f45cc85030a0a 0xdc410080070206 0x2484690400789da)))) (q (q (q (w 0x2fc66984a10db2 0x28043cf8c490f02 0x4ac143870516ee 0x226428883f7025a) (w 0x157c2ae85051282 0x2d7a05fc4ed0a06 0xfdc2308d010eae 0x1a9c44a4201848e)) (q (w 0x141445080bf080a 0x55423640bf89da 0x2fc08187071132 0x14441fb812b025a) (w 0x2d1205fc94109da 0x1d3c5008499197e 0xa1c382861d1892 0x4ac2028cff03fe))) (q (q (w 0x14441fb8941025a 0x140c2af855d0a0a 0x8921b8c4ed020a 0x92c191828f055a) (w 0x28fc1bec337048e 0x6f425284cb006a 0x157c1b8820d02c6 0x2fc08285030a0a)) (q (w 0x1444095812d07ee 0x1c2c684ed1282 0x81419b40078022 0x153412c40bf870e) (w 0x9663d786dd0dbe 0x2fc14383718e1a 0x4ac23e8105080a 0x11f4265445d825a))))) (q (q (q (q (w 0xcdc1e289da917b 0x58c45e8035147e 0x21c4437845d041a 0x140c282847d10fe) (w 0x13b4288886d020a 0x444a0812d0256 0x2acc18548bd800e 0x18a41698a931106)) (q (w 0x1bb44c583a107da 0x21c422d8d05110e 0x4b409585111076 0x250445e83b903ae) (w 0x21b40828505080a 0x5400884ed000e 0x231e3018b4e917b 0x140c23e88bd0ac5))) (q (q (w 0x101414387c710f2 0x13b443681050a0a 0x1c43880111282 0x23463538886917b) (w 0x22f600388bd10f6 0x57c0ae805315e1 0x236638e82870a2a 0x11f443f88711a79)) (q (w 0x311c27685030a0a 0x1c4368105117a 0x6f423648bd8022 0xccc135838888db) (w 0x348434a86c10762 0x1dec250846d0db2 0x1c343838c490f02 0x141420282870e0a)))) (q (q (q (w 0x4ac27685030a22 0x22f43d88941025a 0x21c443f886d020a 0x291a236c0070022) (w 0x1b644ed84a10576 0x6f451f86950646 0x8342658163006a 0x1444095812d08da)) (q (w 0x22f43d8855d1282 0x414281850508fa 0x1c436887110fe 0x20da008c4ed0022) (w 0x132e40e846d8d56 0x1fa45dc802d0cb9 0x1a742e484210f3a 0x29f41d7899101d6))) (q (q (w 0x16c03087130dba 0x222232ec45b0a22 0x153432e87b1975e 0x11f44a0801109da) (w 0x1843e1465d880a 0x8ac0fd82448fd3 0x1c4c3aa82591772 0x22f6374899e84b3)) (q (w 0x26e2016c2ed0059 0x1fa42508d210756 0x144423e81290022 0x2272490c94109da) (w 0x1fa420c802d19ea 0x248444988891142 0x156c008865d0996 0x2504288850308fa))))))) (q (q (q (q (q (q (w 0x19762768505080a 0x1fa64c681dd1ad9 0x5cc087808b0fb1 0x1aac29f8c1302de) (w 0x2442490c36303ce 0x250409489210d56 0x128432688ec92af 0x13b428889410cee)) (q (w 0x139c3fd82ef080a 0x1bb444e85c70972 0x22844e8853f117a 0x4426589571126) (w 0xe6401f48ed8782 0x197201fc3630232 0x140c23e855b11da 0x1d7a32ec4ed0a0a))) (q (q (w 0x188434e80eb0026 0x184202865d0c46 0x144402d85050022 0x1a7232ec94109da) (w 0x153453e84210bc2 0x23b62b1875f88b6 0x1e2c3c787970f82 0x184612840901d6)) (q (w 0x13b4288805b08fa 0x182c34749579282 0xd441a4499d8c72 0x267e0948889043e) (w 0x1d6c115875f1715 0x1e743ac874f0eba 0x267c38982e11772 0xd41258247055a)))) (q (q (q (w 0x1844ab80030056 0x13b4288805b08fa 0x14fc63f475b9282 0x140c3ad850492af) (w 0x4432e84cb09da 0x1d2c2f285e28eb7 0x3ac2a687950d3a 0x11f46128a090812)) (q (w 0x2b345c445e380b6 0x1bd449b45e587e2 0xd8c0f385e50dda 0xe6c37589a486c7) (w 0xd8c4828911121a 0x80417784c886c7 0x22f444e42018496 0xd8c44988a113a2))) (q (q (w 0x1db43d6820106c7 0x91c16985e714fa 0x4a42f180350496 0x250402d847d0ab6) (w 0x13b428884190782 0x1a742f08a7c8403 0x83450480eb0a9a 0x11f420c82010056)) (q (w 0x2504276851100b6 0x1d343a588b28403 0xe6e204878b0f2a 0xd8c17286370ce5) (w 0x1e742108cd30942 0xb4c3a787550f72 0xe6c01a824b168a 0x11f42ad81290782))))) (q (q (q (q (w 0xd5c4b2436380b6 0x1c456588930a7e 0x1444094820106c6 0x1d6c030894109da) (w 0x140c28280110996 0x2c02100c65d09da 0x1294100436385da 0xdc638883708403)) (q (w 0x12842da83c71a41 0x1c4c16a89ad0932 0x106411089ac8a9b 0x1796629875c8bc7) (w 0x35242508d21075e 0x16ec2a682490bc6 0x144402d8baf0e26 0x19762ae894109da))) (q (q (w 0x2022a6c2e10a99 0x178c38e86831916 0x172420c8a8b1892 0x9623adc55d00c2) (w 0xebc040871d0e36 0x12842da8d21037e 0x15343ad8d490932 0x144402d8baf0e26)) (q (w 0x19742ae894109da 0x180c2fb408180c2 0x178c0168897113a 0x11f42dd8249043e) (w 0xb63898511082e 0x6fc44e8b850ff5 0x126425085b5194e 0x1c43ad8d49112e)))) (q (q (q (w 0x2224389854d005a 0x11f420080610102 0x13b4288805b082e 0x44202855d1282) (w 0x1cd4001812e805b 0x11f40308c491412 0x33a43ca40818aba 0x220212cc4090736)) (q (w 0x16d40df82590056 0x1534040893b0932 0x144423e855d00b6 0x1ec4030894109da) (w 0x234a016c011005a 0x19645448a8b03f6 0xec212cc5c90bce 0x2a0c36f839b8442))) (q (q (w 0x3ac34e86c104b2 0x35243c387110b92 0x157402d84ed1892 0x12844d98d2084b3) (w 0x1444094825906ae 0x18426583c109da 0xfa12cc9410022 0x101412c403f83b6)) (q (w 0x8f212cc02d08fa 0x250401682590092 0x1265d88898805b 0x140c2828201005a) (w 0x2b1c4df402d89da 0x8dc2fb42018502 0xedc0fa8288847b 0x541a383490766)))))) (q (q (q (q (q (w 0xc44cf824684b3 0x1843928941004e 0x2504276851100b6 0x1536008802d103e) (w 0x179e01380310495 0x4ba32ec351106d 0x3942f38bb90e1e 0x1294389872500b6)) (q (w 0xb400880610a9a 0x2504276851100b6 0x188c310869c8a9b 0x156c357803e8e3b) (w 0x15343558011106e 0x1284339403f8652 0xb5c3ae47258932 0x1444019881685af))) (q (q (w 0x18427689410a02 0xfc194802d0022 0x7e41c38336807f 0x92c1e189da8eb7) (w 0xac01a8335066e 0x1ee60838d1a8f5b 0x1eb41b8481780c2 0xdc6282875b08fa)) (q (w 0x1b7425086bf08c1 0x1844c847ad8dbe 0x2504276851100b6 0x22ce35388ac9103) (w 0x1b7c35f84a10f85 0x1e4c20448d38dba 0x267e46987af12cb 0xcd40ff81f91166)))) (q (q (q (w 0x14440308881064a 0x140c282847d094a 0x29ec5a249b989da 0x1d7445a8751146f) (w 0xe0c14782ad193a 0x22ac45686950646 0xcd419b824b048e 0x7f4202802b06e2)) (q (w 0x14142ad89b90006 0x144402d80610a06 0x26e6252894109da 0x13b4288805b1a35) (w 0x26e2523c1071282 0x16c008854d102e 0x26e64a084ed0a22 0xd5c43081eb0bcd))) (q (q (w 0xb444986ed103a 0x7ae008803f1372 0x1fdc19b82970c69 0x1a9c4154a8b83fe) (w 0xc9419a81ff158f 0x20cc3a78a3695e3 0xa3c1568c9d0eb2 0x20ac34a83230706)) (q (w 0xcd419b824b048e 0x22040fe84050056 0x2504288805b15e2 0x140c2ad8505105e) (w 0x1c44634a3789da 0x2e6c626882d168a 0x13e435a85cd03fe 0x20ac0ff85db0802))))) (q (q (q (q (w 0x78c07c86ed0d4e 0x1c143a7857d0742 0x18a403080ff020e 0x442858a371316) (w 0x13b4288805b082e 0xd5c54e48c79282 0x1a9c00a891910b2 0xfaa51bc6ed03ce)) (q (w 0xe0c1ab8af18772 0x1bb444083250666 0x29ec1154b4b83ce 0xab43ac8a370e9e) (w 0x1a541918383051e 0xcd419b824b048e 0x2d2c0fe84050056 0x2504288805b094a))) (q (q (w 0x246251bc4ed0a0a 0x2d2e00a88591962 0x26425afc6550dbd 0x28da5bbc05b020e) (w 0x444638061148e 0x2202463c1eb1372 0x7fc2028335064a 0x24124dcc4ed0a0a)) (q (w 0x291e4dc8a378d4e 0x291c07f81071101 0x7ae00881eb118e 0x3e4463c3571415) (w 0x2074449854d03ce 0x4a401f8011005a 0x267c45c403f9282 0x140c282847d0a22)))) (q (q (q (w 0x7fc0fc84a509da 0x22e22a6c06103fa 0x153419a832506e2 0x144402d8061094a) (w 0x153627685031282 0x924038853f02e5 0xf9c1a182d3043e 0x20dc4af83570772)) (q (w 0xc9419983830782 0x267e2a689410252 0x7f4015837d0669 0x24421bec4ed0a0a) (w 0xf041be8881133e 0x1843dc89310a9a 0x2504276851100b6 0x267e05b806e8a9b))) (q (q (w 0x440f5854d007d 0x7ae355881c807f 0x1dcc3a9893b1689 0x157c097872f0e62) (w 0xcc01885011632 0x12940308861004e 0x394276851100b6 0xfc008802d1282)) (q (w 0x153649d8a08805b 0x218636083730db9 0x157c2ae84a51a91 0x128447e81ee9277) (w 0xccc2a688611276 0x7f40fc8881064a 0x2504288805b00c2 0x26e42af855d0a0a))))))))) (q (q (q (q (q (q (q (q (w 0x7be25284ed0a06 0xc941b8837d1101 0x18428181ef066a 0x13b4288805b094a) (w 0x16c03087b91282 0xb44a084ed0a22 0x16d2016c03f0022 0x116422f403f8932)) (q (w 0xdc61ab816e83df 0xdf617282d90eb9 0x337216bc2e305ad 0x22aa171c387070a) (w 0xa8412344598afa 0x1c1c3ae82d7055a 0x114c3c442d780c2 0x280c16b824488bf))) (q (q (w 0xa1428242d780c2 0x117c34042858a06 0x153638887c708a6 0x1a064568b4b1055) (w 0x68a3c4c57d1211 0x1eec22f41a38a7e 0x18d45b587dd0b16 0x1fdc623875b1766)) (q (w 0x1ee60ff84ed0a06 0x2e0a440c57d19e5 0x13c12348fd80a6 0x23f647e851500b2) (w 0x245449dc6a71261 0x140c282847d0f86 0x291e0838a089373 0xf2c1e682eb0381)))) (q (q (q (w 0x2d2e0fc832f0f5e 0x28dc0ee86e90345 0x15f40e58c969707 0x2e0c4148b858dd2) (w 0x44016858d0b0a 0x2f8429f8c669707 0x24a45238b8b88ea 0x1f0a523c90d03ba)) (q (w 0x60452385011716 0x4ec2be81dd0546 0x24a44198865121a 0x26e407c85851706) (w 0xb42c685910b26 0x54276801100c2 0x22c52d87d8948f 0x3e429f886902da))) (q (q (w 0x24440e88937123a 0x26e452388370276 0x1634008806109da 0x21a601685930b22) (w 0x5e62308bb302f1 0x23f408380ff0e22 0x21a40ff87b91456 0x18427685910b26)) (q (w 0x22b23dcc02d0022 0x20ac340890503ce 0x1bac45546818d4e 0x7d41a148698dd2) (w 0x4ec1ab83b9143e 0x24dc488895f0dea 0x163434088b9106e 0x1c1c3ed4681802a))))) (q (q (q (q (w 0x10141928a8b0fb7 0x140c28283351766 0x164c0bc49b983fe 0x23f44dc80050b22) (w 0x1ee434081ff1456 0xb4008806109da 0x19e42d487c282f3 0x311c3ad847d161e)) (q (w 0x2e941b185030a0a 0x11fc33c468185da 0x26e650484770f73 0x2e942a488630f85) (w 0x2bcc3dc846090c7 0x19e423f8b0e8f73 0x7e419783d30b5a 0xd8c3dc800511fa))) (q (q (w 0x13b434082ed174a 0xcbc47e45878b0e 0x31242d5800507a6 0x2e941b185870a02) (w 0x161e276868105da 0x11fc58783870795 0x2e9465386790dae 0x2d2c47e47b985da)) (q (w 0x11843d08741000a 0x14042c887b908ee 0x2e94340858710c6 0x18427682ed06c6) (w 0xd8e0bc802d0022 0x2eda2c3c1f50689 0x9e413b861f0efe 0x158c3e187bd0c46)))) (q (q (q (w 0x19cc0e78c928d03 0x187430f882f1212 0x141423e86808e83 0x16442c984ed0a06) (w 0xd8c00880610b1a 0x164c48b47b9805a 0x263463347bd820e 0x16143de84751662)) (q (w 0x163445581d11162 0x2f3404283fe922f 0x135405d8ba9096e 0x2cc433987fd0c96) (w 0x120423c82d305de 0x1404340886308ea 0xa8c0c0817d122e 0x22c422c81d10276))) (q (q (w 0x13b4455881f1086 0x16442c6858500c2 0x116600a80f90b26 0x24243c486ed0e81) (w 0x1d061ab89ec8d03 0x1bb4403813b199d 0x1d060e783570e82 0x1d023c4c53f191d)) (q (w 0x19e4177c2d305de 0x16343de847708fe 0xbbc431474181f2 0x1a0456387410a02) (w 0x13b43dc80f908b2 0xd8c2c2801100c2 0xbbe0bc802d0b1a 0x116609d83571621)))))) (q (q (q (q (q (w 0xd8c17788b9106e 0xc9438842ef8022 0x1fdc19a840514de 0xd8e0ff85030a0a) (w 0x1014192849f151d 0x13b4282833506c6 0xb5a1b1c1ff00c2 0x154434e862d0646)) (q (w 0x341423085c91736 0x100c4c88515093e 0x1407f81071456 0x7fc47e806106c6) (w 0x34d42b1455189da 0x15442808bb30a92 0x3fc00287070f8e 0x28ac47e8363020e))) (q (q (w 0x13b40bc82ef03fe 0x5e6016801100c2 0x127c177c12f0a29 0x1400984610e62) (w 0x3fc083806109da 0x20a464b8832800b 0x1d545b28b448027 0x1cbc17780610f42)) (q (w 0x1dc449980610ee6 0x102400180350056 0x1843d0876d0f16 0x140c282847d188e) (w 0x1d4c5a242ef89da 0x264439880350056 0x14542f480eb025e 0x184177849f0946)))) (q (q (q (w 0xbbe27685050d32 0x23f44b2874904dd 0x11f417780090002 0x2627685030a0a) (w 0x9be48886ab1125 0x22177c58d0059 0x260bc802d0022 0x2600481790091)) (q (w 0xd8e44986e91139 0x1c7400880611a79 0x11f40168c470012 0x163427685030a0a) (w 0x4fc3ec4009805a 0x22741b181a28aa3 0x224c40e81d10b0a 0x179c03089b88347))) (q (q (w 0x1a0443185008d03 0x13b444c81a305da 0x68e2c9859100c2 0x1a0609d81d11415) (w 0x231a0d1c6ab0345 0x22244e8871d8276 0x1aac07c8893103a 0x197434041a38346)) (q (w 0x1a0645088371222 0xb400880f90346 0xb42c6800902f2 0x68e00a82888013) (w 0x2872144c0150775 0x541ca43bb802a 0xe4e00a8392872b 0x19221cec0150739))))) (q (q (q (q (w 0x5450d4649802a 0x1cc600a8a9c8e5f 0xb021cbc015072d 0x5456d42c1802a) (w 0x1dc600a8adc8e83 0x2ab200cc0150031 0x5457647b9802a 0x7600a801c8f7b)) (q (w 0x1c9a010c0150041 0x545a04727802a 0xc2e00a830a918f 0x287a48bc0151829) (w 0x545d34933802a 0xe3e00a838e92cb 0x265a4c6c01514e5 0x5461f4997802a))) (q (q (w 0x282e00a8cc69373 0xa8a50dc0151a11 0x8ec1774015802a 0x18407289908547) (w 0x287609987d885df 0x287e0e781d71051 0x207c455813b0fd1 0xe5e37a83968fd3)) (q (w 0xf9a523c6af1055 0x644114a7385a6 0x2a7609d8b10951f 0x19e2556c14b0685) (w 0x8ec0044ac785da 0x24bc2e48b448013 0x42400080270062 0x2cd2013c7290ea2)))) (q (q (q (w 0x42635588370276 0x287c084871d1039 0xb42c6826f0f62 0x3e411d800702f2) (w 0x2482084c4ed0a06 0x1aac41b89110276 0x20743c488a08e3b 0x222238ec71d1126)) (q (w 0x1c2c6871d0fd2 0x8ec016858502f2 0x1a02084c1090ab6 0x13b428180f903d6) (w 0x8ec00381790546 0x3e4355868083d7 0x5e415184ed0a06 0x9a38ec23b000e))) (q (q (w 0x22c04b882301c6 0x4ec0e8853f02da 0x1e940f5871d1126 0x3e420185910b26) (w 0xb427685030a02 0x24003806102f2 0x1a02013c2a30476 0x5e441b88a10232)) (q (w 0x7ae11d82a3000e 0x220444e46818d56 0x1c7c2408ac706c6 0x1a0440e88930f86) (w 0x9c2a4859303d6 0xb4003806102f2 0xa8c11d81090012 0x2601087d8800f))))))) (q (q (q (q (q (q (w 0x13642668a0b0032 0x8400e87ec804f 0x124003402d8032 0x206a003c23b02f2) (w 0x1182024c0070022 0x2d6407e84030e56 0x13b460285030a02 0x5e60e488b48213)) (q (w 0x14520f5c1c91655 0x7454742a3882e 0x265c1f345498042 0x1f3238ec2890d03) (w 0x265a38fc0190042 0xfc41f587298766 0x1dc44cb89e08f13 0x225a3d8c7890722))) (q (q (w 0x14523f4c81d0212 0xa1c0b0871100a6 0x248627681bd01fa 0x27861a8834f0091) (w 0x2250fc09f0895 0x1d82004c019003a 0x1cb2547c385070e 0x4144494ac783ba)) (q (w 0x2844664adb9052 0x17242ec48cd8a7e 0x20cc082889c95bb 0x2cae082882a95db) (w 0xe1c4d64b35912a 0x12e41698b209683 0x18244a28d310bf2 0x71442e49458462)))) (q (q (q (w 0x248608189209643 0x1f325a5c36510f1 0x16fc0b68a0b012e 0x2846274b598a7e) (w 0xe5417c80d696cb 0x29c0c781970342 0x2e2e05c80d69707 0x26da5c9c07302c1)) (q (w 0x45c3f849b7827e 0x192c6214b9f821a 0x2a40bf81a29743 0x2e9e1ca81970322) (w 0x221c45c88010fb1 0x2eae29f8be89753 0x2ec61df83bd0345 0xd545ecc1e30f61))) (q (q (w 0x1a060bf86809827 0x30564f083551111 0x248414385f10a09 0x1c402245f189da) (w 0x24860b185b5008b 0x18242028a01115d 0x112a4bbc4ed12ee 0x105c0508c258c2a)) (q (w 0x2172613c4b90802 0x254407c85b3036e 0x242a619c9410252 0x13a43fd490b838a) (w 0x205a61ac44b037e 0xe5261ec51100b6 0x2ac070819705f2 0x5f400a4c3f89ba))))) (q (q (q (q (w 0x287e2738a1e9883 0x2582629c17d1045 0x2e7c42e49618a7e 0xe1c1028330973f) (w 0x1c7e00e871e98bf 0x319601a83871a39 0xf9c12a82530899 0x16cc2f88c4884ab)) (q (w 0x2ad40d145f1837a 0x2c744364ab5872a 0x1182633c007163b 0x2c6c68582870932) (w 0x16340aa81030b6a 0x25042658c6b87ee 0x132e27689f90b1a 0x33e2636c58d16d9))) (q (q (w 0xe841dc81c904aa 0x305463688891142 0x142c2d3854518ce 0x250409484f90d6a) (w 0x10044fc84170b1a 0x95627684cb0a0a 0x132e3f6860912fd 0x1c72636c2310689)) (q (w 0x31d60c8871d82fe 0xf9c248830f0165 0x1c741448c75031a 0xcec0f9820f0422) (w 0x2ebc07c83990392 0x9640a28ba88167 0xcec10782110d56 0x124466b8b888923)))) (q (q (q (w 0xb4c4314491800e 0x237c49b8b0d12a2 0x21aa1cbc6ab072e 0x3c45d4471d8d56) (w 0x265c11687b70072 0x1aac1cb838d1712 0x724003826f0e3a 0x319c12a80b30922)) (q (w 0x2ce1178aac8073 0x2f6201cc039175d 0x2224078c8a10dda 0x319c01c883f1126) (w 0xe66338c1504aa 0x2db21c6c7851429 0x1bb460940398072 0x222460a80f0872f))) (q (q (w 0x95401c883f1126 0x33c45a5403998ce 0x1c19d82110e5a 0x4642c68399039e) (w 0x1c01c896318ce 0x8460998c4081e3 0x4642c68ac71155 0x1c4b18c6701e2)) (q (w 0x258c39640f18072 0x27446338893000e 0x956078858d0072 0x12463bc872907e1) (w 0xe7c1c889970e81 0x25ba1c8c6ed0922 0x208c04481390a7e 0x224c12a8117021a)))))) (q (q (q (q (q (w 0x258c633858d01e2 0x242a078c039000e 0xe463389410252 0x76c444425581e2) (w 0x258c6af885c8923 0xe40788491000e 0x225a38ec25518ce 0x279c44e83ab137e)) (q (w 0x208c41f8917136e 0x25040948117021a 0x1244444800712c6 0x1c744508c670072) (w 0x59201cc25501e2 0x14fc64640f18a7e 0x7442be821084ab 0x9540b680970f9a))) (q (q (w 0x2ec460144918a7e 0x1c7649f893d0726 0x13b427f840511b1 0x40c3884729800e) (w 0x1ca41fd472d81fa 0x1ca600b871c87f7 0x5143a0c9e715dd 0x1cac265c04b0996)) (q (w 0x1ca407e84ed0e5a 0x172426584208e57 0x1cac3cf846105ea 0x11b43948b630206) (w 0xfdc2c9859109da 0x132e35789e1082e 0x254423e83fb08c1 0xfdc2c985910a0a)))) (q (q (q (w 0x319a1fdc4ed0a2a 0x145423683fb0996 0x1dba1fdc03909da 0x1b4434e83cd06ea) (w 0x259c2e4874f0dae 0x5545b18aef0ca2 0x4ac287800709da 0x132e1fa8d5886eb)) (q (w 0x11b41ba89510a0a 0x4a44f086af13ce 0x319c01c84ed07f6 0xdd62c985910b1a) (w 0xd921fdc6550db5 0x842328c1c50276 0x19446334729803e 0x1abc489465186ea))) (q (q (w 0x1dbe05089608e57 0xdd61ba81190ca1 0xd9609481c506c9 0x2502328c9c31891) (w 0xd961ba8c6706ca 0x2a2468b8683079d 0xf3e2e486df0cb2 0xebc36982271505)) (q (w 0x1de44df83ce8ef3 0x20407585c90d3a 0x3ae2ae847d025e 0x1752097c11906c9) (w 0x23142e4875f04e6 0x2d8c3cf84191256 0x40c3968aef0432 0x1c4c357846d13ce))))) (q (q (q (q (w 0x144402d83f70252 0x13b428280e50a02 0x172417a42739282 0x319c4f0827286cb) (w 0x9ce01c8375025e 0x10642e488390211 0x13b4357874116c6 0xf3e02d812905de)) (q (w 0xf3a3a0c7790aa5 0x144401984ff13c2 0xcc10c894109da 0xfdc3898c6701ca) (w 0x2504276851100b6 0xf3e1ba82730072 0x291a395c9e70e55 0x18c414c4779880a))) (q (q (w 0x1a741938b870fae 0x1afc53e8a7b0bc2 0x1f0c1d783c5078e 0x10643bc816311a6) (w 0x101401a802f0e56 0xfdc38984ed0056 0x1f1c476402f88fa 0x1c4c38882190f3e)) (q (w 0x13b4288805b07ee 0x14440178c668533 0xa64097812909da 0x25041e7895108fa) (w 0xbe139803906ea 0x106453d86bf0f85 0xbe4f0802e864f 0x2504017812b08d9)))) (q (q (q (w 0x2642017c375025e 0x178627682850fd6 0xac23681bd02c5 0xbc236812b0bc2) (w 0xfdc0978273079e 0x2504276851100b6 0x2272017c03906ea 0x4be4498363192e)) (q (w 0x2ce4070829f0439 0x139c68c821d84c6 0x1fec1188609013e 0xb4c178864b11aa) (w 0x4bc33488630ce6 0x22843e1848108f2 0x13b4280855b0396 0x1c436888b0072))) (q (q (w 0x224c2c985910b0a 0x3462139c02f0b1a 0x305a14fccd114be 0x224c003886d1382) (w 0x1fea1bac02f0b1a 0x5840dc83cf943e 0x1fa46a4860900a6 0x100444584030212)) (q (w 0x19ca084c417103a 0x334423b847f11aa 0x143c08488951412 0x1634449888b082e) (w 0x1c43685910b26 0x4263348039005e 0x19cc3258d1911a9 0x100c23b847f112a)))))))) (q (q (q (q (q (w 0x19a4084851508ce 0x13fc2be81cb025e 0x21b444584ed0066 0x224c2c88585000e) (w 0xdd440e82730b1a 0x2542084c02f1142 0x164c13981091ab2 0xbc445858d0b22)) (q (w 0x224c64186508213 0x27044f38b65112e 0x1c436888b02a6 0x3e4288805b0252) (w 0x14044a0850501ca 0x9ce017810909da 0x4be4a68b49025d 0x280423a848108f2))) (q (q (w 0x72c22f8d050ebe 0x224c10c879f0f8e 0x207463581030e5a 0x3942ad88a104e6) (w 0xbc44585050a02 0x13b4288805b0e26 0x39601c81091282 0x13fc5b28c331125)) (q (w 0x4a4003886d01f2 0x12e468042739282 0x235422488c514fa 0x222c466853f113a) (w 0xdd64f388970142 0x227430a8c3501d5 0x54c02d8713118a 0x312439a87570142)))) (q (q (q (w 0x100423e83751126 0x105c4f388970832 0x254444589410252 0x13b428889c104e6) (w 0x424072800710da 0x224c0408039005e 0x9cc4a8847d06ea 0x27044f388970832)) (q (w 0x16c20b812902a6 0x13b428884011282 0x394017800710da 0x183c1e740818212) (w 0x10140b188950372 0x105c44982990056 0x21b427685110802 0x3ae23e84ff0256))) (q (q (w 0x14442f881bd007d 0x1d04230403f89da 0x9ce382874f1a0a 0x106444b82310695) (w 0x100c3d683ab04e6 0x1ce40bb872d0252 0x140c02d80330e0e 0x1444445803f01d6)) (q (w 0x13b400380e510da 0xbc040881d0256 0xe408487131282 0x11dc23f812e82ef) (w 0x15342048d0508ea 0x15f40e5879502ee 0x3ac28180330e5a 0x2074095803f1126))))) (q (q (q (q (w 0x16c07288a10102 0x13b408489410a22 0x1c017888b0072 0xe60e78916805f) (w 0x4a040c911121a 0xca40828adb0396 0x3ae0e8839081cb 0x4ec28280f91329)) (q (w 0x4261ad84ed0142 0x392097c2950661 0x39608288330dd2 0x5de04f84e70439) (w 0x20b411886090be9 0x394339864b0c9a 0x20dc3e1848108f2 0x13b441e8505020a))) (q (q (w 0x16442c68585005e 0x876084855b0b26 0x9ce1948adb0a09 0x424139821d0a01) (w 0x4262c6802f09da 0x87637484d30b85 0x84400a818116b1 0x141428080f90ab6)) (q (w 0x12443c813b03a2 0x1c27681091076 0x68a00ac58d0b0a 0x1a02084cbb1144e) (w 0xeac4db4211873a 0x1bd437488b884e7 0xd6c09d8a668533 0x16446ac437583a2)))) (q (q (w 0xe462c683f50b26 0xe444a880f91641 0xf3e00a835b0276 0x52233c6550ce9) (w 0x2644a2446d8722 0x51428a87ef082e 0x27ac41689e70252 0x1644002804b1412)) (q (w 0x541fa84010b26 0x20dc2be80e5020e 0x13b461c882912a2 0x16142c683cf08da) (w 0x479805e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614197995917986568899581444951810054),(3,66526292647977),(4,138553096519884),(5,77380587593332632860598448),(6,8412530502476195242009),(7,72544293960510362747142292),(8,756671263690891289),(9,633892403614391364610530476056),(10,4464589499630854250564),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,138553566380241),(22,1035947774888738918),(23,544993834867269684),(27,66498889919009148279898245),(28,9335137974922450845849),(30,1044953874766020741),(31,2150175606767665305966606706483223),(32,8275497973018716158378332622676000),(34,972886384317177865),(35,108312969494662),(36,756688308402839637),(43,7932928706946014584982),(48,548888),(50,972895727280791687),(52,15089616805076205092868),(53,8560257638483614703761),(54,3726625141846561857561),(64,67706967170383087817064544),(72,9445746397716004733073),(89,104465954054279),(95,454899300049461268),(101,382843355748802585),(104,2150158270771006118244577152696359),(106,1328598175166021636),(114,42041399458570660077530587420957253653),(117,76472859994754359093379225),(120,1013411081966788743),(122,391835709247488007),(123,8560329682881567031432),(132,8191138089631076319382),(133,9335079445722031464596),(143,436884902143926289),(151,490925348289396781),(155,127008022667411),(178,972878685320454279),(187,4706083596713820645676997105942673),(188,131952200777792),(202,1004423675800354956),(204,454892702778335252),(205,1004423673317326988),(207,7969961814927749595272),(209,102266259734690),(244,2292182188181463838263381710028846),(245,10805051408),(246,127008022667414),(247,191322204667997),(248,990910679572062229),(256,828744802392399966),(260,10773132750418941878276),(261,10773348923201055662084),(262,30225949706249592599814150),(264,477902285929774019376743448731),(265,67076719501374),(266,810742502202318980),(267,67627347927078),(268,19949416080169151068422148),(269,1026919682362613892),(270,76473450434700800018735264),(274,3910998007541573992492),(275,1324083581899038726),(276,1324114368627277863),(277,1324114368627269638),(284,1035923583082487942),(286,127558852591751),(294,7382507579),(295,14429913151),(296,8486371573100229017768),(298,8301755493232384573575),(300,106115221520534),(302,8486470664935945076903),(310,60479448473622),(311,15033172020),(313,828755250437480511),(317,1806001728584532012),(320,62129319952422),(322,247613700556306142509884555268),(323,15089828501747556081668),(324,106115691282594),(332,141303419248704),(333,8892402627796626940069),(335,1080990919531282601),(336,19948161548430509430849540),(337,109407246106646),(338,9445800424966601416864),(352,105015844151461),(358,18777495625973433720823837405930176548),(363,17614360175953655691944139750933315588),(369,144296838723723623784526137673458947080196),(375,108099036849946628),(378,454917444139106381),(389,1085473625552068770),(397,141300197630118),(398,67077122302031),(399,1080969475564830864),(400,8523422683936004055175),(403,18777495630924589562697069321106546754),(414,8275485592711628975898357846917186),(433,9482765963555997745204),(434,463926292661289037),(440,7969862722541807911060),(442,15100879001),(444,33853944681723146380099628),(446,14610330271413866733609),(447,1040455223679320279),(454,1819515276648505402),(455,1153027619828285585),(456,477433793545429061),(457,103915996954786),(458,139100905914530),(459,1139534413736255650),(461,96113402976907218217410599),(462,106115557081250),(468,302091223419580002583980638224),(477,1153027619828400290),(487,51082761127398473158287445),(492,7969961819876021706900),(493,9482743478550726713533),(494,121502545084448),(498,6789122479188201242757),(505,80273342496835),(509,67077793103919),(510,887298196832829572),(511,896305396087570564),(515,1459212463857246212),(516,1459221259950268420),(522,1026937276964839556),(526,1468229559387799623),(527,1468220762757849094),(528,1468229558850871302),(536,1035945575865442438),(539,1643872141999194156),(543,6789163015433339715717),(544,7969822195093433688214),(554,130857454854359),(556,1581209),(558,9683574662911381632072028265122590544193785110551),(559,191321466445903),(560,15053020595190753755202),(562,923326993851793540),(563,62129655119919),(564,932334193106534532),(566,4464589499631256920149),(567,986377388634980484),(568,56631426015279),(569,119860593524899),(572,455613016037488158876363300940),(578,70126110225840184721842312),(580,8892375602351109079176),(584,42041399458554944411026682838435135528),(594,876638),(609,436899746557460497),(613,3911142140323983638597),(623,139104395829441),(631,106115020226720),(635,14351972260597132320786),(658,123709958054101),(676,981897982156111924),(680,1134991228871524484),(707,12752191651),(722,14429659271),(733,454899299512557576),(741,213861857525859),(753,144296839210555928168030771995941166981159),(754,32040297616812779986280454),(755,26391030702085),(781,118210252177561),(786,7932928701997742473364),(787,508942496181723153),(793,1639371844329701420),(794,1639371844329504812),(795,1639370194458083372),(803,1080994217999302828),(804,633901471333153050184327495884),(814,138550881722392),(817,131957436235982),(818,131957436039342),(819,131407076245678),(824,119988322751631005075972102),(833,55531914371117),(857,1745043),(860,141303955832982),(883,141303955062848),(896,1751936540138848260),(897,869298094524989600),(898,1769950938648330244),(899,1787965337157812228),(900,414377898519330836),(901,1751958533056086060),(902,1823994134176776196),(903,3318039),(904,1842008532686258180),(905,6308765755),(906,19948751844240868136501252),(908,3252489),(909,3318025),(910,828761848581210245),(911,981897982156013608),(912,3318029),(913,3186959),(914,62129655373895),(915,76473450466210052343873681),(916,8191345248616261517459),(919,9445602261634255175840),(920,77380144655277889709949088),(921,139104864895060),(923,3219739),(925,8275485592107166030057297901273120),(927,3318049),(930,3252517),(931,3285285),(933,3350821),(934,3186983),(936,3252519),(937,3285287),(939,3350823),(940,1769972931565568044),(941,292763115857453076),(942,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(949,3350833),(950,14352044320389790793794),(951,1013411082570768534),(952,1139516821281816738),(953,14499618272979467206722),(954,14794766178158820032578),(958,3350845),(959,3187007),(963,3350847),(964,77378373745326615426252960),(966,56631627014151),(967,3252549),(968,7674633757517434462344),(969,3318085),(971,3187015),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,14647120165776485146642),(978,14610298737421724516418),(979,2150158273189152981948456065581074),(980,224307217989731),(981,67076719501344),(982,123314344733815953424924734),(983,1819512527936544812),(984,77380587377133458709299360),(985,3318097),(988,77378373745326614956474513),(989,3318109),(990,869296994543485073),(991,3318111),(993,32040076413534073967444034),(994,80273342496875),(996,12950091770787864870978),(998,756685010740740136),(999,1026900988382969956),(1001,954843394345042004),(1002,864771401797632064),(1004,138548264091780),(1005,1643850149081956356),(1008,1080944183911415920),(1010,12953370774),(1011,963850593599782998),(1014,1035908187637710950),(1015,684627416702812184),(1016,1008886589873487968),(1018,9445746396616225054880),(1019,486444288650321940),(1023,855786744276238478),(1024,12953395335),(1031,6198781630083369041960),(1035,3136185196506557620230),(1040,200118431785009),(1041,810728206269186100),(1048,508967237945180222),(1054,5704802357),(1056,1567303803656110161),(1058,436899747228819481),(1060,454900949786730537),(1061,42540427871886548447684223523412115520),(1063,1013430876867518624),(1065,436896998047211552),(1067,7121298999747529801873),(1070,6789163015433339715732),(1072,6308732987),(1073,34156065546254697881944112),(1076,1157564208629153856),(1081,2150098844208105591415719610859524),(1088,1153060609002840217),(1094,2150098844208105591415721020260358),(1101,12617998490),(1106,1117012568181407864),(1113,139101106634816),(1118,9335137992517052792985),(1120,1116976830361927800),(1123,8043699247229109936261),(1124,1116968032187777040),(1128,15369306152),(1129,262472306016578131787755569214),(1130,1080990366486618164),(1132,8295720954245783424635853655408644),(1134,1116972980930379896),(1136,77380144799411771899838671),(1150,391858250309730311),(1163,9335137974922450845856),(1168,534849946030915780637762986004),(1175,454917444138770437),(1177,9445818439364708155552),(1181,1876075),(1182,101167217877125),(1184,51682885672982),(1185,6308913214),(1187,17614238568164834107961725334996574212),(1188,382838957635182617),(1189,67077793439806),(1190,1013432525396541492),(1191,51682885394454),(1192,50583374045204),(1193,84122774044758),(1194,123709488226454),(1195,1013394038865428625),(1196,1067469667436363860),(1197,16644481144),(1198,1482872),(1199,138549270413376),(1202,8043748802220791185540),(1203,60480052568134),(1204,119307280253024),(1205,119305065463832),(1206,936832844864536709),(1208,119307280056404),(1209,119307280056406),(1210,1153058408301527209),(1211,1428429530982257704834760262896356801562201263748841414662),(1212,977386682524008512),(1213,101715093749800),(1214,101709120864280),(1215,127558852591785),(1216,864747209320038440),(1217,127558852731046),(1218,127008090284182),(1219,136904298913942),(1220,7382745171),(1221,139104060448961),(1222,9335065917328412917905),(1223,999917878961684615),(1225,855768601864618126),(1227,869296994543542434),(1228,990910679573176468),(1229,441403896880578610),(1230,9445872508951535943856),(1231,7305658333200229924999),(1232,7382745139),(1233,2039860),(1234,9445872508951536042172),(1235,16979525716),(1236,139100301197364),(1237,16979230772),(1238,262470492037476332793191841836),(1239,16979525684),(1240,968383332164452484),(1241,12349259839),(1242,14497276039),(1243,855785095612801159),(1244,633901773564598946092073427106),(1245,508929300297359377),(1246,8302007711854148894868),(1247,62129319952446),(1250,127558852092039),(1251,101715094102056),(1252,9445872508950931939516),(1253,1153060609002676412),(1254,119307280253014),(1255,855785096015585430),(1257,1044936279962443912),(1258,1153060607592603709),(1259,1013428677844189334),(1260,6510305342),(1261,6308741171),(1262,828755251108577392),(1263,46733808001044),(1264,833265444986740821),(1265,131407076188334),(1266,77380144857964063808397509),(1267,127005942423702),(1268,12349366422),(1269,463926292795531271),(1270,9445872482560236716185),(1271,454896551270359060),(1272,1837521430767157324),(1273,454896551270432809),(1274,7969822195093433688197),(1275,1008928926440472731),(1276,53332153090118),(1277,45633759518740),(1278,2271904730338006202848682145497134),(1279,436884902143983641),(1280,1182079707477549035912689670677829907248103428),(1281,2150190453584585897409895756611588),(1282,454892702644117542),(1283,436900846270783557),(1284,262473514794756239832709087236),(1285,123709689569415),(1286,16980336855),(1287,14899970267),(1288,71334740861516985945653381),(1289,463926291520200745),(1290,1432205708694642746),(1291,136904701436001),(1292,486444289657053225),(1293,1013429776952729733),(1294,1134991228871426180),(1296,508960090515308561),(1297,9445602263833815408807),(1298,91820294217736),(1300,184665178586136593),(1301,7181475876),(1302,83015275585556),(1303,12818792558),(1304,990895284665188492),(1305,414377898519330841),(1306,67623992074260),(1307,139103254118496),(1308,4169419059958408093734),(1309,382843355278901268),(1310,936845489248239752),(1311,382835108740366361),(1312,896320790592208983),(1313,436884902009765913),(1314,3910998008641085620268),(1316,508960090515693600),(1317,53332488675360),(1318,114905475432480),(1319,4169401032363879833612),(1320,238708374114467845),(1321,454892702174330888),(1322,990895282853150867),(1323,72845455256526777146785932),(1324,963862685744357416),(1325,10067542163),(1326,14295416979),(1327,131957435981998),(1328,855771900198150286),(1329,1153058409375269017),(1330,1153058409375523000),(1332,292766963879641105),(1333,140754200363161),(1334,1013430876867526816),(1335,15053034108739421585474),(1336,16711360575),(1337,7121298999747529670705),(1338,60480052420678),(1339,495452589698629654),(1340,7674638264415596716168),(1341,67077793439838),(1342,7382720599),(1343,118761685827731),(1344,869298644079460514),(1345,60480052568102),(1346,13356171399),(1347,136903627292807),(1348,33551491928950896100589612),(1349,110016382110509113201205268),(1350,8486475169635755163801),(1351,14905446628856040955950),(1352,7584145475),(1353,62129655570480),(1354,67627347927110),(1355,9445746396616225038496),(1356,9445872500154570481824),(1357,508958440778506319),(1358,12953518233),(1359,9445746394417134698656),(1360,118209849352345),(1361,9445746396066469306528),(1362,1121524414547886164),(1363,972878685320454277),(1364,12349390871),(1365,7969822190145161576581),(1366,104465954029703),(1367,127006345199791),(1368,8707854109071897624645),(1369,12752224443),(1370,76472675441738631538278548),(1371,1080990368634101844),(1372,7121258456349928054824),(1373,101165137207431),(1374,127005942268039),(1375,8191210148874247389329),(1376,936845490254913671),(1377,99517547618454),(1378,8560329700476370092167),(1380,64986551998826948334813319),(1381,12953493654),(1382,9445602261634188050582),(1383,56631627399206),(1384,8855121781692070961176),(1385,1071978770998018193),(1386,8855391997672062066729),(1387,8892371098751481217159),(1388,1747442840008957956),(1389,8264952076524132671509),(1390,56631627382820),(1391,106115221471382),(1392,508942496047636512),(1393,262468981064678267941168398340),(1394,508960089911697440),(1395,90716488089668),(1396,382843355748802580),(1397,91812442480676),(1398,8855247886883912065045),(1400,1153027620096901280),(1401,123314603042287727034376258),(1402,7822234720708013883476),(1403,7382769755),(1404,1010193228270035548701096288322),(1405,508967237811044429),(1406,3910984495093021786156),(1407,7382483003),(1408,7584178224),(1409,761196308224704647),(1410,14429888659),(1411,9150454357554480742416),(1412,3173137230899041058820),(1413,8892262985418631422092),(1414,869298094323663008),(1415,32946918338680239438708780),(1416,12953518230),(1417,14429987000),(1418,14429986997),(1419,88520819679252),(1420,53332421550148),(1421,53332421550112),(1422,11274715176),(1423,1153060605445120093),(1425,75319768064036),(1426,1482836),(1427,32039965719555534293139522),(1428,32040039520042628013457474),(1429,8412399899736201928725),(1430,1117015317564457080),(1431,62129320009798),(1432,981897982156210240),(1433,4169419068205819101221),(1434,8412526029114077519893),(1435,67405289081771745413832844),(1436,936845490254913669),(1437,121501739794452),(1438,1432212305764409390),(1439,1842039871855124526),(1440,17614096554156082120668584884350394414),(1441,106115624247446),(1442,10847144905045612494854),(1443,122060220833942),(1446,972895730905170070),(1447,5030634338930143517415445326135432),(1448,9150521906049252991096),(1449,508963389318750249),(1450,1117010915222388856),(1451,8187682863),(1453,6308634671),(1454,4501496501875354517541),(1455,62128715710511),(1456,1085494518219399313),(1459,12751912999),(1460,414377896640176147),(1461,33853944744784538091667500),(1463,110620845020329074924044334),(1464,1801498680323637266),(1465,277330607695589446404865884176),(1466,454889953395154949),(1467,210471267547021728106296811538),(1468,277330608654923736974124138512),(1469,127008492937429),(1470,12818563123),(1471,3099395315889445421062),(1472,127008023158934),(1473,42041297915283468525867320578510225541),(1474,139104395993310),(1477,6494042131851214160008),(1478,62127776325680),(1479,138552894742660),(1480,292768063391211537),(1481,144128933447737351),(1482,56631425687559),(1483,3800484178484821090336),(1484,382828510462550021),(1485,59380540940324),(1486,262473817100029646078455365636),(1487,554652754423272793073758814304),(1488,1076422438717759505),(1489,463924644199129120),(1490,62128782958640),(1491,76472675441733133845823633),(1493,8302034753243592204433),(1494,59380540940356),(1496,12819202210),(1497,55531578957860),(1498,17614157431096058850378155918396276740),(1499,11732678730511248998446),(1500,14905446628855839596585),(1501,14429962406),(1502,132506722295983),(1503,2150168177918171692144604718940204),(1504,981902380337037398),(1505,7674714826158011170952),(1506,18611342116595589996608210193122328592),(1507,1139547059999326328),(1508,8560329700476840444040),(1509,1117025213370474616),(1510,7674638256168252850309),(1511,53332488609824),(1512,14942340134597927993410),(1513,14610298741271156064322),(1514,1085495069048955046),(1515,1004420928095387712),(1517,12752191511),(1518,62870046276205269243494536),(1519,72845455265533976401526924),(1520,1080983771162443888),(1521,486444291670548557),(1522,1044953874564259973),(1523,14497276111),(1524,8302034753247350358161),(1525,14899937495),(1526,70126110225840185393381574),(1527,262472608284894998395076755462),(1528,8302034716959037333646),(1529,8892267488468502978700),(1530,15503655087),(1531,131957436063918),(1532,1468220762757849127),(1533,1643868844672458756),(1534,56631426162767),(1535,5132046386948918436925387528782000),(1536,292766964148019217),(1538,454914145603756037),(1539,1886474563802689492889026456379398),(1540,9187564043775398912184),(1541,8302034753247149031569),(1542,9445746397715736682656),(1543,1153045214162182304),(1544,67102983767830900373586054),(1547,123707407540377),(1548,508960088569397265),(1549,118761685827737),(1550,508966138030718993),(1551,508960090381090833),(1552,7969822190145161560199),(1553,1035932380249309352),(1554,8892267501115302813832),(1555,8892091835983105417285),(1556,756688860038086696),(1557,1121527164670107745),(1558,16711540889),(1559,6789122479188201316485),(1560,92369111253032),(1563,104465953898535),(1564,414377900465627161),(1565,3726656680787848798233),(1566,232759024658543926704322306069),(1567,5131994385304842168997379719700616),(1569,508967236401635345),(1570,1153054010859249824),(1571,52232909922324),(1572,123314344747336099095494722),(1573,382851052867067929),(1574,633901773527669423098173849748),(1575,8301863579623441465480),(1576,1777731),(1577,810733154071511092),(1578,9445746397716005191833),(1579,8818543570815791923350),(1580,71637415128356456358346950),(1581,9445818456959444811991),(1582,120960776315013),(1583,454899300049502253),(1584,76473450434700800018350225),(1585,130857454854351),(1586,16616749597001832857537264390148079622),(1588,454892702778163205),(1590,127006345199785),(1591,16106971203),(1592,7969714099905612644485),(1593,981901280825409620),(1595,463893304023654407),(1596,954847243642388564),(1597,131957436039345),(1598,118761685901462),(1599,972861642219094161),(1600,292768063391268881),(1602,7969822190145161576583),(1603,1153045214564942040),(1604,508960090515251217),(1607,76472860125378542650794137),(1608,15101255815),(1610,8302034753247350726816),(1611,9445818456959444811936),(1612,77380587593332631719485585),(1613,8302025743848535875744),(1615,8560262142083242205337),(1616,1071984270166909094),(1617,1013431976446263501),(1618,123709958086810),(1619,508967236401635369),(1620,8892253978219376681096),(1621,120411020517526),(1623,11141300287),(1625,153825742729892265251529057576965141217284),(1627,423386199231766547),(1628,10847149439983603220486),(1629,140754200232105),(1630,490945691066671136),(1632,1139543212715376833),(1633,16711950551),(1634,981897982155882520),(1637,1080985420899663984),(1639,6789122479188201341073),(1640,127008962560169),(1641,1468229559052197894),(1642,53332153114646),(1644,9445746396616225063105),(1645,132506252386497),(1647,184665178586120209),(1648,65289927187891973176606855),(1649,8560118005452407775367),(1650,1153058406153920665),(1651,508962289807368260),(1654,122603734704231),(1659,13429734144349726933060),(1660,106114214838422),(1661,53332421533776),(1662,62127776063527),(1664,279807698028289527123580387394),(1665,17614238568165740802326436309092384812),(1666,30830486412040401280090116),(1667,262472003526792244406432153644),(1669,53332622811168),(1670,8560118009301034016903),(1671,1116976830227726456),(1672,117662039179350),(1673,130857387729111),(1674,152464114477142015958780054190553332850734),(1676,130857387729065),(1679,32038674249289998237229062),(1681,436899197473169440),(1682,60479649800254),(1683,1008926177124515936),(1684,9445872508952140120269),(1685,1139532215585275928),(1686,60480052158502),(1687,122060287959187),(1689,2028404386586195586886435954900998),(1692,136901949726870),(1693,1153058409308422328),(1695,8302034753247149424800),(1697,9445746397715736731808),(1698,14899929286),(1699,15101255830),(1700,262474119257666047147430658054),(1701,7969822190145161576595),(1703,3726656680787848798228),(1704,508967237542346769),(1705,382835107062530056),(1708,32040076413534073967386690),(1709,15089914069593136472110),(1717,2150190453584401461496005454520324),(1720,1843415),(1722,108862792409223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c3268d191059 0x11dc23f8b350ce6 0x39423c84818806 0x161419489510afa) (w 0x20dc2c68829002a 0x13b4017846d1872 0x12e45d04479879e 0x2e0c22585f90fe6)) (q (w 0x14543f784170132 0x8c440c8129028a 0xefc62b44d38c12 0x134c4bf85f514be) (w 0x27ac41682310c12 0x1644002804b1412 0x541fa84010b26 0x19a40e5810701f2))) (q (q (w 0x20a441b857d01ca 0x1c23c897d12a2 0xf3c23684ed1872 0x120401785850b1a) (w 0x20dc4a8857d01ca 0x13b42368c391052 0x16342c2802f0652 0x1242002c3cf002a)) (q (w 0x221c1c8850301f2 0x12443c81d10276 0x163400a80051076 0x1600384ed0b0a) (w 0x7d44578397124d 0x279c42d40158462 0x41407f8b7681cb 0x20f44a085050a22)))) (q (q (q (w 0xe46002802f09da 0x2504094835b0edd 0xf1419b43cf800a 0x8341428163006a) (w 0xfd4276845d0256 0x83602d847d09fe 0x272c2cc859f1989 0x1ba40e583830026)) (q (w 0x83441b8833180e 0x11f41fa855b11a6 0x1082009c05b0b4e 0x1eec140842188be) (w 0xe1c3d78d1f0f3a 0x4c1d7820d180e 0xbc003871311a6 0x16c2d3847d07ea))) (q (q (w 0x144a084ed0a22 0x2c1628d288027 0x167c4258b31072a 0x72c30a8c970b32) (w 0x22e442188b50532 0x72c14c893288bb 0x96214cc86b126e 0xd5414c839704fe)) (q (w 0x341214cc12908ba 0x22b42028cb30e4a 0x207c09588af19a2 0x16c20b83f5005e) (w 0x11764a084ed0a22 0x1954360828b0ec5 0x1b7c36e87ad0346 0x3941d583b3076e))))) (q (q (q (q (w 0x5422e83550686 0xfd42ad8299064e 0x4a42d3847d09fe 0x5627685111282) (w 0x29ec23082b5167d 0x11744df84190502 0xe4423e84ff07ea 0xa6600284ed0a22)) (q (w 0xe4400280130029 0x16d44834013879e 0x245c4f381b7002b 0x2a2436f43cf81ca) (w 0xe1c603445d8f5e 0x11f41fa87a108ba 0x7144db8b9e88bb 0xd6c2ae88d30756))) (q (q (w 0x16c20c845c88db 0xf14118801488bb 0x1a541d583330686 0x126425086d90dbe) (w 0x1c4c236845d1a92 0x54c23e84ff07ea 0x5602d812906b6 0x22bc49380391245)) (q (w 0xe61ad80e513ce 0x3434160c3bd0581 0x11bc236c9b719c6 0x21745988117021a) (w 0x112c0db84cf09b6 0x22d461386150b6a 0x277420b84011156 0x1f6223cc35b0142)))) (q (q (q (w 0x217448b8043021a 0x112c25c85b5036e 0xc4430a82691a1a 0x1f82134c0a106b6) (w 0x217408b810d1002 0x27743e1826903b6 0x202134c35b0142 0x277423c82690aba)) (q (w 0x100401c84190142 0x105c1ad847d07ea 0x9cc3f640398252 0x128408b810d0dbe) (w 0x15740ed8d4910ba 0xd6c4f388af120e 0x16c00a80390402 0x13b44a081290a22))) (q (q (w 0x11f41fa8005005e 0x561ad80130722 0xfd4414820d11a5 0xf14603403988fa) (w 0x126425085b50dbe 0xfc040c45d1a92 0xfd438980390aba 0x13b4288805b08fa)) (q (w 0x1bac1f440399282 0x8043b8890d0622 0x279c1dc8907139e 0x215448888ab06aa) (w 0x12641e7403f8252 0x352445789271246 0x6ec04f87fc841b 0x22d44bb8921169e)))))) (q (q (q (q (q (w 0x1ad428584f9103e 0x16c20b83f50802 0x9a64a084ed0a22 0x18e462c81b71499) (w 0x20cc6608615122e 0xec2139c8371032 0x1a6419189db08e2 0x9cc5008035147e)) (q (w 0x83420c8c490f0e 0x4a41fa855b13ce 0xfc2ae826900b6 0x25042768511082e) (w 0x1ad428585450072 0x11f400a801309f2 0xbc002839109fe 0x1c1348355000e))) (q (q (w 0x142c2a2847d09fe 0xfc2ae84f90d6a 0xbc4a083910072 0x8360028013002a) (w 0xfbc1f387710ded 0x6dc1d582d3139e 0x12842da86df0cee 0x8046a480e50932)) (q (w 0x834334829906aa 0x1ad401c803f0aba 0x16c094847d07ea 0xbc4a084ed0a22) (w 0x141c88013002a 0xfd438980808027 0x5602d855d08fa 0x30e40028c3d1281)))) (q (q (q (w 0xbc00984ed0a06 0xe626786668027 0x108201fc8170a09 0x1ebc193879d0f76) (w 0x301c45e83871106 0xfc23e88d303ba 0x21c4008802f110e 0x13b4288805b0092)) (q (w 0x156c2d380051282 0x1f3201fc013000e 0x3c40b78aab021a 0xfc437897b03ce) (w 0x250409480490a7e 0xfe00280070026 0xfc040c8170a05 0x144402d8011005e))) (q (q (w 0x14009894109da 0xccc149820a807f 0x19dc1d58a7281cb 0x352424c84a10dbe) (w 0xe8448b88830402 0x54437897b03b6 0x157c2ae8391110e 0x12441d88710022)) (q (w 0x2504288805b0252 0x13b401f8879000a 0x2040038013005e 0x144402d8011005e) (w 0x14009894109da 0x46353810a800b 0x247a009c30b07d9 0x1f142f5814513ce))))) (q (q (q (q (w 0x8643a98025044e 0x187c13b827916e2 0x5643f88cf0c42 0x217c071871d0f89) (w 0x2454668891e805f 0x145451584170836 0x1d1c000812d0412 0x21fc1388b71002a)) (q (w 0x2cc60b882f005e 0x1b6c2c683ab1212 0x188c276869d0db2 0x1c43f86210c3e) (w 0x56002889913c2 0x87c11885eb123d 0xd12017c6210c3e 0x187c31186db0756))) (q (q (w 0x14003887f005e 0x23643e381ee807f 0x126467815f0056 0xeac02481290695) (w 0x30e4017861f0db6 0x271c41781050a0a 0x13b401f83551162 0x188c00a800710fe)) (q (w 0x188c36c858d000a 0xe72002c0050c3e 0x1e3c4872f05ee 0x237200ac13b1379) (w 0xd1a01fc14b028a 0x297c2fa40499762 0x2ce29e89748103 0x42e0ee854102dd)))) (q (q (q (w 0x7be352800512b5 0x140f789a3113d 0x8262a1844083df 0x2292106c6610be9) (w 0x13ac2e342198ada 0x9c62cf88a484d3 0x872139c4030f85 0x193454a42798b3e)) (q (w 0x25404487d88533 0x4641c9833a8723 0x3be0bd80ee879f 0x16fa0bdc28d0ce9) (w 0x106428b43e99416 0x280420285048843 0x13b4691858d0abe 0x1b940594441837a))) (q (q (w 0x15b42bd802088bb 0x12061d0888888f3 0x124633c849d0ce9 0x1a24cc57d190d) (w 0x15ec10c44d383c6 0x18ec20685dc8433 0x15ac2bc85488a03 0xcb619685d88a9b)) (q (w 0x7744fa88c102e5 0x17862d389690142 0x119a2f8c0051271 0x4341c8462185ba) (w 0x7742a081730216 0xe4409c8a1c8723 0xe462a081dd13ea 0x8c44bf8bf50101))))))) (q (q (q (q (q (q (w 0x114425384308c63 0x252a31dc401089a 0x1412328c6b90756 0x52c3ec80990c76) (w 0x18c44938651028a 0x24dc276850b0c2e 0x20dc082853d0dde 0x18ee0f785f10722)) (q (w 0x140a210c5930841 0x312c20184210f86 0x13b430b8631124e 0x7bc08288df0b4e) (w 0xe4635f8391106e 0xd24326821f1505 0xe4409489e7124e 0x17c437789370c76))) (q (q (w 0xe4648e85f106ba 0x2292210c17d11b9 0xd4574463189b2 0x19465d88d388c77) (w 0xe462f886a10721 0x61c0c083e911b9 0x61e07981d1022e 0xfa61c883c10df5)) (q (w 0x8261b681c50411 0x822340ca8507fd 0x28b2104c3e90276 0x20dc0de81ef020a) (w 0x1c761c889110412 0x4140ae812d0881 0x11062d981bd03de 0x237c4f3858d124e)))) (q (q (q (w 0x82441b81bd123a 0xfa41ae83911222 0x8261f486a10e3a 0xe460a2814b0fb1) (w 0x273c181839d07cd 0x194c4d643e98ca2 0x12c625884488ca3 0xfa22e8c5d10a09)) (q (w 0xfa60e483690772 0x82400286e71271 0x1c740948cd48e3b 0x82610488b88e3b) (w 0xfa2395c1bb183d 0x17c4104886b0e3a 0xfa617883d28413 0xa7c38ec3bf0695))) (q (q (w 0xd54269429f8462 0x8241ae80b289a7 0x6040c7472d8be2 0x20dc1b68ce48e6b) (w 0x110239cc5f10412 0x2444220c1bd0b1a 0x22e439c88df0e5a 0x3dc16082668e5b)) (q (w 0x8c44bf83450876 0xd7465d872d124e 0x3de2f886170412 0x3dc396c6a11239) (w 0x72400340f78be2 0x3dc104836910d6 0x142f040078be2 0x43423688dc81ef))))) (q (q (q (q (w 0x4ec0e2885d087e 0x11b630a80050413 0x3de07b83c10dfe 0x1dc41f382530411) (w 0x73c1dc8cf9139e 0x22dc00288670276 0x3de002800701ee 0xcd414280350a09)) (q (w 0x1407b883484a7 0xcd41c3820a81ef 0x9cc28145e18666 0xd6c07b42738a0a) (w 0x243a07bc005106a 0x1ce645b86ed0b1a 0x1c5c39b80ef0e09 0x13b413940ef8106))) (q (q (w 0x140a39bc1ef020a 0x13b43a0c5051ab2 0x7bc07b810511b6 0x1d1e00285910b26) (w 0x4141998c65147d 0x140c20289468ea7 0x1d1a3afc4ed0a0a 0xa1c4f847478b1a)) (q (w 0x13b42828503080a 0xf0c33b4287820a 0x9cc22982868edf 0x13b40f781051282) (w 0x2fc3d786dc84e7 0x13b428284050e1a 0x1afc096812b020a 0x1d843d78b5e850f)))) (q (q (q (w 0x250414382728ef3 0x1d4c282427383de 0x7bc082823b09da 0x243c37688b704e6) (w 0x4ac46d8747000e 0xa1e00280f7025a 0x1a5414f8a7b1249 0x246c4a08129050e)) (q (w 0x22dc374893504e6 0x1d1c003890f0dda 0xa1e00288db01ee 0x1b7a14fc1050ebd) (w 0xe143a9c7610cb6 0x41405f83330f5e 0x13b428284050e1a 0x57414f812d0256))) (q (q (w 0x1d1c1438105037a 0x7bc00288db01ee 0x8c45be834a8f3f 0x4a43cf8441124a) (w 0xa1c0de88db02ba 0x7bc07b81050e8e 0x292414f40f7800a 0x1d1c4a04287837a)) (q (w 0x265c1088380853f 0xee40e483e7139e 0xe8414f812906aa 0x219c00380f7116e) (w 0x1a9c48d40f7800a 0x1400380f70423 0x7744b585c081ef 0x20d407b80070afa)))))) (q (q (q (q (q (w 0x1634002890f0b0a 0x243c4b58a98853f 0x303c2cc88a48703 0x7444b583810932) (w 0x25021c0c90f106a 0x160c61f4747853e 0x26dc1d589be8f3f 0x43446e8321124a)) (q (w 0x7bc194843f10ba 0x1423689350b9a 0xc86094835b038a 0x1d1a19ec4ed0679) (w 0x1441a829f0642 0xd6c3078208853f 0x1441a829f1236 0x164c2c887368413))) (q (q (w 0x9cc002820911b6 0x9ce002820911b6 0x6f42c6828702b9 0x2ec41a54287820a) (w 0x156c31f89b8853f 0x140c4928231053e 0x4a414389350882 0x236c00384ed02ba)) (q (w 0x7bc08280f710ce 0x8240028273037a 0x7be00280070422 0xdcc104c2930449) (w 0xd540e487b084e7 0x3dc0f788b710ce 0x1a07bc007000a 0x2882143c0f70d3e)))) (q (q (q (w 0x5f40c94321837e 0x11b62a085c48883 0x1716096841b14ed 0x2862307c1c90f11) (w 0x156c27f86cf0c52 0x27e420d88168e6f 0x4a410047479282 0x6ec51447898a26)) (q (w 0x1ede0dd8cde8f5b 0x2d14125875106f9 0x28fc191837c8f87 0xe0c19b47e98496) (w 0xd145118c228fd7 0x1b84191839a9003 0xe6e2e4869d1506 0x1b8619b89d50fed))) (q (q (w 0x28fa1cdc64d0735 0x1c343c2839b0d2a 0x7fc2e485d9080a 0x2acc0d1439b89da) (w 0x20e632f868c902f 0x22945e5865f0d09 0xc2a365c5710d96 0x212e1f6830b9566)) (q (w 0x434242842b11b9 0x5a60b3811702d2 0x1a7c00283571069 0xa2414e898a90bb) (w 0xf921f8c3eb07e2 0x2a7441a43e5812e 0x2176002869f10ba 0x22c64e9899704cd))))) (q (q (q (q (w 0xc2a460c0f71109 0xfb2462c86707aa 0x2314466c3b90392 0x2acc58348cf8d3e) (w 0x1fa2469c58d1912 0x4ac583870700fe 0x16144a0817f025a 0x136420281930b86)) (q (w 0xa9432385050926 0x234c487857d1316 0x41446d892d09da 0xa960ff85cd126a) (w 0x191e2818b1f0fed 0x23341ea83df0549 0xa9634f88cf10ba 0x842040c0810bed))) (q (q (w 0x2bc2152c69f054a 0xa9615283df8392 0x1a7c07bc92d01ed 0xa9634f82a5110a) (w 0x227a3f4c4cd1149 0xe8434f82a50d56 0x3de07b8884854b 0x205e1a58235102d)) (q (w 0xaa40cb80430435 0x250409488170152 0x204c36286a70d86 0x1ce449288671912) (w 0xd3411d869f121e 0x21741f083d707c6 0x1a7c37686eb126a 0x234c1f34043854a)))) (q (q (q (w 0x24d442e81c90772 0x1a7c376890f0dd6 0x74c5838b0c87c3 0xed455943e39026) (w 0xf8e64483e30d87 0x10e152804307c1 0x10a07bc69f01ed 0x842021c0f70742)) (q (w 0xfb446289350736 0x2504096812b0772 0x227c1ef81c911b6 0x246a07bc69f10ba) (w 0x227c08284ed0c8e 0x170c32187e8854b 0xa942be898b141e 0x3dc2c2858d121e))) (q (q (w 0x1aac42e869f0392 0x3de34f892d1182 0x176420287110679 0x29ea152c5c903fe) (w 0x2684129433d8d22 0x3354096812b054a 0x236c49684ed12a2 0x41437589350c9a)) (q (w 0x243c39c885d113e 0x1a7c02180f70dda 0xf8c34f892d1182 0x1bac49a873910ba) (w 0x10c07b86ed121e 0x13944ce40438d3e 0x10e1d0804281ef 0x94e41e83250509)))))))) (q (q (q (q (q (q (q (w 0x10a142c3b90b0d 0x133c41c4043800a 0x10c00288b6854b 0x2ec440b40438d3e) (w 0xf7e31f81a28737 0x29e21f0c1ff0fd5 0x1ebc3a943e38602 0x1d7c28284050e1a)) (q (w 0xe1c1c2812d0256 0x41403681bd02ba 0x163446d892d09da 0x60405888a48e73) (w 0x2f1c3a9c191032e 0x1fa60c185588ebf 0x226a32fc65f18c5 0x1b3c31f81a30306))) (q (q (w 0x219c4e586cb114a 0x180c5de865f0d3e 0x83415f86868307 0x60c36683950cc2) (w 0x60e34f88670c06 0x1d4c0b48abd1a1d 0x219c09d81c50736 0x1ce441a865f09f2)) (q (w 0x1b14363891b121e 0x1a7c4d781830dd2 0x191a0b4c0430c06 0xcd20c1c4ed020a) (w 0xe1416b820d864a 0x7fc2ec8405070e 0x13b432342bf8b92 0x191e5ca82ee85af)))) (q (q (q (w 0x2a40c58bb11325 0x204c04e80bb01b2 0x2f2c45285b3037e 0x4ec0e286cf0ae2) (w 0xb5c39b8b9b0c52 0x16344e58183106a 0x60e0ff88670086 0x1b1608288811069)) (q (w 0x60e0c1890f05ae 0x280c3868bb91409 0xe1c1c2812d0256 0x10140de806d02ba) (w 0x1b1e2e481ff0bb2 0xafa365c55d16d5 0x10c27689f900b6 0x10c36381ff066e))) (q (q (w 0x250215fc58d1282 0x414323c1070c8e 0x1ba4487858d057e 0x1b1e2e488db125a) (w 0x163415f806d0c8d 0xe0c2e488db125a 0x9145d88c3680db 0x1b1c1f08182857f)) (q (w 0x227c48d8169124a 0x1b448786c50d3e 0x246c44f86c70306 0x1a9c0b4869f124a) (w 0x5a632586de80db 0x1b6036869f1109 0x2efa0c1cbb10369 0x17450243e18aba))))) (q (q (q (q (w 0x18417689f91a0a 0x1b1626880d88c8f 0xb5e0ff87eb05ad 0xbb432384bb1719) (w 0x36416183188c8f 0x1b1e25e85b48587 0x3cc0c088c7024d 0x191414e82a70326)) (q (w 0x4ec0b946cd838e 0x1fc0dc81628e6f 0x1d4e43189508e73 0x191a328c6550ca1) (w 0x41c276858d0e8e 0x1d02323c10501fe 0x2c3a3a3c5930b22 0x1dc0b0481788f6))) (q (q (w 0x170454c894c9073 0x19d242ecc0f0a9a 0xe0c626489b852e 0x231606a822a9183) (w 0x1c72466c3231359 0x1b5c33b471d846a 0x234e16e8a8e919f 0x160c26e80ab0929)) (q (w 0xb8a321c643081a 0xb5c10842e3865e 0x10c1e085a70dfe 0xd1c0d280d885af) (w 0x64c0be81270126 0x1241d380a9032e 0x15f43a989410252 0x139c02182ed09f2)))) (q (q (q (w 0xdbc39c881303aa 0x243c43383c1106a 0x221449688db05ae 0x10c44f806d126a) (w 0xa9c0c947538d3e 0x2f42dc8109030e 0x8dc200806f0892 0x343c282808b0856)) (q (w 0x7442e68867001e 0x36418f40bd8276 0x64c154808b034e 0x22943af80b11a1e) (w 0x7442dc859f0b32 0x6142ac41878afa 0x133415488a50ebe 0x2eac2df831f09b2))) (q (q (w 0x744433839b030e 0x86c05e857d0276 0x4ec0e885cd006e 0xf0427687eb0afa) (w 0xe044b481ff121e 0x10c16b875302a6 0x1b434f889f110a 0x2fdc64d8664817b)) (q (w 0x61e2f985f7046a 0x2f634f80bd0421 0x144210dc4ed0e8d 0x1414281847d064e) (w 0x2f449284ed0436 0x221446d892d05ae 0x1b434f8935113e 0x2f43238210817b)))))) (q (q (q (q (q (w 0x227c0368935110a 0x5b210dc69f0086 0x20d407c813b1646 0x41441a81dd020a) (w 0x221410882ed03fe 0x25ac021806d126a 0x2f4082821b121e 0x31e2036c69f113e)) (q (w 0x14a41bf40bd8236 0x8d630585008437 0x2202005c6e90015 0x7945d542a78dd2) (w 0x3de37480f683cb 0x2b8a154c6030cbd 0xa441bc42d787f2 0xa8603082a0863f))) (q (q (w 0x1ec2193c3f71a09 0xfd4504437986aa 0xe061fb8d4886ff 0x2ffa0f4c61d03d1) (w 0x27c3cf40f781ee 0xfde1fb85e28737 0x5da280c49b1535 0x2c04431417783c2)) (q (w 0xb3651582cc8ab3 0x3aa171c5e705c5 0x43439440eb86ce 0x178e1fb8b2e8b73) (w 0x1b2138c59904e1 0x1a7c496804303de 0x193419340438d56 0x2afc084406d8ca6)))) (q (q (q (w 0x7f419a41ef9762 0x191e1ab89168bcf 0x170a32fc0bb0d89 0x13542e146c58396) (w 0x1d1e10b894a8e53 0x28d23a9c3951395 0x133464d475f878a 0x10e00280428f3f)) (q (w 0x1ec64fc84170bed 0xc9a3f5c1b902b9 0xe1418f48638b26 0x1b860ff86e09103) (w 0x1de244fc12b02b9 0x14423bcc385070e 0x1e743d08cd30a96 0x152c096851291b3))) (q (q (w 0x23b625d87a111b2 0x1b2485c7af07a1 0x8aa036c26d09ea 0x245e125822b80a2) (w 0xad43ac874f0455 0x27bc1e88385070e 0x13542df492185da 0x24ce02189a69257)) (q (w 0x35d249fc087133d 0x1a324a2c2370856 0x1c9c18a87710cc2 0x1c4c5dc890a929b) (w 0x22ec475870d0b1a 0x90419b49518086 0x1aa44a8495b87a6 0x5743ad807d0256))))) (q (q (q (q (w 0x1224b0c0f502c6 0x1fec09484e91932 0x180c41f87b702ba 0x2f6a4b0c961113a) (w 0xbb44ff815d0756 0x1aa443a496192c2 0xf041b7896112c7 0x258649986b50086)) (q (w 0x22ca4a6c6031299 0x25a644488b38dc2 0x1f5c3478a8b12b1 0x22ec4018701062a) (w 0x23ba4b5c6a90c06 0x25ae021896b0d52 0x20fc44e894d0ff5 0x342c2da84b912d6))) (q (q (w 0x57403e812b0b1a 0x25363db80f502c6 0xfe4279871115e5 0x16d425d832713f2) (w 0x4ac4b5c58d094a 0x3d40b1815d00fa 0x156c4b485df129a 0x10c4b189611496)) (q (w 0x22242c088b2929b 0x22ce0de8043114e 0xe841f68ab30f79 0x258642683b91006) (w 0x6dc45980430d52 0x253402189630376 0x229c3ad89509167 0x58c03e80f5111e)))) (q (q (q (w 0x1aa4021815d0256 0x2a3c16a890a929b 0x242e3ad870d12b6 0x25344adc04312c5) (w 0x1aa44b588ee929b 0x16d24b4c0430bbe 0x4ac4b4485390a6 0x3d40b1815d00fa)) (q (w 0x285436c49698dd6 0xcd4430869513b6 0x23640148785066e 0x16d402784bb12d6) (w 0x58c0ae85b31a16 0x21b452c8883113e 0x1bac4b4887110fe 0x177c285894d0782))) (q (q (w 0x1aa445347859166 0x23660de8043113f 0x239a4a6c7bd01b9 0x25be0ff89698d4e) (w 0x21843e14975911e 0x23bc2c68975066e 0x3d437588eb111e 0x236402185df02b2)) (q (w 0x24fa3c2c7851166 0x1e123e1c2370856 0x1b428b47858d52 0x1b6477858d0a26) (w 0x13d4459c4a1064d 0x1634289851704da 0x1e140af807d0bbe 0x209207ac95b01ea))))))) (q (q (q (q (q (q (w 0x236602187858d52 0x236249fcbf50729 0x242c45340f581ea 0x1f435488bb11d6) (w 0x58c096812b0086 0x302a485c04312c6 0x234c1e8495b8396 0xd8a469c7af079a)) (q (w 0x1ebc42e83d105da 0x1f43fd870d03aa 0xa2c29a816300fe 0x222c44488930092) (w 0x242c447886d1132 0x4a4095812d13d2 0x1ad41b780f50086 0x1fda42ec15d1266))) (q (q (w 0x1a9c36788e70c52 0x2394024857d074e 0x1ad41b786a913d2 0x92410f83489217) (w 0x229c37488ef05da 0x3d448586a911ca 0x4a442e81590086 0x56649986b506de)) (q (w 0x65c09187c31045 0x1fec52e83a70152 0x224c0dc85750092 0x27a40ac888f1112) (w 0xdbc02180f50252 0x21740db89330d6a 0x29c0d480d882b3 0x5142be87d30122)))) (q (q (q (w 0x200c273890b0296 0x21740db80f511ca 0x5640af807f00e2 0x14520d4c9330086) (w 0x1a6c192894f10c6 0x6a635481a890c7 0x2ec0938a1118e5 0x3640c0817d0d9a)) (q (w 0xe9c0548193032e 0x242e4f480488d9b 0x1f4c05382c31671 0x1b34485814b028a) (w 0x200c37484e70afa 0xb0e0db804311ca 0x253e0538123032d 0x3d40d486a90585))) (q (q (w 0x1fc038885d06de 0x24cc35a815902be 0x1f320acc0431352 0x2a40cb81230f86) (w 0x20ec0248a5d074e 0x286c06c41a98aea 0x1c40c781810342 0x30c40af80a70246)) (q (w 0x15d43fc81a90252 0x21d443788790372 0xdbc02180f502b2 0x21740db89330d6a) (w 0x68605d81b482b3 0x15e463941a98b3e 0x1fdc4b442c38ad6 0x21d4447898b0c52))))) (q (q (q (q (w 0x1f0e02188e50086 0x2ec0da84a901bd 0x56435487c290bb 0x1ab448240f581ea) (w 0x3d607a88d882b3 0xccc3d583af1681 0x1a6c34984f31286 0x16343d887131a16)) (q (w 0x1f0e17487ae8f57 0x12943d883f90f55 0x17e23d5c1bd0b1a 0x1b641d5864b1482) (w 0x16343d886931286 0x23943d588a68f63 0x8c402186a91356 0x166464b47ab81ea))) (q (q (w 0x11fc683497598e6 0x276c1fd85d90bae 0xc8c34a86990656 0xc9a195c337066a) (w 0x18f44ba432780a6 0xb0c42686e91372 0x5dc40149778396 0x297c38e81290fd6)) (q (w 0x229c257897718f6 0x1aa435385f512fe 0x3d411880430f56 0xf343e183d282ef) (w 0xcdc10288728f57 0x3d430481768f87 0x57409489e682ef 0x1fae1bc81b706aa)))) (q (q (q (w 0x99c0388aa902bd 0xd5411887eb0636 0x5dc1aa82850c12 0xac2ec40f581ea) (w 0x1eac1358a8e82ef 0x1fae386831b91a6 0x7063ba873d0381 0xcca07ac0f511b1)) (q (w 0x192c2fd473d8646 0x1dd628b826d082e 0x31ca469c11514a9 0xa341e944d589aa) (w 0x25ee1c3833711b3 0x1faa4bec1e118c1 0x3ec080815b00ee 0x334446083d292ff))) (q (q (w 0x200c21a81b905e2 0x72c04884990b86 0x6e41f4443591de 0x31341c1839b1006) (w 0x167c2cc8c730d4e 0x72c42688ef086a 0x9e44bb439b8086 0xe6e02181cb0736)) (q (w 0x1dd440185850121 0x87c1e981550372 0x25fc1258249065e 0x72c47588bb05da) (w 0x25d449f89ca8123 0x21d404888ef04f2 0x15f40e5839b06de 0x1aa447288a7109a)))))) (q (q (q (q (q (w 0x24607a80f90086 0x1ec21cdc8ed0635 0xe6a1f4c6050462 0x16340de8d0b094a) (w 0x6f42c688450b6a 0x68c5d88ab28737 0x2fd41ca86cf0c7e 0x16cc2ad83e906de)) (q (w 0x21340de839b11de 0x163435488bb114e 0x2462ef80430122 0x40409681550fd5) (w 0x1e4455a439b81f6 0x200c21ac4e70d9a 0x56c18d870d00e6 0x3ec08080f900e2))) (q (q (w 0x213447588bb0afa 0x27c21a44998396 0x12640b081b91006 0x72c426857d01f2) (w 0x23bc47588bb0736 0x19d221ac0f50086 0x1b5c6838ca708f6 0xf2c3ba83af075a)) (q (w 0x92419781f9043e 0x21d4176897f0496 0x229c477839b086a 0x1bfc35488bb11d6) (w 0xe6e04880f50086 0x10c21ac6a911c9 0xe6c37484348933 0xc9a1cdc0910086)))) (q (q (q (w 0x55c28b826d0942 0xc9e2c680fb0202 0xfa62d383e90dfd 0x4b4485828b12a1) (w 0x6f419381610252 0xdbc35488a710ea 0x10c048839b07d2 0x3d407d81010bbe)) (q (w 0x4b40aa896a8123 0x31321cdc0fb0202 0x12cc2f982a90bfa 0x155c2498c73095a) (w 0x262c0088191032e 0x461d0857d03c6 0xaa642683550c1d 0x5843d681b712c1))) (q (q (w 0xfa602183270736 0x1b644fc88fd1165 0x7fc2eb86910d2e 0x1634021862912b2) (w 0x6dc0dd89608943 0x1284660855b0b66 0xaa443a83e911de 0xe8400888e50b1a)) (q (w 0x3e42ef80430d52 0x24407a80fb0202 0x4437684988023 0xee41a242a98122) (w 0x1f4a1f4c23106aa 0x65c05384a182fa 0x16c42ad84ad8322 0x200c0db82490cde))))) (q (q (q (q (w 0x9b40b0804b00ba 0xc9c03687ad0a2e 0xe841f488750736 0xaa42c686a911de) (w 0x40407c85df0086 0x24400886eb01ea 0x1b609688388023 0x1a7c02180111355)) (q (w 0xf341d68bb88023 0x13cc289409187a6 0x443c240f58b22 0x71c5d340118086) (w 0xc9e1ad89e68553 0xe6e17682f10ff1 0x3621f4c35702e5 0x7c419b460f816e))) (q (q (w 0x191a0f8c1ff1092 0x4ec19346cd83b6 0x10c29f88e48eeb 0x24841e2832a8f5b) (w 0x92c038816d01f2 0x54c03081ff140a 0x61a195c2ed070e 0x239c05e842b0bfa)) (q (w 0x15f43ba88750656 0x177c475813b11de 0x95425041878086 0x61c09d80370322) (w 0x23942be83830f5a 0x2d9c50240378086 0xc9c43a82ed12d2 0xf2c1d580430276)))) (q (q (q (w 0xdc193887505da 0x1aa4447813b11de 0x31ca01bc0430022 0x3e40c882790302) (w 0x26944e588e70dc2 0x1ba402183830afa 0x23f41778862830f 0x212434d83370066)) (q (w 0x61c4b489f303fe 0x4ec01b832710ea 0x239400881530bbe 0xde02186a9111e) (w 0x1bb4426835707e1 0x3aa0c3c3830086 0x5d2075c043109a 0x92c07c807112e2))) (q (q (w 0x263456a896f066e 0x61c472884d06ae 0x4447280eb10ea 0x229c3238043111e) (w 0x1aa44268011006e 0x239400881dd0086 0x2dfa01bc0430d52 0x6d2075c337064a)) (q (w 0x2e442e81ad13ee 0x95626685bc830f 0xa92177c2d507a1 0xebc17742a58c06) (w 0xc9e18081a285df 0x92c115c22b0489 0xf2e1d284808657 0xfc64df8b3d14f5))))))))) (q (q (q (q (q (q (q (q (w 0x1e22240c13b15bd 0x1f32250ca7b0d26 0x191e0e38b391582 0x21223bac4dd118d) (w 0x3ae0ff89f301d6 0x259a3c4c07d14a1 0x214a3d6c64f0832 0xad41f847eb8b1a)) (q (w 0xe0241cc281137e 0xe06288851300b6 0x211626e84d10e3d 0x29f20c3c301030d) (w 0x3ec38848538c9a 0x1a0c600485d8202 0x1a5c28685e890c7 0x294410381768a1b))) (q (q (w 0x22ce528870c82ef 0x176e014802b0bb5 0xece45883b30689 0x2a4a458c14b0695) (w 0x136c00c48c185d2 0x40438644cf899e 0x106c28b48c781f6 0x13d465b4517825a)) (q (w 0x23b60f08be889eb 0xba43b9862f1525 0x24fe1138d1f0e9e 0xba41c3812f1525) (w 0x25463418afc825f 0x22da458c2371161 0x1d924acc6e30dd6 0x50c0f647658e16)))) (q (q (q (w 0x2586299852083db 0x187c3118a2f0c35 0x6421685228c37 0x2b408b81970b06) (w 0xe5408482390f8a 0x50c42f82c900ce 0x29a2033c1c5141a 0x19c1a540ad837e)) (q (w 0x7140d881b502fa 0x129436d85850756 0x188c498861b06b6 0x23aa033c1430c3e) (w 0x53c4aa41098d52 0x10b60a7851c8593 0x186e47d852917d5 0x186a017c02f0695))) (q (q (w 0x1b6a30dc8fb0b3a 0x93e30f8623049e 0xd3c43f893b0019 0x242441788fb049e) (w 0x344c39386649277 0x1dc41a582390bfa 0x6d405d80b70172 0x24c4127836f03a6)) (q (w 0x1edc3fb880d122a 0x1ad442f861d10fe 0x187c31186db0756 0x16145a388eb020a) (w 0x20bc44c84a5029e 0x1b6c1d5802e849f 0x93c0a7861f0c46 0x19c30d89091276))))) (q (q (q (q (w 0xd64588402f91f6 0x93e4fd850280cf 0x259a30dc14f00cd 0x105c35089150c3e) (w 0x10b2311c427123e 0x4140ae480d8b0a 0x188c40684a4922b 0x23ec017892d0a5e)) (q (w 0x129630385f2805f 0xa6a311c3591811 0x9f423184db0cce 0x2444377893684fb) (w 0x20362cf892a8537 0xcc248fc1430695 0x321a495c2451ad6 0x15ac507493b8ad6))) (q (q (w 0x18fc1cf86ce92d7 0x1bb4294893a92df 0x10c44849758b2e 0x10c3e94977911e) (w 0x6c428897f8d52 0x21324c6c01f002e 0xa7414488510086 0xe841ab89ed07d6)) (q (w 0x4143fb8876853b 0x214447b882706f2 0x1aac4bb86290086 0x78c35486a7053a) (w 0xa7637689751316 0x64443a80f90fed 0x2134473855706f2 0x25dc353829d12d6)))) (q (q (q (w 0x262c0f186a90c52 0x15ac35589750742 0x18a44c5429d8dda 0x25dc47481ff1736) (w 0x1aa428586ab0022 0xde4354887511ce 0x21321bcc6a70dda 0x78c1bc45578d52)) (q (w 0x166c10e43798aae 0x65c007849318e6 0x3e41d0898b03c6 0x15f447386ed0dc2) (w 0x1aa44718875111e 0x3e14e8379164a 0x58a10ec59b04a9 0x1a9c0074255836e))) (q (q (w 0x3c2ab8396801f 0xe5c0a789e8801f 0x85c36d437986aa 0xde442884d2872f) (w 0xde600780430dda 0x10c08286ab1121 0x134e35388f68927 0x18a444888770fee)) (q (w 0x209c24986ab1316 0x3e00783790086 0xde6294859b1819 0x644b2859d0a35) (w 0x78c54c837908e6 0x124e294829d0dda 0x15f410e400f801e 0x10c60d8bc09123)))))) (q (q (q (q (q (w 0x641ff86a918e6 0x15f43fa84730042 0x1bb429f80f11532 0x3c1ab81e7053a) (w 0x2f040218c72801f 0x79e2cb893a81e3 0xa761bc8b1712a9 0x1fd62c786530dbd)) (q (w 0x24ee0a8814907f9 0x25ae274830d01c1 0x5740b1804f1739 0x2743fd4975980a) (w 0x14402985ec9323 0x2de24c9c78d02c2 0x22a24cac2db05ba 0x1f7c31b4997800a))) (q (q (w 0x130457d499d8ec6 0x269634f88f2933f 0x29a24d3c39d07d5 0x7d42fb49ab8372) (w 0x25da4d7c851084e 0x184453149778d52 0x107c3cd875c936f 0x2e6c5498725051a)) (q (w 0x26e60fa85fa8e4b 0x16524dec3511541 0x50c28e47c98f92 0x180c33284b31383) (w 0x1f9c4d78531084e 0x7c141886b12fe 0x270e42d801b002e 0x21aa4dcc4271371)))) (q (q (q (w 0x5c00f801b12fe 0x216c4dc8851138f 0x26f441f49c39386 0x5c4e387e71032) (w 0x2a224dec01b003e 0x1c4c36f89d918be 0x211c2ce885513b6 0x6c00b801f0faa)) (q (w 0x22024e8c5850756 0x274428f488185da 0x21ac35387cf08ea 0x247c0a185311386) (w 0x7c00b87e703ea 0x32ac239491f8036 0x50c2988c7d123e 0x6c00f80170fce))) (q (q (w 0x270e2bd8c94923f 0x20644e3891f1379 0x26f62788502923f 0x1df41c449d181fe) (w 0x2a5a4eacc4913a7 0x1bc44db49dd8ae6 0xd5c24049e186d6 0x120648f881903ea)) (q (w 0x14724f3c6ab107d 0x7d45dd49eb92a6 0x1d9417949ed8756 0x217c4238bee8ecb) (w 0x1e040de883893df 0x18b40f487591746 0x120442f88470e4a 0x26fc23886c10d7e))))) (q (q (q (q (w 0x1b6434885e900ba 0x2162392c2810c9a 0x25fc39288598d4e 0x1c9600b801f0036) (w 0x267c541805d13dd 0x19343928859165e 0x6c00f801712fe 0x17ac5fc85e88e4b)) (q (w 0x279e08289e690b3 0xe243bd8bd10db1 0x58a423c85f108e 0x211c0de8a391242) (w 0xcdc31686950646 0x1fdc3848bb3147e 0x279c006882303fe 0x1f9c4dc864b10be))) (q (q (w 0x17f43e786090f9a 0x1c9442d897f135e 0x1c2600d8017003e 0x14c433284b313d5) (w 0x109c4dc87091032 0x1aa4426872510b6 0xa0c334897f0fce 0x1c2600d801f002e)) (q (w 0x21aa392c795080d 0xda405947098e12 0x75c54f40b38de6 0xda62b485c083af) (w 0x15a63b187d10b29 0x1f9240cc05102bd 0x271c3f381f5029e 0x1f9600d801f002e)))) (q (q (q (w 0x139c0ea857d14d9 0x21543138023108f 0x271c3f387d50e12 0x7c00b87e5123e) (w 0x1f9c4f6886b0036 0x7c00b801b138e 0x1f962738a6c8e13 0x351242dc14f03dd)) (q (w 0x148242fc70907fe 0x14c466249218a62 0x14842ce8d27037a 0xffc237814f0a46) (w 0x26e6384846508d2 0x1c241ff85270a41 0x27ae2c28d44938f 0x208a4f6c70907fe))) (q (q (w 0x12ec3d0831b0d56 0x2b942da8b1b0fb2 0x167469389c70fa6 0x1f144f6814f0a46) (w 0x11a41ff846f07e6 0x26e64dc870908ca 0x4f438483ff0a41 0x40c38649c78a62)) (q (w 0xb2c33240fd81fa 0x19c22f9c5f70be6 0xc94191837d00ee 0x7fc0cc8a05048e) (w 0x2cc458a882286fb 0x11a4232846f1372 0x53c5c046718e12 0xdf408287d313db))))))) (q (q (q (q (q (q (w 0x1fbc1f987c50ce2 0x17cc2fe87cf138e 0x19a438483ff08d2 0xdf611887cd043e) (w 0x111622184451785 0x1114338c14f0a41 0x1f340ff89bb0046 0x119423789b91662)) (q (w 0xb4463d89c70fde 0x1f3c1be85fb0cca 0xffc23485f30bfa 0x273a222c6690e12) (w 0x2cc42228355029e 0xeac232846f1372 0xffc1be85fb0cca 0x1116334870908d2))) (q (q (w 0x1114411834d0689 0x11a44dc8b3106fa 0xeac384846508de 0x2cc424987d886fb) (w 0x119423784691372 0x2c5459844458e12 0x11bc23284691372 0x1e6c42c44938e12)) (q (w 0xb9433b49cf8f4a 0x1e1c3e6875915e6 0x53c1f88cf90f02 0x26e459883f30f8a) (w 0x1c24232846f08d2 0xdec53d86bf0c9a 0xa0453d821f056a 0x1114693885f0b0a)))) (q (q (q (w 0x1c24232846908de 0x340a1bec37d0fda 0x195451f83330526 0x1b7c4ed86c10a06) (w 0x217c2c286dd1286 0x208c1f987c5020a 0x349c4ec87f50926 0x11bc2328469088a)) (q (w 0x24821f8c37d0e12 0x124e1ff84458286 0x11bc1f889c71989 0xfc6384846508d2) (w 0x16144df89ed0fd9 0x217c1be83f10fa6 0x1f6435480f086fb 0x11bc232846906fa))) (q (q (w 0x1aa43ec437d8e12 0x1e1e08c8c4e87e3 0x23e04780850fcd 0x217e04480950fcd) (w 0x2e5a382c0fb0e09 0x183a490c5c908e2 0x10945f649b9810e 0x17245d144258c0e)) (q (w 0x27be17e839c938f 0x12be25784b30a39 0x27c62bf856f0031 0x382168c2d10cc9) (w 0xf4a06dc0db033a 0x16e20cec2970522 0xd5c67045b9838a 0x27de2cb851e93eb))))) (q (q (q (q (w 0xd861b0831104c1 0xcda4fdc5771a7d 0x2072500c28f051a 0x26460df81bd1322) (w 0x25964b284230031 0x17cc23184ab0849 0x121c2a44425894a 0x16d2252c5550952)) (q (w 0x45c63844a9837a 0x1344258896c8aab 0x15c42a444b1812e 0x2f4c35f8a7a8be7) (w 0x25b63cc879b0ee6 0x273a501cb670bd5 0xa024e7cae51746 0x16ac4ed4a098b1a))) (q (q (w 0x28460f085c69417 0x18b4549828d1735 0x109c5978896942b 0x25b442c4a1b882e) (w 0x1cc417f839c943b 0x1cbc4f787b88e63 0x27be29e8d3a8f73 0x270250fc17f0319)) (q (w 0xf740dd881d0a62 0x133426888930ff6 0x129c4bb84a50972 0x6c21eec4870be6) (w 0x2282243c14f0392 0x193441843dd87ba 0x17ce2c289c0894b 0x2dac31a865b086d)))) (q (q (q (w 0x1fd432a81e8886f 0x17542ec8295086e 0x228420189a8886f 0x16d42c28a0e9063) (w 0x16842d185489353 0xd8c29481e69383 0x1522511c9771126 0x28344bb4a27941a)) (q (w 0x28ae09e8c7e9453 0x1a5c28d84170bd1 0x17f416585f68a37 0xb2e3318665084e) (w 0x198e1d5821f1775 0x19962c28d4512ed 0x1a9c44a89771436 0x225450d8976945b))) (q (q (w 0x25dc2228a1b8d4e 0x95e12b836e888b 0x19c64bb8a1b0ce1 0x1d8c3d086830f55) (w 0x6f42da8af30976 0xbd433885291126 0x22644458b81111e 0x1a441d78713112a)) (q (w 0x53c36c86bf0d26 0x25dc51686a70dbe 0xdba17ac445103a 0x1741a18d1f0476) (w 0x2a0c2f48a15043e 0x53c22282f5112e 0x1c4c1d583af0d22 0x25dc44c86df0db2)))))) (q (q (q (q (q (w 0x268c1e086a7112a 0x95c2fd42f5945a 0xf441d5834708aa 0x224c0de85b50cde) (w 0x109c516864b0782 0x19a417a88d5103a 0x275a12bc9a312ee 0x109c12b84458a52)) (q (w 0x25dc33482f511aa 0x25dc17a88d503da 0x95e4bb814f0cd2 0x78c10e8a990a91) (w 0x14a437681e70afa 0x87612b888912ee 0x2b4a17acb1b139d 0x1e0441c44af895e))) (q (q (w 0xc7467e86c10eb2 0x267c50e84bb0b1e 0x222c46a8a150bd6 0x95c334850b1132) (w 0x224c44b85c912ee 0xc763538895043a 0x64c0d3817f1299 0x13741e585830156)) (q (w 0x270464487fb03a6 0x14c440e883f0b0a 0x224c12b888912ee 0x2aca337c671043a) (w 0x20fc18487bd0512 0x1fec12b83cb1112 0x207410e88930376 0x1eae4bb86710a62)))) (q (q (q (w 0x28343d587751671 0x224c0db81bb0ff6 0x19c4298881d043a 0x148c0a6814706fa) (w 0x2f723bac9770cde 0x29c0cb818d07ba 0x1cc2c78bb4831b 0x6343fd8a210e56)) (q (w 0x1c407c83cb0392 0x2b9458d816102ba 0x51c1be80250eea 0x19bc2918129029a) (w 0x95c44488991116 0x149c447821d1126 0x25dc3388531103a 0x964bb831d084e))) (q (q (w 0x63620780af0929 0x2efc68a868307a5 0x16cc2da855d0e26 0x17b415b8c110b0a) (w 0x224c0df89671746 0x105c44c888b14da 0x109c44b85c90846 0x11d43fd86a7112a)) (q (w 0x137c44486a9111e 0x634411817d028e 0x227426d863d0b06 0x20fc5068965004a) (w 0x16ca10ec9770852 0x10145d6425787c2 0x2c6c5e98b6b0e0e 0x2e8c490886304ae))))) (q (q (q (q (w 0x714449881d1326 0x38c10e81b70396 0x223c444818d1046 0x18f435484df0b06) (w 0x28344b2847509b6 0x227441f88991116 0x225c2e48429004a 0x1a9c44a8977084e)) (q (w 0x15342de421d8ff6 0x224c1b184e50a52 0x95e012889d12ee 0xc54346843917d5) (w 0x192c10e84e90dd6 0x22544b38025113a 0x109c44b84170d4e 0x2fac4bb42b792ee))) (q (q (w 0x68c1de8bba863b 0xf2e41f8301061a 0x1a341eec4390639 0x87c10e84e90796) (w 0x259c32585c90bda 0x225c20b86a7112a 0x25dc012889d084e 0x6f45bc89a887c3)) (q (w 0x151c447881d0806 0x2eb44b285270a62 0x18a431e86c9063a 0x30441f88991116) (w 0x22241f08657043a 0x108c12b8967056e 0x225c20b86a7112a 0x25dc012889d084e)))) (q (q (q (w 0xadc1ee8688856f 0x87c10e84e90796 0x227432585c90bda 0x1a9c44a8967004a) (w 0x25dc2138897082e 0x18545738262856f 0x2b3a18ec09f0626 0x10042e4831d043e)) (q (w 0x225430a809f08a2 0x109c44b84170d4e 0x9444e821d09d2 0xc764bb82b70a32) (w 0x227418082390795 0x25dc2138429004a 0x259a1e5c31d043a 0x1a9c44a868d0c96))) (q (q (w 0x25dc2138897082e 0x9444e821d09d2 0x151c54443dd8796 0x2eb44b281fb1062) (w 0x1a24314863d1736 0x22242f487130c96 0x222c1e583dd0dd6 0x225c2e48417107e)) (q (w 0x1a9c44a8977084e 0x9444e821d09d2 0xc7443682b70b0a 0x25dc4e082b6863b) (w 0xf7405580da87bb 0x9444e821d09d2 0xf2c18e843d056e 0x118c2ce825681b7)))))))) (q (q (q (q (q (q (w 0x152210ec9771126 0xd8c511821d1122 0x25dc4498529004a 0x1b3c3f483de843b) (w 0xe544e585490ae2 0x271c5e24257907e 0xf8c1ca42b79636 0x1fec15b81b71322)) (q (w 0x22644458383015a 0x136c23a8895107e 0x1aa44478025113a 0x8742c2886d0d4e) (w 0xc76012889d1396 0xd8e0db899101c1 0x1fec15b80ab0602 0x95c4e58383015a))) (q (q (w 0x11d444a88991116 0x223c012889d09b6 0x21b4353821d0d52 0x14c42f94257863a) (w 0x1a2c16989ff103a 0x1e6c42c864b0dae 0x172412b8bd30b1e 0x225428588991116)) (q (w 0x18f426d847501b6 0x8744bb8025113a 0xb143a942578d4e 0x225c301868f1a52) (w 0x18f426d883f04ae 0xdba12bc025113a 0x11542908c230a62 0x1fec4a880ac858b)))) (q (q (q (w 0x1a440a782c50602 0x1b7c36c83ab075e 0xf0406d88951132 0x1c4c4368025113a) (w 0x268c10e86a712ee 0x1ddc4ec876c858b 0x2bf41c583af0cb6 0x1ac40e43018d06)) (q (w 0x2b41e987fb037a 0x9444e84db01b6 0x1ae436821d12ee 0xc042e48455112d) (w 0x19fc33e82c500d6 0x225444c888b05a6 0x1c4c23a8025113a 0xb1610e89770d4e))) (q (q (w 0xc7c0558ab10ba9 0x2544056806b0ff6 0x1b7c36c83af0d22 0x225444c86890c96) (w 0x227431e84db08ea 0x160c389886d004a 0xd8a035c21d0d4e 0x222c3fd82b70156)) (q (w 0x254215bc4751132 0xadc056811f075e 0x1ac30188970b92 0x225444c8713058a) (w 0x223c012889d09b6 0x21b4353821d0d52 0x16ec2e4822a80d7 0xebc3d789510526))))) (q (q (q (q (w 0x1d54175811f075a 0x26e462981928457 0x8ac3fd80ab038e 0x1102115c8990706) (w 0x26e45f98823072a 0x2b43fd80ab038e 0x20fc2c1818d0456 0x227431e84db112a)) (q (w 0x2f44353821d004a 0x222c436825700d6 0x1ae10e84751132 0x1a0a115c0db0cc9) (w 0x95e1c5826b16de 0x95c1e982db1a29 0x1dcc5bc87770fc6 0x95e2da87130eda))) (q (q (w 0xc4c04f80ab1479 0x16d412b84bd0ff6 0x222c40e81bd1636 0x227426d84751132) (w 0x95c2988c9e84af 0x223c03586150456 0x22544bb84db0d52 0x36c012889d0d4e)) (q (w 0x28a42a4406b843a 0x137c44e406b80d6 0x289c0358889004a 0x36c6a2402592ee) (w 0x944bb85a312ee 0x1ae0e3885a804b 0x36e2a780e70f4d 0x283a073c1490691)))) (q (q (q (w 0x15bc39a421d8ade 0x37605b80dc8457 0xbf43de839d1461 0x104449d8b8084af) (w 0x30c26280a48527 0x40438240c38192 0xade26e89b88193 0x71c3de83b50ffd)) (q (w 0xbf60158406858b 0xc0638587d70c65 0xc763cf85990011 0xd8e2b384570ac1) (w 0xe2e46f86a91175 0x1f821dac00511c9 0x10bc11e43cb86fa 0xf763848864847b))) (q (q (w 0xf7e0c0859917e1 0x2af21f0c1210795 0x44c1f043e382a2 0x2094021882687c3) (w 0x21d40218876881f 0x10e626d8450885f 0x5fc0d9443d8816 0xfa609d83e88883)) (q (w 0xb0a22ac25701c1 0x167429242c38aea 0x6a60ea81a88a33 0x2582292c57d12f9) (w 0x7543f245498286 0xfa60e783e88a9b 0x27d22a7c61d1339 0xee4243413f827e)))))) (q (q (q (q (q (w 0xc0630e8300890f 0x95a0f7c1c703dd 0x3ec106425783be 0x12b60e384ac841b) (w 0x9de68a82771329 0x158641b81051141 0x159e2b685990d89 0xf2a2bac9e50c91)) (q (w 0x6040be85bb8032 0x241450989068b7b 0x9a637782688be7 0x187605886410929) (w 0x65a146c28d0bad 0x229a319c57d074a 0x2ac15b4649932e 0x196e2b68c54856f))) (q (q (w 0x199603e810302bd 0x23a2337c4eb17bd 0x19f602186718d52 0x1f2233fc54f0ce5) (w 0x19f447c468b988e 0x10b2346c59d0cfb 0x28342df802d094e 0x129e33e857d0396)) (q (w 0x129c2cd85970059 0x72c4e1402d8cfa 0x19f2016c02d0d1a 0x221a016c02d0a52) (w 0xaec2f744a792c6 0x16641b445ef856a 0x262bd800886d3 0x1a8c4798931050d)))) (q (q (q (w 0x221c0a78903050f 0xa1c443468d930e 0x196a143c68d1206 0x9e2a080270b32) (w 0x11b42cc859f0011 0x15040e880270b8e 0x9e1af83488013 0xa1c013821f1471)) (q (w 0xa6c37386a1123a 0x268c09d85a70012 0x111c2458bec8013 0xf427682a2804f) (w 0x4a40a783911206 0x184435188f309ca 0xa1a14dc53d126e 0x158431188b90e72))) (q (q (w 0x23cc29e86110d4a 0x2441b89370d46 0x75459d82688547 0x240c27682a3102a) (w 0x1a942b0829b130e 0x24dc35188f30012 0x2c8c22842698a7a 0x7fc27685050802)) (q (w 0x35ac502429b85da 0x101449880bf0547 0x181c49384ed0a0a 0x1ce440a84e70536) (w 0x9a417688df0a7a 0x28fc1438009106e 0xa1c0ff8009106e 0xe0c1dc880084d3))))) (q (q (q (w 0xa6e0ff823b066e 0xa6a033c12900cd 0x22e4373835913de 0xa1c48185a704d2) (w 0xa1e35188f284d3 0x9a64d1872d04d2 0x9a214dc6b512b9 0x15dc62e42699986)) (q (w 0x11b62008a1288a3 0x2414d8561050d 0x270c4b2400984d2 0xa6e0c08ca484d3) (w 0x28aa2a0c1bb1029 0x2a44b546238a62 0x1a3600485f08cb7 0x43e08e810f0fb1))) (w 0x1b1634687eb1221 0x16cc691855f0702 0x16342768931037a 0x1c0c68d1222))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,1135000021944164437),(4,16913473761),(5,9335137996365679403184),(6,8412530502476195242009),(7,16980385985),(8,1139537711398584407),(9,633898145016045481903791554720),(10,1013428675763445908),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,16980017204),(19,70126110248360382821957830),(22,139103657795686),(23,876630),(27,1139537711398125655),(28,1085498917272559790),(30,1044953874766020741),(31,136349576364152),(32,8275497973018716158378332622676000),(33,16979255381),(34,972886384317177865),(35,108312969494662),(36,101166613807254),(43,7932928706946014584982),(48,548888),(50,972895727280791687),(51,16711688215),(52,15089616805076205092868),(53,999917326320287889),(54,391835709717291015),(64,1080991469421314214),(71,7895895594564756512854),(72,14905446628855973748768),(86,436884902009708561),(89,136904298733737),(94,84122639843412),(95,454899300049461268),(97,5435965562736259462538561948024836),(100,14499438108649850052614),(101,382843355748802585),(104,2150158270771006118244577152696359),(106,1328598175166021636),(109,2150170652589545835751205056823317),(110,7674638256168252833927),(114,722987208043732520057752944644),(115,118209849376915),(117,30528476340580330452099078),(119,1003645157517535577973785055962404889754124292),(120,9335034403677772824780),(122,6107619350),(123,626470506219336878835851903152),(126,14942245541958624911366),(132,16979419220),(133,9187491959788853706900),(135,1135006622168555654),(143,436884902143926289),(151,4169428067157662908461),(155,127008022667411),(159,7969961819876021706887),(172,123159597318240),(178,972878685320454279),(180,16039788606),(187,3726683684792017559557),(188,131952200777792),(189,508967238280519717),(193,8191129076934129139854),(195,4888615376302194322883018631553160),(198,1062970472298815621),(202,1004423675800354956),(204,454892702778335252),(205,1004423673317326988),(206,59927746158624),(207,7969961814927749595272),(208,8191286718314249896081),(209,102266259734690),(212,1013423728363749521),(224,2150173129678328833665702167773200),(235,9445746394417134698689),(242,1013431976714248337),(243,9445872500154771898583),(244,279807395833728110513388732462),(245,10805051408),(246,15503909017),(247,999893686149103761),(248,66498890031566697129222185),(256,828744802392399966),(260,3910998007541573992485),(261,10773348923201055662084),(262,29139474259987),(264,139104864895076),(265,67076719501374),(266,810742502202318980),(267,67627347927078),(268,1117016417478754424),(269,127008694296791),(270,14899962069),(274,3910998007541573992492),(275,1324083581899038726),(276,1324114368627277863),(277,986405427121127564),(282,132506520756388),(284,1035923583082487942),(286,127558852731015),(294,7382507579),(295,414377898989232148),(296,8486371573100229017768),(297,247613700556247612757293187076),(298,88512363921416),(299,8117436684477937098892),(300,106115221520534),(302,8486470664935945076903),(308,557140121105163047491534602400),(310,60479448473622),(311,15033172020),(312,1117016417612955768),(313,3910998008641286946853),(315,18611342099260499994968268333807779889),(316,9335137992517053178016),(317,1806001728584532012),(318,8892375605099149762725),(320,62129319952422),(322,12953518243),(323,16913473620),(324,106115691282594),(326,486444291670286381),(329,1040449725718372514),(332,67627549253702),(333,15101313243),(334,9445746393866840514580),(335,94569141387414),(336,885524789128048197636),(337,17614360282423148605284148812043329540),(338,1153054011261837488),(339,139104395993241),(340,9335043388883439091857),(347,112710680453255),(351,55616934111899904349904932),(352,12819243173),(353,1139534415615606868),(354,7121240438656440869006),(356,15101255887),(357,1080995317578129614),(358,2292162378722577750530310229311524),(360,131957436039311),(363,32039670540121858879045636),(369,17614360195767043919009538290217033746),(375,35737282355232),(378,18777576767992760172867338799596191776),(382,1459212463857246217),(384,4132561619849797025836),(389,8892199942722308939938),(397,14905478176593689354272),(398,76170628674978484984578208),(399,4132561606655657517102),(400,508960090515578897),(403,8892168410377017901201),(405,10847144908894574551076),(406,3726683693039764267029),(414,62129319993438),(432,72846340790325854235574436),(433,191321466445908),(434,463926292661289037),(436,9445746396066469290144),(440,7969862722541807911060),(442,15100879001),(444,1153045214095073440),(446,80273342496881),(447,32040223973969267557703684),(448,9297618428146066399257),(453,688195),(454,1819515276648505402),(455,1153027619828285585),(456,16912670852),(457,103915996954786),(458,139100905914530),(459,60480052248614),(461,756683909819277361),(462,106115557081250),(468,302091223419580002583980638224),(473,8560158546095726968968),(474,1008922872884494423),(477,1153027619828400290),(485,131951194325124),(487,6789217066326187851929),(492,7969961819876021706900),(493,9482743478550726713533),(494,1966243),(495,1013430322749120654),(496,131953543258246),(497,127008022921351),(498,828750302635278469),(500,118760209064072),(504,117107787350148),(505,80273342496835),(507,17614360255194815450199064448174727207),(509,67077793103919),(510,887298196832829572),(511,896305396087570564),(515,1459212463857246212),(516,1459221259950268420),(519,1139528367697231896),(522,1026937276964839556),(526,1468229559387799623),(527,1468220762757849094),(528,1116977928732704888),(530,616566683673625961724223586502),(534,122060287959238),(535,1139528367697362984),(536,1035945575865442438),(538,139103254085716),(539,151102985232606863449344830394791119798330),(540,8892375597402568556680),(542,8892375597403105501320),(543,6789163015433339715717),(544,999903583431557262),(546,123709488152726),(552,123709555384453),(554,544756488549360165234882478216),(556,1581209),(558,1139547610023395497),(559,191321466445903),(560,15053020595190753755202),(562,923326993851793540),(563,62129655119919),(564,932334193106534532),(566,887265758219247657),(567,986377388634980484),(568,56631426015279),(569,119860593524899),(572,123709890871443),(576,1335320),(578,70126110225840184721842312),(579,122060220670106),(580,8892375602351109079176),(584,62129655373872),(585,7932829618957179732100),(588,139103254085719),(592,828724460756123735),(594,62129319755838),(595,11274977320),(596,436900846270685209),(598,66498742345049960996716628),(599,67103352950439494349406353),(600,7969925792727800356997),(609,436899746557460497),(613,3911142140323983638597),(615,132505782591621),(617,139102583029846),(618,68010121088617062100770900),(623,139104395829441),(631,106115020226720),(634,51682885181459),(635,14351972260597132320786),(640,62128246104143),(646,495452590235639891),(651,463922444504342535),(652,15101255893),(653,8191327264451435749459),(658,1139543211977195665),(672,1134986277444395033),(676,136903627686041),(678,123709823836305),(679,4021840609816753848364),(680,1134991228871524484),(682,972865490711134341),(683,16979877972),(684,4169396558455630217264),(688,1135006072345108501),(691,140752589643984),(692,2150173131189928875084352686768172),(698,633901471333153050184327495877),(707,12752191651),(722,14429659271),(732,122060555886739),(733,8855419053362740609158),(734,1080977173958058118),(738,495452589698260999),(741,213861857525859),(744,3726688205987186515988),(749,59380405968901),(752,722987208486467894123423760388),(753,153825244208546615888860015588246815055911),(754,32040297616812779986280454),(755,238718270792957957),(759,56629546967087),(760,138555108810837),(761,69521647351997886754103337),(775,7674566190327542120583),(781,16711868609),(782,8892321549808993599661),(784,62129655259183),(785,118207768854673),(786,7932928701997742473364),(787,508942496181723153),(792,9150598490336890830968),(793,9335065910729732423820),(794,1639371844329504812),(795,1639370194458083372),(797,3136216737647807332357),(801,139103590523025),(803,7674638260566366494760),(804,963886881375723584),(808,279808000481105357465559973932),(813,1085462628690698376),(814,138550881722392),(815,932333093527847048),(817,14428921895),(818,382828509992763397),(819,131407076245678),(823,72846082454832482526281868),(824,139103656788052),(830,139103657705574),(831,279807698028244488926941003820),(832,896317491789316228),(833,55531914371117),(837,2150173131189781296628164591108116),(838,138553565306965),(857,1745043),(860,141303955832982),(865,12953551035),(866,1134954940558073888),(867,436900846203306001),(869,2271899775857433903283341997129772),(870,1139543209829220505),(880,77380587498685011130130452),(896,1751936540138848260),(897,869298094524989600),(899,1787965337157812228),(901,1751958533056086060),(902,1823994134176776196),(903,3318039),(904,1842008532686258180),(905,6308765755),(906,19948751844240868136501252),(908,3252489),(909,3318025),(910,15503581334),(911,981897982156013608),(912,3318029),(913,3186959),(914,1837514832556367876),(915,76473450466210052343873681),(916,77379554490089513927573649),(917,508960090381033489),(918,16913473636),(919,9445602261634255175840),(920,77380144655275690216931488),(921,139104864895060),(923,972878685320454280),(924,292756517445337105),(925,8275485592107166030057297901273120),(926,32989308690452),(927,3318049),(928,262472305868968153700064837652),(930,3252517),(931,508967237945114662),(933,3350821),(934,3186983),(936,3252519),(939,3350823),(940,1769972931565568044),(941,292763115857453076),(942,1783483730447679532),(943,4538191810746502094868),(944,1819512527466643500),(945,1842030525603495980),(946,262462633281657466569179332624),(949,3350833),(950,14352044320389790793794),(951,4169459600602197123133),(952,1139516821281816738),(953,14499618272979467206722),(956,122105677222671446914342965),(958,3350845),(959,3187007),(962,139098422149144),(963,8301863595016805597320),(964,238713322386694149),(966,56631627014151),(967,3252549),(968,7674633757517434462344),(969,3318085),(971,3187015),(973,3252551),(974,3318087),(975,1013430876934627488),(976,14942340130748496445506),(977,14647120165776485146642),(978,14610298737421724516418),(980,224307217989731),(982,508963389520404559),(983,1819512527936544812),(984,1044962118283829335),(985,3318097),(987,436871705521192977),(988,9445602261633315635345),(989,3318109),(990,869296994543485073),(991,3318111),(993,2150185501824502583400235148558340),(994,80273342496875),(996,262472306053458114634320543810),(998,756685010740740136),(999,1026900988382969956),(1001,954843394345042004),(1002,864771401797632064),(1004,138548264091780),(1005,1643850149081956356),(1011,963850593599782998),(1013,53332153065504),(1014,1035908187637710950),(1015,684627416702812184),(1016,1008886589873487968),(1018,62128917176382),(1019,486444288650321940),(1030,8302025743848468381841),(1031,6198781630083369041960),(1035,32946918338681888840368172),(1036,175654130839355399),(1040,200118431785009),(1054,5704802357),(1056,1567303803656110161),(1058,981899629007347752),(1059,139103322169489),(1060,454900949786730537),(1061,77380144655278989490012320),(1063,1013430876867518624),(1065,62129319927895),(1067,7121298999747529801873),(1068,12027772588649064611918),(1070,15089733919008555704326),(1071,7895967656007152246870),(1072,6308732987),(1076,1157564208629153856),(1081,2150098844208105591415719610859524),(1088,269893900553137056182186655785),(1094,2150098844208105591415721020260358),(1101,508967235126427693),(1103,139101106503744),(1106,1117012568181407864),(1112,15503704199),(1113,1002751381052680664796064972806),(1118,9335137992517052792985),(1120,508966138433511469),(1122,30830043577577798159613956),(1123,14942159966418879291398),(1124,1116968032187777040),(1126,2150158270771006118239079124811820),(1127,508958990064410672),(1128,15369306152),(1129,990909028627644563),(1132,292766964148117536),(1134,1116972980930379896),(1136,77380144799411771899838671),(1142,1013431976714764433),(1150,391858250309730311),(1157,12349440150),(1162,382835107532316694),(1163,88859811093664354722439204),(1167,12886237208),(1168,463926291318824992),(1173,17614360195765532466564594627235840004),(1175,454917444138770437),(1177,16979525719),(1181,968382232652865668),(1182,101167217877125),(1183,1260136400556190741138992870093782566262071302),(1184,51682885672982),(1185,6308913214),(1186,15503335559),(1187,17614238568164834107961725334996574212),(1188,382838957635182617),(1189,67077793439806),(1191,8117526762517664243845),(1193,84122774044758),(1194,123709488226454),(1195,1013394038865428625),(1196,1157564208629350464),(1197,1013431976714739857),(1198,1482872),(1199,138549270413376),(1202,981902929958592674),(1203,60480052568134),(1204,139102448812116),(1206,809646941758216480777805856834),(1207,9445872508950931841197),(1208,119307280056404),(1209,119307280056406),(1210,262473817100029646079260827668),(1212,977386682524008512),(1213,292763115857379348),(1215,1139490979067232343),(1216,864747209320038440),(1217,127558852731046),(1218,127008090284182),(1220,7382745171),(1221,139104060448961),(1222,16980295843),(1223,999917878961684615),(1225,3800484196624749502471),(1228,990910679573176468),(1229,441403896880578610),(1231,508967237811183693),(1232,7382745139),(1233,2039860),(1234,16711843924),(1235,77378373754333815016538272),(1237,292766963879583761),(1238,262470492037476332793191841836),(1239,127558852304982),(1240,968383332164452484),(1241,12349259839),(1242,14497276039),(1243,1153058409979248793),(1244,936836693155217543),(1245,508929300297359377),(1246,50583239294995),(1247,62129319952446),(1249,1013431976446238880),(1250,127558852092039),(1251,463926293466570784),(1252,9445872508950931939516),(1253,1153060609002676412),(1254,119307280253014),(1256,50583239565331),(1257,1842007436060737580),(1258,17614238568164229386743456695851630636),(1260,6510305342),(1261,6308741171),(1262,9445746394417000456352),(1263,46733808001044),(1264,136905372475545),(1265,131407076188334),(1267,1139500321626857493),(1268,12349366422),(1269,14430027871),(1270,15503909077),(1272,121510330744965),(1273,454896551270432809),(1275,1013430327178879126),(1276,53332153090118),(1277,1013431976244936864),(1278,2271904730338006202848682145497134),(1279,436884902143983641),(1280,29140346839060),(1281,855766399955296354),(1282,454892702644117542),(1283,436900846270783557),(1284,508963389251969062),(1285,436900295306797089),(1286,16980336855),(1288,9445746396616225063057),(1289,463926291520200745),(1290,62129320009773),(1291,136904701436001),(1292,486444289657053225),(1295,846779545021481100),(1296,508960090515308561),(1298,91820294217736),(1305,414377898519330841),(1307,139103254118496),(1308,4169419059958408093734),(1309,382843355278901268),(1311,382835108740366361),(1313,436884902009765913),(1314,3910998008641085620268),(1316,508960090515693600),(1318,114905475432480),(1319,4169401032363879833612),(1321,454892702174330888),(1323,72845455256526777146785932),(1324,963862685744357416),(1325,10067542163),(1327,131957435981998),(1328,855771900198150286),(1330,1153058409375523000),(1333,140754200363161),(1334,1013430876867526816),(1335,15053034108739421585474),(1336,16711360575),(1338,60480052420678),(1341,67077793439838),(1342,7382720599),(1343,118761685827731),(1344,869298644079460514),(1345,60480052568102),(1346,13356171399),(1347,136903627292807),(1348,33551491928950896100589612),(1350,8486475169635755163801),(1351,14905446628856040955950),(1352,7584145475),(1353,62129655570480),(1356,9445872500154570481824),(1361,9445746396066469306528),(1362,1121524414547886164),(1363,972878685320454277),(1365,7969822190145161576581),(1366,104465954029703),(1367,127006345199791),(1369,12752224443),(1371,1080990368634101844),(1372,7121258456349928054824),(1373,101165137207431),(1376,936845490254913671),(1377,99517547618454),(1378,8560329700476370092167),(1380,64986551998826948334813319),(1381,12953493654),(1382,9445602261634188050582),(1383,56631627399206),(1384,8855121781692070961176),(1385,1071978770998018193),(1386,8855391997672062066729),(1387,8892371098751481217159),(1388,1747442840008957956),(1389,8264952076524132671509),(1390,56631627382820),(1392,508942496047636512),(1394,508960089911697440),(1396,382843355748802580),(1397,91812442480676),(1398,8855247886883912065045),(1401,123314603042287727034376258),(1402,7822234720708013883476),(1403,7382769755),(1404,1010193228270035548701096288322),(1406,3910984495093021786156),(1407,7382483003),(1409,761196308224704647),(1410,14429888659),(1411,9150454357554480742416),(1412,3173137230899041058820),(1413,8892262985418631422092),(1415,32946918338680239438708780),(1417,14429987000),(1418,14429986997),(1420,53332421550148),(1421,53332421550112),(1422,11274715176),(1426,1482836),(1427,32039965719555534293139522),(1428,32040039520042628013457474),(1429,8412399899736201928725),(1430,1117015317564457080),(1431,62129320009798),(1433,4169419068205819101221),(1435,67405289081771745413832844),(1436,936845490254913669),(1441,106115624247446),(1446,972895730905170070),(1448,9150521906049252991096),(1449,508963389318750249),(1450,1117010915222388856),(1451,8187682863),(1453,6308634671),(1454,4501496501875354517541),(1455,62128715710511),(1456,1085494518219399313),(1460,414377896640176147),(1461,33853944744784538091667500),(1465,277330607695589446404865884176),(1466,454889953395154949),(1469,127008492937429),(1471,3099395315889445421062),(1472,127008023158934),(1474,139104395993310),(1477,6494042131851214160008),(1479,138552894742660),(1480,292768063391211537),(1481,144128933447737351),(1482,56631425687559),(1484,382828510462550021),(1485,59380540940324),(1489,463924644199129120),(1490,62128782958640),(1494,59380540940356),(1496,12819202210),(1499,11732678730511248998446),(1501,14429962406),(1508,8560329700476840444040),(1509,1117025213370474616),(1510,7674638256168252850309),(1511,53332488609824),(1512,14942340134597927993410),(1513,14610298741271156064322),(1514,1085495069048955046),(1515,1004420928095387712),(1520,1080983771162443888),(1521,486444291670548557),(1522,1044953874564259973),(1523,14497276111),(1524,8302034753247350358161),(1529,8892267488468502978700),(1530,15503655087),(1533,1643868844672458756),(1534,56631426162767),(1536,292766964148019217),(1543,1153045214162182304),(1548,508960088569397265),(1549,118761685827737),(1550,508966138030718993),(1552,7969822190145161560199),(1554,8892267501115302813832),(1556,756688860038086696),(1557,1121527164670107745),(1558,16711540889),(1559,6789122479188201316485),(1565,3726656680787848798233),(1569,508967236401635345),(1570,1153054010859249824),(1571,52232909922324),(1572,123314344747336099095494722),(1576,1777731),(1581,9445818456959444811991),(1582,120960776315013),(1588,454892702778163205),(1590,127006345199785),(1591,16106971203),(1593,981901280825409620),(1595,463893304023654407),(1598,118761685901462),(1599,972861642219094161),(1600,292768063391268881),(1602,7969822190145161576583),(1604,508960090515251217),(1607,76472860125378542650794137),(1608,15101255815),(1616,1071984270166909094),(1617,1013431976446263501),(1619,508967236401635369),(1620,8892253978219376681096),(1621,120411020517526),(1623,11141300287),(1628,10847149439983603220486),(1630,490945691066671136),(1637,1080985420899663984),(1639,6789122479188201341073),(1642,53332153114646),(1644,9445746396616225063105),(1645,132506252386497),(1647,184665178586120209),(1651,508962289807368260),(1654,122603734704231),(1659,13429734144349726933060),(1661,53332421533776),(1662,62127776063527),(1664,279807698028289527123580387394),(1667,262472003526792244406432153644),(1669,53332622811168),(1671,1116976830227726456),(1672,117662039179350),(1673,130857387729111),(1679,32038674249289998237229062),(1682,60479649800254),(1683,1008926177124515936),(1684,9445872508952140120269),(1685,1139532215585275928),(1686,60480052158502),(1687,122060287959187),(1689,2028404386586195586886435954900998),(1697,9445746397715736731808),(1698,14899929286),(1699,15101255830),(1701,7969822190145161576595),(1703,3726656680787848798228),(1704,508967237542346769),(1705,382835107062530056),(1709,15089914069593136472110),(1717,2150190453584401461496005454520324),(1720,1843415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ac3258a710dbd 0x1a34488858d0be2 0x20540db8c8089db 0x17c2364cc7f02de) (w 0x335448846e79346 0x22e42f880670d1a 0x1e2436289468e0b 0x15840de815d0b66)) (q (w 0x244446f8931106e 0x1c1437383290d1a 0x18c24246c5910e 0xd2411c86c9150a) (w 0xd7c443813b185a 0x13b453885430d42 0x184438284f90d8a 0x1a34488858d0be2))) (q (q (w 0x18b41518198890b 0x24aa151c1ff1736 0x18b415180ff05c6 0x284c20281ff1736) (w 0x181c49382a385da 0x17c446f8931123a 0x221c3828485126e 0xb8e2f886e70c1a)) (q (w 0x2472276c6a10be1 0x237c49884ed0546 0x1a944508887126e 0xa8e2f884850e0a) (w 0xa8c3828381106d 0x1bf417185f114d6 0x1a3424287050782 0x3212003c931000e)))) (q (q (q (w 0x240c151c1410a62 0x197435888f3000e 0x50c31242e382a6 0x54c171810f0cba) (w 0x1ac447980071206 0x8c41d9410f838a 0x9601288a085c7 0xc9a1c0c76d15b1)) (q (w 0x2a452b4327861a 0x12162598d448767 0x2a0a259c5290a39 0x14d422844ed9a3e) (w 0x4e375801288a3 0x147618a84e91581 0x1d92134c52904d1 0x17c633986770522))) (q (q (w 0x2fca019c0330701 0x2e40e381b30312 0x1aa400288e68313 0x18360e382b68703) (w 0x138e271863d0929 0x1ef418482890881 0xa4e149844c8613 0x9214cc29914f5)) (q (w 0x4341e5444d8732 0x5944f083711556 0x18962a1836b03b6 0x189409a8aa70795) (w 0xdac0ed816513c2 0x1c479436b8a86 0x1fc6a945439206 0x1a8c4088aa500ce))))) (q (q (q (q (w 0x268c1ac87b90d7a 0x1bcc1b5883307ba 0x2ce05988830a7a 0xf2a003c043000d) (w 0x23ba08ac123022a 0x19c4a0436b8d46 0xdac58988ff0b1a 0x19e059890d06b2)) (q (w 0x1bc439886f10e5d 0x28045b940b3850a 0x1a3c1678038850b 0x2ca01cc3d50d0e) (w 0x90a033c06706b2 0x72403340b3865e 0x90e2cc829a80cf 0xa6e354804311dd))) (q (q (w 0xf2a197c49717c1 0xd662aa816d0116 0x23fa1b5c5731331 0x1142db43d5800a) (w 0x2f3c4ba404582c6 0x742d081b48ae7 0x37c05484d10512 0x2dc15b82c501ae)) (q (w 0x317206bc14d010e 0x2a320a6c3cb1996 0x15c55583cb026e 0x15e0a185310546) (w 0x4de49a8b1307a9 0x1aa412e86f71599 0x9761dc83431702 0xf7437b8acd134d)))) (q (q (q (w 0x23bc12e88ff0536 0xf040bc83b9026e 0xfbc1cf86f6826f 0x72412c830307ce) (w 0x24da09bc3b9026e 0x53c47f81798536 0x1dfc1d84137826e 0x1e2c36c88610576)) (q (w 0xdfc204858f0426 0xa8e2d18d4484bb 0x28343218be112ca 0xf7434d81991232) (w 0x66412e8332858b 0xdfc321832e84bb 0xea2197c9291232 0x87c1978a051402))) (q (q (w 0x24a412e83231776 0xe3212eca0d1022 0x1c3c36e86d910c2 0x7f409885ab066e) (w 0xc00086651732 0x157c3db88ff04ba 0x7f4197425d8aba 0x97434a8a3f0332)) (q (w 0x14142af855d141a 0x204449b82c50a06 0x20cc1e08aed0f6e 0xee41aa80251106) (w 0x4dc1a6835711fe 0x53209bc067121a 0x149c4da8c7d0d66 0x23fc0a7813711de)))))) (q (q (q (q (q (w 0x3c49b413782f2 0x109c0a78444829b 0x5440a483ca82f3 0xd5430482e284bb) (w 0x4de0a68136858b 0x53630184270079 0xb8e41b8d5311e5 0xcbe4128005104d)) (q (w 0x336c1c6c00f0a85 0xffc223439f826e 0x5260a881491276 0x7401083fd088d) (w 0xb240a489f712ca 0x14a40eb43a98a52 0x4dc27286f5073e 0xe7e30189ae83af))) (q (q (w 0x921b5c53506d5 0xbfc12843d58d62 0xbfe0e484ee84a3 0xbfa1f7c0250622) (w 0x92128c3b904a2 0x94401244458d5e 0xee418582fe84a3 0x9445fa85871502)) (q (w 0xd3409b83ef0772 0x43c41b4251804a 0x4ec5658024821f 0xc2e4b2852285ff) (w 0x23d21a6cd0b164d 0x2acc00943ef8932 0x4e09b83b90392 0x23da277c9890a05)))) (q (q (q (w 0xe8400943818702 0x25fc5dd88508027 0x7c00b801b03ea 0xbf2009c3b90026) (w 0xbf65cd8add08fe 0x25222c3c47f16fd 0x2a3c0484625870a 0x14bc2a1409185de)) (q (w 0xccc07d8d328cbb 0xd061a085208ccb 0x23d2343c0091221 0x234c1be468d8086) (w 0x2f4418d46a5929e 0x1ac634f80088d5f 0x22d21dbc3b7155d 0x109c2124137826e))) (q (q (w 0x240a212c6070a5e 0x1a8c21246078d3e 0x1aac01244258d42 0x3600680248d8b) (w 0x1b26191838513e5 0x150a373c3b91559 0x1094378c6a30d3e 0x1bce34f8886884b)) (q (w 0x1c16358869f1221 0x1bc4212860114c9 0x1c1450b83408e13 0x180438486bb1306) (w 0x31ca1a0c6f1084a 0x2bd235dc5710b06 0xe7c0a446f18242 0x150c2858985029a))))) (q (q (q (q (w 0x1a8c35b8c2b0cf6 0xd0437187050c02 0x15f45084149884a 0x10961c386508683) (w 0x2d32300c68d11c9 0x27145624651827a 0x46608c80248cf7 0x16ea346cb290b69)) (q (w 0x11e42b685bb803a 0x842dd44798af6 0x1ade35f87c88b77 0x1b8e45380431151) (w 0x19721c9c3930049 0x160c2dd45398a72 0x13642dd45718ae2 0x286423b86788cbb))) (q (q (w 0x1cbe2ce88f68e13 0x261ae845d0011 0x117631682051735 0x12be4b285a3095d) (w 0x170426c85970e3d 0x13661bc85290b8e 0xe222cbc3271799 0xe6436145c18ef6)) (q (w 0x1b0e25c86468733 0x1cc621185310ca1 0x221a328c4230ca1 0x21da39ac6690026) (w 0x1aa44434753800a 0x1a5c2e88a3e8eab 0x175a2e8c1050d32 0x129a0bdc62d02f6)))) (q (q (q (w 0x33ec59344fd89fa 0x1a5e43f88710b62 0x19ac34b84fb0b61 0xccc27e85d50c56) (w 0x3c3558879004a 0x1b741bb88870d3a 0x7a432986c110c2 0x194c33585b10aba)) (q (w 0xdde43886d90caa 0x1b0435f86d3086d 0x5f405787cc886f 0x125c386804b0b7a) (w 0x19dc5ad89ad0ec2 0x3fc0cb8191086e 0xccc2e9820701f2 0x19a443f88710662))) (q (q (w 0x1afc34a862d0c56 0x221c1bb83a10d82 0x16d40db85b10ab6 0x19545ad8676815f) (w 0xf0443f80af044a 0x2be1bb86c10c5a 0x3e408286231035 0x1fe43be83890666)) (q (w 0x1b0405784c715e6 0x21c41bb86950d7e 0x10bc31683c110fe 0x21e2057c88709f2) (w 0x18a444380af1316 0x60442240af894e 0xc240d981470c8e 0x51e0e4883b036a))))))) (q (q (q (q (q (q (w 0xc2650686430e3d 0x1fe423a84c71a01 0x221c50683090e3e 0x16242c78a590846) (w 0x2cbc326829910f6 0x21c443e87351106 0x1d4c43a4309882e 0x1bcc4428755084e)) (q (w 0x131c03443098612 0x494012406995e6 0x25ec4668332824b 0xdde1e683d3055e) (w 0x10be32a8b570ced 0x24c221bc8cf07a1 0x1bac4b741098212 0xb1425088e889f7))) (q (q (w 0x18046448803013e 0x1aa4021800f06aa 0x32419942c58a16 0x89c01283870e9e) (w 0x1a541d7834f1a3e 0x29ec14089bf0942 0x326389823b0a2e 0x19f4113c6ab0021)) (q (w 0x42416286e30192 0x1aa420780430716 0x285427642c58a16 0x13b60218b24881f) (w 0x239c63480ef02bd 0x1e4415486a701f2 0x15f4273809f03aa 0x189c28786951006)))) (q (q (q (w 0x21341c584a51296 0x1644354823b0086 0x193428685c5049a 0x3be285858d07de) (w 0x2a4a207c64d081d 0x11ec54944fd852a 0xf0c1e284370a1b 0x1a6409786651a0e)) (q (w 0xebc207893f0bd6 0x13b4126802501de 0xb142e285930b22 0x8ec1c581090c9a) (w 0x10c0a9822711d2 0x284c68f40ef8d52 0x18d4541847f0b8a 0x4be3b187df0602))) (q (q (w 0x2e6c2e281ff1a3d 0x34b433242279506 0x231c44643019a3e 0xfba180c5c50602) (w 0x142c2c2858d170a 0xcd40148162881f 0x1c1c3328101078a 0x13d44d087070f12)) (q (w 0xf0c54988ef081e 0x22ec2e28301078a 0xeb4113875d0f5e 0x142c2a188eb075e) (w 0x11ec3b78300844f 0x29f42c98d0703d2 0xebc1d6812f0f5e 0x1284064836e8603))))) (q (q (q (q (w 0x1ad4113812f0602 0xebc19483c102a6 0x32647588bb075a 0x23bc53e862f0f49) (w 0x127c20d85250e0e 0x144c28a82e30b0a 0xc94080815502b6 0xcc419b88e50d36)) (q (w 0x54c0ce8295037a 0x300440188eb1176 0x55446c412f870e 0x1b6434a83330662) (w 0x2304477840f04da 0x4be097838711e6 0x272c0558bf30729 0x1ba413c856718e6))) (q (q (w 0x15f40ea884d09d6 0x18bc28081c0833b 0x230433b8a7d025e 0xdc1e988e9156e) (w 0xe1c19488eb1176 0x169c47188ef05d2 0x1aa060c19d0182 0xa2c42680c10b3a)) (q (w 0x329c28683f68183 0x17ac077887505da 0x9344b88691065e 0x23a455b84a51296) (w 0x23ac19480c1006e 0x3be47188ef0b4e 0xaa405489b907c1 0x75442683bf1762)))) (q (q (q (w 0x138426a412f8afa 0x89e1f084ac8383 0x52c0d483df0b75 0x2dc27382b7025e) (w 0x75401283a5044e 0x3ba097c19d0afa 0x23a455b8a7d0192 0x14fc19788e3006e)) (q (w 0x229c47880c10a52 0x169c2e186ed0dca 0xca40ce857d03aa 0x1282077c4e7025e) (w 0x14f4162800f06de 0x238c01b88e912e2 0xca407785850b3a 0x67447785a7025e))) (q (q (w 0x2adc06489be806f 0x23bc412801111d2 0x66c4ab40c98652 0x30406440ef817a) (w 0x941f086328183 0x16144dc80ef0182 0x15f440685bb0156 0x1674471819d03aa)) (q (w 0x1b9447886ed114e 0xdc2cc81c10682 0x7542be803717d2 0x3061d18024806f) (w 0x92064c20f0049 0xd4c01240ef927a 0x66e19d8024825f 0x92093c329024d)))))) (q (q (q (q (q (w 0x44c01241218242 0x47608e80248227 0x920cec3390049 0xd4401241c1869e) (w 0x83e194836e83ab 0x9210ac3290429 0x2c54012422792ba 0xb1658280248553)) (q (w 0x92171cb430049 0x2b0c01243019572 0xce61948ada865f 0x9219dc32915d9) (w 0xca40084341879e 0xd3e3c380248023 0x15821a8c3610049 0xf8401243298652))) (q (q (w 0x43e087802486a7 0x921b0c6f10049 0x277c63440258732 0x1a6c51f436f880a) (w 0xae01580290a0a 0xe662e4864d10b1 0xe8e083863b066d 0x1f9a1d2c1f9066d)) (q (w 0x179a1e1c14b028a 0x133432e43cf8202 0xf8604980d887bf 0x171a1fbc5291791) (w 0x14a410c8aa30c62 0x7541a3437986f2 0x74445e88f2880b 0x26fc53e80d0881f)))) (q (q (q (w 0x117414087ad0e26 0x150c37688a701a3 0x16fc536858511c6 0x16ec1ef84750b8e) (w 0x14fc3cf88bb11d6 0x103c55b88ef03a2 0x310c453440f8bbe 0x79464784b91006)) (q (w 0x2adc0e8853f0b7e 0x19ca20dc8ef0bbe 0x3443158bad08ee 0x194437688e3114e) (w 0x14fc45d88eb181e 0x23cc2ef8ab703a2 0x166420d40d191de 0x23cc06882c3081e))) (q (q (w 0x9c1ba861881a3 0x303c3728967082e 0x14fc20d82c3099a 0x16142ef8ab703a2) (w 0x9e47988e701a2 0x1e92068c2910519 0x4040aa87071a16 0xa46007889e851b)) (q (w 0x146448142c38932 0x10d21bac8f31222 0x205a207c3750522 0x29f433a86770a02) (w 0xe2c25383d5140a 0x106e20782c311e6 0x2c3c5418c6d124d 0x19d433b850108f6))))) (q (q (q (q (w 0xe2c20d835514fa 0x75c20782c31172 0x103c16188b91222 0x53c6a385428587) (w 0x103e27c85431222 0x1c021f4c53107d1 0xce403b850509e2 0x1e4c20483e91052)) (q (w 0x11ec31b87d70fba 0x19d433b807103fa 0x4c5028249048a 0x23d443c814f05c6) (w 0xce6003800f1186 0x96418181c907cd 0x23d43b8814f06aa 0x1c19c800f10aa))) (q (q (w 0x22aa19cc2c3081e 0x103c19c86e31ae2 0xad415d82c309f2 0xaac13583af055e) (w 0xb2c68942c38756 0x14c40a0816c8673 0x1df43ef43e98116 0x92a207c6350712)) (q (w 0x150441b441b80ee 0xe61eb80388933 0x144212ec25d05c5 0x162c327841914ea) (w 0x1634326826c85c7 0x8fc6b5833484db 0x2c60588194847f 0xcb20cac4e513f5)))) (q (q (q (w 0x198c36f432d8d32 0xf5e43b864d0502 0xba419882950ce9 0x17468f42e9870e) (w 0x10661c2873c80bb 0x65a252c3af16bd 0x170a090c0a70242 0x5040b544a78dd2)) (q (w 0x33f410b4085810a 0x121a217c64d085e 0x2162266c9c30b7a 0x1b6c3ac86910f32) (w 0xab410b44d595fe 0x1ba462d42ad96ae 0x1a4c676851a89c3 0x15f444344ed8c9a))) (q (q (w 0x1694614880e8a03 0x714298813d0aaa 0x1ebc13b89fe8a1b 0x15cc0828b1c84ef) (w 0x144608286c48a1f 0x234443d887f0a1d 0x206c39a886f037a 0x143e3aa88750a1a)) (q (w 0x1eba13bc7a104ed 0x12f436f80830e36 0xdbc0278277093a 0x41448a8163017e) (w 0x21fc2d48713163a 0x19a4468887b10e2 0x206c43781bd1636 0x9de3aa88750abe)))))))) (q (q (q (q (q (q (q (w 0x356c24ec2db13fd 0xddc02780830f5e 0x24540b180bf06de 0x1b140de8b1b020a) (w 0x2f445e98c490e32 0x221c13b85b50b1e 0x21c443f850f0abe 0x21bc0de88d110f6)) (q (w 0x206c3aa88750e6a 0x9a421643778a1a 0x16740e58a6d0ada 0x21e427285291076) (w 0xdcc0f4426986ee 0x19e433b8ba50576 0x6f42da89ff07a6 0x191c07187148577))) (q (q (w 0xaec169839b05e2 0x15cc027855d00d2 0x174448a817702c6 0x21ec438887f020a) (w 0x6f43aa887511a2 0x19cc25187728577 0x20c03487170b6a 0x15cc02785db0aba)) (q (w 0x1a6572815d02c6 0x21fc15d86af1499 0x1d5443a8ae510e2 0x206c13488830d8a) (w 0xbd215dc8870a1a 0x2bc15442f58c9a 0x1b044d68b5b0cea 0x21fc2da86d90976)))) (q (q (q (w 0x5ec5728b1b10e2 0x1d5443a88d110f6 0xaec437830913d6 0x1a720bdc2691106) (w 0x58c191804f05ae 0xaa4082891502ee 0x21d4468887b10fe 0x33c12b42d78eaa)) (q (w 0x2b4c36181470ae2 0x307433c82c50ff2 0x3441028289110e 0x26b416681e90516) (w 0x20ec2c286d105ae 0x192c468887b0612 0x21fc0bd86530caa 0x21c4134888315ca))) (q (q (w 0x21d415d886f1636 0x33e286881b0eaa 0x19ac2ea84ff00d1 0x33c51085b30b6a) (w 0x21ec438887f02f6 0x21d4134888311a2 0x1a6286881b0eaa 0xeac0ef812104b9)) (q (w 0x16cc36e87f90ab6 0x1a442e8844d1442 0x206c15d886f00d2 0x21ec13488830a1a) (w 0xc043aa887511a2 0x234443d80690ba2 0x143440d875510ea 0x27aa034c2bb10de))))) (q (q (q (q (w 0x1a40de886f0612 0x191a067c50d1036 0x19cc16980af058a 0x221c50688450cee) (w 0x234443d82691106 0x1b6434881bb0ff2 0x1a40de886f019e 0x13ba068c50d1036)) (q (w 0x33c06885af0a22 0x1a43aa8875110e 0x1ef2067c50d1036 0x20ec16286c3004a) (w 0x93c4308208804b 0x16bc01281051466 0x21d40dd87f910fe 0x1a40de886f0eaa))) (q (q (w 0x33c32a850d1036 0xbca012c2691106 0x2bc2eb8679040a 0x21d4468887b0ba2) (w 0x1f32057c86f0eaa 0xe8405782c50242 0x156c62488870ed6 0x21c443f80250b62)) (q (w 0x20ec0dd87f901ae 0x21bc3aa8875036e 0x143440d8069037a 0x220c06786550ca6) (w 0x3cc323402584d2 0x2ac0cb819304ae 0x28342b888450e3e 0x161456988870742)))) (q (q (q (w 0xc24067864b004a 0x6f40dd886f0ff2 0x206c41d8069036e 0x221a012c2690a1a) (w 0x78c28084d90dda 0x10da034c02510f2 0x1fe41cd84b90372 0x72c2c288ed0b7e)) (q (w 0x86c1ef8a6c815f 0x72c05783d710fa 0x1a443788870afa 0x220c01288790a52) (w 0x142c286881b04d2 0x1a6083836e804b 0x21d4012800710ed 0x15e44e440258eaa))) (q (q (w 0x33e2cf8728815f 0x200a068c3670049 0x1c443924037806e 0x142c4e6898e81af) (w 0x1c3404840f38282 0xf5441241078f12 0x19343a34141800a 0x1fcc5688d50828f)) (q (w 0x10c402417b9066 0x31dc08340439006 0x1ebc3bc83a484bb 0x12ec2d487a10dbe) (w 0x19342af855d194e 0x1abc2d94269820a 0x2cba15dc6770982 0xc04142cd883e)))))) (q (q (q (q (q (w 0x133c22442d78262 0xc260a1832e8603 0x92044c0890049 0xdcc57f426584ca) (w 0xcd434c868286cf 0x2eda1b7c209044a 0x168469343778d2a 0xb843b1439b8b46)) (q (w 0x356c1e683d3075a 0x2dc21043a585de 0xfea0d8c1b50362 0x11ec35b43d78586) (w 0x7fc48b8a048843 0x1a3c17d8666885b 0x14401444d8d0a 0xd02251c8051026))) (q (q (w 0x7541978349144a 0x54c48f802500e2 0x75409d834f0782 0x1458187d2897b) (w 0x6dc25e885f087e 0x542968537069e 0x4ec08c8a5b03aa 0x23740778048802b)) (q (w 0xd3c52d80151576 0x247c0ea813b0216 0x5608c83c102a6 0x5ac01d832f0681) (w 0x247c0ea81b7023a 0x12609d83c102a6 0x5ac55d8a5b0fe1 0x540db81d50232)))) (q (q (q (w 0x333a00ac0490276 0x296c011410b83aa 0x4640b5810b1576 0x7540db8015037e) (w 0xd8200ac0490276 0x1260a583c3000a 0x42e1b080050fcd 0x150a08ec141104d)) (q (w 0x18c30741418d8a 0x5061ea814080c7 0x2ec407786810965 0x167416289e9068e) (w 0x201a0a0c141029e 0x20a2197c7f3037a 0x43a1a7c1b9037e 0x51c48643c38d8a))) (q (q (w 0xf8c5648907061a 0x2a41e181bd0fe2 0x87c1d58bb101de 0xb144f48349068e) (w 0xd3c19781b7029e 0xed20a3c0150282 0x4740de88f507aa 0x89c0a08015028e)) (q (w 0x7bc0608120802b 0x18c46e40c18362 0x2ac5f983930242 0x6a410c80c104e2) (w 0x64a031c4eb0696 0xecc58581a50432 0x2ec41c980a9061a 0x18a060c4eb077e))))) (q (q (q (q (w 0x18e0608121007e 0x2e433780ab04e1 0x47627583930312 0x2ec01f84410b2d) (w 0x15ec10c82710352 0x44c0c8403f89d6 0xfc031811382fa 0xfe40980c1023a)) (q (w 0x42c02480b70359 0x44c0908191024a 0x42c0c280dc8093 0x6a400e4063824a) (w 0xf543e940b78296 0x2ac05b87e7000a 0x5fc1938063032e 0x48427580490302))) (q (q (w 0x18c0c940498226 0x2ec4054830d032e 0x13ac09081130092 0x6cc19f81ae8093) (w 0x1242bb854280c7 0x6e401f86c5033a 0x6dc00a812f0786 0xf54251403f9ae2)) (q (w 0x6e400a812f007e 0x11ca01fcd710786 0x4941b589fb0b32 0x4bc4338005109a) (w 0x1242cf895a8093 0x14275884d0aee 0x6c43388510046 0x35c401f801f002e)))) (q (q (q (w 0x6e400a812f036e 0x24c234403f8786 0x5f40c580d91372 0x167c05d80cf00c6) (w 0xf84232404989ce 0xd4c0c7817d034e 0x16ec2e180ab056e 0x139c2b3804908f2)) (q (w 0xfc37c83dd036e 0xf043628015025e 0xf0c0dc86c5102a 0x561e181bd04de) (w 0x2ba01fc6a91221 0x160435d40498dd2 0x279c12a8a9880c7 0x1ba435484650fa6))) (q (q (w 0x1dc3ed40af8796 0x2bc2788cf7125e 0x105428285c908ea 0x21ac35389e70f9e) (w 0x10041f9837d004a 0x14643e987ed0a52 0x142c1e5839f0902 0x1ba422640b787fa)) (q (w 0x139430a87d908c6 0xe7c28c8415091a 0x2dc1fe850b0796 0x2dc35387d8816f) (w 0xff4354886a816f 0x1435088668183 0x2dc3f380c10fa6 0x34c22740cf87fa))))))) (q (q (q (q (q (q (w 0x1a3c21885c7062e 0x122c24680670012 0x139429e861108c6 0x52437780cf082a) (w 0x3043e9800510ce 0xdf41e580b70fce 0x261fe828304fe 0x2daa033ca130019)) (q (w 0x210c0de80b79746 0xa542e481f506a2 0x6dc05b40c1804a 0x32c0938383032e) (w 0x19c01286150182 0x2c6456e8bad052a 0x12043f681530b92 0xfcc1be83cb073e))) (q (q (w 0x1f3c1fe80470802 0x1054247848b08ea 0x263e980090fe2 0xfc400480070fa5) (w 0x24353886a8013 0x15e42a6400987fa 0x14a414e81e708e6 0x247c39c80230dd2)) (q (w 0x1b2a023c3cb1086 0x271c3fb897b08fe 0x6f400680670ae6 0xe7c3f680470fe2) (w 0x1f4c00389e70fce 0xdf41e580250d52 0x1a9c3e783f30f8a 0x11e48f88430fb2)))) (q (q (q (w 0x98c1698caf13fd 0x5740b1812900e2 0x279c2ab4067837a 0x108c0578472816f) (w 0x12240f3844700e2 0x1fc4374852909ca 0xf2c30a80b700ce 0x1f6400481f503e6)) (q (w 0x26340238843123e 0xdf400940478fb2 0x112023c7d9008e 0x1c9c0114045837a) (w 0x15cc01281bb0c2a 0x1f3c3e28a3303fe 0xf2c3e981050d4e 0x8e3ec804707e2))) (q (q (w 0x2402287d50742 0xfc43e9810507fe 0x15f43f887d9008e 0x1163ec87ef0ab6) (w 0x15cc01181bd0fa9 0x1f3c3e2824f0706 0xfc43e981050d4e 0x11429487f10fb2)) (q (w 0x11bc1f880f10fde 0x1f64023846908ca 0x124c07840238ab6 0x11a4232846f07e2) (w 0x9da022c7d9008e 0x16d40cc84b9184a 0xc2c5848585064a 0x15cc0948071009e))))) (q (q (q (q (w 0x6f40ae806902c6 0x1f141be80130faa 0x1f3c00383ff07e6 0x1f4c08280090d4e) (w 0x3c402283cb0fde 0x11943ec846f07e2 0x92004c04708d2 0xea437080678c2a)) (q (w 0x243f886e909ca 0x1f4c08286a70f9e 0xfc407883cb0fde 0x11a402280230fb2) (w 0x26023846f08ca 0x422011c0070715 0x13941ef4047800e 0x2de0928360815f))) (q (q (w 0xcba060c59d0735 0x76461740cf869e 0x3660e9851c81a7 0x277206ec14514b5) (w 0x146407b41098a6a 0x36e1fc80da81ef 0xca085c61f13f9 0x71c352403387ea)) (q (w 0x47615982ac8227 0x1152090c297081d 0x724425412583a6 0x5063158708825f) (w 0x264a015c1030055 0xdb401241038b92 0x51e3098024828b 0x920a5c3030049)))) (q (q (q (w 0xc1c0124185860a 0x32606480248313 0x920c5c2f70049 0xc44012418f861e) (w 0x69630b8024833b 0x920d3c5ff0049 0x182401241a98c0a 0x6c61ae8024835f)) (q (w 0x920d9c3550049 0xbec01241ef8626 0x7d617c802483e7 0x9204dc09b0049) (w 0x284012409f813e 0x25604a80248143 0x92046c08d0049 0x704012421986b6))) (q (q (w 0x89e11680248383 0x92116c2330049 0x26401242318462 0x8ce12d80248133) (w 0x92117c22f0049 0x97c012425584c2 0x97e133802484b7 0x8e2012c2630049)) (q (w 0x8ec10a42398476 0x98611d8318842b 0x1b12107c23b041d 0x4ba004c7d90012) (w 0x67412f412f8512 0x98e11885f68477 0xe72133c1b10d79 0x27a41a183e7044e)))))) (q (q (q (q (q (w 0x9be0d9814f0772 0xcc4075869b11f9 0x1b6036810684e3 0x4040af80290669) (w 0x8c40d480248053 0x8cc0738008804b 0x6cc11d403b8076 0x8ce34d825281cf)) (q (w 0x141411dc47d0811 0x1e340288d5284a7 0xe0c0c7870284ef 0x9fe45c81b3036e) (w 0xe442bb81230321 0x5fc58982590a86 0xf9c0a5818b0346 0x9fc24c89110772))) (q (q (w 0x22e443581530366 0x1c320bfc1b70706 0x147a07ec0fd137a 0x2d5459685230866) (w 0x6462ee840d0826 0x68a13fc65712cd 0x306a141c18903e6 0x50c0b88d0f0852)) (q (w 0xa5610c80a10a62 0xdc2156c1b30689 0x20da088c1350222 0x4433e42b38f0a) (w 0x43400442b78a16 0xf64555813f05ef 0x4fe0a1835703b6 0x5cc0b7806505ed)))) (q (q (q (w 0xbde55580658286 0x12ac33d803d0011 0x109c68985fd0596 0x106c3368376807b) (w 0x1bfc38687830782 0xf5c367876104f6 0x1a0c31489110706 0x1a5419283230ab6)) (q (w 0x174403487f7066e 0x230c0828a3f1466 0x24340ff86b51212 0x9ec01f88e484f7) (w 0xbe61f7891084f7 0x57a06bcb7501ad 0x3172029c05300b6 0x4cc004405b93e2))) (q (q (w 0xa0c34441398272 0xbee570890c8507 0x8b6215822d0bf1 0xa4a181c9b10a41) (w 0x852149c1af084e 0x182c21c427d84fa 0xb1c11c4305881a 0x2ec40d583b2858f)) (q (w 0x7e417082be8357 0x142c17c42bf8516 0x8c40d385f6860f 0xc362c685168617) (w 0x6400e80210011 0x762bc856b0033 0x229a010c59b11c1 0x167c00c430f801e))))) (q (q (q (q (w 0x14d46a1431186d2 0x22404a80088627 0x8bc0a883488113 0x152c4cd40958382) (w 0xb6016892682a3 0x354218bc0bb0031 0x86439b431985e2 0xc9e29f81dd0142)) (q (w 0x1724081841f1971 0xcfe2018ce6865f 0x2221a2c18f10ad 0x382099c1750266) (w 0x3860e380a9030a 0x246a2843b1a5d 0x13220bac093010e 0x2fec58c41858922))) (q (q (w 0x12ec14b8b0f0c6e 0x10221a5c6770cea 0xd3e28281990abe 0x10121a8c4090a09) (w 0x7fc13843538286 0x8560c6821484e3 0x7c00b801b0011 0x6e038825a802f)) (q (w 0x37a00fc68d0b6d 0x96e0e38ca9062e 0x135c00c431783de 0xd560f78ca904b6) (w 0x2522137c18f04dd 0x1d7c36f435b90c2 0xd9c112435d8db2 0x47c36b831886c3)))) (q (q (q (w 0x168c0c143218642 0x53c26b80bb0766 0x31220c1c017038e 0x163c2d58367874a) (w 0xcd40fc838886d3 0x9cc19a436d8666 0x109436f42738666 0xdc63578419079a)) (q (w 0xbc25d87a10635 0x12a21bbc8db0a16 0x1a7c46d83770d5e 0x142c017855f0aba) (w 0xa5441a437d837a 0xdf61be838b8d3e 0xdf61be869f1269 0xd5201ac03506fd))) (q (q (w 0x28341aa437f838e 0x6dc0df88130136 0xd204dc1bd106a 0xd65748337017e) (w 0xd56464825b1025 0x31244d68d5b0069 0x24b401ac55f0aba 0x221c9c10511b6)) (q (w 0x1c3c098822f01c6 0x24543d7804f1776 0x18f40c6897b02c6 0x2f2c1c98497114a) (w 0xeac1d683af141a 0xe2c082892d0a16 0xdf42ad869f0136 0xd620c803481c7))))))))) (q (q (q (q (q (q (q (q (w 0xf4416981690d11 0x28345e588a50c7a 0x163c24b80670136 0x38c46d892d006a) (w 0xdf434f838b020a 0xb4c16d8354806b 0xe2c50689ff1796 0xdf434f80e3006a)) (q (w 0x232418b8812806b 0x15741b8409b9796 0xd439940e38abe 0x5a649c80358d3e) (w 0x69429786fd04cd 0x5a42d383c1034b 0x278c1414035806a 0xef45d884db0c82))) (q (q (w 0x32ac1a38019077e 0x6c40a7852118fa 0x5c29781470292 0xd60b48035028f) (w 0x5a65aa86b30605 0x24e20d8c61d0429 0xddc25442158d52 0x23c42af855d037a)) (q (w 0x329a133c935042a 0x236c49680e30dae 0x6f413385a9126a 0xd410a88f1020a) (w 0x99e0be800881c7 0x2ac306818d0326 0x28340e388a50c7a 0x6f466f418d89d2)))) (q (q (q (w 0x60c0c64283820a 0xa0c19b88130706 0x8d20c6c10503fe 0xd9a0d8c40d0362) (w 0x18e40d888a5092e 0x6f42ad818d1236 0x24b446d8a0d1796 0xd449c821511e2)) (q (w 0x85447840e381c6 0x38c0f68834831b 0x3741ac4283924a 0x14c407c81c5027a) (w 0x842181c0e3106a 0x156c18186ff0dc2 0x24e401a85a70782 0x155406e80088423))) (q (q (w 0xc0e0e2813d07d2 0x20d428580f9139a 0xeac501431781c6 0x2a221aac5c90dbe) (w 0xd662af855d017e 0x16142dc80f30011 0x246c364835906aa 0x642aa863d0362)) (q (w 0x71409e87311796 0x142c18b89cd141a 0x24e446d80350ab6 0xa0c0c680e3106a) (w 0xd7c17b40e38422 0x1a7c49340f38a66 0x620c6c0e30292 0x5c5068643095e))))) (q (q (q (q (w 0x38c34f82868363 0xa0e27f8a128423 0x3ce0e2814301e5 0xa0e14186a11656) (w 0x1762143caf3194d 0x8843b1828707ea 0x1724364845d140a 0xa1e176864d03fe)) (q (w 0x1574285802f0e5a 0x14bc0d8817a85ef 0xa1c326882b029e 0xbc13482f70aba) (w 0x9a663780f30a16 0x2e640b1823f1409 0xb5418f87f685ef 0xcdc1c3838505ee))) (q (q (w 0x20ca16ac1ff037a 0x157c16a82f781e6 0x9a449488d70506 0x204429781b0862f) (w 0x246417b814f0f6e 0xa0c1348937062e 0x63407180350422 0x60c18280188363)) (q (w 0x1edc0b1881500e2 0xca429c814f1956 0x1a7c41b81bd123a 0xca416a883684d3) (w 0x9a434f88df1262 0x844079855f0cd2 0xd4071818d0362 0x38e05785be806b)))) (q (q (q (w 0x2eea0c6c14f1956 0x8e40048d2f0356 0x2ac5f2860d17e6 0x13a40c181c70032) (w 0x5240a78cab002e 0xd438241838c22 0x1674295818c8357 0x2834071418d8396)) (q (w 0x243c071c59d0396 0x6c60d5855b006a 0x6c2093c17d024d 0x6ac01a890f0a52) (w 0x84605580188363 0x156c0e584e514d9 0x8e60d58035121e 0x8e437c81cb06f1))) (q (q (w 0x6c401a890f0782 0x7d45c540358356 0x6c601a88b88357 0x7d60db826f0931) (w 0x6c211cc2df0ced 0x2c4a0d8c69f0c36 0x193468042698366 0x344c25a82ca84df)) (q (w 0x236c2e6826f124a 0x109c6a2426f926a 0x9bc48d8399124a 0x7241dc814f036a) (w 0x16a42c78bd30f36 0x236c496850b0b0a 0x22dc478855f0aba 0xd448786a9126a)))))) (q (q (q (q (q (w 0x684452426f8362 0x28341dc814f165a 0x5f45a8428383be 0x2acc0558b070326) (w 0x77c1d083b90506 0xa0c165c4dd1026 0x24d41378c891026 0x20d401a88b70ab6)) (q (w 0x4ba137c1b1121e 0x4be00b84fb0742 0x22dc2ad826f12b2 0x6c449c80350362) (w 0x324442784cc8363 0x22dc0f1855b0a52 0x6c42ce81b1006a 0x14a42728cd884df))) (q (q (w 0x22dc13786f50ab6 0x6c40c681b1006a 0x273409f418d8ab6 0xd445b818d0a16) (w 0x6201ac18d01e6 0xc02079c57f0ade 0x264208846b0846 0x2da4098413f80b6)) (q (w 0x245418d804f0e1e 0x23c408281bd02c6 0xd42858935042a 0x20d413488b7125a) (w 0x4fc0b4418d921e 0x2c2209fc0170a4e 0x58c039807916d2 0x142c506809b122a)))) (q (q (q (w 0x4140de88db006a 0x22dc09f88f11272 0x9a44878835031a 0xa0c2c182ca8137) (w 0x23c408287b71026 0x26c45b8215121e 0x353c48d413f906a 0x4fe09f893882d3)) (q (w 0x37c05482cf04c1 0x134425b865f036a 0x229459689650176 0x5a205dc017038e) (w 0x283405d40df8c86 0x58c094807101be 0x204c49c83c1122a 0x243c0de81050f6e))) (q (q (w 0x854478809b006a 0x2205dc13f106a 0x1acc4da8be700b6 0x7dc0c840df8a4e) (w 0xd4281869b147e 0x246c3058639020a 0xd449c81051a9e 0x20d405d80df11e2)) (q (w 0x27dc00c409b8136 0x68a05dc52912aa 0x5c144413f802e 0x63600b83ba82d3) (w 0xe720c8c0170729 0x5c3de41a3802e 0x85600b89648363 0x2ec2130c017071d))))) (q (q (q (q (w 0x5c1a0426f802e 0xa2600b829e8507 0x1aa14fc0170d99 0x5c12b406b802e) (w 0x49600b812484af 0xa4a165c0171361 0x5c15f4293802e 0x2c10a80f6802f)) (q (w 0x2e29486e903ce 0x38e294857d01c5 0x4f404dc9390136 0xafe4d989da81ef) (w 0xc1411a809704f9 0x5a41f540978c16 0x5bc086808884fb 0xb2c290416f82e6))) (q (q (w 0x4f40b68555021a 0x26a09ec531038a 0x37446e4173852a 0x4f406ec08b02ce) (w 0x3dc0e2855500ae 0x112207bc09b0a62 0x5b408682cb08da 0x19404b80dd1236)) (q (w 0x32ac2aa8bcb114a 0x50c29881c50e62 0x249407b81730136 0x64450f813e80cb) (w 0x7b403240978356 0x52c13e40658136 0x2c3a04dc18d0392 0xbb415d40dd8b12)))) (q (q (q (w 0x47412440f7837a 0x1464483413d8442 0x186c34f81a482cf 0x24720b9c0650d62) (w 0x353c45341a58d3e 0x26920d2c1a50c36 0x1a8c35081a5020a 0x6ae34f8836834b)) (q (w 0x5cc0328035034a 0x193441e80f6834b 0x19343488a0281ef 0x7b617683d10756) (w 0x244c3518c3b11d1 0x239a124c149105a 0x7b436c427d8d46 0x37c45d8bd1029e))) (q (q (w 0x281431582210ec2 0x7fc3648b9b08ba 0x19340de80f704fa 0x116c16640f785da) (w 0x88c3ac8799050e 0x1b2422e8a050442 0x1a8412480f71056 0x3de285802f05da)) (q (w 0x37c477833b1a9d 0xd407b86a11232 0xd60d2806502e6 0xd601a870500c9) (w 0xd41af81c500ad 0x1edc40a403580ca 0x14bc47983290306 0x1a1c06f869f028e))))))) (q (q (q (q (q (q (w 0x6ac03280350d3e 0x45c165405780ca 0x50c2a48171021a 0x3de0a280a10a66) (w 0x2a1c35c82c70691 0x5240a1835f136e 0x19401a805701ee 0x6bc1db8080806b)) (q (w 0x6cc25040578462 0x2404499893880cb 0x25140894081806a 0x8c40d385f481ef) (w 0x7240d183e68227 0x51e0dd8b92828b 0x1c320a4c2310511 0x1acc004417180f2))) (q (q (w 0x30043d7417388a2 0x8c43d84183879a 0x26c0c581a2834b 0x62e37b809b831a) (w 0xd22044c08902d5 0x2220c6c2190462 0x86409d81c50d66 0xefc0c340898236)) (q (w 0x2e605c8a60830f 0x2020d3c6ad1239 0x1afc3d041ab8d46 0x88e268801883db) (w 0x4ce0e2813302dd 0x2692124c34d0b65 0x20430380070356 0x83412e4035806a)))) (q (q (q (w 0x2411786e68103 0x23400441ab8d66 0x35ac4f9408d8132 0x976147889a8133) (w 0x172c34e8cfb09ed 0x1b6213ec20b0e86 0x58a143c6530b1e 0x6e19a81f70036)) (q (w 0x452144c67d124d 0x250a147c5091162 0x141c1e283c90ab2 0xa5608280cb0a0a) (w 0x22ea15dc00f1151 0x13f419b42c7907a 0xc3c47942cd9402 0xc8c52286da859f))) (q (q (w 0xb561b083330d2a 0xb7e2f4805d0bd5 0xd8419986990646 0xc063d085c085ef) (w 0xb3215dc2bb1205 0xd84446425d84ba 0x976326825c859b 0xaca11bc2371559)) (q (w 0x8f401d42b3800a 0x6740d980e704aa 0x9201dc2310352 0x694144402583ee) (w 0xb448340e78a16 0x69613488ae805b 0xebc4ff423d91f2 0xdc1ba4255823a))))) (q (q (q (q (w 0xc3e5008224860b 0x223419986991729 0x202c6898808862f 0xf6c130431f900a) (w 0x169c35a81b3068a 0x192c4ec831f0756 0xbcc33c867515e6 0x19a42a78bd11912)) (q (w 0x1d9c3b18761006a 0x29bc39542618eb2 0xca62f886df0ce6 0x44c19dc26911ed) (w 0xca41a2c64b0683 0x114c2608a45047a 0x17a130c76304c2 0x16cc194c15b02aa))) (q (q (w 0x2f44114841d02a2 0x1e5c2e58af3016a 0x131c26087230e9a 0x9f43a187490e96) (w 0x199401880fb0416 0xc8c4a483310666 0x8f2018c6c1050e 0x9840188361068a)) (q (w 0x153c0c286788063 0x6cc02b802c816b 0xcea018c0310cd2 0x8f41a08a5f0616) (w 0xc601882ab0cd2 0x15e0f48af30cf1 0x1754179847d0e55 0x1d8c4d681e900ae)))) (q (q (q (w 0x27620c2c7590ece 0x1a640c281e98762 0x1d6411287810666 0x120c02a80c4830b) (w 0x6ec3958073028e 0x26b4579805705e6 0x7a43ac87670ec6 0x1d843ac870d0f02)) (q (w 0x8c40d785f480af 0x612062c64b047a 0xccc34a8323050e 0xbcc2e78674828f) (w 0x2c9c3b4869d0e56 0x1b642c48bd101b6 0x15c19186c10662 0x3ec0808105133e))) (q (q (w 0x17c202bc361028e 0x1fd41438c8906f6 0x31402b858f0976 0x13c0b140578062) (w 0x36e5ae8334818b 0x81c1918225066d 0x3140ae414798d2 0x57c02a80c6818b)) (q (w 0x19b406281c300e6 0x29420385d50cd6 0x276c2b48457188e 0x1cfc19988730d32) (w 0x1d8411287950e42 0x2960a386530ec6 0x8c412c814b0035 0x6e0ae81290366)))))) (q (q (q (q (q (w 0x23d4063c1af1941 0x6c118817f001e 0x192c05283230666 0x9cc1918a448037) (w 0x9a447a401b8036 0xcc2052c3750522 0xaec47a414796ba 0x6c08280a48297)) (q (w 0x6e02b8031005a 0xfa052c2cf11c9 0xb5408280a50a32 0x6e02b814b0036) (w 0xcca01fc4c70471 0x1e8434a877b0712 0x9d43fa83fb13b2 0x1b642d6817680af))) (q (q (w 0x5de63486950d32 0x1c640b180c50105 0x2bca041cbd30b5a 0x1a5435f833313a6) (w 0x19dc0bb80830db2 0x267c13a8057055e 0xaf201fc655007e 0xaf2041c05900aa)) (q (w 0x20c0b08051009a 0x17a00fc01f1042 0x16b467e86770562 0x107400f815b02aa) (w 0x17543ee885d0f36 0x1a443d084610f4a 0xfec4ec86df0066 0x41432a899f0fea)))) (q (q (q (w 0x1b541948248803f 0xcb41c4841d028e 0x1dec42e879b0f46 0x1e8423087a50066) (w 0x12ec57b80fb020a 0xae415786750cee 0x267c01f801f056a 0x59a00fc65504ea)) (q (w 0x1414019c0a516f6 0x52c24d86730ba6 0x2f8c339403f8b0a 0xfc180404d8c56) (w 0xfe0188333066a 0x13401f81050065 0x1a4c35f86df0b0a 0xb0c0a586950d22))) (q (q (w 0x9d432a801f07ae 0x6e4c080310036 0xbc451084c7086d 0x58c06282d6803f) (w 0x1ab455b403182ba 0x37c47340339226 0x192c019811311ee 0xfe35f8af28067)) (q (w 0x153c3578af90ce5 0x19ca026c24d0ec6 0xcc02684c1197a 0x37c55b40338cd2) (w 0x1aa4481404d8512 0x31c041c8e300bf 0x136325804d0462 0x1abc36c803f0b69))))) (q (q (q (q (w 0x134126899f0ec6 0x7c01881050066 0x6f418d871b0e1e 0x2bc1fb40338cd2) (w 0x23dc48281af0436 0x154c3d0403f8226 0x174433c8363098a 0x1b5c369869d01b6)) (q (w 0x189c19280ed01d2 0x1c6c018813105e2 0x3140ae86530e1e 0xb40b18071007e) (w 0x27c18f404d8c96 0x8c42fc403f807e 0x31e0d78427015f 0x23d4402894502e5))) (q (q (w 0x31e06388e301d3 0xf141e38b33066d 0x132434586bf0dba 0xa542e8833f0f42) (w 0x1340dc803f018e 0xfe016864b0ca6 0x18ac06d84bf03d9 0x3b433a86770bc2)) (q (w 0x4c41788079064a 0x574387871b0062 0x1363a280c502c6 0x344206dc30511c9) (w 0x19fa089c0db16f6 0x311c2ca84530936 0x3a2089c5850226 0x93a074c0db16f6)))) (q (q (q (w 0x1e842b18ba50792 0x3a42e8833f188e 0x6e41ae85850226 0x1f1c3e8803f009a) (w 0x1d8c3b0875d0f6a 0xfe019802d0832 0x1cc0b080550185 0x1c34063804d85e2)) (q (w 0xcc016831b0e42 0xfc08080fb020a 0x1540dc80c680ab 0xfc0828033005a) (w 0xdd435480da80ab 0x1ca026c04d00e7 0x1c84386804d0372 0x154325824d0ec2))) (q (q (w 0xfc082810101f6 0x27fc21040338066 0xebc33b8ba507f6 0xb743108655094a) (w 0x6e00d8033007f 0xce4938013115d 0x27b4026c0131151 0x4ba02ac01b0066)) (q (w 0x67437582a500c6 0xcc09b8055114e 0xec45c40558036 0x4dc02a80639206) (w 0x42a02ac01b0066 0x1b041b9855f0426 0x2c24112836113a2 0x31458d802b10e6)))))))) (q (q (q (q (q (q (w 0x1ce082815d02c6 0x29141998a0b049d 0x2ba061c105044a 0x1b0413986db0c96) (w 0x41403980c30646 0x112c5e88a4c80e7 0x157c1c484010ef6 0x3b44e883330a0a)) (q (w 0x1c40158b09064a 0x4140ae8163018a 0x30e04f837e815f 0x53c3fe85230b42) (w 0x6a405781bb0026 0x9d40268427026e 0x6a4026842700e6 0xcc02a8063026e))) (q (q (w 0x22aa02ac01b026e 0x52c01981790076 0xee00d813700aa 0x6bc02ac42704c5) (w 0x1ce49188ff00c7 0x2a3c4d68bd10d8d 0x2bc1d7849c815f 0xc944e883330abe)) (q (w 0xac1bf8b091016 0x57458d80c500e2 0x23a4082862502c6 0xa2449380df141a) (w 0x6a413140c7837a 0x62401240e9884e 0x4a45848149041a 0x57406280710056)))) (q (q (q (w 0x1aa4471810502c6 0x1cc06380e91206 0x5e44864025837a 0x31e074807391fe) (w 0x12469486610321 0x159c00c410b8dd2 0x13943748bd50216 0x31c48188f50462)) (q (w 0x9401680730352 0x6e017803b0036 0x20f404682931175 0x314445f842714fe) (w 0x1abc52440259196 0xee58d8ae50f42 0x9ca039c013114d 0x42c00c40c78d2a))) (q (q (w 0x44e482821b0592 0xb4200dc0250035 0x10ac116806f15ae 0x72c3cf8391011a) (w 0x15dc22886b302e6 0x39c18385350462 0x142c14481af0a86 0x6e00d82b7004b)) (q (w 0xb2037c1050ce1 0x28040d283871486 0xda073c92700de 0x9bc5dd412f8372) (w 0x5260b482ac828f 0x39e00d806301cd 0x52611881491151 0x240538123012d))))) (q (q (q (q (w 0x134a091c1c70d66 0x48c4718105017e 0x3004402809f128a 0xa2c0a483870516) (w 0x39c144801b0022 0x6c01289028037 0x168c0d0401b81ce 0x95c59b8174804b)) (q (w 0x137405581250326 0x283401285710032 0x7241d0814f0772 0x19a448387b71016) (w 0x6c4578033001e 0x3b41a7403380de 0x13c09880fd064a 0x58c474870f0f26))) (q (q (w 0x1aa4048878902ba 0x1bc019802d037a 0x142c017801b1196 0xce02c80b2805b) (w 0x2752037c4dd0445 0xcdc34a8323050e 0x7fc0cc8d4f0167 0x12d42d181b481cf)) (q (w 0x2022091cd130672 0x526163880301ce 0x6c40c98b3904cd 0x15c400c8ab30156) (w 0x5244a2802500de 0xee450681c90246 0x1edc1d08669029e 0x12b401285708293)))) (q (q (q (w 0x7fc4dd8803128a 0xee40e4812311ce 0x4141d08669029e 0x526009814901f2) (w 0x645eb81750cbd 0x7fc2008a3a82ab 0x160c32288ad092a 0x1bc05481550d4e)) (q (w 0x53c50681eb1216 0x229c08287b70ffa 0xbc35a8149041e 0x28da054c0350a16) (w 0x3c009866904f6 0x5e4455400f806a 0x3e35480a9001e 0x342c2d983511081))) (q (q (w 0x1a7435f86d50b6a 0x66412087a913fe 0x41c192820d01da 0x1e240ae8163009e) (w 0x2443dd8793074a 0x294c47340a9837a 0x1dc0b080590d4e 0x2a408280fb020e)) (q (w 0xb1c285802f037a 0xb400d800f0d52 0x36e28580da80b3 0xccc38383c50189) (w 0x1d0434d84f11286 0x7f422984570b2a 0x1d44216832b016a 0x1d843ae87b30f7e)))))) (q (q (q (q (q (w 0x1ce401782ed007e 0x211c40841498832 0x27ac15f4155921a 0x1a9c30181130332) (w 0x524213814f02aa 0xb1c285873901b6 0xcc08341138d52 0x6e417589ab02c2)) (q (w 0x41407d80db00fe 0x1aa416380590226 0xb400783c1041e 0x142c017801b0d6a) (w 0x1f406a400f806a 0xb94125832b0836 0x22b2016c1f904d6 0xa5c3fb80338026))) (q (q (w 0x1cc08286a7066e 0x83435482c7005a 0x41406d402d83f2 0x1d6c3548c011486) (w 0x6c016838705c2 0x1dc462400f801e 0x92c122820d00fa 0xb60fc826b05ca)) (q (w 0xee409180e71239 0x77c4988669029e 0x1edc40a88b911be 0x1664f688f3020a) (w 0x28cc48e81f70469 0x68c0c9855b1a9e 0x1c7400c825b019a 0x35140be85a1035a)))) (q (q (q (w 0xee44a28b610012 0x27b44798105084e 0xc542748b39171e 0x16449b807f83be) (w 0x23cc08287b7102a 0x205202cc8b913da 0x353c4dd855b0a9a 0x19a401e891d03fe)) (q (w 0x244429481d714fe 0x23cc082842700b2 0x22e400d892713da 0x1fc40a403d801e) (w 0x24dc0eb89110f6e 0x237c45c803d005a 0x249c4f688f3020a 0x2201ec00f0036))) (q (q (w 0x139c53f814d128a 0x52440a8529126e 0x2a439c875b1222 0x27b44798105007a) (w 0x237c4988927084e 0x3e00d850b001e 0x20141d0858101ed 0x293a01ec8e30f6e)) (q (w 0x72440281970146 0x3e41d0858101ee 0x52c45488e3007a 0x3c1448011009a) (w 0x7fc269403d8036 0xcd40598a3280b3 0xf402c807f820a 0x6c0a5804d005a))))) (q (q (q (q (w 0xa2400888fb117e 0x1aa4471402d801e 0x23ec0548105007b 0x166400c4059917e) (w 0x129c30182790216 0x52427381e111fe 0x41439c875b100a 0x23d42be86a911c6)) (q (w 0x22fc00d802d00b2 0x4600782890022 0x197c03780f30249 0x2405380930456) (w 0x25140e986b3022a 0x20542a18669005b 0xabc14240598f6e 0x664502832313b6))) (q (q (w 0x1ab43d8891d043e 0x1edc02c89370c06 0x163445c85431262 0xb440a40599206) (w 0xb62a186691912 0x16cc68587c70ac9 0x55c0ad885d01ea 0x87c0ff824700ee)) (q (w 0x180c35687b1123a 0x163402c802d126e 0x150c46f82890036 0x22e40078903000e) (w 0xc7410e402d8022 0xa3c20580598032 0x78c29a83b90f3e 0x75c33485430aee)))) (w 0x240c01683070512 0xb600888b9001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,712789),(4,9798992004),(5,9335137996365679485104),(6,8412152194057900466201),(7,968357489613905945),(8,1139494275453984793),(9,16980123760),(10,4362502177),(11,6789077394806905610281),(12,14631420108),(13,684603222010429465),(14,139103322218702),(15,508960088569151505),(16,77380144799410672119767247),(17,712771),(18,7933032301282316173457),(19,594280135930690246224391077941),(20,238718269719232517),(21,382835107062423557),(22,684603222748733465),(23,876630),(24,688374454119786140626445303824),(25,1139536057567313984),(26,983093),(27,1139534415010627600),(28,72846488539945769025134777),(29,8214655695967918288620993328357408),(30,139102582915156),(31,34156065501202756810432537),(32,8275497973018716158378332622676000),(33,1139528367697166352),(34,84122438516868),(35,876631),(36,1139543211977056444),(38,1139528360985804864),(41,39034340671495),(42,127558852730920),(43,153825244086790254010582193062509302611988),(44,623989789994725268503765024928),(45,118761551675525),(46,32039153918680209994088487),(47,14363041878),(48,548888),(49,15503908904),(50,7120952175840937566248),(51,16175145000),(52,55531041890309),(53,122060220498065),(54,2150150839503587060190527094988818),(55,14631444625),(57,1139527261474160704),(63,18777495616065983512120274581312536601),(64,2150190453584844192359324135456793),(65,14362001492),(66,64986551926765506207555719),(68,14295441448),(70,9799016488),(71,7895895594564756512854),(72,14905446628855503986720),(74,118206560108584),(75,626449649592270564209365942312),(76,17614360282423148863547570844007194628),(77,140750441873448),(79,9731907624),(80,10268778536),(82,116554675683392),(86,436884902009708561),(87,9683530055973641664619564531065200861235476955153),(88,8228238761505041260692),(90,55829867982868704181630943024793354256),(91,81922609545268),(92,7010550965915417206929),(93,123709488201878),(94,84122639843412),(95,454899300049461268),(96,122609976574048),(97,132505782067240),(98,17593863929863),(99,37178379951158487872290836),(100,95118829191208),(101,382843355748802585),(103,1008889889078911009),(104,106115288473640),(105,828746454143213701),(107,16783207357379012012678742896518774790),(108,132504104345735),(110,269901155288799500807684243500),(111,1761493),(112,936843839980765224),(113,16980386007),(114,722987208043732520057752944644),(116,132506655055912),(117,30528476340580330452099078),(119,101166680678452),(120,9335034403677772824780),(126,122407133819733020384477188),(129,463926289104052231),(132,1153045213960839328),(135,16911859736),(136,7969952812676766965907),(140,10268876852),(142,6912614447),(143,436884902143926289),(144,4132561606656060268602),(147,7822117628767976325173),(151,76472860080267769451651097),(153,972878684850651176),(155,16107044928),(156,10268893316),(158,56628003282952),(159,12483674284),(160,4169419066555477917737),(162,869299194036617390),(163,14429814950),(165,117654187327552),(168,53882311630898),(170,9335133483412619001872),(172,123159597318240),(178,972878685320454279),(180,12953575596),(183,7969822190145161576488),(184,122406174318798821029650438),(185,15101239430),(186,122060220276873),(189,72541157635654984176836632),(193,122105418783588136345870353),(195,596754806677446393188637089928),(197,76171477301769266768838696),(198,127003861893160),(199,106114751537192),(200,16980091054),(202,1085491220154327200),(204,454892702778335252),(205,846777896022474804),(206,132504104607784),(207,7969961814927749595272),(211,16913178724),(213,959372835851108392),(217,12953526312),(224,12415565864),(234,12416393268),(235,15101075568),(242,1013431976714248337),(243,9445872500154771898583),(247,132503030603816),(248,66498890031566697129222185),(249,132503030849576),(250,76170259604951630589788193),(256,828744802392399966),(260,3910998007541573992485),(262,29139474259987),(263,9150449853403419287593),(264,119860593041549),(266,119861197504711),(267,67627347927078),(268,12416393256),(274,3910998007541573992492),(275,11745419304),(279,11208286248),(281,30226281675577079130800132),(283,127006345199751),(285,1459221261091119108),(287,17614360195763416514307347751828004868),(289,1843419),(292,262472608248019529044683407392),(294,7382507579),(295,414377898989232148),(296,12952928308),(297,97926681156481205154250756),(298,463924092295569433),(299,990898032773046412),(301,8892312542607792283784),(302,508963386298834964),(303,8560118009300832550952),(306,8560118003803140194344),(308,14429986856),(310,508963389251969046),(311,1564844),(312,30528587057082366291255337),(313,32038895686785024890617876),(315,31133566480214698580189191),(317,594278923167447933365554323481),(319,56631627472966),(320,62129319952422),(321,828757999954894900),(324,15436791910),(326,1182071540700742911100902374766373612128714758),(328,139103321096256),(332,62129319952454),(333,139104327958615),(334,9445746393866840514580),(335,139104395731097),(336,885524789128048197636),(337,14430101702),(338,1153054011261837488),(339,139104395993241),(340,14429986868),(345,83571004596248),(351,101165136855091),(352,12819243173),(353,6442967087),(354,14429610036),(355,14227628085),(357,118210855846020),(358,18279035040888010283838377429049704454),(367,272378848977474111987511558184),(369,508963389251969103),(372,4169459592355054501933),(375,35737282355232),(378,2292174759634423112335914890182688),(379,2231327530822213524286684298280980),(380,15034138720),(381,72543813750604074743832608),(382,11953954086056383250441),(383,12953264180),(385,118761685459092),(387,15033172055),(388,118209245290548),(390,463924093771784199),(391,262462633392378467256709267476),(392,77379554494590914934702240),(393,1153045214564884640),(395,17614360195765532466555587427980992532),(396,508967237542486033),(397,14905478176593689354272),(398,76170628674978484984578208),(400,508960088569225233),(403,15100747816),(407,6612793470667110846540486774358041),(412,1080990919531618510),(414,62129319993438),(421,18777576753135665833003421051694481412),(424,97926681120450758465191940),(425,118210251923508),(429,423385098176864281),(432,4058761112965068734508),(434,463926292661289037),(436,2150175607070118121799148515008553),(437,123709353992340),(438,95507501194035058425798676),(439,262473816066903880566762225684),(448,1139536064412590180),(454,123709421158593),(459,60480052248614),(465,46733271146501),(487,238718270792998917),(490,1744948),(491,67077793382447),(498,828750302635278469),(503,139103255052384),(515,1459212463857246212),(516,1459221259950268420),(524,35738087759892),(527,1468220762757849094),(535,62129319837743),(538,139103254085716),(542,8892375597403105501320),(546,1876020),(552,15101239429),(556,1581209),(559,191321466445903),(563,62129655119919),(568,56631426015279),(578,131406069620934),(579,122060220670106),(592,828724460756123735),(594,62128715735087),(600,7969925792727800356997),(609,436899746557460497),(613,3911142140323983638597),(618,272378848977420079788173148204),(623,139104395829441),(624,9335137992517187502295),(625,76473450412173454421926028),(630,972895724596158547),(634,51682885181459),(652,15101255893),(673,16913187028),(680,1134991228871524484),(682,972865490711134341),(684,4169396558455630217264),(696,139104328851662),(698,633901471333153050184327495877),(707,4021768548371941965830),(738,495452589698260999),(752,722987208486467894123423760388),(753,153825244208546615888860015588246815055911),(754,32040297616812779986280454),(759,56629546967087),(761,69521647351997886754103337),(774,13758505095),(786,382841706414252057),(794,1639371844329504812),(801,139103590523025),(804,963886881375723584),(813,1085462628690698376),(837,2150173131189781296628164591108116),(857,1745043),(866,2072628),(868,454899300452180009),(881,1139528367697559616),(896,1751936540138848260),(901,1751958533056086060),(902,1823994134176776196),(903,3318039),(905,6308765755),(906,19948751844240868136501252),(909,3318025),(919,1026944425064693846),(924,292756517445337105),(925,8275485592107166030057297901273120),(930,3252517),(936,3252519),(939,3350823),(940,1769972931565568044),(941,292763115857453076),(942,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(953,14499618272979467206722),(958,3350845),(964,238713322386694149),(967,3252549),(969,3318085),(973,3252551),(974,3318087),(975,1013430876934627488),(985,3318097),(987,436871705521192977),(993,2150185501824502583400235148558340),(1013,53332153065504),(1019,486444288650321940),(1036,175654130839355399),(1054,5704802357),(1060,454900949786730537),(1065,62129319927895),(1068,12027772588649064611918),(1076,1157564208629153856),(1088,269893900553137056182186655785),(1103,139101106503744),(1113,1002751381052680664796064972806),(1157,12349440150),(1162,382835107532316694),(1168,463926291318824992),(1175,454917444138770437),(1186,15503335559),(1188,382838957635182617),(1193,84122774044758),(1195,1013394038865428625),(1199,138549270413376),(1204,139102448812116),(1206,809646941758216480777805856834),(1208,119307280056404),(1209,119307280056406),(1210,262473817100029646079260827668),(1212,977386682524008512),(1213,292763115857379348),(1233,2039860),(1237,292766963879583761),(1238,262470492037476332793191841836),(1241,12349259839),(1247,62129319952446),(1256,50583239565331),(1276,53332153090118),(1282,454892702644117542),(1283,436900846270783557),(1284,508963389251969062),(1286,16980336855),(1289,463926291520200745),(1290,62129320009773),(1308,4169419059958408093734),(1311,382835108740366361),(1314,3910998008641085620268),(1325,10067542163),(1341,67077793439838),(1342,7382720599),(1348,33551491928950896100589612),(1351,14905446628856040955950),(1352,7584145475),(1353,62129655570480),(1363,972878685320454277),(1369,12752224443),(1383,56631627399206),(1384,8855121781692070961176),(1386,8855391997672062066729),(1394,508960089911697440),(1397,91812442480676),(1406,3910984495093021786156),(1412,3173137230899041058820),(1421,53332421550112),(1436,936845490254913669),(1449,508963389318750249),(1480,292768063391211537),(1481,144128933447737351),(1482,56631425687559),(1484,382828510462550021),(1485,59380540940324),(1489,463924644199129120),(1512,14942340134597927993410),(1534,56631426162767),(1548,508960088569397265),(1549,118761685827737),(1552,7969822190145161560199),(1570,1153054010859249824),(1572,123314344747336099095494722),(1595,463893304023654407),(1617,1013431976446263501),(1619,508967236401635369),(1628,10847149439983603220486),(1669,53332622811168),(1673,130857387729111),(1682,60479649800254),(1685,1139532215585275928),(1698,14899929286),(1701,7969822190145161576595),(1703,3726656680787848798228),(1704,508967237542346769),(1717,2150190453584401461496005454520324),(1720,1843415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16340de84f500d9 0x20541d58b9080db 0xc1c0b98945046e 0xb41e0820f00da) (w 0x237c144801b0d6a 0x4448185431262 0x4a007c035001e 0xbda008c8a31522)) (q (w 0x107a00dc64d04ba 0x15c4b685ef00a6 0x6c21784c10976 0x229a016c02f04ba) (w 0xb1c016810504d2 0x1a9c0194057801e 0x1d5c3cc832e8067 0x25d42af8c490ee6))) (q (q (w 0x17240178b1b1746 0x29e506825a8147 0x1ff404f84e903de 0xca054c1370376) (w 0x4c05481050146 0x1aa4163805700e6 0xb40264057801e 0x22fc35488e3020a)) (q (w 0x1ca016c00f00ae 0x1aa444f858d00ca 0xb6007802d000e 0x95c0c98b39024d) (w 0x15c400c80ab032e 0x28341d0806f004a 0x2b546a8404d8392 0x53c1dc804d1006)))) (q (q (q (w 0x1aa43268669114e 0xcca02bc00f005a 0x58c34c82410696 0x41432682f515ca) (w 0xd2a032c1fd03fe 0xd8416c842f0982 0x16ac53d40a98c9a 0x2a4199824f0d2a)) (q (w 0x1fc0ff81fd00ca 0x15c032c10504ba 0x1aa4285802f058e 0x48202bc00f005a) (w 0x1fdc19b84030646 0xcc0ff8a130332 0x1aa402b8073020a 0x238a019c00f005a))) (q (q (w 0x31a02bc2c700ca 0x13d41468a7b0442 0x9b417188531a4a 0x15c2c6830d1412) (w 0xba02bc64d058e 0x15c0094073808e 0x1aa403980330c92 0xb60078035005a)) (q (w 0x17842e48ba3065d 0xc40988079064a 0x1c3c3ce87450ea2 0x3143b0875d0e36) (w 0x10644bd815d02c6 0x941084031837a 0x1bc070826f012e 0x53c506809f038e))))) (q (q (q (q (w 0x7c018880301f2 0x6f418d803f0076 0x60a00fc2c70a16 0x40c4b44025951e) (w 0x30c40180250e1a 0x40407d88ef141a 0x6f412a8031020a 0x1aa400f82c70a16)) (q (w 0x7e007802d00e6 0xce47181050061 0x10c03888b30049 0x105c03380c3089e) (w 0x13cc42989f90536 0x16d412484b90a8e 0x163418687eb09ea 0x6f412a8033000e))) (q (q (w 0x1aa42a286a9058e 0x3c01685a70d6a 0x7e0398035003e 0xf42019c04711f5) (w 0x58c09482411366 0x25a201dc1bd02ba 0x7fc354803b020a 0x1ad41e0820f0102)) (q (w 0xb40078073037a 0xb1a00fc035003e 0xe0200fc01f0d52 0x39451f402d8d4e) (w 0x22aa01dc1050466 0x4dc0098869188a 0x3f40768252807f 0x1d0c3a487010f26)))) (q (q (q (w 0x1b7a01dc1050076 0x9fc24f82090586 0x54426586c11512 0x14141b2869d040a) (w 0x3b410689d10666 0x2c242e48105064a 0x58c062802b0076 0x1a2a023c10502ba)) (q (w 0x1b7c3488bfd08f6 0xb0c1eb842f08ce 0xfc326801b023a 0x9dc56740578a16) (w 0x15a03cc10500a6 0x4142858047036e 0x142c01786a9014a 0x52c0028290808f))) (q (q (w 0x20f4052405787de 0xd402b86a9008e 0x19a413d8158808f 0xd428c88ab0026) (w 0x1354229840880ff 0x25e3b08a450f26 0x2a6110821707ad 0xdb422f868b06b5)) (q (w 0x1e543c7877d0f82 0x2744282847d0812 0x8cc0398b0901da 0x5740628789020a) (w 0x4f416640b3820a 0x974326800100fa 0xd8404b80ca818f 0x1934054409780e6)))))) (q (q (q (q (q (w 0xd844a480968153 0x193412e80c70152 0x6dc0398105007e 0x11c03f80a50166) (w 0xfe01a80570a16 0x4f41258323061d 0x1f40fe83cf0746 0x1e4c11d407d820a)) (q (w 0x8943b0824f0196 0x8cc51f4097820a 0xe5a054c10518ee 0x2ce32c82210586) (w 0x66419b832306dd 0x414039803f03fe 0x2cc02b807f014a 0x460088035008e))) (q (q (w 0xb7c65c8657083d 0x4c40148699007f 0x1e7438780030002 0x10643ac874f0ec2) (w 0x20642f64001805e 0x1c34001c053172a 0x42f08699064a 0xbc3b0870b0e86)) (q (w 0x1c540af40018832 0xc9410180031612 0x6e419983370d32 0x6000897b070e) (w 0x1d3c3b0879d007d 0x38c21a40038eb2 0x1f2a01fc01f0053 0x127c42c85950f36)))) (q (q (q (w 0x1b7c34886bf0bd2 0x11e32c83af0db6 0x172403c80bf0005 0x414000c6250002) (w 0x142c0178047007e 0xe007801f0022 0x58c062812b02e1 0x4b45c9403f82ba)) (q (w 0xfc08080fb0e1a 0x1aa401b812f004a 0xfbc0198011007a 0xf44354812e804b) (w 0x44012811d075e 0x11c000402587de 0x940028001820a 0x4401a80030066))) (q (q (w 0xea001c00f003e 0x5740b1802b009e 0x146445d4025820a 0x8c41e88c3117e) (w 0x30410a8d448047 0x1004271827a8057 0x190c05585f3120a 0x201c506802b0b06)) (q (w 0x11ec05a402b806a 0xbb43268a930cee 0x1384353872e8067 0x554374829d003a) (w 0x1d843d9850b0066 0x1ce4312875b0056 0x2cc0398029020a 0x1c3200ec5df0022))))) (q (q (q (q (w 0x17244978079041a 0x1d8400e802b83fe 0xa408286250eb6 0x4403980b30046) (w 0xa601a802d003b 0x11fc075888101ad 0x284c63b820d1736 0x8c008802903fe)) (q (w 0xac01640298166 0x414312875b0ec2 0x2cc039801d0052 0x7c01180110006) (w 0x23ca001c035001e 0x172008c00301be 0xa34360847104ba 0x29ec4df8299067a))) (q (q (w 0x282413682e310a6 0xc3449888df026e 0x97a00ec58d09ea 0x1acc0a2808d044e) (w 0xc45c81b30772 0x22e400e819d00ce 0xc008890311e6 0x15d4225401d801e)) (q (w 0x23420b80670d5a 0x1acc4fc89370c96 0x12e4279885314fa 0x1bec3f585b50492) (w 0x1ad400e83c1037a 0x23cc2d3893111be 0xc00889030b1a 0x9ca00ec035001e)))) (q (q (q (w 0x31c12e82211ad6 0x1b42c68a09137e 0x13a459c8008803f 0x7c49b831501b2) (w 0x22e40e487b7102a 0x7e46f893100da 0x7fc50985871735 0x1acc00f86ad123a)) (q (w 0x163418684f5003a 0xc47980111206 0x28c0124011801e 0x150c08288b903ea) (w 0x44007800709f2 0xc200ec00311be 0xc498801d04aa 0x3c0088007020a))) (q (q (w 0x7e0038064803b 0x5d4243818104b5 0xc5427c85430b0a 0x85c36c402389d2) (w 0x25a012c6590442 0x1f0a014c0a903f2 0x94014807906de 0x7c49b802306b6)) (q (w 0x237c49888b900fa 0x7e08287b7102a 0x7fc2af80ed06a1 0x3143c980fd0e1a) (w 0x24545cc80910102 0x41400e801f037a 0x24c446f800f0022 0x6cc0d540118006))))))) (q (q (q (q (q (q (w 0x7648888b908a2 0x14d418981090621 0x65421e831c803f 0x23400f86f900ce) (w 0xf042bb81cb0d66 0x244429a86b5003a 0x974166401d806a 0xdac02c40238c9a)) (q (w 0x15dc3cf802301f2 0x75c32685c512be 0x2cc29a89311172 0x1464481801d11be) (w 0xf2406b40299222 0x7c427a84750102 0x161418e81ff1426 0x1be43568195123a))) (q (q (w 0x5cc0e5804b003e 0x7401483c10aee 0x23cc28c85351206 0x237c01a800f0d6a) (w 0xc00889111262 0xb0c2ac86de803b 0x13b400d8503023a 0x237c45c81d70c9a)) (q (w 0x150c29481051262 0x237c000891109f2 0x57a000c0071262 0x8c1b08077062e) (w 0x22e40eb864d04ba 0x6e46f8931020a 0x16740a78ca30175 0x6c39c881509ce)))) (q (q (q (w 0x150c29480010166 0x244400e84f9020a 0x6001800f0022 0x62001c60d0011) (w 0x14d41b5879f0486 0x2392007c1cb0aee 0x22a2008c8f501be 0x12400c401b871a)) (q (w 0x79c2be81910042 0x14a400581f30dd2 0x2e000883700ce 0x172416f8ba30081) (w 0x20bc3b180611056 0xeb402a86a7105a 0xf4c17382db079a 0x209406187f3019e))) (q (q (w 0x20dc03386a9141a 0x209c419800b1052 0x18fc01c401d8002 0x641f682a502d2) (w 0xe8450681c90136 0x674033882709be 0x20dc00e881f0dd6 0x26b200ec0011066)) (q (w 0x24845d187630e76 0x20bc030882b0b92 0x1a9c000882d104a 0x1aa44128b1b01d2) (w 0xe1c1c280cf0002 0x20dc50680c3003a 0x209c419800b1052 0x4c40f400b8002))))) (q (q (q (q (w 0x2e00088370016 0x760008d71104d 0x129434a82e900b9 0x1614140829914f6) (w 0x27c03780e100d6 0x193418c824d0fe6 0x20dc5068063105a 0x209c4178269103e)) (q (w 0x400e88290016 0xd400082b28017 0x38c41b400b8016 0x7600088290002) (w 0xd400e82b3104d 0xda415f401d8002 0x20bc03081991a9e 0x7e005801d0002))) (q (q (w 0x148c69580b10031 0x109c48583a70546 0x943854019941a 0x1f5c3ee8bd10e26) (w 0x284c5cd84030c6a 0x7c07c8019105a 0x207c107814f002e 0x20bc03086b50026)) (q (w 0x20dc354882503fe 0x401a800b003a 0x1a9c00088271056 0x41598001106e) (w 0x121419c4013806a 0x4c33484271a26 0x7c07f82a08033 0x83c125814f00a2)))) (q (q (q (w 0xf041768a390642 0x209403481ff0d6a 0xd40098001003a 0x87c2fd401f8016) (w 0x2b440bd8a050c96 0x2c213814f009a 0x1aa400f881f0772 0x740098669106e)) (q (w 0xd8404c40218002 0x1aa4412801f00d2 0x28543268b530bd6 0x20ac010882d0b92) (w 0x2c009882f00c2 0x37200fc001106e 0x130425d8201002e 0xbb4653820f1526))) (q (q (w 0x7403086b50782 0x20b432685cd0016 0xd4009801f0032 0x13200bc001029e) (w 0x53c00b881f0772 0x20b4326817b0d5a 0x4c334801d0032 0x441b801f0016)) (q (w 0x41598001104e 0xa9c4814001806a 0x4ec0c6400b85f2 0x22400040138002) (w 0x4cc08b8952802f 0x97a00cc00102de 0x761a182650582 0x8bc0e280bd02d5)))))) (q (q (q (q (q (w 0x4ec0508067003a 0x8642c684a10536 0x1c00982890002 0xfba003c0170a86) (w 0x5c2a18007064e 0x306402140078002 0x110c03380e111fe 0xd0c00e83ab04de)) (q (w 0x5ac0868045045e 0x71400c80a107ca 0x5c2a180070276 0x23d200cc0010432) (w 0x40038019064e 0x19dc26380428033 0x19341f382d3031e 0xee40e788ff0742))) (q (q (w 0x3440a588f9053e 0x4c00085430dc6 0x1e00b80070032 0x4e47282a711dd) (w 0x43408b82cb1835 0x14c4050819e802f 0x400cc1430432 0xe1c0574007800e)) (q (w 0x7e1818000803b 0x14c400f80170001 0x46c00740178002 0x2c47f400f8002) (w 0x61a005c0170002 0x6440568805011e 0x5c17c80070706 0x7e00081c50276)))) (q (q (q (w 0x5c471801700bd 0x8e22c80008043 0xe1400e855f0985 0x6fc0568b1b05de) (w 0xbe4003815300c2 0x2e200ec0170002 0xe9c0c8801f04de 0x7e00081c50276)) (q (w 0x196c09f826f1565 0x4ec00b809d030e 0x71400f80258002 0xa7c324801d0086) (w 0x13e401a800111f6 0x7e00b89030042 0xa600b86a71205 0xa8419280ff0669))) (q (q (w 0x1a451c824b00a2 0x74014838103fe 0x23ec000815305da 0xd401080071206) (w 0x7600b801f11fe 0x13e400e80230dc5 0x7600b89030042 0x8fc34a83d70bc9)) (q (w 0x5b407c875b0332 0x54c030807b12e6 0x14403886c903ba 0x28e417681ff0496) (w 0xa41c0813b000e 0xd400d85a70016 0x8427c88fb003a 0x2e00080171206))))) (q (q (q (q (w 0x1664086800301e1 0x7944ab879f0aaa 0x40ee80170a7e 0x4ec00580430afa) (w 0x13e400b89030002 0x16a001c01d0042 0x69a005c4110962 0xbf200dc6a90b9a)) (q (w 0x1443ae85e50f1e 0x92c1c38385056a 0xbac056811f140a 0xd40018931000a) (w 0x154200ec00703fe 0x2740b681350016 0x20540ec811b0a76 0xbe400d891d003a))) (q (q (w 0x3c00080170d52 0x308455380088017 0xd5c08d853b0222 0x22c004400f83b6) (w 0x4ec359855502da 0x3c0e2811b12f2 0xd400180050002 0x1a9c479400b8016)) (q (w 0xd400180050016 0x1e4c2038a12801f 0x342c03d80750bca 0x92c50282ef0122) (w 0x9402182eb037e 0x16343898383070e 0x2c47582f9038a 0x5c00381ff0002)))) (q (q (q (w 0x6e01a8003000a 0x21241388477140d 0xbe42c680070036 0xc01a8005002e) (w 0x23bc479800f11ce 0xd400180050016 0x169c00980008037 0xd400180050016)) (q (w 0xc002800b11e6 0x178a009c01b006a 0x9c41c385e510a6 0x28e40a0824b00a2) (w 0x1c4c35388e703fe 0x5c17c858d094a 0x1400588f311d6 0x4c17680350006))) (q (q (w 0x1a540cc401b800e 0x5b42f280f907ae 0x1c000813b004e 0x239c2d3866911d6) (w 0x2c01a8003000a 0x169c4b880eb070e 0x14403886c90282 0x28e417681ff0496)) (q (w 0x1c009800f11ce 0xc002800b03a2 0x6000801b006a 0x2c00080230c91) (w 0xf54000c035002e 0x1600084448007 0x22a2003c0010d89 0x2e000882705fe)))))))) (q (q (q (q (w 0x3e04380930011 0x66a009c00101dd 0x44d140178002 0x7600082a88037) (w 0x2bf200fc0010589 0x400640218002 0x8e0008282801b 0x942012c001021d)) (q (w 0x405b40278002 0xae00081d48053 0x52016c0010231 0x40e040158002) (w 0xce00080c88063 0x25201ac0010611 0x41a940378002 0x4e46a580088003))) (q (q (w 0x29a01cc165154e 0x3e274801f001e 0xd401580330045 0xd629880388047) (w 0x8c08f8803039a 0xac00083ab04de 0xe0c01480168047 0x242c1d583cd0066)) (q (w 0x340188037068e 0x53c06f8023104a 0x440418005002a 0x4400188a68023) (w 0x5e00380248023 0xd1c004801304dd 0xdc018814f003e 0x5c00fc00d0027)))) (q (q (q (w 0x644144017800a 0x21452d80088033 0xac01681d901a6 0xf4417588070286) (w 0x20a400083ab0032 0x2bac0a34001802a 0x2614582e103f6 0xf4c40382d3001d)) (q (w 0x244401089ab05f6 0x3c4034019802a 0xb4c17682eb121a 0x244400c83ad07a2) (w 0xbc004801505de 0x5c0008013120a 0x71401a4001800a 0x7c40f802b103e))) (q (q (w 0x600280011156 0x4004c0070a85 0x74000c01109f2 0x9c334818a801f) (w 0xf04005800d0366 0x14007800111ea 0x22000c01b000e 0x4001c50b0006)) (w 0x1600389028003 0xc0028d710001 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h78 h79 h91 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3905,(R u1 Z3 1),(R u1 Z3 1)⟩,Z899,Z1712,Z2678⟩,⟨⟨(R Z163 u36 36),Z4029,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1064 85),(R u37 Z1913 37),Z2904⟩,⟨⟨Z473,Z4130,Z473,Z473⟩,Z1218,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1496 u89 89) u125 125),(R u78 Z2374 78),Z3608⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z187 100),(R Z4048 u62 62),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u78 Z502 78),Z4149,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1234,(R (R Z2220 u105 105) u123 123),Z3378⟩,⟨(R u79 Z761 79),(R u78 Z1542 78),(R u79 Z2421 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u100 Z1859 100),Z2795⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u85 Z1157 85),Z2025,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z547,(R u91 Z1375 91),Z2268,Z3475⟩,⟨(R (R Z799 u14 14) u15 15),Z1606,Z2484,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z405,(R Z4100 u62 62),Z405,Z405⟩,Z1193,Z2052,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1431,(R (R Z2352 u14 14) u62 62),Z3524⟩,⟨(R u78 Z818 78),Z1650,Z2606,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,Z904,(R Z1735 u36 36),(R u100 Z2683 100)⟩,⟨⟨Z175,Z4035,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2908⟩,⟨⟨(R Z480 u14 14),Z4135,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1222,(R Z2165 u105 105),Z3322⟩,⟨(R u78 Z705 78),(R (R Z1524 u14 14) u62 62),(R u63 Z2385 63),Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z958 u27 27),(R u100 Z1800 100),Z2753⟩,⟨⟨(R u78 Z287 78),Z4069,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1128,(R u101 Z1986 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1288,(R u100 Z2254 100),Z3415⟩,⟨(R u79 Z768 79),Z1548,Z2437,Z3668⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1866 100),Z2804⟩,⟨⟨(R Z378 u136 136),Z4088,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1167 85),(R Z2033 u36 36),Z3198⟩,⟨(R u91 Z554 91),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u37 Z2278 37),Z3495⟩,⟨(R u79 (R u78 Z806 78) 79),Z1620,(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4013 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,(R u101 Z1894 101),Z2859⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,(R u100 Z2056 100),Z3304⟩,⟨Z607,Z1438,Z2356,Z3550⟩,⟨Z823,Z1654,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,Z923,(R u100 Z1753 100),(R u100 Z2690 100)⟩,⟨⟨Z179,Z4040,Z179,Z179⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨Z489,(R Z4139 u62 62),Z489,Z489⟩,Z1226,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u78 Z720 78),Z1530,(R u63 Z2394 63),Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z971 91),Z1817,(R Z2774 u62 62)⟩,⟨⟨(R u78 Z293 78),Z4073,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R Z4158 u62 62),(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2258 100),Z3427⟩,⟨(R u79 Z773 79),(R (R Z1574 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R u100 Z1870 100),Z2813⟩,⟨⟨Z395,Z4092,Z395,Z395⟩,(R u85 Z1171 85),(R u100 Z2044 100),(R u63 Z3225 63)⟩,⟨(R u91 Z558 91),(R u91 Z1423 91),(R u37 Z2290 37),Z3501⟩,⟨(R u79 Z810 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3757⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,(R u21 Z1048 21),(R u101 Z1901 101),Z2875⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u57 Z2074 57),Z3308⟩,⟨Z615,Z1447,(R u78 Z2365 78),Z3557⟩,⟨(R u21 (R u1 Z849 1) 21),Z1658,Z2627,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,Z1782,Z2695⟩,⟨⟨(R u100 Z183 100),Z4044,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1102 u150 150),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z497 78),Z4144,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1230,Z2201,Z3353⟩,⟨(R u79 Z754 79),(R u78 Z1538 78),(R u79 Z2412 79),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u100 Z1852 100),Z2790⟩,⟨⟨(R u79 Z334 79),(R Z4077 u62 62),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1143 21),Z2011,(R u122 Z3091 122)⟩,⟨⟨(R u79 Z543 79),(R Z4165 u62 62),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u122 Z1327 122),(R u100 Z2263 100),Z3445⟩,⟨Z794,(R u91 (R u79 Z1585 79) 91),Z2469,Z3701⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1028,(R u37 Z1876 37),(R u63 Z2824 63)⟩,⟨⟨Z401,Z4096,Z401,Z401⟩,Z1189,(R u100 Z2048 100),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z570,(R u91 Z1427 91),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨(R u78 Z814 78),Z1643,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨Z152,Z4025,Z152,Z152⟩,(R u21 Z1057 21),(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,Z1214,Z2117,(R Z3312 u127 127)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u21 Z1461 21),Z2369,Z3602⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,(R u1 Z5 1),(R u1 Z5 1)⟩,Z900,Z1729,(R u100 Z2679 100)⟩,⟨⟨(R Z164 u36 36),Z4030,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1065 85),(R u37 Z1914 37),Z2905⟩,⟨⟨Z474,(R Z4131 u62 62),Z474,Z474⟩,Z1219,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u78 Z654 78),Z1500,(R u78 Z2375 78),Z3610⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z247,Z4065,Z247,Z247⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u78 Z503 78),Z4150,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u57 Z1242 57),(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨(R u79 Z763 79),(R u78 Z1543 78),(R u79 Z2426 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1861 100),Z2796⟩,⟨⟨(R Z374 u136 136),Z4085,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1158 85),Z2026,(R u122 Z3195 122)⟩,⟨(R u91 Z548 91),(R u91 (R Z1388 u89 89) 91),(R u100 Z2269 100),Z3488⟩,⟨(R (R Z801 u14 14) u15 15),Z1608,Z2485,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u101 Z1889 101),(R Z2853 u127 127)⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,Z1194,Z2053,Z3301⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1432,(R (R Z2353 u14 14) u62 62),Z3525⟩,⟨(R u78 Z819 78),Z1651,Z2607,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3911,(R u1 Z10 1),(R u1 Z10 1)⟩,Z906,(R u100 Z1749 100),(R u100 Z2685 100)⟩,⟨⟨(R u100 Z176 100),Z4036,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1076,(R u101 Z1936 101),Z2909⟩,⟨⟨(R Z484 u14 14),Z4136,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1223,Z2170,Z3323⟩,⟨(R u78 Z706 78),(R (R Z1525 u14 14) u62 62),Z2387,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z962 u27 27),(R u100 Z1801 100),Z2765⟩,⟨⟨(R u78 Z288 78),Z4070,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1129,(R u101 Z1987 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,Z1293,Z2255,Z3420⟩,⟨(R u79 Z770 79),Z1553,Z2439,Z3670⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1867 100),Z2806⟩,⟨⟨(R Z379 u136 136),Z4089,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1168 85),(R Z2034 u36 36),(R u122 Z3201 122)⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2281 37),Z3496⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511,Z3753⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4014 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u101 Z1895 101),Z2862⟩,⟨⟨(R u1 Z420 1),Z4118,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2057,Z3305⟩,⟨Z612,Z1439,Z2358,Z3551⟩,⟨(R u21 (R u1 Z836 1) 21),Z1655,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u100 Z1754 100),Z2691⟩,⟨⟨(R u100 Z180 100),Z4041,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z491 78),Z4141,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1227,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u78 Z721 78),(R u78 Z1532 78),(R u63 Z2399 63),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3936,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u100 Z1846 100),(R Z2775 u62 62)⟩,⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u122 Z2998 122)⟩,⟨⟨(R u79 Z539 79),(R Z4159 u62 62),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2259,Z3428⟩,⟨(R u79 Z774 79),(R u91 Z1580 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1022,(R u37 Z1873 37),(R u63 Z2814 63)⟩,⟨⟨Z396,Z4093,Z396,Z396⟩,Z1182,Z2045,(R u63 Z3226 63)⟩,⟨Z565,(R u91 Z1424 91),(R Z2299 u173 173),Z3503⟩,⟨(R u79 Z811 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,Z3765⟩⟩,⟨⟨⟨Z146,Z4021,Z146,Z146⟩,(R u21 Z1049 21),(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),(R Z4122 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1203,(R u57 Z2076 57),Z3309⟩,⟨Z616,(R u21 Z1449 21),Z2366,Z3559⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,(R (R Z2641 u113 113) u123 123),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z933,Z1785,Z2700⟩,⟨⟨Z184,Z4045,Z184,Z184⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z498 78),Z4145,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1231,(R (R Z2217 u105 105) u123 123),Z3357⟩,⟨(R u79 Z757 79),Z1539,Z2413,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R u100 Z1853 100),Z2791⟩,⟨⟨(R u79 Z335 79),Z4081,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1144 21),Z2019,(R u122 Z3094 122)⟩,⟨(R u91 (R u79 Z544 79) 91),(R Z1335 u89 89),(R u100 Z2264 100),Z3449⟩,⟨Z795,(R u79 Z1587 79),Z2471,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4004,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,(R u37 Z1879 37),(R u63 Z2826 63)⟩,⟨⟨Z402,Z4097,Z402,Z402⟩,Z1190,(R u100 Z2049 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z576,(R u91 Z1428 91),Z2329,Z3519⟩,⟨(R u78 Z815 78),Z1646,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨Z153,Z4026,Z153,Z153⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2893⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,Z1215,Z2124,(R Z3313 u127 127)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1462 21),(R u78 Z2370 78),Z3603⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,Z901,Z1732,Z2680⟩,⟨⟨Z172,Z4031,Z172,Z172⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z2906⟩,⟨⟨Z475,Z4133,Z475,Z475⟩,Z1220,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u78 Z702 78),Z1501,Z2382,Z3611⟩⟩,⟨⟨⟨Z35,Z3929,Z35,Z35⟩,Z955,(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4066,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u78 Z504 78),Z4151,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u57 Z1245 57),Z2250,Z3412⟩,⟨(R u79 Z764 79),(R u78 Z1545 78),(R Z2429 u127 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1864 100),Z2799⟩,⟨⟨(R Z375 u136 136),Z4086,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1159 85),Z2027,(R u122 Z3196 122)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2272,Z3491⟩,⟨(R u79 (R u78 Z804 78) 79),Z1609,Z2486,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u101 Z1890 101),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,(R u100 Z2054 100),Z3302⟩,⟨Z599,Z1434,(R (R Z2354 u14 14) u62 62),Z3545⟩,⟨Z821,Z1652,Z2610,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3912,(R u1 Z11 1),(R u1 Z11 1)⟩,Z908,(R u100 Z1750 100),(R u100 Z2687 100)⟩,⟨⟨(R u100 Z177 100),Z4037,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z2910⟩,⟨⟨(R u78 Z486 78),Z4137,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1224,Z2181,Z3325⟩,⟨(R u78 Z718 78),Z1527,(R u63 Z2388 63),Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3933,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z967 91),Z1808,Z2766⟩,⟨⟨(R u78 Z290 78),Z4071,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,Z1296,Z2256,Z3422⟩,⟨(R u79 Z771 79),(R u63 Z1557 63),Z2444,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3996,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1016,(R u100 Z1868 100),(R u63 Z2811 63)⟩,⟨⟨Z380,Z4090,Z380,Z380⟩,(R u85 Z1169 85),(R u100 Z2042 100),(R u122 Z3202 122)⟩,⟨(R u79 Z556 79),(R u91 Z1421 91),(R u37 Z2284 37),Z3498⟩,⟨(R u79 Z808 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1045 21),(R u101 Z1896 101),Z2863⟩,⟨⟨(R u1 Z421 1),Z4119,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,(R u57 Z2067 57),Z3306⟩,⟨Z613,Z1440,(R u78 Z2359 78),Z3553⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3916 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z1763,(R u100 Z2692 100)⟩,⟨⟨Z181,Z4042,Z181,Z181⟩,(R u21 Z1083 21),Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u78 Z492 78),Z4142,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1228,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u78 Z722 78),(R u78 Z1536 78),(R Z2404 u15 15),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3937,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z980 91),(R u100 Z1849 100),(R Z2777 u62 62)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4075,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3052⟩,⟨⟨(R u91 Z541 91),Z4162,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3430⟩,⟨(R u79 Z775 79),(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4000,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R u37 Z1874 37),(R u63 Z2815 63)⟩,⟨⟨Z399,Z4094,Z399,Z399⟩,Z1187,Z2046,(R u63 Z3227 63)⟩,⟨Z566,(R u91 Z1425 91),(R u101 Z2304 101),Z3505⟩,⟨(R u79 Z812 79),Z1637,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨Z147,Z4023,Z147,Z147⟩,(R u21 Z1050 21),Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1206,(R u57 Z2080 57),Z3310⟩,⟨Z617,(R u21 Z1452 21),Z2367,Z3560⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,Z934,(R Z1786 u36 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z185 100),Z4046,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z499,(R Z4146 u62 62),Z499,Z499⟩,Z1232,(R Z2218 u105 105),Z3359⟩,⟨(R u79 Z759 79),(R u78 Z1540 78),(R u79 Z2415 79),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R u100 Z1854 100),Z2793⟩,⟨⟨(R u79 Z343 79),Z4082,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1154 u151 151),Z2020,(R Z3103 u123 123)⟩,⟨(R u79 Z545 79),(R u91 Z1372 91),(R u100 Z2266 100),Z3472⟩,⟨Z796,(R u91 (R u79 Z1591 79) 91),Z2482,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1033,(R u37 Z1880 37),Z2829⟩,⟨⟨Z403,Z4098,Z403,Z403⟩,Z1191,(R u100 Z2050 100),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 Z1429 91),Z2330,Z3521⟩,⟨(R u78 Z816 78),Z1647,(R Z2590 u113 113),Z3816⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2894⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,Z1216,Z2126,(R Z3314 u127 127)⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1470 u157 157),(R u78 Z2371 78),Z3604⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u100 Z2676 100),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3909,(R u1 Z7 1),(R u1 Z7 1)⟩,Z903,(R Z1734 u36 36),(R u100 Z2681 100)⟩,⟨⟨(R u100 Z174 100),(R Z4032 u62 62),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2907⟩,⟨⟨Z479,Z4134,Z479,Z479⟩,Z1221,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u78 Z704 78),Z1511,Z2383,Z3612⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z957 u27 27),(R u100 Z1799 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u78 Z284 78),Z4068,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z509,(R Z4152 u62 62),Z509,Z509⟩,(R Z1256 u27 27),(R u100 Z2251 100),Z3413⟩,⟨(R u79 Z765 79),(R u78 Z1546 78),Z2435,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1865 100),Z2802⟩,⟨⟨(R Z376 u136 136),Z4087,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1166 85),Z2031,(R u122 Z3197 122)⟩,⟨(R u79 Z551 79),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2276,Z3493⟩,⟨(R u79 (R u78 Z805 78) 79),Z1614,Z2487,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u101 Z1892 101),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z415 1),Z4116,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1196,(R u100 Z2055 100),Z3303⟩,⟨Z605,Z1437,(R (R Z2355 u14 14) u62 62),Z3546⟩,⟨Z822,Z1653,Z2613,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,Z920,(R u100 Z1751 100),(R u100 Z2689 100)⟩,⟨⟨Z178,Z4039,Z178,Z178⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z2911⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,Z1225,Z2188,Z3326⟩,⟨(R u78 Z719 78),(R u78 Z1529 78),(R u63 Z2390 63),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3934,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z970 91),Z1811,Z2769⟩,⟨⟨(R u78 Z291 78),Z4072,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4157,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1305,(R u100 Z2257 100),Z3424⟩,⟨(R u79 Z772 79),(R u63 Z1562 63),Z2450,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3997,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u100 Z1869 100),Z2812⟩,⟨⟨Z382,Z4091,Z382,Z382⟩,(R u85 Z1170 85),(R u100 Z2043 100),(R Z3208 u125 125)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1422 91),(R u37 Z2287 37),Z3500⟩,⟨(R u79 Z809 79),(R (R Z1630 u64 64) u160 160),Z2548,Z3756⟩⟩,⟨⟨⟨Z139,Z4019,Z139,Z139⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2869⟩,⟨⟨(R Z429 u137 137),Z4120,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1201,(R u57 Z2070 57),Z3307⟩,⟨Z614,Z1446,(R u78 Z2362 78),Z3555⟩,⟨(R u21 (R u1 Z847 1) 21),Z1657,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,Z1765,(R u100 Z2693 100)⟩,⟨⟨(R u100 Z182 100),Z4043,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1085 21),Z1958,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z496 78),Z4143,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1229,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u78 Z723 78),Z1537,Z2409,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3938 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z982 91),(R u100 Z1850 100),(R Z2778 u62 62)⟩,⟨⟨(R u79 Z331 79),Z4076,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1142 21),Z2009,(R u122 Z3090 122)⟩,⟨⟨Z542,(R Z4163 u62 62),Z542,Z542⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2262,Z3443⟩,⟨Z777,(R u91 Z1584 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3697⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4001,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1024,(R u37 Z1875 37),(R u63 Z2823 63)⟩,⟨⟨Z400,Z4095,Z400,Z400⟩,Z1188,Z2047,(R u63 Z3231 63)⟩,⟨Z567,(R u91 Z1426 91),(R u101 Z2317 101),Z3506⟩,⟨(R u79 Z813 79),Z1639,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨Z149,Z4024,Z149,Z149⟩,(R u21 Z1052 21),(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4125,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1213,Z2086,(R Z3311 u127 127)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1458 21),(R u78 Z2368 78),Z3598⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R Z1787 u36 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4047,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z501,Z4148,Z501,Z501⟩,Z1233,(R (R Z2219 u105 105) u123 123),Z3372⟩,⟨(R u79 Z760 79),Z1541,(R u79 Z2417 79),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u100 Z1855 100),Z2794⟩,⟨⟨(R Z349 u69 69),Z4083,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1156 85),Z2021,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u91 Z546 91),(R u91 Z1373 91),(R u100 Z2267 100),Z3473⟩,⟨Z797,(R u91 (R u79 Z1596 79) 91),Z2483,Z3743⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4007,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1036,(R u37 Z1885 37),Z2838⟩,⟨⟨Z404,(R Z4099 u62 62),Z404,Z404⟩,Z1192,Z2051,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1430 91),Z2340,Z3522⟩,⟨(R u78 Z817 78),Z1649,Z2594,Z3817⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,(R u85 Z1061 85),(R u37 Z1911 37),Z2903⟩,⟨⟨Z469,Z4129,Z469,Z469⟩,Z1217,Z2135,(R Z3315 u127 127)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1475 85),(R u78 Z2373 78),Z3606⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),Z2677,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
