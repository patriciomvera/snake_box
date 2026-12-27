import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2690460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 15906250925) (lf 14027448519) (lf 139104127393965)) (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (lf 1466515) (lf 51682885648454) (lf 16980549813)) (node (lf 14563877015) (lf 139100906021045) (lf 139103053717709) (lf 1157563658807279808)) (node (lf 99517413531813) (lf 6912860231) (lf 9003056068993060733092) (lf 3211631))) (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 7583965261) (lf 1076488969238724782)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1564839) (lf 136904298930391) (lf 1024123)) (node (lf 14832279693) (lf 532543) (lf 6376054863) (lf 3178789)) (node (lf 127005338443943) (lf 4765294601) (lf 8781695141208057757862) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 26941055115281) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148088985) (lf 4501428942933745877018) (lf 563017030879117372)) (node (lf 6510092321) (lf 17248559295) (lf 141302345490649) (lf 3178813)) (node (lf 97318121824421) (lf 1695939) (lf 1117024664621465768) (lf 1597592))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (lf 132503030833321) (lf 51132995624981) (lf 2056439)) (node (lf 12147925125) (lf 9224227824150620029082) (lf 68725718556749) (lf 7449862207)) (node (lf 811043) (lf 5704884293) (lf 15504023779) (lf 3178833)) (node (lf 1925293) (lf 14832738501) (lf 68727060930605) (lf 12886237248)))) (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (lf 12684992653) (lf 14966972615) (lf 7584211047)) (node (node (lf 13758472325) (lf 123159530176596) (lf 13758472325) (lf 13758472325)) (lf 29140480991253) (lf 119311441748167) (lf 16712130791)) (node (lf 14563942553) (lf 139101174472877) (lf 9298167940976811344076) (lf 3195139)) (node (lf 125906229502117) (lf 6912794631) (lf 61029808136231) (lf 3342703))) (node (node (node (lf 2483101701) (lf 136350717116456) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 1107989973884518550) (lf 123709622493337) (lf 1007675)) (node (lf 990895282450497676) (lf 12953575599) (lf 123710025162959) (lf 3162407)) (node (lf 127005338427527) (lf 4698177544) (lf 132506789404901) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 62125695672337) (lf 5839151123) (lf 1007715)) (node (node (lf 1243022085866012676) (lf 136354877866086) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 4228358203) (lf 16846151899) (lf 139105067180253)) (node (lf 15100813465) (lf 17248559265) (lf 141302345474257) (lf 3350935)) (node (lf 11879653541) (lf 1925339) (lf 909419) (lf 15302066276))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030800529) (lf 46734747664404) (lf 2056403)) (node (lf 7822230218758660702340) (lf 68723570860085) (lf 123709890978005) (lf 7382745150)) (node (lf 1859747) (lf 6778560517) (lf 59380406698052) (lf 3277149)) (node (lf 1532067) (lf 15906480269) (lf 68726792233005) (lf 1597603)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 14966972559) (lf 7584210991)) (node (node (lf 113261375774854) (lf 15772319828) (lf 113261375774854) (lf 113261375774854)) (lf 29140413874196) (lf 8191327264458147414166) (lf 2023655)) (node (lf 1270064576834265106) (lf 16980091061) (lf 6510338139) (lf 3326211)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 60480052314150) (lf 10201726992))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 132506252353741) (lf 62129655382064)) (node (node (lf 3422740499) (lf 131956428636256) (lf 3422740499) (lf 3422740499)) (lf 2039989) (lf 1008925627905638552) (lf 1135045110511911098)) (node (lf 4228128791) (lf 35738356260897) (lf 53332690051153) (lf 3326247)) (node (lf 26940786663461) (lf 745551) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 14698586323) (lf 811059)) (node (node (lf 12147925139) (lf 16643981419) (lf 12147925139) (lf 12147925139)) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 141304224653501)) (node (lf 106113677861009) (lf 581699) (lf 8302034753247350751392) (lf 3227975)) (node (lf 368675) (lf 6241787981) (lf 1958123) (lf 16107372656))) (node (node (node (lf 2751602697) (lf 15436636262) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 9003002018649834406084) (lf 1728691)) (node (lf 10268893331) (lf 68723570810925) (lf 14832853205) (lf 141304224686305)) (node (lf 29139809902597) (lf 125908377247941) (lf 59380406452260) (lf 3228003)) (node (lf 3288703013) (lf 6376005711) (lf 139104396091621) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 7583965263) (lf 132507192058063)) (node (node (lf 88520417992841) (lf 123159664394326) (lf 88520417992841) (lf 88520417992841)) (lf 12148056213) (lf 9076798001593970114710) (lf 17249018073)) (node (lf 119859250946194) (lf 4362592315) (lf 6510338127) (lf 3178773)) (node (lf 56628003266567) (lf 127008023044231) (lf 127008828350631) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 35737416622097) (lf 1080987069898670284) (lf 132507057856721)) (node (node (lf 14161191059) (lf 15301697636) (lf 14161191059) (lf 14161191059)) (lf 1384601) (lf 6376104027) (lf 68726792364093)) (node (lf 423372451980984334) (lf 35738289143840) (lf 53332622934048) (lf 3309867)) (node (lf 26391030841380) (lf 1695949) (lf 136904835899561) (lf 11275534376))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 132503030849705) (lf 14698569875) (lf 2056437)) (node (node (lf 12147957909) (lf 136355548954736) (lf 12147957909) (lf 12147957909)) (lf 12819325083) (lf 68725718605909) (lf 9445872513899808129212)) (node (lf 1335331) (lf 1630403) (lf 9445746396616225063072) (lf 3244363)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 68727060930661) (lf 11275624488))) (node (node (node (lf 84122371432581) (lf 1925315) (lf 84122371432581) (lf 84122371432581)) (lf 1482931) (lf 9003002017000365523092) (lf 16712114389)) (node (lf 14429659287) (lf 11658900734477227950124) (lf 15101305045) (lf 141303956250817)) (node (lf 55528894275589) (lf 954875284410613892) (lf 130307497435301) (lf 3244397)) (node (lf 7315234853) (lf 5302181903) (lf 139104396091565) (lf 15302156388))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 12684992677) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 9731940485) (lf 16912449603) (lf 9731940485) (lf 9731940485)) (lf 1482805) (lf 51682885648406) (lf 16443547861)) (node (lf 10805780629) (lf 16980091067) (lf 14832804045) (lf 1157561459784024256)) (node (lf 125905692598437) (lf 5302181895) (lf 9003074083391570215076) (lf 3244399))) (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 7584096337) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564823) (lf 123709622509721) (lf 8389615707)) (node (lf 990879889287708812) (lf 516155) (lf 778327) (lf 3195173)) (node (lf 11342766215) (lf 5436399625) (lf 9076843046387410583718) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 12953395353) (lf 14967087323) (lf 68726725247036)) (node (lf 53330676293649) (lf 12953559217) (lf 123710025113761) (lf 3195197)) (node (lf 11879653543) (lf 1794255) (lf 1117024664621449384) (lf 14228324436))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 106114751766673) (lf 51132995510293) (lf 2023635)) (node (lf 14295408773) (lf 1548349) (lf 12839366271999406669900) (lf 8188182622)) (node (lf 1351843) (lf 6778626117) (lf 1876069) (lf 3211601)) (node (lf 1433763) (lf 15906480325) (lf 62129722466349) (lf 548899)))) (node (node (node (node (lf 548871) (lf 16644333688) (lf 548871) (lf 548871)) (lf 15906349229) (lf 16040714439) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661720085) (lf 122610110881991) (lf 16712130775)) (node (lf 14563877001) (lf 16980123837) (lf 1826911) (lf 3227907)) (node (lf 125906229436549) (lf 56630687948871) (lf 60480052543558) (lf 3252619))) (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 101553901350691461298487312) (lf 62129789829200)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 1581237) (lf 136903762026649) (lf 16980599003)) (node (lf 990895282853150860) (lf 105565935583406) (lf 123160269373646) (lf 3211559)) (node (lf 15503515783) (lf 5369282568) (lf 136904835916005) (lf 9664552976))) (node (node (node (lf 1543577607) (lf 116561118134336) (lf 1543577607) (lf 1543577607)) (lf 35737416572945) (lf 6107586579) (lf 1007699)) (node (node (lf 1243039678052057092) (lf 138553901154406) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 8254890043) (lf 14967070875) (lf 139105067180221)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 123709890896033) (lf 3227973)) (node (lf 15637815465) (lf 1053962173398220994) (lf 876643) (lf 15436284006))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 50583239688212) (lf 2056371)) (node (lf 1237015) (lf 35738221977645) (lf 139103322218715) (lf 141304224751857)) (node (lf 1351717) (lf 55531042086981) (lf 59380406698020) (lf 3342685)) (node (lf 1925307) (lf 8707854109071898083468) (lf 110016382146554406048989228) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 16040714383) (lf 7449927759)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 32988905898004) (lf 9076798002144061571222) (lf 2023639)) (node (lf 12550627475) (lf 16980091053) (lf 6510338135) (lf 3350935)) (node (lf 1368103) (lf 127008023109831) (lf 131407277777095) (lf 9663963152))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 123709085556881) (lf 141303419363565)) (node (node (lf 3025491222364862709779) (lf 136354475212896) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1581225) (lf 1117015867454570648) (lf 2072701)) (node (lf 6375612439) (lf 35738356162593) (lf 53332690051105) (lf 3162411)) (node (lf 22542605918217) (lf 745539) (lf 136904835915945) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 91882494582086001678942224) (lf 14295916691) (lf 679987)) (node (node (lf 14295408787) (lf 16644923512) (lf 14295408787) (lf 14295408787)) (lf 12819341499) (lf 1810525) (lf 9445872513900345131228)) (node (lf 123705863905425) (lf 680003) (lf 9445746397716005191840) (lf 3342663)) (node (lf 483373) (lf 7315529805) (lf 1925347) (lf 16644243576))) (node (node (node (lf 9740061023700435124228) (lf 876611) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3959857203) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (lf 118207768879251) (lf 11658630518499585720364) (lf 16980353243) (lf 141304224686273)) (node (lf 55528894308389) (lf 117111747289221) (lf 130307766132933) (lf 3309923)) (node (lf 4094042157) (lf 7449747535) (lf 132507057823949) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 114910844559501) (lf 125358687682646) (lf 114910844559501) (lf 114910844559501)) (lf 9002857884217955877012) (lf 123709622509781) (lf 16712016089)) (node (lf 12684894363) (lf 4362592315) (lf 794719) (lf 3227925)) (node (lf 10846892702916925472774) (lf 963883583311200390) (lf 131407143297191) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 62126769446959) (lf 1008921229322190992) (lf 141303419314353)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 2039977) (lf 6241869907) (lf 68727664902236)) (node (lf 1318945) (lf 292768064666468384) (lf 53332622835744) (lf 3326251)) (node (lf 22542538801160) (lf 1679555) (lf 136905372803241) (lf 12080840756))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 8043744303020015894674) (lf 2007267)) (node (node (lf 14295441557) (lf 138554572243056) (lf 14295441557) (lf 14295441557)) (lf 16845889723) (lf 53332555767885) (lf 9335178535360133824700)) (node (lf 303139) (lf 1728707) (lf 1859683) (lf 3260747)) (node (lf 1433773) (lf 14027432133) (lf 62129722662989) (lf 12080021539))) (node (node (node (lf 92918464454789) (lf 16107044931) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 9003002018649834291348) (lf 16712114357)) (node (lf 14429642899) (lf 12953559227) (lf 139103322218701) (lf 141303419248833)) (node (lf 88253503491431971867082756) (lf 1026932878448541828) (lf 9003074085041039229124) (lf 3260781)) (node (lf 7315365933) (lf 7449862223) (lf 139104127590605) (lf 15435874339))))) (node (node (node (node (node (lf 286725) (lf 1925283) (lf 286725) (lf 286725)) (lf 11611185293) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 11611021453) (lf 16913031292) (lf 11611021453) (lf 11611021453)) (lf 33538661834789) (lf 47834259308566) (lf 16443547829)) (node (lf 10268876937) (lf 139101174472885) (lf 16980353237) (lf 3162371)) (node (lf 125906229469349) (lf 6912925767) (lf 9003074085041038983332) (lf 3285391))) (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 6510223377) (lf 62129856946257)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2023615) (lf 136903762043033) (lf 8389615675)) (node (lf 990895282853200020) (lf 516143) (lf 778319) (lf 3309861)) (node (lf 15503532199) (lf 5436383241) (lf 9076870068535266164902) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 46732801122323) (lf 15772467302) (lf 46732801122323) (lf 46732801122323)) (lf 16711491737) (lf 16846135515) (lf 141304224768237)) (node (lf 10805780625) (lf 12953559201) (lf 123709890961617) (lf 3244349)) (node (lf 97318121824393) (lf 1925327) (lf 1925227) (lf 14362542166))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 132504104607917) (lf 50583239802948) (lf 2023603)) (node (lf 14295670933) (lf 35738222026805) (lf 12839492374438441861196) (lf 8188182590)) (node (lf 1368227) (lf 6778691653) (lf 59930162520101) (lf 3162451)) (node (lf 1532079) (lf 13758931085) (lf 68726792429645) (lf 1597475)))) (node (node (node (node (lf 286739) (lf 16912449571) (lf 286739) (lf 286739)) (lf 15906218125) (lf 13893165199) (lf 62129856897071)) (node (node (lf 96216999387271) (lf 126458065109076) (lf 96216999387271) (lf 96216999387271)) (lf 32988906012708) (lf 119311441649815) (lf 2040055)) (node (lf 7969714099905612644488) (lf 12685058221) (lf 53332690034775) (lf 3252619)) (node (lf 6641602578041397330052) (lf 47834057990151) (lf 60480052543526) (lf 3187075))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 132506252353743) (lf 62129789829168)) (node (node (lf 3422724115) (lf 15033262176) (lf 3422724115) (lf 3422724115)) (lf 1482921) (lf 136904298930329) (lf 16980598971)) (node (lf 4228128795) (lf 1581121) (lf 122610177982670) (lf 3227943)) (node (lf 8486285992611741450374) (lf 5369266184) (lf 128108608659625) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 117660629778496) (lf 2617319431) (lf 2617319431)) (lf 62126769446953) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 10268876947) (lf 16107044971) (lf 10268876947) (lf 10268876947)) (lf 4228341787) (lf 14698569883) (lf 141304224719085)) (node (lf 15100813457) (lf 1597507) (lf 141302345441441) (lf 3293509)) (node (lf 8560081976655523119240) (lf 1679437) (lf 1007723) (lf 1245291))) (node (node (node (lf 2751537159) (lf 15302418532) (lf 2751537159) (lf 2751537159)) (lf 7084346957107568115856) (lf 117112149942421) (lf 1859795)) (node (lf 5838659603) (lf 68723839311925) (lf 15101305051) (lf 141304224751841)) (node (lf 29140078370853) (lf 55531042021381) (lf 55531914428452) (lf 3318163)) (node (lf 1053944579064430754) (lf 1695823) (lf 110016824881924623630434348) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 1712209) (lf 7449927727)) (node (node (lf 44533509398543) (lf 136353669906516) (lf 44533509398543) (lf 44533509398543)) (lf 12685058213) (lf 9076770979996205891734) (lf 2039929)) (node (lf 14698111123) (lf 9298023808194401697964) (lf 6510338135) (lf 3211529)) (node (lf 56628003282983) (lf 118211393151111) (lf 131407277777063) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 35737416622121) (lf 132505178579089) (lf 132507192107217)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 1581209) (lf 1117015867454554264) (lf 68727732019293)) (node (lf 6375858209) (lf 35738221944865) (lf 53332555735073) (lf 3195179)) (node (lf 26940786663433) (lf 876635) (lf 136905372803301) (lf 1245219))) (node (node (node (lf 4765048839) (lf 12885778496) (lf 4765048839) (lf 4765048839)) (lf 91882494649641645491191824) (lf 14698602707) (lf 67076786634802)) (node (node (lf 117110136283283) (lf 16912449643) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 53332555817045) (lf 9445872513900345131196)) (node (lf 123708011454617) (lf 811075) (lf 9445746397716005126304) (lf 3162443)) (node (lf 876591) (lf 6241755205) (lf 2056427) (lf 16912679036))) (node (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 3557187603) (lf 9003002018649834406036) (lf 16980582645)) (node (lf 10268893319) (lf 11658900736126696767540) (lf 123709890928845) (lf 141304224555201)) (node (lf 55528088969221) (lf 125907840311429) (lf 130307766132901) (lf 3342691)) (node (lf 7315267629) (lf 6375989319) (lf 132507057823917) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 123156577386536) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 53331750412305) (lf 131407143362735)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 1466535) (lf 136903762043093) (lf 9445854497302812360920)) (node (lf 12684845197) (lf 4362592303) (lf 6376087639) (lf 3326229)) (node (lf 10847144907794593103878) (lf 1035941177349128326) (lf 9076870068535266394310) (lf 9664225296))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 62125695688721) (lf 1080978823360118928) (lf 9445818464107210014928)) (node (node (lf 14161207443) (lf 131956697071716) (lf 14161207443) (lf 14161207443)) (lf 2039961) (lf 8255152219) (lf 68727664902204)) (node (lf 4362346513) (lf 35738289045536) (lf 53332488618016) (lf 3178801)) (node (lf 26391030841352) (lf 1794253) (lf 1080992019110461608) (lf 12886147136))) (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 1744981) (lf 2007251)) (node (node (lf 117108257235077) (lf 138555109113976) (lf 117108257235077) (lf 117108257235077)) (lf 12550824091) (lf 68725987057749) (lf 9445872510601273245884)) (node (lf 319523) (lf 1859779) (lf 6913040483) (lf 3293515)) (node (lf 1417379) (lf 14832771277) (lf 62129722662957) (lf 12080930868))) (node (node (node (lf 92919001391241) (lf 16107724912) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 1761367) (lf 16980549861)) (node (lf 14429642887) (lf 139101174472891) (lf 15101305037) (lf 1157563659344281792)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 9003074085041039229092) (lf 3309933)) (node (lf 11879686309) (lf 7449731087) (lf 139104127590573) (lf 15436374118))))) (node (node (node (node (node (lf 548869) (lf 16107044899) (lf 548869) (lf 548869)) (lf 15906218149) (lf 14027448463) (lf 1957999)) (node (node (lf 13758505101) (lf 117661971955796) (lf 13758505101) (lf 13758505101)) (lf 33538661834773) (lf 51682885550102) (lf 16443416757)) (node (lf 14563877013) (lf 12953559213) (lf 16980353229) (lf 3187075)) (node (lf 125905424130181) (lf 5839052807) (lf 1892455) (lf 3309935))) (node (node (node (lf 1409359877) (lf 131952670539816) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 7583965201) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1368215) (lf 136904298930389) (lf 1007707)) (node (lf 990895282853200012) (lf 12953575611) (lf 123710025195735) (lf 3326245)) (node (lf 15503581351) (lf 5369282628) (lf 9076870067985174806694) (lf 125353990062096))) (node (node (node (lf 7231862348606289805445) (lf 12885450816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446957) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 46732801122309) (lf 131956831289446) (lf 46732801122309) (lf 46732801122309)) (lf 1116998272785121432) (lf 14967070931) (lf 141304224768189)) (node (lf 12953329817) (lf 17248559281) (lf 141302345474265) (lf 3326269)) (node (lf 128104984289447) (lf 1794243) (lf 893035) (lf 15033630816))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 50583239802900) (lf 2056419)) (node (lf 117110136283269) (lf 68723839311931) (lf 12839492372788973043788) (lf 8188051518)) (node (lf 1466531) (lf 5704818693) (lf 59930162274341) (lf 3178845)) (node (lf 1925295) (lf 15906611405) (lf 68726792429613) (lf 1335363)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912769148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 16040845519) (lf 7584211023)) (node (node (lf 113811198713999) (lf 14227955796) (lf 113811198713999) (lf 113811198713999)) (lf 32988906012692) (lf 9076798002144061571270) (lf 16577781975)) (node (lf 1269787) (lf 139100905971885) (lf 6510338139) (lf 3293443)) (node (lf 8412526040113757855906) (lf 56630687883271) (lf 56631426072614) (lf 3219847))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 16040452239) (lf 123709085573265) (lf 62129789599792)) (node (node (lf 5570207763) (lf 15772418144) (lf 5570207763) (lf 5570207763)) (lf 1482905) (lf 1117015867454570708) (lf 16846119099)) (node (lf 6375612443) (lf 35738356260913) (lf 1843297) (lf 3309863)) (node (lf 1384489) (lf 630851) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 123158187999296) (lf 4764803079) (lf 4764803079)) (lf 62125695639569) (lf 14430150867) (lf 811091)) (node (node (lf 117108257235091) (lf 16108052592) (lf 117108257235091) (lf 117108257235091)) (lf 8254906427) (lf 16846119067) (lf 141304224719037)) (node (lf 15101075617) (lf 565315) (lf 9445746397716005191888) (lf 3211591)) (node (lf 385069) (lf 5436448837) (lf 1941739) (lf 1925272))) (node (node (node (lf 2751537157) (lf 15435874371) (lf 2751537157) (lf 2751537157)) (lf 8855301943827497320616) (lf 121510599237829) (lf 1859763)) (node (lf 5838659591) (lf 68723839311917) (lf 139103053766869) (lf 141304224751809)) (node (lf 55528357437477) (lf 97926681115943859833552900) (lf 486444291670442020) (lf 3162467)) (node (lf 1417261) (lf 5436465223) (lf 110016824868412175078228012) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 6510223439) (lf 110620845065368920025317422)) (node (node (lf 44533509398537) (lf 138552693194836) (lf 44533509398537) (lf 44533509398537)) (lf 12685058197) (lf 9076798002144061472918) (lf 16712130777)) (node (lf 14698373275) (lf 1564735) (lf 6510338127) (lf 3293449)) (node (lf 56627600613383) (lf 127007486173319) (lf 128108608413863) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 132506252353681) (lf 141303419363537)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 2040001) (lf 1794139) (lf 68727732019261)) (node (lf 4228079639) (lf 35738289143856) (lf 53332622934096) (lf 3244331)) (node (lf 26940786647049) (lf 12175328519692063703106) (lf 132506789388457) (lf 1335448))) (node (node (node (lf 9597689991) (lf 15772155968) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 14430134419) (lf 2023669)) (node (node (lf 10268876933) (lf 16913358972) (lf 10268876933) (lf 10268876933)) (lf 16845873339) (lf 68725987057755) (lf 9445872513900345000124)) (node (lf 123708011454609) (lf 1614019) (lf 9445746397715736690848) (lf 3195211)) (node (lf 483363) (lf 7315497029) (lf 1941613) (lf 11274616867))) (node (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 3959840787) (lf 9002984002601856041108) (lf 16712114405)) (node (lf 118207768879239) (lf 11658900736126696767532) (lf 139103322218709) (lf 141303956250849)) (node (lf 55528894341157) (lf 125908377182341) (lf 128108474179749) (lf 3178861)) (node (lf 4094009381) (lf 7449731143) (lf 139104396091597) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 6510223437) (lf 1080995317913600174)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466519) (lf 119311441764505) (lf 2056315)) (node (lf 12684894357) (lf 4362592303) (lf 778331) (lf 3277083)) (node (lf 96218610196615) (lf 5436399685) (lf 9076870068535266394278) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 35737416605737) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 12953493657) (lf 6376087635) (lf 68727664771132)) (node (lf 6509830161) (lf 35738154827808) (lf 141302345490653) (lf 3326257)) (node (lf 26391030824968) (lf 1925325) (lf 1117020816129425576) (lf 1245251))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 51132995625029) (lf 2007219)) (node (lf 117110136316053) (lf 16845856923) (lf 68725987057741) (lf 8255299647)) (node (lf 417827) (lf 1613893) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 1532077) (lf 15906513101) (lf 68727060930637) (lf 12885426211))) (node (node (node (lf 756683911430455428) (lf 16643981379) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532083) (lf 47834326425623) (lf 16980549845)) (node (lf 10805780631) (lf 12685107381) (lf 16980386013) (lf 1157563659344150720)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 8707908163813707907236) (lf 3342701)) (node (lf 12685025453) (lf 4058707078566841466894) (lf 130307497500845) (lf 876579))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b6a46fc3850901 0x1a8437348e18a0a 0x2396220848291c7 0x239e35d864b08c9) (w 0x1b9a474c3650ae1 0xf9404548eb8c96 0x1b7432c86d891db 0x15fc32d85848db3)) (q (w 0x1994337859e8aff 0x1b7630486e48b0b 0x11d42f8804306f5 0x19fc35586d308e2) (w 0xb5408c48ef88a2 0x120a478c1230256 0x34c01148f38ca6 0x23d623884750086))) (q (q (w 0x11ce23d865d08e5 0x1b4c23dc66908e9 0x110423348f78cfe 0x23ee35086be91f3) (w 0x12462488663092d 0x210442285f11071 0x225c2f8888a892f 0x1bb442748fd9126)) (q (w 0x198436948ff8dde 0x240e2ae858a9203 0x1d5a482c0df08e9 0x1e143bd49078f1e) (w 0x242633a869c8ef7 0x15b2485c6790d39 0x17c42bd490d8c9e 0xad415c8812921f)))) (q (q (q (w 0x244e15987bc9223 0x245e48889158f72 0x1b8a48cc6a10dc5 0x2476240891b8c96) (w 0x1b9248fc44108d1 0x1a1c48249218d42 0x61445d81ec920b 0x1b620c0c1630302)) (q (w 0x19fc44a49238be2 0x19fc41949258cea 0x1db43ae49278d02 0x24a60ec83b70e72) (w 0xfe61fc83fd1239 0xff634083050dad 0x1cea48ec2e30dad 0x43239dc1d90e26))) (q (q (w 0x113c23a492b81b6 0x24be328856c925b 0x24c618886810dad 0x14ea499c6ad03d9) (w 0x36c41949358a26 0x1824374493781b2 0x141433f84749273 0xabc15c88109277)) (q (w 0x24fe0fe81ec927b 0x220640588810045 0x1b624a0c65d0dad 0x251628389438bee) (w 0x20b22d2c6910b49 0x213a4a3c83702aa 0x1b624a4c149028e 0x524086494b8bae))))) (q (q (q (q (w 0x253e35386e6929b 0x1b9a4a8c5f10c79 0x1aac26849538c9a 0x255e27983ca92ab) (w 0x7624acc65308d1 0x197c36947398e72 0x116408a84d092b7 0x257e0b9829292bb)) (q (w 0x1eea4b0c6a10d79 0x1f0a4b1c2bd0562 0x5cc1464965857a 0x25a6357867292cf) (w 0x14e24b5c5130901 0x25be289896d8282 0xadc3de82ed0d7d 0x23d426985050faa))) (q (q (w 0x5941ac86690d3e 0x23d63dd867900ce 0x241e1db89070f01 0x25ac3e249718c2e) (w 0xa74339843f089e 0x23d4344859906fa 0x6943dc48f58cf2 0x23d4141896292e7)) (q (w 0x25d6190833c91eb 0x25e611989778282 0x9344bb497b8c8a 0x25ec4bfc7d112fb) (w 0x1ef24bdc2bb0f72 0x1a644bd8981856e 0x25ee03887908d33 0x1cdc4c1c78b0e15)))) (q (q (q (w 0x81c3024985801e 0x7b24c3c57b0b02 0x238a4c4c301061e 0x260c3ac498b8642) (w 0x1a624c1c3b7001e 0x12741ac839b0802 0x165c033859b11ea 0x23d626f85368d33)) (q (w 0x11924c6c377130d 0x11044b5498f86ca 0x264634c837d0f86 0x1bbc3de897d12e5) (w 0xcea4b9c6eb0fa2 0x14ea19dc6db05c6 0xc4c0f649938a36 0x141c4ab43038606))) (q (q (w 0x89e113809092af 0x1b9a4cac1730ad9 0x1c424cbc3210a36 0x9f406047118e26) (w 0x266632785688e27 0xbb44b1499b88ca 0x267e13f8672933b 0x1afa4d0c4550d5e)) (q (w 0x1a643e184dd133a 0x1f5435086f90f7a 0x146c29b46f992e6 0x108c3ea84dd1347) (w 0x1a643e186f90fa2 0xbb447d46f992e6 0x269634f86e692e7 0x262a4d3c1730371)))))) (q (q (q (q (q (w 0x1a8435d49a98a16 0x26b635586729357 0x1ab41e5860103d9 0xc0c36c86d70d56) (w 0x1f3c17687d512ae 0x255e0b985708c03 0xcfa4d7c4230a75 0x137435d49b1849a)) (q (w 0x175c1e586ab0faa 0x1f3c322863f07be 0x8cc19f46458d3e 0x166c4d887d10c8a) (w 0x6943dc86990f86 0x69c15b87bd0c02 0xd640b2839312c6 0x1a74244829d0ce6))) (q (q (w 0x1f142cb86890df2 0x1ef40a085991322 0x25cc4c04599856e 0x1f5433d87bb09ba) (w 0x1a643e185990cea 0x180633b869c8b33 0x191633c849d0d39 0x6f233dc2ed067d)) (q (w 0x178435e4699849a 0x10a6214853a8df3 0x1c2e386870b001d 0x11aa386c6770af5) (w 0x194c233499186ca 0x87c1a549b38522 0xd941d4421f844a 0x26d628d8538844b)))) (q (q (q (w 0x20e24b4c45512d1 0x1cec3c449b786ca 0x26ee1eb86ba9373 0xeaa4dec1a103d9) (w 0x26140ec49bf8846 0x270615b882c930b 0x7624e1c423074d 0x19242b447378e6e)) (q (w 0x1d663ac83b6938b 0x271e18682ff03d9 0x11944e4c64b0d7d 0x27361b283a69397) (w 0x24c44e7c66b0535 0x274e14e867293a3 0xa424eac24d134d 0x134c09549d792b2))) (q (q (w 0x276e041812a93b3 0x11924eec5fd0af9 0x1c1400749df89b6 0x3ac24347058e0e) (w 0x278615b884c8e0f 0xb824f1c35f08c9 0xd641cd49e584fe 0x185c18d89b88737)) (q (w 0x26e637186e7043a 0x16024f3c513135d 0x176435d49e986ee 0x27b604280a293d7) (w 0xa3c4f7c64d0d7d 0x27ce1bb847293e3 0x238a4fac3210671 0x144c40d49f78a36))))) (q (q (q (q (w 0x114c140867293f3 0x1b0635086c093f7 0x16624fec1130655 0x141423a4599857a) (w 0x2806227849293ff 0xb7616f82dd0ce5 0xb7e2f082f10d79 0x7b216ac2d50629)) (q (w 0x1b8a17dc2fb060e 0xf8c2be43078c22 0xd7c2394a038b02 0x281e2008550940b) (w 0x148c504c3210dcd 0x2836328856a9417 0x18243714a0f8522 0x16ac2b085a29423))) (q (q (w 0x14a42474a138d12 0x1154293848e942b 0x3ec22b8494942f 0x192435d4a198d26) (w 0x160a50ec5691437 0x102c30f4a1f86be 0x288e102812a9443 0x289630986151251)) (q (w 0x153a513c64f0b1d 0x15842cf4a2989a6 0x28b6304858a9457 0x1552517c6090c59) (w 0x19242c5415782ae 0x28ce1cf84649463 0x28d621685290aad 0x28de21884fd0ab1)))) (q (q (q (w 0x28e629384ed0aa5 0x169a51dc5d90d79 0x28fe3038a3d86fa 0x1c4520c4270759) (w 0x29161c284869487 0x1b5a523c37d0b1d 0x126c5004a4989fe 0x29361af856c9497)) (q (w 0x1b52527c6070b39 0x1b5446b4a518be2 0x224c304888c94a7 0x295e304858c94ab) (w 0x168a49fc221127d 0x37c23b4a5980ba 0x29762d385c094b7 0x296a52fc52311c9))) (q (q (w 0x156252dc687089e 0x1c440074a6187be 0x16a434785a28e23 0x1c41d64a638ac2) (w 0x3e452f88a094cb 0x18243174a5f81d6 0x15742c64a67884e 0x29ae0a9879a94d3)) (q (w 0x29b6126824b0f5d 0x18c2537c2d70ce5 0x15742c74a71884e 0x1b6a53ac38514e7) (w 0x29e62eb8a778d3e 0x19ca53dc6a11415 0x109c3c840b98172 0x29fe27b847494fb))))))) (q (q (q (q (q (q (w 0xbf618482fd03d9 0x1672527c37d149d 0x15cc3694a818ac2 0x2a1633385829507) (w 0x238a543c3651181 0x8140c84a898a46 0xfc4764a8b807a 0x89e02f822691db)) (q (w 0x1ac2545c1631515 0x174431046b18baa 0xe761ac839c8c43 0xde222dc35b08b5) (w 0xd5c1bd437986ae 0x6b60b281ac86f7 0x180a30fc5d10c3d 0x173c30246038b9e))) (q (q (w 0x6460b181908c0b 0x63a0c6c1630319 0x1a2c322418f82c6 0x296e24f8a5a8c8b) (w 0x288249fc163127d 0x171c2f74a218ba2 0x17b62e385ec8bdf 0x66a2f5c5c70bd5)) (q (w 0x5740ce419b82ba 0x11361a9844c833b 0xe421b7c34f06dd 0x56c0bd439186a2) (w 0x185e2e4861682f7 0x5f22afc5cb0abd 0x56c0bf417d82b6 0x277633e89dc82ff)))) (q (q (q (w 0x23ba4f4c68313d1 0x14841fc48ef878e 0x2636341898c87f3 0x3a512c5c91449) (w 0x1c24007470f8e1e 0x1c2639981d8801f 0xeda0ecc73503b1 0x1d5c1db47338eaa)) (q (w 0x1d563ad83b68e6b 0xeda3abc75d076d 0x1d9422643b78ebe 0x1d6e3b8855e889b) (w 0x157a3aec7750abd 0x1dbc2af475f8ee6 0x1ca63c687288abf 0x1cca384c78d0e11))) (q (q (w 0x1e3422647338f1a 0x157e3c6855e889b 0x1d0a391c78f0e45 0x1e3c00747438f1e) (w 0x7663c781d8801f 0x1c6a39ac78f0e69 0x1e2c396471b8f16 0x1d2e3c5874a8e5b)) (q (w 0x1d6a3a8c78b0ea1 0x1e143aa475b8f16 0x1c5e3b687168eab 0x1c3a3a6c76d0e99) (w 0x1db43ab470f8eda 0x1c9e3a487268eaf 0x1c72398c7490e61 0x1d243a3471d8e92))))) (q (q (q (q (w 0x1cfe3a4873e8e8f 0x8a3a4c8790045 0xd6c01143c18782 0xd5e1ab802286b7) (w 0x8a3b2c7e50045 0xd34011476d90ee 0xd661ac8022869b 0x8a1aec35d0045)) (q (w 0xf1c01143bb8776 0x1dbe40b8022878f 0x8a3b8c86d0045 0x2124011477390c2) (w 0x1e1644280228eeb 0x8a3c5c87d0045 0x21c4011478d90ca 0x1f063e080228f1f))) (q (q (w 0x8a3f2c8690045 0x1e7c01148179062 0x8601083ca8047 0xf2a3cfc7e90795) (w 0x741e54017802e 0xf2e402879e803b 0x1d923a4c8050e91 0x200c3b6476582b2)) (q (w 0xd363f3834c8edb 0x1d721aec16906b9 0x5843af475d82c2 0x157e0b0855e8ebf) (w 0x1dba3adc1610eb5 0x1fe43b8476f8fb2 0x1dce3f687728ee3 0x1e123bac7e10ee9)))) (q (q (q (w 0x20243c54785901e 0x1e363f8878c8f17 0x1f023c7c7fd0f1d 0x1fd43f2479f8f6e) (w 0x1f963ee88168f83 0x23ba011c7950045 0x19441484795877a 0x1ff60b98a0e8fd3)) (q (w 0x5cc401c92f0519 0x9d413989849013 0xa4c1478171102f 0x7401088809063) (w 0xd5a424c8d3002e 0x2202430c0f501e2 0xa32432c0f501e2 0x1a442d14869941a))) (q (q (w 0x18f2438c1a510db 0x1b5a43bc5f30862 0x19a443cc6030416 0x19fc23a847307c6) (w 0x1dba43ec4f711ee 0x20ea442c0cf01ba 0xe1c38548ef870a 0x283624184870892)) (q (w 0x283e42086091075 0x1f9243cc8790da5 0x167a546c0f501e2 0x134c29c4a8f834a) (w 0x2a4e1af84789523 0x2a5651d864d12cd 0x2a2c0954a9785c6 0x286e50d856a9533)))))) (q (q (q (q (q (w 0x260e22284431305 0x180a54dc4230759 0x25641474a9d840e 0x1b5c1008932953f) (w 0x65c4c249338db2 0x181c3164985832a 0x2a8e12689749543 0x7b2552c32d0e05)) (q (w 0x253a131c26304b6 0x19a424a4aa78a1e 0x2aae28885389553 0xbe2556c69f0dad) (w 0x18b217cc7090e82 0x6e2557c5c70b92 0xeda558c15d02b6 0x1df42f74ab389aa))) (q (q (w 0x110c2334ab58eae 0x2ae626a8464956f 0x252a555c4d51555 0x1ab436b4abb89a6) (w 0x1ccc3b384e6957b 0x1a7c28586e6957f 0x39423a4ac18926 0x28b2561c6810a0a)) (q (w 0x843ba4ac58aba 0x1b8a563c017003a 0x2b2e3158ac994f2 0x1b9a566c5d70c55) (w 0x1aa428d8acf8646 0x171c2e4862a95a3 0x5842b587f695a7 0x13744d54ad582b6)))) (q (q (q (w 0x173435e88d495af 0x1a8451d4ad98b8e 0x2b5e2ec8ad695b7 0x1c24179c74105e5) (w 0x1b0c35d85cd0596 0x2b7613c829a8d87 0x2b7e1f2803f06f5 0x3940958ae188f2)) (q (w 0xc7419e4ae38d0e 0x2b9e35286be95cb 0x2a2c14d867115c5 0x17644d54ae38256) (w 0x85410b86e495d3 0xd4c1a7846495d7 0x85410b86e895db 0x17b2578c25515df))) (q (q (w 0x2bce2e387330eee 0x95612a87090e79 0x1d8257ac02f0ae1 0x7d42f64af78e66) (w 0x2bee2e5856a95f3 0x2bf60ae815b0375 0x287257fc2e715cd 0x163a50ec5e5079e)) (q (w 0x15742b54b0180a6 0xfd41fd858a9607 0x1460288b00960b 0x2bd2580c55d0ad1) (w 0x262414d4af582ea 0xf642b849898d02 0x1bcc4234b0787aa 0x1132584c88310f6))))) (q (q (q (q (w 0x113623084bb015e 0x1b5a25dc31115b9 0x1cec3bf4b0b8cd6 0x1b8a57cc5c715f2) (w 0x1b9a586c5cd0b92 0x15a2587c31b0d52 0x1a044e84b1187b2 0x2c4e227847893a3)) (q (w 0x1b8a58ac5d70da5 0x2c5e28b853b07e6 0xce257dc5c715f5 0x159432a4b198636) (w 0x271435e4b1b8d6a 0x2c7e20b83aa963b 0x15c2590c04506ad 0xb9c58c4b238d72))) (q (q (w 0x2c9623086549633 0x1dc2593c02d0375 0x2ca600b8021003a 0x11e2595c1ab0551) (w 0x2a6456e4b2d81ca 0x2cbe18b86e69533 0x1242590c1631641 0x215c5634b318a16)) (q (w 0xf3c1e9899a958f 0x2cc61be8b309667 0x1b9a3c1c7830c2d 0x1aa43724b358a2e) (w 0x3ac0c982a8966f 0xf3c1e988e69673 0x1d5c3be85ea9677 0x185a59fc1fb167b)))) (q (q (q (w 0x8fc39c4b418f12 0x39425d4b43846a 0x186c0d3859e8977 0x5c00e878c968b) (w 0x24a25a3c8a10042 0x110c2324b49961e 0x2d3635686da9697 0x1b8a5a7c3210dd1)) (q (w 0xdf42484b518c0e 0x2d561dc852a96a7 0x12625abc6ad0da9 0x143c3ab4a47948e) (w 0x143c3ac4b598a2e 0x110c55c4b5b8a2e 0x113c24e84749573 0x2d7e200843896bb))) (q (q (w 0x996132825d03d9 0x168a5b0c37d0931 0xd625b1c4990cda 0x1a8c35d4b6581aa) (w 0x2da6188829a96cf 0x2dae190851b0dd1 0x18b25b6c6a10db9 0x2dbe2b58a690362)) (q (w 0x4aa5b8c45706b5 0x18245b74b73810e 0xfd429d4b6f8aba 0x1c9c0bd4b75874e) (w 0x2dd620b8b7496ef 0xa6a11cc23915c9 0x17942b44ae581ca 0x2bb442f4b7986c6)))))))) (q (q (q (q (q (q (q (w 0x2df61f1837a96f7 0x162a5bfcb050a75 0x2dfc5c0c3f307de 0xd441a783a696ff) (w 0x2e1628c853a9707 0x1af25c3c1f902f5 0x2ec08c4b8985da 0x2f605e845a8177)) (q (w 0x2e2e38487770bd5 0x18aa5c6c4250a75 0x4840504b8f8c12 0x2e462ec862c8243) (w 0x1b4a5c9c6f10c79 0x13dc2394b958de2 0x2e662f886d2972f 0xe725cdc57310f1))) (q (q (w 0x16c52c4b9d80ba 0x2e7e2eb856894b3 0xe725d0c0f90925 0x2e962498ba38812) (w 0x2e9e30583810b15 0x2ea6190851b1271 0xfdc30886a91251 0x2eae24086e90dce)) (q (w 0x15f2513ca2711bd 0x167a5d6c5f50312 0x24d22ccc59d0b32 0x15842be49358282) (w 0x16ac2b0870c975f 0x2ece22784949763 0x284a5dac0d10edd 0x15842cc4bb78356)))) (q (q (q (w 0x1b8a5dcc6890b56 0xfe41ff4bbb8c1e 0xffe307837f07f3 0x1b62496c49b1259) (w 0x3f45d94bbd89ee 0x26664cc8468977f 0x119a5dac0e11769 0x248225fc4b9097e)) (q (w 0x19ca5e0c607062e 0x2f1633b8bc38ac2 0x19525e3c2ed1529 0x10c23a4bc98d42) (w 0x2f3633c8bcb88e2 0x2bb25e7c5610739 0xd441d44aed89ba 0x5242a94bd1869e))) (q (q (w 0x2f564b5886297a7 0x2f225ebc13f0851 0x24125e4c35506a6 0xd444e149058952) (w 0x5342a84bd9869e 0x1bc421b855497b7 0xd4c1a8896a97bb 0x2f8628588e297bf)) (q (w 0x23c2503c529140d 0x1ac1d440898112 0x2f96061846897c7 0x2f8a5f3c13d12e9) (w 0xe9a5f1c34f06a2 0x5c1a64be9882a 0x12525f5c42d0042 0xd3c4ca4bed8d1e))))) (q (q (q (q (w 0x2f544334bef86aa 0xd445eac4a9093e 0xc2c36c4bf186a6 0x2fae2188bea97e7) (w 0x23825fac57908f1 0x19fc53f48e18cfe 0x4ac019810c97ef 0x10bc2ab4bf981ae)) (q (w 0x124c204849497f7 0x1a2c24e849297fb 0x3006376852a97ff 0x102624a84090a55) (w 0x29fa601c6890d39 0x11da602c675094e 0xcf2603c47507c2 0x21d45f54c098496))) (q (q (w 0x1a242d7869c97d7 0x300e2d58c029817 0x303624780650925 0x30321cac3950921) (w 0x303e345844f093a 0x1a2c25086f70d39 0x304e2f8857c9823 0x125260ac3790b01)) (q (w 0xd445164c1780c6 0xa542be4a2d86aa 0x306e34f86549833 0x2e5c33185730d39) (w 0x17dc1bd4c1d91ee 0x36c4ff4c1f8be2 0x113c24f89ff8cfe 0xd4c5f2810c9843)))) (q (q (q (w 0x19a44a04be5869e 0x308e20a85369283 0x1b5a5ccc67d1731 0x298436c4c258cd2) (w 0x10b400e8bea94c3 0x1b4c2ac86ab0862 0x2fae43a86f10be2 0x11d2613c1490ab1)) (q (w 0x17c45ab4c2988a6 0x14a407b839496af 0x30ae2b08580872b 0x29424aac52712a9) (w 0x30341ac4a518cfa 0x11c433486d2985b 0x30be33f83db07be 0x18ba37cc2ef0df1))) (q (q (w 0x1812618c251084e 0x33c1a64c338416 0x30de126862e986b 0x30d261cc2ed0519) (w 0x36c5ae4c3581ba 0x21c0534c3b8cf2 0xc444914435886a 0x1c6e38d8744987b)) (q (w 0x219a61fc50508e1 0xef45aa4c4195da 0x310e18b82a896ab 0x220a622c4550925) (w 0x2f6443d85f115da 0x10940a2879c988f 0x2f941a78351074e 0x1a0c06d84769893)))))) (q (q (q (q (q (w 0x14544334c4b889e 0x1202627c149189b 0x12144314c518a46 0xd4c1a880eb01f2) (w 0x5245f18be498a7 0x2f440358c4897cb 0x1b6c2eb86309893 0x2f94624886698ab)) (q (w 0x2f94625885e97cb 0x24ac0a98c4c97cb 0x1ac038879d0902 0x20541a9835117a2) (w 0x24ae5f288630572 0x30c6278be30219 0x24ac42f84690902 0xd4c1a88be510c6))) (q (q (w 0x404495cc53069e 0x243e33e890e8203 0x218c24f8c4710bd 0x218a5f1c92b17be) (w 0x311e2518be598a2 0xd445f18c4b90ce 0x15842bd892b06a6 0x24ac2518c4097c7)) (q (w 0x19f4441868310be 0xd4c1a88be517c6 0xd445ec8c4a97c7 0x16a45ecc87b06a6) (w 0x248a5f1c92b17c6 0x220c4338c418de2 0xcf417182ed0a6a 0xaa2625c4d3066e)))) (q (q (q (w 0x218c1388c4d8d26 0x1b8436f84810caa 0xd541a98351062e 0x312c157882e8dbf) (w 0x1cc38b872e9897 0x1c0da80970336 0xad442340078016 0x86c36f80071896)) (q (w 0x163c2c58b830326 0xd541a88bd116f6 0x1e516887b08ba 0xd440038bd510bd) (w 0x404495800786a6 0x195204bcbe310de 0x2fbc40a41018512 0x1b7e15782b9105e))) (q (q (w 0x25e04b871790d6 0x11c2495c4c30a55 0x28025bdc4f70cfe 0x29ec4314a018d26) (w 0xc5c5954bd58d26 0x9c42c7833710de 0xa4c14781b3036e 0xd541a880c3186a)) (q (w 0x2f44157882f05da 0xad442382b9102a 0x5140358bd5021a 0x20545e880710f3a) (w 0x2fc415a88470572 0xd446108be49657 0x2cae595888306a6 0x2cac43083770e2d))))) (q (q (q (q (w 0x23c238bc0970fce 0x1f9e01f80430026 0x134c1a88c4717d5 0xd4c1a7814908ca) (w 0x21ac33e871710be 0xb3c19b4b2b8dbe 0xa2c3848655059f 0x6740dc816d0512)) (q (w 0xd5400588730fc6 0xae440a82b5108e 0xabc417834f08d2 0x1ca41a9871710be) (w 0x18442f7862c8e53 0xebc5168729039e 0xae440a824d0dbe 0x2cac43d82b5108e))) (q (q (w 0x13943b387690ef6 0x11941d983af1106 0x217c1a9834f10ce 0x1cb40ce43b38e2e) (w 0x1be439b81b90e53 0xc7c18d8a2d0512 0x93419b8bc90d42 0x205400588730fc6)) (q (w 0x217c1a784690572 0xecc17683530e2e 0xad442382af105e 0xad419088468017) (w 0x8d411f8b8a8ef7 0x9cc35e877b066e 0x21cc3f18bc90d42 0x1b7c15c8815075e)))) (q (q (q (w 0xabc41783b305da 0x2e00582b5108e 0x25ac43180f91891 0x217c005835306a2) (w 0x8140c643af8e2e 0xb8c2be812b008a 0x21bc19f85610b52 0x2f6400385350be2)) (q (w 0x25c1d781091706 0x30c15c82b5108e 0xd3c23284d308d2 0x2bb4441867d055e) (w 0x218c07c871710be 0xd4436f886b12d6 0x15f2084c00b06a6 0x16a4042803f031a))) (q (q (w 0x105443780a70ac2 0x25c0858b83000e 0x25ac43180f90cfa 0x21ec2f8823306a2) (w 0x5145768883049a 0x211c084824b0f3a 0x21ac15c8815056a 0x1c5c42f800b0dbe)) (q (w 0x3e46248353055e 0xd44005896b10c6 0x1e38b885f06a6 0x2e22c81150181) (w 0x1dca003c0070f7d 0x224400e80170042 0x124c1cc8b70812f 0x1dca084c68f0922))))))) (q (q (q (q (q (q (w 0x48a085c0cd01ae 0x121208ac4fd010e 0x1a3c1cd42058882 0xeda1d7c59f0b42) (w 0x267a1d9c3d90972 0x129c48544598d22 0x1b7e022818c8a6b 0x199c2be870d0406)) (q (w 0x1bac2f889230da6 0x163c10d819a8e2f 0x1584438477b8b16 0xc2c37986d88f3b) (w 0x7b41818b4c8f7f 0x3140638710908f 0x21ce26e89ca90bf 0x5c00e80210f3d))) (q (q (w 0x354389490b8f9e 0x11544aa499f88a6 0x205c147495589d6 0x28b617886be902f) (w 0x4fe212813f0a75 0x2bb607c84a30921 0x1e722ffc5ff0b05 0x79418a479d8b5a)) (q (w 0x144c4724b2b83b6 0x56c0af8c38969b 0x1fba5c1c7db16e3 0x25409c4b8b81f2) (w 0x1e4c4ba83210222 0xf443aa81450e3e 0x24d429c8aab07de 0x75c00684410902)))) (q (q (q (w 0x25628a87ff0fc6 0x148c19088eb0905 0x4e62eb8ad48223 0x1f7a38fc0f90929) (w 0xd942b64ad593ea 0x2f460b0815b1793 0x11e2558c24d1561 0x69c5154a4d949a)) (q (w 0x2f562eb856a9457 0x120a5ecc2af0f69 0x843b2491b9236 0x27723b2c017003a) (w 0xb8c36d4be38312 0x2fae1eb83a697cb 0x295a5f7c3e306f1 0x1b8a52bc16102ba))) (q (q (w 0xeba5f8c6a10a26 0xe6a2d0c5a10802 0x30e62cf8c358816 0x1f7a623c1bb0fad) (w 0x1f6c5b88c49856a 0x2f645c14b7197b2 0x21c661c88709707 0x278a5b8cb710f69)) (q (w 0x2f443fb49e389a6 0x313e3788b991897 0x31224a5c2e31295 0x14843748c538642) (w 0x13943b387330c1e 0x119c23484bd07aa 0x201c29787ff0fc6 0x1a7c3da84ff189e))))) (q (q (q (q (w 0x11040b0815f0caa 0x180a3f1cb71101a 0x19f43ffc3e9041a 0xb8c36b86d90256) (w 0x1f6c0ad815f051a 0xae43eb4c5797b2 0x1f7c62dcab118b3 0x1f8c0618c570dea)) (q (w 0x52427f8c4f100e 0x195434f8b71101a 0x1ed4220816102be 0x2d360758b4c8fc7) (w 0x432627c06b0375 0x1ed422e847d095e 0x56c0ae8b4d189e 0xae43eb87e30fe6))) (q (q (w 0x2543ef4b4d8f6a 0xa4204ac13b028e 0x2f643ed815b02be 0x2545a680c3189f) (w 0x2563da87e30fe6 0x1ed23f1c5130a6d 0x25604a8b4d857a 0x1b5a62bc68d0a69)) (q (w 0x317e1718c5d8a0a 0x11e2630c46f1761 0x30c5024c638cd2 0x317e33f8c5e940b) (w 0x12a427b8c2514fd 0x15bc3fb4c258cfe 0x1b64491835f0bae 0x317c334850508f2)))) (q (q (q (w 0x19fc171816102b6 0x2dc440680950fd6 0xcc44d7456f8186 0x317c34f85130dce) (w 0x2543f58b71101a 0xbdc38d80ca98cb 0x75c0e8800d000a 0x15bc4038c6503a3)) (q (w 0xa341488b71012a 0x2f643ed815b02be 0x15be201855883af 0xa3417180db1849) (w 0x56c0af81d70fe6 0x2543f58b71101a 0x75e3da8bd90fb6 0x1bc43ef8c5b100d))) (q (q (w 0x1ed45b8880d0dea 0x2dc40e841d783ae 0x1a9c32a41d1812a 0x5840af84470e37) (w 0x139e1e884e6984b 0x144c612893512da 0x744065871d0ed6 0x75c3f98c4f051a)) (q (w 0x56c006800502be 0x2f643ed809516e2 0xfbc325896a800b 0x1a44515400d962e) (w 0xf641e88630812b 0x1fac33e8c4a83a3 0x20043b241d78cfe 0x1d961718aba8e3b)))))) (q (q (q (q (q (w 0x311a4b6c0051715 0x574086806b0572 0x2aee0ad8c4f0186 0xcf43c9824b18b1) (w 0x1f7c55d813b028a 0x2aee4b68c53056a 0x141c58bc04506f1 0x19f436c857d0af6)) (q (w 0x7b4356845896e3 0x181c2ce8a2b0912 0x2dc42eb85fd0c56 0x1a4c52b87fb0ac2) (w 0x1fdc33e880102b2 0x128c3f9842317a2 0x56c0af828d05c6 0x1fbc55d849f0fd6))) (q (q (w 0x5665ec87db000a 0x201a244c66716e1 0x1224528415982b2 0x5642f8828d05c6) (w 0x127c3f58bd10fee 0x1fbc0ad815f1576 0x1ed45ec87db000a 0x17dc218864682b3)) (q (w 0xad455887de8913 0x1ed440382b90fae 0x200627d8a608c8f 0x19a452881390da9) (w 0xa340eb849305c6 0x1fbc0ad815f12da 0x191c5ec87db000a 0x25b45a9858e8273)))) (q (q (q (w 0x57409c868f0ff6 0x4e600287ef02c2 0x75e00286930fdd 0x16a43348a470ff5) (w 0x2f4417187f714a2 0x57c0ae80f9051a 0x2f643ed816102b6 0x1fac0eb864702b2)) (q (w 0x4e400287ef093e 0x19fc24d8a7e8273 0x4e43da4159889e 0x50454889228273) (w 0x30843f58bd10fee 0x142c32380050fde 0x312417187b50272 0x56c406828d0f6a))) (q (q (w 0x75e0af8bd90fb6 0x4ec0aa82e315a9 0x17dc21885590db2 0x14a4293871d09f6) (w 0x1ed40eb87f30946 0x1fbc40686470272 0x2b7a09ccb83000a 0x4ac23981d78d06)) (q (w 0x4e4624464788ea 0xad43da41398f6a 0x1c7609c8b4d0e06 0x134c2308c1b0db5) (w 0x26d20b0c16102be 0xae43eb81b9066a 0xb8c0b0815d0fe6 0x19f40af815b051a))))) (q (q (q (q (w 0x313c5e887f70be2 0x2f643ed86f30fbe 0x1fac09c84a30e3a 0x143f787b5093e) (w 0x2d3415a86fe82bb 0x128c0ae81390f6a 0x1600287ef0f6a 0x4e627c868308e9)) (q (w 0x4320aec2b90f69 0x1ed43c9896d028a 0x2bf4035800500e2 0x5743eb82910186) (w 0x56c5ec87db02be 0x56e1aa875e800b 0x1d720aec3550eb5 0xd542af415f86aa))) (q (q (w 0xd5633c8b5c82c3 0x16622afc44f17fd 0xf7461745998d12 0x1d6e33e8b568e3b) (w 0x2efa3aec6891789 0x53408a475f8d26 0xece2e383b2822b 0x8e23c9c4ef0f29)) (q (w 0x171c55a4239827a 0x1c5e33b87168f2b 0x2cca1ffc52107fd 0x16d438b47b587a2) (w 0x1f5e1e88a1c8e2f 0xffa3edc4e11675 0x2acc23243ff8832 0x105c036898310be)))) (q (q (q (w 0x31c1d383a9083e 0x136c1db47df800a 0x15744ca47eb89aa 0x1fce27f8c3c8fdf) (w 0x1b644e8866917e9 0x39418885050dae 0x11e40228b7c8fef 0x24c44e886d90cd2)) (q (w 0x19fc28280e50622 0x1a9c08084688ff7 0xa40268af31306 0xe9c1d483d303f2) (w 0x15a42b68ac514e6 0x255a080c0050aba 0x1d96404898f0eca 0x1b643ffc7ff0255))) (q (q (w 0x20360bc8290900f 0x25b635584f31261 0x2c5a50ec3e30db1 0x291e2be8a2b87c2) (w 0x263c234885f0fd5 0x15dc1bd4a57800a 0x162a530cc07008a 0x2a462ae8a7f870a)) (q (w 0x12041d3843f1525 0x2ace45d8b289563 0x2ad62fc830f0db1 0x66a55dc64f08cd) (w 0x176c2b44ad5809a 0x2d9257ec64f06c6 0x26ec2324b2981ce 0x1c640644b3389c2))))))))) (q (q (q (q (q (q (q (q (w 0x5fa59dc0050e0a 0x9042154b4d83e2 0x7e42f64b538486 0x2d5e327856d0ad2) (w 0x260a2b7c56f0aa5 0x177c233846b06ce 0x1b6a5aec0050d72 0x13f42aa4b6589fe)) (q (w 0x86c3174b718862 0x192c5dd4b838426 0x2eee24d8b7a9717 0x2efe02c805d0921) (w 0x3ec1ce85290925 0x2f1600c86931432 0x15ac1eb85dd1251 0x1b8a5e8c0050ada))) (q (q (w 0x24a25ecc6a70a3a 0x2fd6002851d0a42 0x2ffe219842f002d 0x301e32d866d08f1) (w 0x306e29d83d10a71 0x242634586eb1211 0x28924dcc0051371 0x144184a25800a)) (q (w 0x261600289849063 0x3a382c0050e09 0x144c1400f800a 0x1c4600287109307) (w 0x1c3a385c0050e15 0x1439c470f800a 0x1cee002873a8e73 0x1c2239bc0050e6d)))) (q (q (q (w 0x140ec4709800a 0x28360028a0c83b3 0x2d22361c0050d85 0x144944b49800a) (w 0x2d0e0028b429253 0xbe212ac00504a9 0x1457c42f9800a 0x2eae0028baa95f3)) (q (w 0x217a40bc005102d 0x105c4944005800a 0x1f4c24f88a490bf 0x127425587c4984b) (w 0x12943e14c25984a 0x184c4634c2f910e 0x35c4404c3d8c1e 0x1d543b44c47819a))) (q (q (w 0x50419c44e789ce 0x1c3c39c4c498642 0x1a546128c2e9897 0x6942d6859e984b) (w 0x5cc40d4c2f8ac2 0x4640944c4f9136 0x314e0098041007a 0x316610381fd0c81)) (q (w 0x66e39b872d0335 0x1f0262dc4230c5d 0x22bc0108017003a 0x319e38883b698cb) (w 0x31a628384f31215 0x31ae20b837f074d 0x124a636c14b0695 0x31be22b869301f6))))) (q (q (q (q (w 0x256a50ec3e11439 0x29f43e8495b8cd6 0x554251855894fb 0x834105812a98e3) (w 0x26f60b289bc841b 0x2efe07b8bbf0219 0x138a500c0f91401 0xd2a639c7330ece)) (q (w 0x18aa100c20b0402 0x31d630786e307e2 0x31de290837f0901 0xe141c3800502bd) (w 0x31ee0558b3a98f3 0x319a63ec2170c2d 0x13fc36c4c7f86c2 0x175433e86d49903))) (q (q (w 0x2c5c2be4c838b9e 0x174c2e783bf0af6 0x30be3488c2e990b 0x134c26e86d911ad) (w 0x19fc36a4c878b9e 0x22ea644c5cf0baa 0x1a445474c8b8afe 0x6fa547c5d30ba2)) (q (w 0x5cc0df4c8d80e2 0x167c033859c991f 0x322664488d69923 0x3192649c60918b5) (w 0x147c5124c958a36 0x287a64bc6e511c6 0x173c0df83ad02d6 0xad44854a1f8ba6)))) (q (q (q (w 0x32661df83c9078a 0x1ce264dc5e11251 0xdf43834c9d85d2 0x1a442d387078552) (w 0x328647088d6993f 0x20fa651c6910b3d 0x1c46474ca582e6 0xf141df85a91566)) (q (w 0x1b7c2bd4c8f8792 0x173c0f08ca78afa 0x112432a4ca98ba6 0x32b619083369957) (w 0x8cc41f8caf85da 0x1f3a658cc9910ae 0x235c6588cb3855e 0x173c21b863d0de2))) (q (q (w 0x78464c826d04de 0x322a658c5d103ce 0x322e2e7835f06ca 0x215c6588979115d) (w 0x3341ac4cb19932 0x32d60a2810d01ae 0x33462689fd0181 0x1e41ac84570502)) (q (w 0x9b440280f9196a 0x165c64c81e703c2 0x20163e783991962 0x235a4fec4a30f9d) (w 0x1374643883f0622 0x105c4c1846514ae 0xe9c036806f083e 0x127c44883650752)))))) (q (q (q (q (q (w 0x20144fe88af0f9e 0x209443a85c506fa 0x32c42d488bb0c76 0x79c64c81e104de) (w 0x321e157883e900b 0x32de0dc8cb582e6 0x64c45d82330f9e 0x174c2e888050b4e)) (q (w 0x78413785a90d22 0x209465881e71932 0x209465a81be900b 0xbb46444cb59176) (w 0x194c6284c8985c6 0xabc41f8c89051a 0xfc46334c518f9e 0xe9c05583d10972))) (q (q (w 0x11a42328481090a 0x21d42e2844106ca 0xabc6528c509913 0x32d40378c891122) (w 0xf141be839b0092 0x209464c88570466 0x31463e788a11176 0x31442d38193196d)) (q (w 0x174434888050f9e 0x18ec41282330ba6 0x9bc65885a91176 0x20160f38c9903c2) (w 0x173c2ea867f0da5 0x22ec0c0857c98a3 0x174c2e781eb03ce 0x322607083588303)))) (q (q (q (w 0x2eea658c4a10735 0x113c5e54bbb889e 0x2a3a65ac4f70cfe 0x1b52402c8050396) (w 0xb8c46b86db0a7e 0x173c2ea833711c6 0x142c64c88570466 0x235c176883e8a7f)) (q (w 0xb8c1768ca0951f 0x1b6a650c5cf0baa 0x19f4220857b13c6 0xbb465088d71122) (w 0x174c2e785d505c6 0x23b4041837893c7 0x272c06184d30256 0x224446b8315123e))) (q (q (w 0x15fc341867d06be 0xcfc09d81c90afa 0xefc0f581e113c6 0xa0c11985d30b9e) (w 0x1bf24f1cc9910ae 0x23b404d855904d2 0x22bc3e7812b0946 0x2a7c43984d30186)) (q (w 0x224446b83151396 0x15fc341867d06be 0xcfc09d81c90afa 0x174c2e781eb03c2) (w 0xa0c64c88570466 0x235c33e8c848137 0x228404d82ed1942 0x326442b869513c6))))) (q (q (q (q (w 0x726145846a8137 0x215c5bf83311669 0x278e40288c51932 0x2bcc306819914d1) (w 0x21d42e289291306 0xc7c36e41998886 0x1bc43b388cf0e12 0x6644f188af09ca)) (q (w 0x110c26983d90db2 0x5e4234846b0c96 0x17142b685690516 0x2014462855d0b9e) (w 0x235c17282eb05c6 0x215c650889105da 0x22441b281999932 0x22ec64c88571942))) (q (q (w 0x215c1198cad0136 0xc8442b409b9932 0x22ec342818093c7 0x2cd6016817a8303) (w 0x26e04d82ad107d 0x2dfe0fb81fb0ad5 0x26e04d82bb11a5 0x32de17282eb0e75)) (q (w 0x49265cc8eb11bd 0x261265dc1270076 0x308a65ec27304ea 0x1a1441f4c2389a6) (w 0x2ac058857b0522 0x322c38588bb02d6 0x1b4037835f06ca 0x1d8c21583ab074e)))) (q (q (q (w 0x2ccc28e87590e6a 0x11041028c770902 0xe143e784a91122 0x21d42e985cf0b8a) (w 0x201446286a1115e 0x8144fe88a0840b 0xc844904205915e 0x22ec52d8ca493fb)) (q (w 0xd7c645857f1122 0x173c0df83a902d6 0x15fc53988ba994b 0x32fe2e7816b0366) (w 0xabc41f82ed0525 0x15f2660cc9910ae 0x10c45d83790d06 0x5ac0d98cbf14e6))) (q (q (w 0x1ac08680c31982 0x174c2e783bf194a 0x329640288c50466 0x32941be89a90921) (w 0x215c3e780f902a6 0x282c4504ca59932 0x235c10286a1194a 0x173c21b863d0de2)) (q (w 0x188c42b88af0ba2 0x3264136809304de 0x26c41281e703c2 0xa0419582a88127) (w 0x1a4c0f581e701f6 0x32644bc88568137 0xd943f740938126 0x25e61c28a26840b))))))) (q (q (q (q (q (q (w 0x1aea513c0cd0e91 0x321a660c6a309b2 0xb8c64188d705da 0x326442b8233066e) (w 0x321e15e87ce9907 0x197415786d5151d 0x1a4c2e785d50926 0x197c29f4a8f85c6)) (q (w 0x3e42518a8f0552 0xcac4bb88af0f9e 0x215c11981eb066e 0x784137863b0d26) (w 0x14fe04981e71932 0x175417182ed14a5 0x2e740864a538b9e 0xc8429f4a8f892a))) (q (q (w 0x24c0e58c9910ae 0x7ac0f3832a8a7f 0x32846564b9d9932 0x8cc52f8cc39122) (w 0xaa2662cc9910ae 0x20fc3e78cc5173a 0x294c6564b9d9966 0x8cc31d8b9d0cae)) (q (w 0x215c0498cb3107e 0x72c1374b9d9932 0x24c0f381e1173a 0x2ac5224b9d9932) (w 0x1b42c8870b0dc2 0xd7c1c283a90366 0xc7c45d87370b06 0x5c40b9816d0636)))) (q (q (q (w 0xa34147833702d6 0x18ec13c883f14a6 0x79c0f0882504de 0x21d42e985cf0b8a) (w 0x201446280930466 0x14fc4508c9910ae 0x72c5ce865f04e2 0x7140d640938126)) (q (w 0x19c3af41b380b6 0x19c60b41c5835a 0x71c0e0857c80cf 0x72e04985d30b9e) (w 0x163c29fc6491415 0x215c0498193070a 0x294e40288c51932 0x32d424789a911ad))) (q (q (w 0x2f140d18749073a 0x326442b83c50d26 0x24c24d81c5089e 0x294c45081e7100a) (w 0x2e7634181ca8347 0x134c370867f0675 0x18f429e853b0dfe 0x1eb421d84250286)) (q (w 0x29a430488cf04d2 0x17540e38b9d1176 0x173c1e283bf0ba2 0x1a5404981930466) (w 0x326442b81a3115e 0x1f3a0d1c805118a 0x22840d181c5093e 0x24c40281e714a6))))) (q (q (q (q (w 0x71639d87888347 0x7060e381c10afd 0x4842bf863b0ab1 0x5ac3e78153021a) (w 0x209413681b9086e 0x18c02f83790382 0x173c1df81e10022 0x6cc0c98c990466)) (q (w 0x68c0f388050126 0x1afc09d89d880bf 0x235c17686a1067e 0x20fc18a83790086) (w 0x6040e088ed0cfa 0x6b40e382690396 0x79c0f088bb00be 0x8cc2e783bf03d6))) (q (q (w 0x215c0d188050126 0x70c049405f9932 0x10dc5c988d680c7 0x209413685bf194a) (w 0x158c53a88a100c6 0x79c2e881e100be 0x64c40288c50b9e 0x17e64c86950126)) (q (w 0x142c37e8a2908c9 0x704508867d06be 0x192432784150396 0x29a42c6862f1176) (w 0x17c467826f0c12 0x8cc2e781e703c2 0x231434a80930326 0x32640d18891100a)))) (q (q (q (w 0x128c1c288a080bf 0x18ec3708c828243 0x110465f88bb0902 0x22841bc8a730b22) (w 0x443e784a30242 0x9bc0d681bd0372 0x78402f8063104a 0x326411983bf03ce)) (q (w 0x201446280930326 0x17e45781a31122 0x235c031c4dd12e5 0x160c342867d107e) (w 0x6e4008816b06f2 0x79c0e38825035a 0x8cc2e985cf077e 0x215c02f80930326))) (q (q (w 0x68c44888051932 0x322c0b5828c8243 0xbb435f88730c9a 0x19f441f88d709ba) (w 0x22440908c850d0a 0x326442b805f0346 0x4840cc88ba8243 0x66630689288303)) (q (w 0xeb438a814300e5 0x60420f800f067e 0x295c0bc8983088a 0x6bc1b283890ada) (w 0x224411988750b8a 0x29a41fb855d0346 0x326442b805f14e6 0x201446281211176)))))) (q (q (q (q (q (w 0x269c41280930326 0x22ec04981930466 0x32cc41f405f8242 0x234a02fc05f0127) (w 0x312202fc05f190e 0x1c3c397412185da 0x68e26b8a248303 0x144c0d6c4230a6d)) (q (w 0x7061c28ac48367 0x24a20c8cc530321 0x2db20e1c5dd0bb6 0xd9423441c78642) (w 0x9a6020818c8397 0x15a2136c4d70a6d 0xa3219dc56d170e 0xaac42b443b84e6))) (q (q (w 0x145c30986e28c77 0xd9426c8b4a8dff 0x111c28e8480900b 0x1c243bb48d3870a) (w 0x28a657b842a93b3 0x294e0ba836d0ad9 0xe3e0cb838f14e5 0x130252bc31b166d)) (q (w 0x13e423c4a69825a 0x2bde25f892894e7 0x2e1e1f8860f0c5d 0xcda5c9c30b0db5) (w 0x12e435d4b9d849a 0xba435e4bc58d46 0x314e4948c178d4a 0x1cda628c4f718a1)))) (q (q (q (w 0xb8c36c4c838c22 0x322e0f98928990b 0x2842652c0270e15 0x91c19b4cbf8d42) (w 0x18bc0fa862a998b 0x1d543b484e4998f 0x1da61ec862a8eab 0x14f2664c3d50ea9)) (q (w 0x19f42c14ccb89b6 0x18aa666c5d30b9e 0x333e2ef86bb07a2 0x2312668c3f5074d) (w 0xfc46684cd38d1e 0x335617689f499a3 0x335e18f831b0e71 0x2cca66cca310db9))) (q (q (w 0xebc4624cdb8882 0x170c4d382050326 0x174c1e285d11176 0xebe3118825190e) (w 0x116c666801306f1 0xa740dc867302d6 0x170434885a70326 0x22441d7867d1952)) (q (w 0x17442ea84a90736 0x174c1e483c5077e 0xae4412883f190e 0x2e21e2c6230f9e) (w 0x1ac45d810d0cfa 0xaa40c981bd13aa 0x9343e785d30baa 0x35c3e740b98502))))) (q (q (q (q (w 0xeac1c288c48793 0x1eb41258071191e 0x18fc3218415086e 0x17c2e785d10de2) (w 0x64c65188c499bb 0x22ec2e189a7040a 0x12a41bc8891199a 0x321c2e983bf0ba2)) (q (w 0x4321dfc8250f9e 0x13fc1e28bf9144e 0x22ec0b981bf00d6 0x17542e78b650cfa) (w 0x1f3c15c8825107e 0x1b941fd83b2878b 0x193413a89530e22 0x23e448f829106da))) (q (q (w 0xefc08680c30ffa 0x1ac02683c50022 0x63c4d38173037e 0x22445b2867d1176) (w 0x278c19b82e31942 0x209466e88cf049a 0x173c2ea81e10572 0x20fc42b87cf10ea)) (q (w 0x11f446b88af1966 0x29d42c48100831f 0x157463b836514fe 0x16c445d8441118a) (w 0x314441285b71122 0x17443788cdd0c7e 0x17c43a85cf0b8a 0x40646b8cb3107e)))) (q (q (q (w 0x209452f824d1985 0x20fc3e782b9031e 0x215c08088cf1966 0x9444ba418f915e) (w 0x1f3c09d81530f5a 0x404467818f03c3 0x2e2080c8af10ae 0x128c42b809b0542)) (q (w 0xae441280f90d26 0x33341d7409b8f9e 0x224408680370072 0x128c3a48cb50792) (w 0xde412824d0f9e 0x197c033832b1899 0x128c0f581e70cba 0x2d943e780f90d26))) (q (q (w 0xdc190833705c6 0xae4412824d0136 0x32cc41f85cf0baa 0x215c0f087cf01f2) (w 0x16fc33e8a1e806f 0x20941258c8f00e2 0x10dc3d682b9190e 0x1bc431f8643082a)) (q (w 0x173c2e88037119e 0x20fc42b87cf00be 0x235c08088a11966 0xe42394037915e) (w 0xdc53d885680bf 0x2094125833680cf 0x10dc15c83210f5a 0x26a42a985510dfa)))))))) (q (q (q (q (q (q (q (w 0x19c45084a30292 0x23ec26986b30f9e 0x22bc659883f05da 0xde01b8857190e) (w 0x2fca033c3f7076d 0x27ca04dc6f509fe 0x326401b40b981c6 0x40621b8642806f)) (q (w 0x217a0c7c4d30365 0x2a9c11f82351836 0xc844bb8141126a 0x2c3c43a85c503c3) (w 0x18ec41280370a26 0x7ae1908cb883cf 0x79e3e782c103cd 0x24a2160c6490b19))) (q (q (w 0x2bbc60d83af87e6 0x24d43748aa705d6 0xc8462489770282 0x144c43a85c5161e) (w 0x79e0f3883f006e 0xefe384874105ed 0x1f3c0f382b510ad 0xf1632b85a683cf)) (q (w 0x24a21e4c67d1951 0x8742c645bf89ae 0x312401b463b8432 0x2be23a4cc9910ae) (w 0x64c0dc89d5046a 0x1f7c26d837d0b4e 0x231432787e908ca 0xd9410289950ae2)))) (q (q (q (w 0x174c2e285d102e6 0x28922e2c03710ea 0x16a446286e9154e 0xcc420f8423119e) (w 0x1b6c26985390a6e 0x173c2ea83c90cfa 0xf2601b82e310ea 0x22ec1028cd30b89)) (q (w 0xa0c0f388a10792 0xbb446b82e505d6 0x24c3a48ca11122 0x1f3a049c857104a) (w 0xd9c23541e78572 0x32640f380928793 0x79e0fd86308127 0xde049851b006d))) (q (q (w 0x23ea049c3651219 0x31c38545c589ba 0xdac58884648b9f 0xfd41fb89188ba3) (w 0x136435186be8ba7 0x1d262f386bc8bab 0x6ec0df82130339 0x13b427e8ac68f5b)) (q (w 0x1f7e02a81ba8f9f 0x1fa636d869f0dc5 0x1af23f9c6f10fe5 0x73c0ce48258d4a) (w 0x1eb45a6817f037a 0xedc39887ac82ff 0x215e31588cc907f 0x5fa43ac2330695))))) (q (q (q (q (w 0x3c387872b0e4a 0x22860fb81be9123 0x2152457c2510c61 0x22ee2e385cd1712) (w 0x24a2462c5890dd1 0xd4448c8b0d07ee 0xbac0bb8292919f 0x1ba425e806691af)) (q (w 0x19e3878cd70dce 0x1984499821f0551 0x19f437a86d70696 0x874467421f806e) (w 0xbc4467c91911c6 0xbbc3a448f989b2 0x243622081ca8e93 0x5fa48fc4bd1415))) (q (q (w 0x1ccc3ac87210e5a 0x6e42c4819c93c7 0x5fe398817e93e7 0x5fa50fc2af1059) (w 0x5860b0815f0e42 0x58432a84bd13c5 0x20920b0c8910162 0xdfc633417f85ce)) (q (w 0x110446f489186ce 0xd9c1bf816093c7 0xe8402983d50882 0x2394220848113c6) (w 0x11042338469000e 0x9345574161921a 0x5865868160921b 0x1cda033c71100cd)))) (q (q (q (w 0xabc3de47298e52 0x289e0d585a293c7 0x6fa52fc027164d 0x1f5253fc027005a) (w 0xc844624b11855e 0x8fc39b872d0f5a 0xb453f81bb046a 0x231663d8053004e)) (q (w 0x1c4f18b0d161e 0x1104240805302c2 0x172c32a4b2791ca 0xaac5934b4d8b9a) (w 0xfdc3154b278506 0xe842324c5187de 0xa4a63dc4410902 0x254a643c16d05d6))) (q (q (w 0xa4414981bf065e 0x1cda647c02b0062 0xa2c17581b90436 0x2d0c19083370dd2) (w 0x31c062870b0e1e 0x323c0334c99800e 0x19e2348c8707aa 0x2c3c02980071189)) (q (w 0x2c9c0b0883d105a 0x58647284410902 0x23160b681f30525 0x1cda567c6a9159d) (w 0xeda647c8c515de 0x1ba437383f70d4e 0x5b41d081be9943 0x323c65083250e6e)))))) (q (q (q (q (q (w 0x7d40df4c8f959e 0x11a41ea8c8e9947 0x14c388870b08ce 0x1c47284410902) (w 0x3282659cb0d1953 0xcbe11a832f0e76 0x1ba435383f70ea9 0x6740de4cb98dce)) (q (w 0x1cdc39683a1070a 0x2c3c1978cb9063e 0x23940768cb2865f 0x330e50887ac9967) (w 0x310439b88590e5a 0x9cc17181f30426 0x6ec42788510c9a 0x19c1488293037e))) (q (q (w 0xc0b8836d0056 0x119c23484d31966 0x11042408053000e 0x2162001cb0d11ca) (w 0xc0c3748c410c22 0x214439b8211064a 0x13fc3f0817302da 0x7ec17b4cb3806e)) (q (w 0x254a666c5711012 0xbdc39b828d064a 0x17c43214cd38e8a 0x1e6c42c84370de2) (w 0x27cc11982410486 0x2162120c1cf0c0e 0xa3431582e31882 0x139432683d907a2)))) (q (q (q (w 0x334c1208bd90dc6 0x2b3c6598ccd10a2 0x1104240805308c6 0x1d1458686b311ca) (w 0xe143d6424189fe 0x90463d8acf1966 0x2394220848100a6 0x2c3c64c4241961a)) (q (w 0x1c2c586824109cb 0x3c39580050ed6 0x11042408053018a 0x1c00180c711ca) (w 0x224463c871a8483 0x314220836506c2 0x904272884e8e37 0x14c0b08b0d0006))) (q (q (w 0xe47284410902 0x2c9c120c2b50f75 0x1c2c64744e58006 0x120402980070e22) (w 0x11a41ea87cd11ca 0x2c2a3a2c44108ce 0x330a3b5c21f0cfa 0x31040ec87d10e56)) (q (w 0x9cc17181f30426 0x6fc0dd87c90c9a 0xdb401582910526 0x14c076874502e2) (w 0x11a43e688e50902 0x1d16220846709a6 0x19ac34f8b2f043d 0x1edc37a867d0dae))))) (q (q (q (q (w 0x15c4231898e843f 0x53c10f87c902e6 0x26c2eb84ff0616 0x239422080eb0e8a) (w 0x23940768ca8843f 0x27ce30886e88e8b 0x87a3b2c3650ec9 0x87e2728003056a)) (q (w 0xc10f82b50f8d 0x1eec15a81608007 0xcbc42e4161964e 0xf54472848100a6) (w 0x2c34220846708d2 0xba4467421f851e 0x9d4147821f09b2 0x1c0b8816d1952))) (q (q (w 0x119c23483d50902 0x217210fcb0d0882 0x9d4139806711f2 0x2c3410f82910526) (w 0x23942408053000e 0x1104233846907aa 0x172448c88d4843f 0x162448c82f6865f)) (q (w 0x1c2439687410f5a 0x9cc10988c50e6e 0xa4414981bb037e 0x120402981710056) (w 0x1396220846911ca 0xcbc10f832d0e8a 0x1d6426c84c0843f 0x2464599813707ee)))) (q (q (q (w 0x21742c4c6a111c6 0x1c2c1978acf1932 0x1c02980c7018a 0x231615a87d48e8b) (w 0x31438587450b12 0x14c003821f018e 0xcbc47284410902 0x1eea001c00302c2)) (q (w 0x4c429d421f8556 0x1b9a197cca107de 0x1ba21f7c6a90592 0xbdc0de8cd70436) (w 0x24a43a383a115de 0x135458687eb0eae 0xdfc1f784dd09b6 0x5b46548275051e))) (q (q (w 0x11a4240800702e2 0xe86586844108ce 0x9d403384e51951 0x1c23383a10522) (w 0x11042408053161a 0xcbc3f5406791ca 0x3282197cb0d09b6 0x14e429b8131079e)) (q (w 0x19c002832f08ca 0x12040298b0d000e 0xc0b088e50882 0x19e3ab815a8007) (w 0x1cda0b0c37f070a 0x1d62197c243046e 0x213a1d0c4e109b2 0xba421d44e589fe))))))) (q (q (q (q (q (q (w 0xc6418e87368877 0xedc398819c8b13 0x1f223a2c37f070a 0x2172467c851056a) (w 0xdc41687e11312 0xd841c3889091f3 0x121402787de9123 0x148c00147df81de)) (q (w 0x1bc4379884e8007 0x2c2e2f887be9313 0x2e1c25c81d10ea9 0x2c9e5f2828e83a3) (w 0x210263cc2750e21 0x15ea63dc8370de2 0x19f4647c5610b52 0x20e441d84971082))) (q (q (w 0x7b601b81ec892f 0xc0a4c6c0371319 0xdc4e34303806e 0x261e01b8986938f) (w 0x24fa17dc03705f5 0xdc17e493f806e 0x5e01b801685fb 0x98a499c0371265)) (q (w 0xdc00e4263806e 0x8601b8020803b 0x211a132c03704c9 0xdc5ff4847806e) (w 0xde01b89bc97ff 0x1f924dec0071675 0x9343184b3b802e 0x86c10c89209933)))) (q (q (q (w 0xbce38482f29953 0x5c010801d0f1d 0x330e00187b89967 0x2cea666c6a505e5) (w 0x334e0108b3b803a 0x1dba66ec04b0755 0x1dea66fc0170042 0x1934146405180a2)) (q (w 0xabc1568cc28ef7 0x30ae2d68c2a99c3 0x338e17282eb0e71 0x15b2672c3870909) (w 0x21c3014ce78aba 0x33a609586db010a 0x30aa675c5d90ae1 0x1f02615c685030a))) (q (q (w 0x5f2676c0cd01ae 0x3bc6724cef8e42 0x33c6157881099cb 0x1e7a679c2030db1) (w 0x130267ac0d101c2 0x1e744544cf78d46 0x9d44484cf99156 0x1754220828f08d2)) (q (w 0x22441d0846499f7 0x162267ec44106fe 0x4f419f8339048a 0x31c3858cfc848b) (w 0xbb42ea8cfb018a 0x9122c4c053000e 0x337a122c23919c6 0xc9c0f64cdf803a))))) (q (q (q (q (w 0x33f6306862e99f7 0x224210fc21f0f79 0x58432a4cff81da 0x33ee1948cfa82c3) (w 0x1b9263fc36718fd 0x12c1d44d018c22 0xeb2025c387090a 0x13640b04d0387a2)) (q (w 0x5861a884410d42 0x174265cc3211971 0xc49e4d058aba 0xa32670cce10f76) (w 0x31f419b4d0783f2 0x10b42aa4c7d8dca 0x1bc442e4d098de2 0x2bac19b4d0b8df6))) (q (q (w 0x224413a81609a1b 0x18b20b0c365069e 0x1c2c1d048918c22 0x11a423280c5018e) (w 0x336c26c81609a1f 0x24641fb8d0f0d42 0x1104003848100a6 0x3140638c4a82c3)) (q (w 0x23ec2338a2d07de 0x2464029821d02c2 0x238c00388e50902 0x148c67084410d42) (w 0x32840398d0282c3 0x1ef4190824500e7 0x1c2c38882b30e2a 0x31c029800f0e1e)))) (q (q (q (w 0x23942348481018a 0x33840018441000e 0x32e2625c2b90a46 0x14bc65cc3d5069e) (w 0x32e42404cdb8902 0x336a65cc5230882 0x58448985230882 0x32e20b0c2b91896)) (q (w 0x1104240839f126a 0x135467f49138a46 0xd3c1b2838519f2 0x12041be81611896) (w 0x58629188e50882 0x282a625ca250dd1 0x4dc2604cb98d4e 0x1c6c63f8ca10c9a))) (q (q (w 0x314232836118ee 0x119c2408053000a 0x148c47281378882 0x5866708161000e) (w 0xc84122871500e5 0x14385870f001e 0x244c23480c5018e 0x14c40a8ce10b12)) (q (w 0x58447284410902 0x330c48885230006 0x338409b800302c2 0xc0b088e5102a) (w 0xf441d340038a46 0x173429186e280e7 0x168a001c0030b92 0x28842cf41379872)))))) (q (q (q (q (q (w 0x916211893482c3 0x29221e8c22d1441 0x60c4ee44418dda 0x162630d859e8307) (w 0x212238ac4ed1091 0x156238dc42f0866 0x2e62472c6f1086e 0x182451849138de2)) (q (w 0x330e2fe81ec9873 0x27aa1f0c3e106f1 0x2fbc2be4cdb938a 0x14b42a74ce18b02) (w 0x1b4c1dc83bd07be 0x10c5f74cf990f2 0x326a5f7c5810afa 0x13f40104c9b8bbe))) (q (q (w 0x8cc5334cff89da 0x2f463248bd09a07 0x18b2687c30b1059 0x261a688c63107e6) (w 0x13f438a4d1386f2 0x13b467f8b3a8e2b 0x13ac27d8cd29677 0x343618f8d0c9a2b)) (q (w 0x120268bc23b1121 0x205c5fa8929071a 0xe3614782731a2e 0x2372550caa10b3d) (w 0xc454f4d1994f6 0xea4026858e8063 0x138426c89289a37 0x27664ec85ea9a3b)))) (q (q (q (w 0x242a68fc4310ab1 0x5dc4944d2189fa 0x16ec2d988c69a47 0x349621083b68b67) (w 0x22ca693c6230e05 0x34a642d86f50a26 0x33262348cc908cd 0x34ae27584fb1091)) (q (w 0x1d52696c3211271 0x10945324d2f8842 0x34ce15e87bc9a63 0x1cb41974d35856e) (w 0x31fa69bc7ad037e 0x19d4220434f869e 0x84418144418616 0xa4c4a587fc98ff))) (q (q (w 0x1ab410381909a73 0x273a0c8c9d10db2 0x1aac36b49d19516 0x29261858a489a77) (w 0x1b9c308860f17a1 0x304a5e8cacf0dd2 0x5842d14c138cfa 0x34fe33e88be9a7b)) (q (w 0x7b23adc75b04c9 0x2d1436c8d418bf2 0x350e36b86670d5a 0x13426a2c2e31891) (w 0x134632e8659022e 0x16d42b08a471761 0x329c0fe857c948f 0x1aac27986da9a8f))))) (q (q (q (q (w 0x1b8c18d8a249a93 0xaf43e54d4b8dce 0x1ab45a281ec9a9b 0xd944044d4f8cce) (w 0x15f450e8b169aa3 0x19d452886670e1a 0x29462da85f10dd6 0x354e32086070fd1)) (q (w 0x2eba6aac69f1415 0x1ab46614baf8b52 0x17ec28386d29987 0x1b4c3338ca69aaf) (w 0x356e18f88309ab3 0x6726aec3d30f29 0xf7c43c41818302 0x35860a680a49abf))) (q (q (w 0x1b62613c4ad184d 0x330e18186d71986 0x27726afcd5f0da5 0x18ba4eec5fd19e6) (w 0xaf43dc4cf38dc2 0x359603689be9ac7 0x2ee46b3c60716d5 0x35ae11d8ce29ad3)) (q (w 0x6626b6c4ff1985 0x5b414641998c16 0x276e06b89da8c17 0x116a6b7c4cb0231) (w 0x32b205fc0bf099a 0x35ce46c8d71849a 0x9fc22c80bf05c1 0x116603681bc85c3)))) (q (q (q (w 0x2802085c0db0215 0x126c65a4a01893e 0x300e33b8c02996b 0x12223fbc6850fed) (w 0x1a445a244898de2 0x355e33e8d56968b 0x2be24c1c3531305 0x1a3c5b14af983ea)) (q (w 0x125e359849696c7 0x330a5ebc51b17ad 0x19f46b64cc38cfa 0x326e2e38c9a9adb) (w 0x6620e1c5c70385 0xe1c3a241998b92 0x32861a88ca08e8b 0x7424dccb0d1371))) (q (q (w 0x1fdc3fd41d1955e 0x1d161a887448fef 0x2d723fdcb0d1941 0x1bc6334aaf8b8e) (w 0x35743174b5d8842 0x1b643568d4098cf 0x35061818ca18dae 0x357635584eb19f1)) (q (w 0x35d6330866b0551 0x2d761d38b5d0751 0x24a2527ca4f0dd1 0x1e40864d778d4e) (w 0x24c44b681909af3 0x2d920c8c31109fe 0x1a043ff812b13a2 0x644378831109fe)))))))))) (q (q (q (q (w 0x24c616086dc8323 0x329a4b6c6eb1815 0x27462b08baf0406 0xc842918a4f0901) (w 0xaa418b86e8949f 0x168c2d2866f0c0e 0x25ac241837d01d6 0x7b2337c5130d22)) (q (w 0x2af63408311157a 0x35ee333865b0dad 0x14146a182e30525 0x5cc69c4d7d8d22) (w 0x35f26bfc4f71a73 0x5cc00187c30f6e 0x1ee43e485af0dd6 0xc49287d30f76))) (q (q (w 0x335c4f987389afb 0x360e37685349b03 0x361646c88931162 0x6726bfc6ed1afd) (w 0x1ca44ea4d87809a 0xbac19886e90c22 0x5cc036829305ca 0x9340b98513037e)) (q (w 0x36263e685871546 0x1f0c6c48d7f0f8d 0x1eec3dc87c90fa2 0x35f66be80030fa6) (w 0x17c438b8c610961 0x14d45234c6192da 0x1bac2f8871718c2 0x3102523c5ab0d12)))) (q (q (q (w 0x31862d485f113a2 0x35fe277850119bd 0x93421186070c5d 0x291c3e387d11772) (w 0x1f0c34485ab1b06 0x11f46be87d30f72 0x24ea523c003124a 0x2fca5dcc0d308a6)) (q (w 0x291c4c04bf38a0a 0x27a40208472948f 0x96c499404186ee 0x291c3e9425b8696) (w 0x21043fe88bc9267 0x35f6006853a948f 0x1f226c4c2710551 0x1a541634d8b82e6))) (q (w 0x33ec0d38d889b1b 0xb8c18482fd051e 0x69c0f64d898d22 0x1f2415485fd1b1f) (w 0x175c37387fd062e 0x1b64335869f0d5a 0x1a443db87b90dae 0x1b23)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,15089819494550180372486),(3,67),(5,986386184996552851),(6,436896998047211552),(7,1769950938648330244),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(24,3136216737647807332357),(27,1040433780048076967),(32,70126147164368727669645445),(37,47834259292167),(40,10847149439983603220503),(47,8117540287059636330629),(49,563003285440045109),(51,262474119626695511910847709250),(57,51132458647620),(68,66498963782546636447826053),(73,55531042136100),(74,1071984270167023791),(75,981901280825409620),(77,139104060448961),(92,1031445275444158597),(93,119859250946199),(94,981902380739747991),(95,117661972979867),(128,77380144857966263972266129),(132,69823657410009289765077124),(133,84122639843412),(136,5839003670),(138,1013422626436186257),(144,68725986828341),(155,74357498236005668575559814),(156,8449622214436684710036),(159,6510329873),(171,77379554490089513994952849),(172,1139534415213011092),(173,222108194734179),(174,218259904036963),(175,224307217989731),(176,609139043437913678974176051366),(189,10773132750418941878276),(190,10773348923201055662084),(191,68726725025851),(192,30830043577577798159613956),(193,9335097462319832473769),(198,810742502202318980),(199,121503618965591),(200,76472970819332340091977876),(204,279808000370424893023302664236),(205,32038674249289998237229062),(206,1324114368627269638),(209,2535576054278599099717986134999084),(214,62128917299292),(217,62128917282903),(224,62129320009815),(225,279807395833728110513388732462),(226,1652879341253935148),(227,68727060881473),(228,3394583752918373408805),(229,55531042127892),(232,37480869804611960046108720),(235,134704470204557),(236,1769972931565568044),(240,262472608248006008349324165161),(243,508950742452011053),(245,56631157776449),(246,102266259734690),(256,9445800424966601416864),(258,463926292661051433),(262,1067474069577007252),(271,10201071668),(274,55531042029576),(275,13825794191),(284,4362461201),(288,12953485364),(290,62128917241921),(298,277330607695589446404865884176),(301,42540427918928269018182463084981125265),(305,869296994543485073),(306,1085473625552068770),(308,810742502202318997),(310,563003286044237904),(352,67627347927078),(359,553978492321488944),(362,9298023808193998979227),(366,9076897086833086128283),(367,563017031214342189),(368,5071206585475893846513996392792251),(377,32038895677780574549164076),(380,37480611392548597437677612),(381,106115557081250),(382,1139516821281816738),(385,139100905914530),(387,67077793366063),(407,14610330271413866733609),(413,88255311515560969450618884),(422,80273342496835),(423,32039855016569794759639046),(426,1121517267924459668),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(439,11953940565911115702276),(444,116561924366468),(445,125358017388676),(454,84566505047530714461522628837789189156718228222935044),(455,463926292795170823),(456,12027736550504854511622),(458,8302007728900203028615),(461,117661570228358),(462,126457663250566),(464,119688268305299409180672066),(471,2251609936497483573855380341899308),(473,15053034108739421585474),(475,15053020595190753755202),(477,923326993851793540),(479,37480611406061045989883948),(480,932334193106534532),(482,9039976579837755703462),(483,986377388634980484),(484,50583239294981),(485,119860593524899),(488,131957435982015),(496,121510263562372),(503,6308732987),(508,4058707082415199346758),(510,9445872513898734166197),(511,7584014415),(516,609134207402535274839065378966),(532,508960090515308561),(538,8892253978219376681096),(541,68723436593188),(544,1139548161390158017),(550,1751951388109856789),(556,26391030841351),(557,981902380739747986),(569,990910679573102740),(573,9261364524272049627284),(580,9335137996365679403184),(584,999917878962077846),(587,76471790025011701868167220),(605,1139544860438995108),(607,52232909922324),(616,1103503969262198971),(626,1139532214645293120),(627,2515281262251981731508037960171586),(666,9445854497302006997205),(671,6644490305),(687,1121518367436087446),(695,9445746396616225054880),(703,1062977070777794724),(706,1071984270166614182),(708,74357830281905344559308966),(716,9187550532977523703905),(720,71939646596776409890603142),(722,1071984270166769830),(729,1121524411662205030),(735,20771337609745775615891122542405337132),(738,68725986992188),(743,119989023840511190087385094),(744,454917444139106381),(745,8389255239),(746,68725584339004),(757,13429734148748914294828),(758,13429788193594314162220),(759,13429788191944442740780),(767,73752924623204367514050724),(768,9445854497302007029976),(769,1080994217999302828),(770,1135039063399170220),(773,270245118056177705),(779,13503521126143398363182),(783,131957436039342),(784,131407076245678),(797,56631426015279),(802,1153058409375523029),(803,66498890031626629103747220),(823,8560329672981129912402),(829,562985691106377760),(844,508942494772543496),(856,138555311210682),(864,68726725247036),(865,37782916774043436552929324),(876,1153060608667254972),(878,67077793439806),(879,887308094182588581),(892,563017031214440493),(895,67077122302031),(898,1751936540138848260),(899,74356280566222827522080855),(900,1751958533056086060),(901,1787965337157812228),(902,9187541525778134745284),(903,1823994134176776196),(904,1842008532686258180),(905,7748447747163028619411),(906,1117016417478754424),(907,76473745654667421699965096),(909,9150598490336890331256),(910,9445872495206566863053),(911,9076770979996205891737),(913,3219749),(915,3350821),(916,32040297616812779986280454),(918,3252519),(920,3350823),(921,14352044320389790793794),(922,14499618272979467206722),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(927,3350833),(929,3219773),(930,32039855025575894637199399),(931,3350845),(932,563017030409134125),(933,3252549),(934,3318085),(936,3252551),(938,307041169819187842248950251586),(939,14942340130748496445506),(940,14610298737421724516418),(941,633901773564567400001813487778),(942,9224493560170953719986),(943,972895731307823239),(946,77380586962747861326274601),(948,508967237274173517),(949,348491185207636623302928506920387826942102),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,864771401797632064),(957,67623992074276),(961,14610325770565971460142),(962,1134987379439861884),(965,1080944183911415920),(966,963850593599782998),(967,1035908187637710950),(969,9445872508950864920789),(970,307042076661112988414421516332),(974,127008962560169),(975,83572682702980),(982,10847144905045612494854),(986,55531042119757),(991,1139543212715376833),(992,1008886589873487968),(999,1013431426019229760),(1003,68726255394893),(1005,68725181653069),(1007,391858250309730311),(1009,53332488675408),(1010,810728206269186100),(1011,990911778010693765),(1012,76473561164703736517214302),(1013,123314344747336099095494722),(1015,463926291520200745),(1017,1139543212245655733),(1019,140754468642997),(1021,1837520330114523198),(1022,486444288650321940),(1023,72544293960510362747142292),(1024,77380587521266241387331744),(1025,454900949786730532),(1026,68726255476821),(1027,633901773527669423098173849748),(1028,454900949786730537),(1030,454892702778163205),(1035,2150098844208105591415719610859524),(1042,68726724984891),(1048,2150098844208105591415721020260358),(1055,17614339972782491715411980240757522438),(1059,76473561164703735578198178),(1060,1117012568181407864),(1067,1080924390957080656),(1071,2150175605558518084890695901233196),(1072,887298197302730884),(1074,1116976830361927800),(1076,486444289120182308),(1078,1044962122311188646),(1080,609136625549358436971187585158),(1081,563003285440069692),(1082,9445602264933595349041),(1083,77380144857964065217847501),(1084,633901773896676373164203933900),(1086,633901773527669425848832401556),(1088,1116972980930379896),(1090,7859069664260307075112),(1096,62129655119919),(1104,274745968568901640),(1111,508966136890007569),(1117,105561505751093),(1122,16913014908),(1127,15301640256),(1129,6912958551),(1131,454899300049461268),(1135,56631157776466),(1136,1139548160517644476),(1137,8389378110),(1138,76473450434699700238286993),(1139,563009333223923780),(1140,59380406591524),(1141,6308913214),(1142,108313439240333),(1143,1035926876180766772),(1144,8117549265121833009292),(1145,51682885394454),(1146,563003286044147789),(1147,77380587570808037050065044),(1148,475422778704764485921533329460),(1149,8389361724),(1150,8744711522236567945300),(1151,1157564209166024768),(1152,9445872512251077689564),(1153,60480052568134),(1154,8302025742199402438809),(1155,13540387581146570522690),(1156,9335174030110970544343),(1157,119860593524888),(1158,62129588150313),(1159,9335137996365948010692),(1160,10268180520),(1161,9335178533710396661980),(1162,10201071656),(1163,524328),(1164,8389509214),(1165,60479448473622),(1166,9445872513900344999997),(1167,51133398310977),(1168,8389509182),(1169,9445872508951536042172),(1170,139104663568468),(1171,139104663273524),(1172,262470492037476332793191841836),(1173,123160269398222),(1174,9003024538847128756372),(1175,55529901023268),(1176,508967237945114662),(1177,626467481986069718777570451476),(1178,53332153073729),(1179,84122639433780),(1180,62129319952446),(1181,1139529467276443796),(1182,10268082216),(1183,105015844151461),(1184,1153060607593439420),(1185,9445872508950931939516),(1186,1153060609002676412),(1187,6641553030194527731764),(1188,88520954478656),(1189,1153060607592603709),(1190,8302007694811517321352),(1191,6308978750),(1192,77380587593335931865440464),(1193,6308741171),(1194,1139534415481462938),(1195,486444289657053225),(1196,46733808001044),(1197,1153060608667254963),(1198,1126021967399051411),(1199,454896551270359060),(1200,8389492796),(1201,2039860),(1202,16711843924),(1203,454896551270432809),(1204,74357940935341591244529842),(1205,53332153090118),(1206,9335174031760842088664),(1207,53332488675393),(1208,2271904730338006202848682145497134),(1209,68725651284021),(1210,4362469408),(1211,6510092336),(1212,56631157776422),(1213,83572547723273),(1214,62128917061673),(1215,1080947479962722345),(1216,16711352384),(1217,32039670540121858879045636),(1218,2150190453584585897409895756611588),(1219,623995533130310267332200071364),(1220,1157564208629153856),(1221,8389378113),(1222,623994323909329235074650570885),(1223,55531511914578),(1224,55531511914516),(1225,6510215200),(1226,454917442998018089),(1227,8188076097),(1228,486444290798026772),(1229,486444291267928132),(1230,136897586798653),(1231,959366236768223379),(1232,9076897086833690337467),(1233,6510313552),(1234,16845094974),(1235,454892702644117542),(1236,14966300737),(1237,8389492828),(1238,76473634987712128990462130),(1239,62128917299232),(1240,508942496047636512),(1241,414377898519330836),(1242,6510313504),(1243,1026919676791791668),(1244,36876370028337545041420332),(1245,563017029805252677),(1246,234198726703366148),(1247,62128917102600),(1248,136901277777972),(1249,62128917102660),(1250,67627213692996),(1251,103915996954786),(1252,68725651431484),(1253,563000536661000252),(1254,55531042111558),(1255,9261364506677514371220),(1256,4949504701725126823706373920293032),(1257,9224480056518695862439),(1258,4169419059958408093734),(1259,382843355278901268),(1260,277331515939669825596911108140),(1261,8117414157133347430533),(1262,77380587552798587014054061),(1263,436895898602676292),(1264,136903559659584),(1265,12886384704),(1266,1126004373065261210),(1267,62128917241888),(1268,8560320698775009263749),(1269,563017031214735452),(1270,7674638263316085088398),(1271,68725651243059),(1272,563000534983155732),(1273,62128715710511),(1274,4362567712),(1275,8389402686),(1276,963862685744357416),(1277,9224480056518695886995),(1278,8389509185),(1279,1139529467276443801),(1280,122060220833945),(1281,9003056068993060806820),(1282,990910679572062229),(1283,68010194893611054185111712),(1284,8188051521),(1285,8187994177),(1286,14647138180723541983236),(1287,1080990366486618164),(1288,67077793439838),(1289,1121523316177813670),(1290,74357239914028594649227462),(1291,9076811514592278274246),(1292,118761685827731),(1293,563009333827960868),(1294,1153060606586691772),(1295,105563384447028),(1296,131957435981998),(1297,8117414164280978440340),(1298,33551491928950896100589612),(1299,9076843046387410583687),(1300,2271892347914856037619194541916176),(1301,121510263562405),(1302,563017029805056045),(1303,62129655570480),(1304,67627347927110),(1305,414377900465856583),(1306,77380144799408473029337248),(1307,9445818456959042035872),(1308,9445746396066469306528),(1309,563017031214735420),(1310,9076870067985174544455),(1311,9076838540034976899143),(1312,62126970511368),(1313,62126970707985),(1314,56631157776406),(1315,72543961702884874863845396),(1316,9445872513900345041089),(1317,9076811516241478590614),(1318,604181237950603191448037507108),(1319,74357498236005660052045889),(1320,9335174030110769184956),(1321,454917444138770437),(1322,1080990368634101844),(1323,7382507579),(1324,9076843046387410083975),(1325,968391031027835033),(1326,5030646720749273548753976197185702),(1327,22542538678277),(1328,604185167070210948325298184340),(1329,8892371100950437871782),(1330,43985028849681),(1331,62129319575569),(1332,36875705900513246224834593),(1333,8301899612818707578896),(1334,1080943079768596521),(1335,74357940935336641697374386),(1336,62129655119889),(1337,9003024534998502375572),(1338,56631627538470),(1339,9335151509363249086587),(1340,9335151500565008048237),(1341,8389320769),(1342,131951597060177),(1343,26391030702085),(1344,9076870068535266418886),(1345,633901773896676369315980345541),(1346,9261364533069014925476),(1347,1135032458745126981),(1348,8389320766),(1349,125355601207437),(1350,810732055700734004),(1351,40878426359450087458638480498427609236),(1352,60480052568151),(1353,9003002017000365129797),(1354,4612194980714644938793),(1355,6973432271944817221673),(1356,604183656060397776692957151380),(1357,62128917086216),(1358,1080994217999302821),(1359,382843355748802580),(1360,609136625549358410579149946928),(1361,62126769381408),(1362,1157561459784024129),(1363,6510305342),(1364,9261373529272213880982),(1365,53332421550112),(1366,9445872510600199241851),(1367,2535581007851702181243768159764486),(1368,604181237950323938583386914886),(1369,1026940575633997924),(1370,9445872508950931742893),(1371,50583642480660),(1372,53332421550148),(1373,54432000286740),(1374,77380587498728999716487330),(1375,307041169708493863709275947074),(1376,75869171951797976918310974),(1377,1139529467276443829),(1378,62129320009798),(1379,981897982156210240),(1380,76473561092628545058742366),(1381,626471412470813042770552012880),(1382,130299712094288),(1383,770107),(1384,794683),(1385,7584178256),(1386,1324083581899038729),(1387,563012082607071317),(1388,16912310332),(1389,68727060865084),(1390,1098981675319459988),(1391,15302434957),(1392,73752887702699021316554893),(1393,4949472510447700955404735215829140),(1394,9002970478057132277924),(1395,68725651243067),(1396,68727060865116),(1397,8187682863),(1398,1013431976379072665),(1399,6308634671),(1400,91882494784757880850841616),(1401,307042983687519092713074475052),(1402,486444287844851717),(1403,17614197983535865760865219207527497748),(1404,37480832969660160073408558),(1405,7181475876),(1406,62129185644621),(1407,68725651284027),(1408,59380540940356),(1409,59380540940324),(1410,56631426277455),(1411,55531578957860),(1412,1157493281471881280),(1413,1139543212245614785),(1414,876638),(1415,6308765755),(1416,16912916604),(1417,9003002018100078477460),(1418,9445872513900345000045),(1419,116561924366501),(1420,68723839295520),(1421,37782953708079925550268453),(1422,563009333827764284),(1423,53331616120840),(1424,108312969494662),(1425,4612140933121606918180),(1426,4501446957881608257557),(1427,626473226745202411854532853780),(1428,7859209291242790887558),(1429,1135012671898681519),(1430,9003002017000365523125),(1431,12818792542),(1432,972895727079120967),(1433,563017029335531597),(1434,10773132750418941878293),(1435,7382483003),(1436,1107989973883478039),(1437,8302030241950336450612),(1438,2271899778577775274351287710793772),(1439,2271899778577775274351287710793789),(1440,15053047628335000698926),(1441,14905446628855839596585),(1442,1085495069049110703),(1443,981902380337037398),(1444,2150168177918171692144604718940204),(1445,50583642480708),(1446,7181320242),(1447,7382745153),(1448,16040018014),(1449,831924723608170158329017245737),(1450,15034212557),(1451,110016824881920224040419396),(1452,14942340134597927993410),(1453,14610298741271156064322),(1454,18777495598732707489532599266479063046),(1455,1080987069898653895),(1456,9076798001593969721415),(1457,70126220933327874010955926),(1458,9335178535360133865660),(1459,68726725247067),(1460,9335151479123860553876),(1461,7382769729),(1462,68727060881470),(1463,508966138433806377),(1464,9445818456959444689056),(1465,8117490733720645304465),(1466,53331616104480),(1467,15089670863666976956420),(1468,68726255534157),(1469,9335065929974743187652),(1470,130307430326404),(1471,55531914371117),(1472,56631426162767),(1473,62127776063527),(1474,53331683303456),(1475,62128782958640),(1476,563017030878896181),(1477,62128715882575),(1478,53332622442513),(1479,62129655570512),(1480,563012083211083824),(1481,9335178535360133824705),(1482,76473782561672966145056988),(1483,9335065929974743072916),(1484,9445872513900143747292),(1485,42540427933790804778730351012907417797),(1486,508942496182009897),(1487,130298906689604),(1488,9076798002144061571225),(1489,126458804101254),(1490,609136020532996765652402487430),(1491,62129319985231),(1492,62129319977025),(1493,18777495608639855208526839753340338220),(1494,73753367372096930460377261),(1495,9003096605238333579428),(1496,1121526065091354820),(1497,9076770979996407218326),(1498,815243901531111464),(1499,1121523316177813639),(1500,139102718173331),(1501,1139534415213011140),(1502,9445872506202488479932),(1503,67103352950413652806238343),(1504,16040583293),(1505,75566940623003906559590578),(1506,68726725271643),(1507,4612194980714980483113),(1508,55531914567716),(1509,9003002018649834406021),(1510,9187469459386929922181),(1511,1031449123063652486),(1512,279806489139381420537086984228),(1513,9445746397716005191833),(1514,130298906689572),(1515,7584096273),(1516,7382720599),(1517,8302034753247350751377),(1518,76473450434700800018350225),(1519,6510272579),(1520,14966300734),(1521,9335097462319832539309),(1522,9335178535360133824573),(1523,4362469393),(1524,14026326084),(1525,59928753053766),(1526,8523368657784919343254),(1527,73753035317191154599231637),(1528,68726859505751),(1529,1153060608667197633),(1530,262472003526792244406432153644),(1531,9335065929974743187604),(1532,66498889919009148279898245),(1533,77379554490087314904318097),(1534,9076770979996205965462),(1535,1013429776952729733),(1536,9482766001496598986958),(1537,1153058409308528856),(1538,9335174021313602404500),(1539,1022438075987951764),(1540,292768063391268881),(1541,9445854496203099398360),(1542,9076798002144061571207),(1543,1121518367436087431),(1544,9187577559523157352663),(1545,9335137996365948010660),(1546,604184865318429938479590047876),(1547,68726724976693),(1548,73753182904656193364926645),(1549,53332622811168),(1550,348491185613331859818718580726797480648852),(1551,1139543212782297220),(1552,139102651064473),(1553,121510061416542),(1554,136903760986196),(1555,9445854485756329459865),(1556,9003002018649833898131),(1557,1040457421158785193),(1558,4990022473165680938140083596443780),(1559,130857387729065),(1560,62129789476881),(1561,1135039063399170237),(1562,131406002446470),(1563,508967236401635369),(1564,67627549253702),(1565,1121517267924459673),(1566,131956831281231),(1567,9335151498367663227076),(1568,9335137994716412084412),(1569,1107983376009314367),(1570,9076798003793396162710),(1571,1116976830227726456),(1572,6510092348),(1573,255044061170305523542269575212),(1574,968378385436033174),(1575,8412679160296561352741),(1576,62129655373895),(1577,20771378196846996932004104412875571244),(1578,626473226745130336672335659056),(1579,1153058409375604949),(1580,8892402627796626940069),(1581,62129789739056),(1582,9445872513900344942780),(1583,1153060609606721597),(1584,5132053817309347941824291428270248),(1585,9261364524271848161428),(1586,1008926177124515936),(1587,20605326119331164229889256190315462700),(1588,139103053660312),(1589,53332153065540),(1590,9445602264933595480209),(1591,122060287959187),(1592,77379554481079565961142425),(1593,262472305979671137239970709570),(1594,67077793480783),(1595,5839142991),(1596,15089733919010300411908),(1597,9482765963555997745204),(1598,906208985126926689974234890300),(1599,139100905816111),(1600,1153060608667295932),(1601,14610330274165867102252),(1602,1153060608667254845),(1603,292763115857453076),(1604,7342619381939397869702),(1605,2150158270771006118243477641109550),(1606,26391030824977),(1607,9003096605238333579460),(1608,9076870068535266394247),(1609,62129319977008),(1610,1008926177124515935),(1611,309521885859214903958502326316),(1612,508966136890007593),(1613,309519165997544756919495245870),(1614,122106119944511073196294188),(1615,589329282504707858800415850583),(1616,633901773675301922483006193826),(1617,490917101146767368),(1618,14647012043646870560774),(1619,604186074354943536044875022504),(1620,8388993063),(1621,549493036447842323),(1622,4362567728),(1623,68723839246384),(1624,9187491977934352736390),(1625,1035947774888738918),(1626,1139534415213011077),(1627,15089914069593136472110),(1628,6107619393),(1629,990895282853200005),(1630,2150190453584401461496005454520324),(1631,68727060881502),(1632,68726725238869),(1633,9445872502353861918882),(1634,508942496182009901),(1635,62129789599789),(1636,2515281263158676100723159224303636),(1637,436895898468458528),(1638,309522188201296226113074610220),(1639,563017031214809165),(1640,6375989316),(1641,981897982156111924),(1642,68723839246368),(1643,1819512527936544812),(1644,508967237945180222),(1645,4612194984565687418948),(1646,43985162919943),(1647,981897982156013608),(1648,73753035317191154599231620),(1649,14905446628856040955950),(1650,5839142919),(1651,56631627382820),(1652,42041906573286160531337529889851080849),(1653,563012082606833700),(1654,1008890439170834528),(1655,14315123785353289572356),(1656,92369244815400),(1657,508958990064410672),(1658,99516004081798),(1659,4612109407376003186714),(1660,42540427933790804778689814218214670550),(1661,106115691282594),(1662,508963388110798895),(1663,123709890871443),(1664,67077793103919),(1665,97314363203601),(1666,463926292661289037),(1667,490925348289396781),(1668,76473450434700800018735264),(1669,1157557610485874752),(1670,67074571862063),(1671,1139514621653680180),(1672,62129655373872),(1673,5111771407403501709985383521550468),(1674,9335065932723052249140),(1675,62129655259183),(1676,1135043453592985665),(1677,463924642387099655),(1678,2535563671855448907461402672087084),(1679,77380144799410672119685280),(1680,1013431426824650904),(1681,17614319690372888063741565640496234533),(1682,123314603042283878139674690),(1683,1157561458710020209),(1684,77682819079699906169593920),(1685,9335169517714511872120),(1686,62129319952449),(1687,2515298597341762042045660530327618),(1688,53330877685777),(1689,16711680064),(1690,2039872),(1691,279806489176112752157872160774),(1692,77380587498685011130130452),(1693,9445872510600199495868),(1694,74357793388417197140197542),(1695,1139547061609234532),(1696,77380587606848379209236642),(1697,42540427923887284501318277863484915874),(1698,12684369985),(1699,604186074354943536044875063464),(1700,1139544861982810300),(1701,302088502893881115386365616172),(1702,16711991398),(1703,626473529050466816413817733282),(1704,454910295635566633),(1705,42041784871399689607357053514445881438),(1706,16845037633),(1707,1153060609606852813),(1708,42540427918933106160482617329886527656),(1709,17613609744135224228829794031091482630),(1710,5192923329948036491541780325138646),(1711,633901773896676373164203933905),(1712,8301971678658546483336),(1713,16711483432),(1714,508960088904769543),(1715,16039813185),(1716,1121523316176986177),(1717,122105677222655503727239217),(1718,9445872502354197463202),(1719,122608030015634),(1720,62126769537065),(1721,9150665990445566754857),(1722,138001461330070),(1723,304565289076457720656460890156),(1724,65287897906426778783719557),(1725,1153060608063275196),(1726,436900846740561952),(1727,9335047913926496157736),(1728,122105677222671446914318380),(1729,9335174032859749687509),(1730,626472017671790775265550663764),(1731,1324114368627269641),(1732,626467482465779645785764700180),(1733,1026904281481289765),(1734,864790095777169529),(1735,1040433780048060578),(1736,2854839791713383404650417531315605282069323796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690460,get4 s2690460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364437989af0fa1 0x1f0c33f853909a6 0xc6c68d890a26 0x36426c9c7bb0f6e) (w 0x3624289867f0a0a 0x364600187c30f6e 0x365600185050f85 0x1fa43a0821d0e11)) (q (w 0x17741f782f712a6 0x1ff414982910bae 0x25aa3a0c6b302e6 0x4c447586e9147e) (w 0x2e45dc879f0356 0x1d043e485610966 0x1f343dc852f08fa 0xc3e1867f0d22))) (q (q (w 0x3ac6c48513065a 0x1f446ca87bb0f6e 0x3ac6c98d910de6 0x24cc6c686950f76) (w 0x87450687368e83 0x5c448d88eb07de 0x23cc148828f02da 0x1f3428987410906)) (q (w 0x1d0600387bb0f72 0x335c19c8d6b0679 0x35ae0b887ac947f 0x20e04180e30255) (w 0x1b5a499cd8d1265 0x148c64f4d899aaa 0x7b448581a70c3a 0x1f242fe85fb19f6)))) (q (q (q (w 0x19ac35686ab0ffa 0x2ef46bd86d70bae 0x19fc37a87b90f76 0x1f0c3e384f70f6e) (w 0x1d04499830b0006 0x88611081ec8e83 0x21c60d2869110e1 0x335a499c4210c55)) (q (w 0x2be42b54d8d848e 0x15840c389e89b23 0x16942c28706830f 0x23ac37183170c0e) (w 0x1a44289866f0c96 0xce46c6833e8cdf 0xedc2ed89328e0f 0xda4497493397b2))) (q (q (w 0x24ca0bcc179101a 0x5dc38888170c22 0x24be147829304ea 0x28342238afd0eb1) (w 0x24ce28983ff0906 0x338a6c6c3db06f5 0x28fe51f8707039e 0xe326c9c1110f79)) (q (w 0x12041b185670a3a 0x24bc32980530096 0x5e41ff828f0526 0x5e4387438d91ae) (w 0xa3c6178ce30f92 0x1ba44a986070c22 0x3bc07681310266 0x235e3e887cd000e))))) (q (q (q (q (w 0x5e43038c2f0f91 0xc84291870f0dd2 0x1c51f80ef01da 0x1d0446b87d10f9a) (w 0x193450541798f76 0x350c171828f11af 0x1edc0bc86f10b62 0x1eec33f87410d22)) (q (w 0x364c00187c309ee 0x203449941798f7a 0x16b447987d10f92 0x1c33785130b62) (w 0x3152479c1a50f9a 0xa3a497c2e3066a 0x23cc3e3493384e6 0xcc44d2892e91e7))) (q (q (w 0x108c4d7838d09a6 0x16b43e887c90366 0x1c33785130b62 0x1f0c33f81a50f9a) (w 0x5e43e388f30006 0xacc3dd87410f7a 0x58450941798e82 0xa4c0f8833e82c3)) (q (w 0x108c64c438d85d6 0x23ce4ee8d588e83 0x167c205801d0735 0x11e401b83710b46) (w 0x198433486ad0d56 0x28fe2d685610cfe 0x19ac34f8b51193d 0x19ae34f8b2f0cce)))) (q (q (q (w 0x2f72434c17310d1 0x841ab4b2f829a 0xddc1b883cb003a 0x2f760d38d4096a3) (w 0x31562d881a50cdd 0x318a5eec16517b9 0xd4c2404d4386f6 0xfdc3c1435186a2)) (q (w 0xd4e243891b141a 0x96a3c1c3170ff5 0x4ac10688ed19f6 0x26c36b8c630616) (w 0x141418586f5029e 0x23b60d3866a8ff7 0x21f248dc0c30ff5 0x25b437684a71806))) (q (q (w 0x2d0a6c9c675094e 0x365619f83390636 0x20c67480871a85 0x350e282867f0256) (w 0x365e277850119a5 0x366601f80390141 0x2b343694d9b86f6 0x1c640654acd8c0e)) (q (w 0x367e00387051b3b 0x34dc3e4879d0f71 0x367c016802717a2 0x2ac077848106fa) (w 0xc84088864b0d4e 0x1f3400385871416 0x320a3cec523159e 0x1084318862f0bc6)))))) (q (q (q (q (q (w 0x2832197c759065e 0x1ef22f1c70b01de 0x5e4061879d0ff6 0xc3e1867f0f6e) (w 0xb4146479d8fa2 0x3bc62f8c839b3e 0x4444a9869f0156 0xc3e183211416)) (q (w 0x1fea69bc5230f76 0x1bc469b87bd0cfe 0x5e406187c70f3a 0x1e7600187c30f6e) (w 0x2a6c05580271b3d 0xe1c21f835f0906 0x134c558847508e6 0x11f421184b30366))) (q (q (w 0x144c29787c30186 0x1f0c33f879d0fa2 0xaa21c3c00302f2 0x64c20f87310f06) (w 0x9c52f83ad0f5a 0x3ac0558d9f005a 0xd7c4b58ce50906 0x24ec2398671087e)) (q (w 0xc3e180c30a0a 0x161c23e84b30a26 0x31543dc86910a5e 0x1e741c3878382f2) (w 0x1ee44bf8980870f 0x1f0c6c987c70576 0x5e41c380c30006 0x14145ee866e8f3b)))) (q (q (q (w 0x30c6c987c70cfe 0x1f0c2d786eb02f2 0xe1e1c3879d0006 0x1b9c47586a71755) (w 0x19be49783310842 0x2a823cec0db070d 0x23846a185d70ae6 0xb8c6ad83368ff7)) (q (w 0x321c0b280230ff6 0x1dbc1ad824d1486 0x114c33686690eda 0x103c2a8402386be) (w 0x170c2d3841516a2 0x1ac52c805d075a 0x1a4407a81ab021a 0x1fee254847306be))) (q (q (w 0x4424bfc03f11e1 0x93453f8d9f0156 0x12c3fd80230ede 0x10fc34880070006) (w 0x25fc15c835f0cda 0x11d422984510292 0x13dc25484730cfe 0x8c3fd878a8047)) (q (w 0x11cc0a482b912fe 0x11d422884530cda 0x8e33f84a909ee 0x12e12682510f2d) (w 0x19ba055c0eb0221 0x25d419b869f05d6 0x19be29183211416 0x141415c881d049a))))) (q (q (q (q (w 0x22c4456867f000e 0x8e3ce83870046 0x1dd2034c41300d1 0x1a42d3476f856a) (w 0x29ac3fd4069872e 0xae448888591486 0x290c3cd497f856a 0xad4488815310b2)) (q (w 0x25fc3b78039021a 0x1144229866d09ee 0x12a45cb835f17ee 0x25fe15a885a8073) (w 0x3ac52fc5230905 0x1e745fb843f0072 0xe601183870952 0x120c2238a0d065d))) (q (q (w 0x29ae15a884e8f3b 0x8e1c380230072 0x24da01ccbe5066d 0x293a5d5c3870006) (w 0x1f941bb82b90b86 0x114c336843f0d22 0xe1c2548b9717ee 0xcf409d87fa949f)) (q (w 0x24f415c8317049a 0x114452781ab0552 0x2eac5fb86710cda 0x12a427b88410d22) (w 0xad441647fb870e 0x20dc1c387fb149f 0x10fc52f47fb8046 0x1fec0758a8d1796)))) (q (q (q (w 0x8c41b84f70952 0x2c9a011c67f070e 0x1fee37389530d3e 0x34e252fc2e313e9) (w 0xd5c5bd4a8d8186 0x5c01083cb06b6 0x15bc3c98431003a 0x1bc425484f70ab2)) (q (w 0x8c5d5c149164f 0x175c4344be5870e 0x31565cc86d31152 0x2024549c0c31525) (w 0x15aa672c67f1a72 0x17c44548d3782e6 0xb8c6414d438bae 0x19246a186db0ff6))) (q (q (w 0x254c07680ef0d3e 0xc8429181111416 0xae440e80030cfe 0xa4a3fdc505070e) (w 0x2d02502c809140a 0x1fec5354b418e76 0x1fee0118be5070e 0x1fec41b8bab070d)) (q (w 0xdec5bd40238046 0x33e438e86690ff7 0x37408185ab0ab2 0x364c6c184f70dda) (w 0x19fc255896d0d12 0xe1c15e80228207 0x223c003866e8047 0x20640018893049a))))))) (q (q (q (q (q (q (w 0xc44484ff0572 0x167c1e885a294d7 0x269c0c982a90b86 0x196c32f867d1116) (w 0xae440c824d14d6 0xc44980ab0d22 0xc1c380231066 0x5cc29f856a8157)) (q (w 0x248c36c888b0bae 0x1bc400182e309fe 0x14fe46b896687a3 0x2ebc2bd84fb162d) (w 0x19f42b085a918c2 0xf4429f88fd1116 0x2ac31182b91032 0x20cc44483870d66))) (q (q (w 0xe1a055c0030046 0x19f45d743d1856a 0x2ac1e8884a8a7f 0x8c4b280030046) (w 0x141440340ab8006 0x1144238465f81b6 0x2c0a46bc67f09de 0x2f2c5be48fd82e6)) (q (w 0x1b5c491866908e2 0xc2c33f85050f7e 0x17c42d489d094d7 0x2a4e549895693a3) (w 0x14bc23e82b50965 0x10fc3278a4c97cb 0x2f345be8470949b 0x3172630c67f0da6)))) (q (q (q (w 0x1c3262ec67f0616 0x1a5c630446f88de 0x22aa34bc6610cc6 0x20dc40e88a911fa) (w 0x31860aa8b2691fb 0x19fc672866918a9 0x320e1af895698ab 0x350e33485d708f2)) (q (w 0x315417186d70db2 0x315633f8d390186 0x19a43288bd51729 0x13dc33f8ce512ce) (w 0x350c36b4d5b82e6 0x30c6ad82e3177a 0x350e27b867f1a72 0x2fca6adc66908e1))) (q (q (w 0x103c3214da18be2 0x11e26d1c42d1a12 0x15b2134c58304d2 0x32820bac17506d2) (w 0x14046324ca185fa 0x2f2c3fd4da589de 0x21023fdc4f70cfe 0xe5c2d34da78fee)) (q (w 0x306230ec61d0352 0x2e6449187170cce 0x1fea38bc5b50be2 0x1b5c2fb8c198cd2) (w 0x13dc33f830b177a 0xd161a285589b53 0x28726d5c6d71abe 0x1fec238871d068a))))) (q (q (q (q (w 0x19fc6d48dab0cd2 0x19a45bd434589ee 0x2ef436b8b7d1b53 0x2c0a14bc29701ce) (w 0x25ec0df4dab8bae 0x19fc14b4dad94da 0x1c7460c429789ee 0x357e27b867f1abe)) (q (w 0x2e646d7c6611b05 0x30126d8c4f70b6a 0x129c27b867f183a 0x1aac54188d6980b) (w 0x15cc6d448d78cfe 0x13dc33f8bbd0dae 0x30761e5835a9507 0x2e43348d57003a))) (q (q (w 0x13dc5a88b7b1772 0x1b5c5418dae9b53 0x2a0e25384f70cfe 0x2c0c1b18b7f15e5) (w 0x15740b987ef12ce 0x2ad655a8abc9b5f 0xbc5a187df0e1d 0xa4c329827304ea)) (q (w 0x5cc57d89671012 0x204c15a87b8957b 0x111c3098dae9687 0x2a4646f8a910ca6) (w 0x146c5a183510d66 0xad43c14db38c46 0x1f2a3c1c8211026 0x36de1e88db5856a)))) (q (q (q (w 0x2bd46cf4db98506 0x120c2eb80ed15eb 0x19ac52686d30fbe 0x14145ee80db1a72) (w 0xc6dc8853070e 0xa0c0b9851b0cfe 0x36cc14186950f06 0xedc63c8dae8f07)) (q (w 0x2a441eb83690a3a 0x22ac47e87ef071e 0x31546d280ab07da 0x1e0c43388ad103a) (w 0xe3e14186230d66 0x23ac18b8d7518b9 0x291446f819301d6 0x22da3c1c51312f2))) (q (q (w 0x22a4428878307a2 0x7aa1c7c283071e 0x19ac48e41eb8a26 0x19fc2828bdd1892) (w 0x2bd21e8c8210a26 0x3bc60d8aef15f2 0x50407689771a72 0xc35985050222)) (q (w 0x7823c1c513161e 0x1e0a0f0c513161a 0x31dc4dc47838c46 0x7ac3c183d091fb) (w 0x141462a41eb871e 0x7820f5c1eb103a 0x207c0f0c513161e 0xe3c0f588a910d6)))))) (q (q (q (q (q (w 0xe3e120882c83d7 0x20da1e8c1eb0fee 0x8d419e47838fee 0x1a9c46f89b8923b) (w 0x20bc0f04a91888e 0x7ac1e887f71022 0x318a0f0c1eb0f06 0x19fc69c86d30186)) (q (w 0xf463fb882c83d7 0x306c0068cb909cd 0x24723c1c5390a76 0x2fcc409491d863e) (w 0x25e459c8a4495eb 0xa0c4e88bf310a6 0x19842f8895b0cfe 0x1a7c37383171246))) (q (q (w 0x2fa24adc5131732 0x9941af864311de 0xc244e887dd04d2 0x248c2f8867f060a) (w 0x2e6435686690cce 0xc14188882c860b 0x1a7c371860712b6 0x14142898b991246)) (q (w 0x35545cc430583c2 0xc160f083050a0a 0x7b2477cda103c1 0x282c427495b84be) (w 0x2e6434f830511de 0x204a0f0c50503c2 0xc2c42843058616 0x25e6171886911df)))) (q (q (q (w 0x343a57ccd870371 0xc162eb830512f2 0x167c2ce81a90735 0xbf441081a98b86) (w 0x1f6441388131422 0x3394477497988fa 0x6a417e48ef85c6 0x23bc41687dd141e)) (q (w 0x144c371860712f2 0x198433386690d3e 0x19fc23e83050da6 0x6a60f083110d2a) (w 0x2bd44778bf31059 0xee443c86cb0cd2 0x7840d483110cfe 0x54412d41a98a0a))) (q (q (w 0x10a409d865e860b 0x1f6433f83050f2e 0x1fdc1c346d3904e 0x284418b88210da6) (w 0x19fc36b869f0dce 0x141423e89f9104e 0x2a4c69c46d39026 0xc141c348798cfe)) (q (w 0x284421488b70f4e 0x1a7c28987f9117a 0xc143cc47f98dae 0x1f745078429070e) (w 0x175c3fc88791082 0xc5c37186690db2 0x1b5c34f85130dce 0x284445b43058cfe))))) (q (q (q (q (w 0x5e45078879148e 0x11e423880c3020e 0x4ec1008603143a 0x1b9c3718317060a) (w 0x19a436c85d70a26 0x1fdc33f86d70d3e 0x5e60f081a90da6 0x5e2100c2010c05)) (q (w 0x21e41e841798a0a 0x1b6436b85d70cd2 0x5e428288510cfe 0x5e60f081a90da6) (w 0x21ec45e8abd1081 0x2f643ab41a9849a 0xc1619f87070c52 0xc1441387f70351))) (q (q (w 0xcfc29d8c1b001a 0x5042898b0d17be 0x6a60f0817905c6 0x26bc09d865f0f71) (w 0xc1623e882713f2 0x26bc45e88791b4d 0x1b6436b85d70cd2 0xc1433f853909a6)) (q (w 0x5e40d481410a26 0xc44687417983c2 0xb1e14182c68353 0x2b342d343058d2a) (w 0x158434881a70cd6 0x2ac41be838510a6 0x141466180db0846 0xc143f085130cfe)))) (q (q (q (w 0x7840bc830b10b2 0x192c46f43058352 0x1f42214ca1107a3 0x356c36b465f856a) (w 0x28443e5466b8cfe 0xe1c28286d70d3e 0xad43fb85130cfe 0x1b4e18281e10cbe)) (q (w 0x28440f688ed10a5 0x1b5c2fe869f0d5a 0x1f84289867f0db2 0xc1436988590a0a) (w 0x1d5a0bcc17903c2 0x306c66b800d1522 0xcfc11f83390a76 0x233443d82e30a26))) (q (q (w 0x5e40f08141104e 0x10a4410430593ce 0x5e40a083048da7 0x14e42698d88860b) (w 0x5e418285130cfe 0x35620bcc1790282 0x161c51785d70b82 0x2c52182c6950cfe)) (q (w 0x19fc67288690cd2 0x8c18288aa8e0f 0xc4c41b87071152 0x213c12682e30fee) (w 0x20740f088b10616 0x2842182c50502f2 0x1a7c01188ab0a46 0x5e4458867f0dae)))))))) (q (q (q (q (q (q (q (w 0x14143fb830503c2 0x23843348ae082f3 0x36c0a387ff0256 0x78618585050cfe) (w 0x1ffc54589cf11c1 0xc1607283490256 0x204c37981e10f71 0x1e0a1a4c52f02f2)) (q (w 0x208c40a80030d66 0xd240a0847d13f2 0x283407685e28693 0x6a4571882c8bc7) (w 0xe7c3cd8809028a 0x1414428867f084a 0x5dc3d641a981b6 0x1d0c0ec873105ea))) (q (q (w 0xe8c30b87810f12 0x120c4b5805311be 0x8740d4851307de 0x111c5538bd912d6) (w 0x14e429d800d09ce 0x215458480031836 0xd2435986230a26 0x14bc0bc86f310a2)) (q (w 0x14e0988aa6801b 0x20fa0d4cb07157d 0x6a429b841f0746 0x120c46f8c7700a6) (w 0x5cc52687df12d6 0x141406d800d143e 0x2154584867f0006 0xd2435986230a26)))) (q (q (q (w 0x14bc0bc86f310a2 0x14bc0bc86f30f7a 0x1bc1b48a9a801b 0x6a60f0870280a7) (w 0x3429781790d2a 0x120e00687d105eb 0xc2c282867f0609 0x18245648b6e860b)) (q (w 0xc2c18283870f96 0xbd4241867f0a0a 0x3429781790692 0x14bc0bc86950e06) (w 0x144c17a87c9001a 0x1acc55f896e801b 0xbd6003800d0006 0x120e0dc87311b0d))) (q (q (w 0xbd60068cb905e9 0x5bc324855d1371 0x2c1c1ea85690e0f 0x1c1c2b8474387b2) (w 0x14dc1e983cf0ad2 0xd2400682f50e86 0x35f217acb0d0c46 0x1c0c00682f50282)) (q (w 0xcb429781790d2a 0x2a6217ac513001a 0x141433f80e50622 0x14e448f8abe8693) (w 0x3400186b31afa 0xbd4289886b1172 0x306a17ac00d0282 0x3428982f50282))))) (q (q (q (q (w 0xbd61558386801b 0x15844e88d471aa5 0x211a383c5f10b52 0x2ebc3208c5904be) (w 0x237c3cd88530b52 0x111c5ec8607084a 0x17c433f800309ce 0x21543f08b09001a)) (q (w 0x14e42698d7d0de6 0x188c289853b082a 0x190629781790d66 0x185e371821d0c2d) (w 0x1c0a3a1c64b11d6 0x1a542978783856a 0x108c46f88c705ea 0x139c22386950e06))) (q (q (w 0x14ec29c8b0d1afa 0xd4429781790c82 0x11ca17ac6b30006 0x144c17a464181b6) (w 0xbd42898c1a85eb 0x11fc567879c85eb 0xf5454d83a700de 0x108c0038447157e)) (q (w 0x15fc2b085c08f13 0xd7c2eb816b0b06 0x1c45328631037e 0x11fc1a9479d849e) (w 0xeb4558806f070a 0x23ac32586e3043a 0xd4e21f847906be 0x1e1c3a181311489)))) (q (q (q (w 0x31ac1a9841f0eae 0x111c475847906be 0x16721a9c007087e 0xabc34887070c6e) (w 0x214c2b088590b52 0xd4c24088df06fa 0x5e433f850501b6 0x244417a800d0a5e)) (q (w 0x1a5469382b510aa 0x144c15a852f02f2 0x5e437987d105eb 0x15cc47043538a5e) (w 0x198c33484730b3a 0x2b2c56180e50c0e 0x1f2c1858561070e 0x1e24240837d0cfe))) (q (q (w 0x14dc26983ff0852 0x108c00186b3161a 0x11f434a84b30f72 0x341a985130a5e) (w 0xbd617a87bd05ea 0xd4e40986f3104d 0xe143278051090d 0xa0c678405191be)) (q (w 0xcfa23fc8210e0e 0x11fc4dc823f1142 0x12f424088df0746 0x1acc20b84e7088e) (w 0x1c006867f0006 0x5e434a832d0e06 0x134c5868c1b0a5e 0x14ec20a82f50a72)))))) (q (q (q (q (q (w 0x5e434a8d270a26 0x11fe17a832d0a5e 0x15ce2d481ab0b49 0xc3598d7d157d) (w 0x1c1e58683511836 0x1f2c30385730f3d 0x237c5ec8bb90172 0x1a5423e84b3088e)) (q (w 0x12041be84d30a5e 0x1c0c29c8707088e 0x3429781790d2a 0x144c17a847f065a) (w 0x1ba2006c2f50282 0x1bfc3ac40b9864a 0x14432584470e5a 0x3217acb0d11be))) (q (q (w 0x172442b447f8572 0xac1b745738b8e 0x2afa015c3ab074e 0x306c17a470787b2) (w 0xbd614183870f96 0x343a1c1af122d 0x340d782f48f13 0x3217ac47f000e)) (q (w 0x11fc17a87bb055a 0x363c481410a26 0x15ea17ac3870f95 0x2fca23fc3df07b6) (w 0x350c42847898de6 0x2c9c63089471026 0x350c3dd47ad9312 0x26243d687b90f92)))) (q (q (q (w 0x1ee46a187c88f5b 0x1fda3fcc6f10fc3 0x1fe43dd483f8de2 0x282c29183d08ff3) (w 0x340bc898907a3 0x2c9a0bcc00d1156 0x36843de48579292 0x215c378800d0f5a)) (q (w 0x5e441f8179001a 0x5e45d587f88f5b 0x1fe46aa89128ff3 0x1fdc3d6817909ee) (w 0x10a20bcc1790de2 0x22ac45887ad8a46 0x2dea3fcc179001a 0xe9c46f835f087e))) (q (q (w 0x15642a984150a16 0xe1427b81550952 0x215c3d687d090af 0x21a63d6885890af) (w 0x36dc429485790ae 0x215e3fc817910ae 0x215c37a886910a5 0x1fdc42bc7f902f2)) (q (w 0x21a437a89e290d3 0x154242bc7f910ae 0xf4442b48698952 0x21e60a9855090d7) (w 0x21bc27b867f0cdd 0x19be463824d1186 0x208433782af1075 0x5e43fc885710d6))))) (q (q (q (q (w 0x12ea0bcc86b0f96 0x16c15444bb8cfe 0x1fe61238a2e8cdf 0x1d0e1e8874302f1) (w 0x1d0c3e582b902f1 0x1d0e19389e482f3 0x5e242bcb7f05f1 0xabc435c00d0156)) (q (w 0xcda006c00d0f8e 0x2a7414d48a1863e 0x20fc00648df8db6 0x15341a4483f90d6) (w 0xd26006886b0fee 0xc4446f83e30db5 0x2fdc5cb86690ce2 0xd2443584f70cfe))) (q (q (w 0x21ac072800d107e 0x12ee0b184ba8693 0x153600d816910e1 0xd261a482ad10d5) (w 0x1b6c41fc5790535 0x23e42bc86da90e3 0x1dd4563861d0622 0x114c228837106ee)) (q (w 0x2e5c33186690ce2 0x12a406f8905057e 0x13dc2b0867f0d66 0xddc2c1461d8506) (w 0x1874141821e91bf 0x5e41a4800d10d6 0x18761888870843f 0x24145cb86690ce2)))) (q (q (q (w 0x13dc33f84a901be 0x21c6188886a81bf 0x44246fc18b11bd 0x361c395800f01da) (w 0x2a82007c5870422 0x1ab436d85d70aea 0x1b40c9800f03da 0x1a440df81b900de)) (q (w 0x158433f87d1049a 0x5ac27b8c4102f2 0xd240c487b9000e 0x19fc4388add10d6) (w 0x3410f886b01be 0x12ec43580e50692 0x88c0e6400f90d6 0xdc0f68a590b0a))) (q (q (w 0x199413e827b06ae 0x11f451f861c806f 0xdc006867f09ee 0x60c43581851856) (w 0x158400785ad030e 0x19ca006c1790692 0x39400640378d22 0x16b423e854d10d6)) (q (w 0x360bc8349001e 0x3e37586f310b5 0x10a206fc42910b1 0x3c46488d91a52) (w 0x144c06f885282f3 0x5e447f86ef01bf 0x2f945354179801e 0x36c526896a8307))))))) (q (q (q (q (q (q (w 0x210c0b983850a0a 0x22cc45f88291192 0x7aa0c2c00d0cfe 0x61e1af85d70a0a) (w 0x2c0a0c2c2bd0309 0x61e0b987ef030e 0x1f4a0f5c5d717e5 0x144c214421f801a)) (q (w 0x1f2c0c387c884f7 0x9ec3e841878f72 0x16f40e08d8484fb 0x61e0c281868693) (w 0x343e986eb04f9 0x6143e58187030a 0x1bac346834884fb 0x9f445588a91166))) (q (q (w 0x1eec0068003030e 0x2eac3f04185830a 0xee429641878de2 0x33e42a786690ff6) (w 0x13dc33f8d5f1aba 0x70446c427d8952 0x9f437688bf0383 0x1a7213ec00d08fa)) (q (w 0x1f4c37684a70d2e 0x19fc0c385bd04fa 0x6160c284f7001a 0x340c28d4d1191) (w 0x61e4b18842830b 0x1fdc0c2c00d030a 0x1bac15787d284fb 0xd26006827d030a)))) (q (q (q (w 0x3413e8aa502f1 0x5e60c282b10692 0x1bc445f81c11191 0x340bc827d0dda) (w 0x19a46cd847882f3 0x31244248c5f011e 0x97c0a286430bee 0x109427387b1096e)) (q (w 0x306c29c8415082e 0x36c6a0861b0a76 0x19fc00186b30a0a 0x144c40588d110fe) (w 0x216c0a0800d070e 0x1fdc00681790306 0x60e4be88d8811f 0x7841c34185801a))) (q (q (w 0x20a40c2885b0fee 0x22cc0bc808f001a 0xc14381408f801a 0x6140d48386830b) (w 0x1a20c2c08f02f2 0xd6c42481ab00ea 0x11e4603845308a2 0x4ac432808706f6)) (q (w 0x10943d881450106 0x202c62482e3126a 0x2e320d4c0db0d22 0x19fc0d441438286) (w 0x144c0a0853909a6 0x5e40068283070e 0x7060a287d28353 0x2b8c0e081430f61))))) (q (q (q (q (w 0x19fc28280e50622 0x6a44218513001a 0x22cc0478185001e 0x159c0df400f801a) (w 0x108c1268a9b1932 0x50e4a78bd0811f 0xe1a0c2c2bd001d 0x3c0bc81850562)) (q (w 0xa5c0818386801f 0x11f437684a71b26 0xabc10f800f02f2 0x5e4007852f0046) (w 0x8e69b88b8801f 0x40e46684230ae5 0x1db20c2c1731791 0x6a600e80170042))) (q (q (w 0x706227849b091d 0xad442a83210dc9 0x26a0f0c5c90b9a 0x934316421f8be2) (w 0x9f630c8a8084bf 0x367a0f0c1e10f99 0xa5e003870b0742 0xaa2182c55b0af9)) (q (w 0xf5c2f5434981f2 0xf0c3c9843c87af 0x13ac5e944bb877a 0x2d140b281ec89cf) (w 0x123c606839d0b42 0x195c2fc86390c6a 0x46c6bd86d70db2 0xf0c22a8955022e)))) (q (q (q (w 0x13ac355854f0aa6 0x14b600187c48237 0x167a08dc4e70236 0x53421e454d854e) (w 0x153c1de83c30236 0x1f0a08dc4eb0aa6 0x3442644bb8976 0x53425d45739096)) (q (w 0x13ac2a9854f09ce 0x24404f411b8236 0x3424d87c48977 0x20e2273c11b0f86) (w 0x19ca2c2c9b71332 0xd2a2d0c16702d2 0x173613285f919f6 0xd419480110975))) (q (q (w 0x180c042826301d2 0x173421e87ff0402 0x26c08b86d70cfa 0xef41e1895d0616) (w 0x128c4aa86ab07fa 0x1bd42aa811b0936 0x22a01ac52709d6 0xc2c403812b165e)) (q (w 0x542d080e90cfa 0xef401a81dd003e 0x1a4c35584eb07fa 0x46c24d84a308aa) (w 0xd60a786f50a4e 0x77641980031069 0x80645280031249 0x12ee00680030ee5)))))) (q (q (q (q (q (w 0x168601a82b50a59 0x49440c80c30ff9 0x139c44584cb0566 0x19f410082b50b42) (w 0x317436b85d703ba 0x1104185809b029e 0x1aac27583fd006a 0x175c04d40358dea)) (q (w 0x110644681731606 0x1bd41fe838703ba 0x210a1fec00d08fa 0x139e41989c1001a) (w 0xff22d0c2b71129 0x206444585a109fe 0xacc155838702f2 0xff433e8a4887fb))) (q (q (w 0x368c2e043fd8dea 0x23cc15b834316a2 0xd418486cb04d2 0xaac33386590566) (w 0x9a633484f70dea 0x96c1a58d030f61 0x17f446488d919f6 0x9a436c8a831882)) (q (w 0xe1c32c800d09ee 0x1e82134c6f50556 0x1d6c131889314ce 0xc5c185834b0466) (w 0x87c4468a550dca 0x1bd4155838704d2 0x87e1fe86ad0d3e 0xacc40c84411115)))) (q (q (q (w 0x87c15584e7070e 0xaac1c38179065a 0x202a0bcc2b3043e 0x87e3f6800d056e) (w 0x5e610f814f02f1 0x53c50e856f0795 0x126c5dd84f70616 0x87e37a87f10fda)) (q (w 0x98e37a849b0689 0x226c69c867f1235 0x13dc13188351036 0x14a468442638dea) (w 0x1ffc1f4809704d3 0xc2c04d814f0256 0x222c37a8d390186 0x221c40c883309fe))) (q (q (w 0x5e4155821f04c6 0x1e743d04263806a 0x15544498415085e 0x206434a867d1a12) (w 0x17ec04d43098a52 0x13fc0a78309012e 0x221c2d080350dea 0x30b2184c26302f2)) (q (w 0x36a429481c118de 0x1a4c227849b196a 0xc2437a80350f8a 0x5e401a821f04c6) (w 0xd9458041798566 0x87e16086e48383 0x2972131c52d02f1 0x1eea184c37d0c0e))))) (q (q (q (q (w 0x1bd43dc87c91a72 0xace15984ff0556 0x201c1f482691215 0x53c15980c30256) (w 0x1bd427f830b0136 0x492134c263006a 0x33ec074876b0176 0xd41e58021002e)) (q (w 0x53c0bc82ab08ba 0x1ab404d85fd0bf6 0x19f437a830b0dae 0x49401d808a81d3) (w 0x100424c80bb024e 0x3a42948555085e 0x17ec2fe86690d5a 0xc2c04d814f0dae))) (q (q (w 0x98c34980350dea 0x5946c740358cfa 0x1e7201dc5610b4e 0x1ee43c887d114fa) (w 0xd601a82688117 0xd204dc3251a01 0x1a4c38f403589fe 0x2d1c00180968177)) (q (w 0xd615a803481d3 0x841e583571775 0x10cc5ff8097003a 0x5e62948bfa812f) (w 0x46a131c6571201 0x198455442698a4e 0x1254263852a8567 0x183c37443438922)))) (q (q (q (w 0x3ec1ab43458a2e 0xbbc19f43cb81fa 0x1c0c36c43fd847e 0x131e178860a8883) (w 0x139e33086691581 0x168634380e51259 0x115c14080fb0181 0xd641ad848e8183)) (q (w 0x1b0466686ba8b9b 0x182e001884c8c07 0x109c3ce45738ae6 0x1cec3bf85ee8c3b) (w 0x18d62d585808bdf 0xcda31cc24b1919 0x2de4494466585da 0xc00688888d2f))) (q (q (w 0x61432781ca8d83 0x5940b485a2830b 0x20d400681dc8ddf 0x1dae37b8c0a8e3f) (w 0x1e763db82bd1015 0x14fa0b0c5ab02c1 0x6c09b453f8be2 0x11c209bc16902ca)) (q (w 0xf5403947e189f2 0x12ec53d880e80e7 0x6c00a801f0eea 0x1fee1ec8c728fdb) (w 0x5940b3832b0691 0x1e720b3c1e903c6 0x2e8c24a41e38fda 0x113c34980f91402))))))))) (q (q (q (q (q (q (q (q (w 0xe041d3432b893e 0x17ec2c143499702 0x1e3434981668f3b 0x6e00f801b002a) (w 0x6a0b3c3f51251 0x173a00dc7b703c6 0xe2438541e3818a 0x31422284668b9f)) (q (w 0x6c15a87b68fdb 0x5a40b18a028fff 0x201e211899282d3 0x239a405c3c30d61) (w 0x123a407c3610bbe 0x135c5b3486b8d26 0x22e627c847290e3 0x15ba0b0c68902c1))) (q (q (w 0x19aa466cda9023e 0x156408f8bbd16fa 0x239e27b887d1abe 0x23b629384e90aa5) (w 0x239a2d0c4f90b41 0x177c35d48ef8936 0x203e270880e91e7 0xf1c2e684a31929)) (q (w 0x14aa2e6c3bb0782 0x1ffc1e383c10946 0xd64349849491f3 0x23fe07c87ff06b6) (w 0x1a4c24c48f991f2 0xd6c1ac80f911f2 0x24063cf88f98ffe 0x168c2ce82290c3d)))) (q (q (q (w 0x142c2e6879e8453 0x241626e85368b9b 0x2cb248dc6790fc1 0x288a48fc68709a6) (w 0x80e10685830406 0x72c2b8828b1639 0xc5a3420d86ca 0xf1c1dd83c11202)) (q (w 0x246a4aec7ff125b 0xd6c1ab891b894e 0x25be4ae87730ffe 0x14dc269869b08e1) (w 0x144c3c786890452 0xd5c1ae862304f6 0x1dcc33c835b06b2 0x108c4808b4712ba))) (q (q (w 0xeec1e0896f18ca 0x170a34dc7ff078e 0x25762d3859d034a 0x3194254810b08e5) (w 0x1f824b7c4d309ae 0x143429b47e18952 0x1a0c3f08c650846 0x1a8c4b789eb1566)) (q (w 0xc3b9835b06ae 0x24045a384bb0f0a 0x1ffc1e383bb0782 0x1f863cf869b1102) (w 0xf0448081b3168d 0x6ce3ff83c70776 0x181c0cc895d0f1d 0x1dc42ec862b182e))))) (q (q (q (q (w 0x42c23c86570d06 0x137c48f87e505be 0x188c21181b309a6 0xd641ab834d06ba) (w 0x1e14001877306b6 0xf044808b470976 0x22043ff83c70776 0x42e3f0879f0d36)) (q (w 0x42c63284a90c81 0x2d1c00187730f3e 0xf1c1dd83c11202 0x319427c87ff06ae) (w 0x2d1c00187730216 0xf1c1dd83c11202 0x12a445c410b8ffe 0x1e14350810a8367))) (q (q (w 0x2d1c34d88810976 0xf1c1e083bb1202 0x149c606410b8ffe 0x19cc26780208c83) (w 0xb7232bc5610726 0x246234dc99f08a6 0x1f861d08b870c1e 0x6fc0dc8a2f1b0d)) (q (w 0x73c65681f703f6 0x1c0e88b0f1b02 0x1f843de872f0f9a 0x1e323f0c0070f9a) (w 0xbe2440c0f101ea 0x259a165c2cb0d42 0x4f419f42f993de 0x21f248fc24b1173)))) (q (q (q (w 0x1a7243ec4a7180a 0x198c33483e31736 0x19fc23a847311ee 0x24e049846491ef) (w 0x257620f84df0a79 0x11da13ec39304f9 0x101c04f447794c2 0x17cc2bd409f814e)) (q (w 0x19961268664880f 0x25be205840f0921 0x25e634783931429 0xcfa4c4c4f51a3d) (w 0x21b24c9c1fb03ea 0xb5409549b98ac2 0x106469742d58246 0x273e2938c449383))) (q (q (w 0x279621686f70a9d 0x18d633b85610c69 0x6ca4f3c4f108e9 0x7c414941b381b6) (w 0x19d469f49ef83e6 0x280e09e8c0893f3 0x130c20183dd19a5 0x24de49b8474941b)) (q (w 0x2856218842d1675 0x288e219842f19a5 0x153c07f84010921 0x22207fc5290ade) (w 0x20d2044c3bd09fa 0x8bc0484a3f94f6 0x29163078d1c845f 0x1f9607b80f30fc9)))))) (q (q (q (q (q (w 0x273454d806d0721 0x2d5c0e54a478846 0x345468f8cd29493 0x334a526c269146a) (w 0x23ba52cc42d0862 0x1562477c6ed196a 0xaf43dd4a5d829a 0x2dc459d855294c3)) (q (w 0x17645b74a65946a 0x326c27186ba94cf 0x29ae1c483a889c7 0x2c0a53ec13311c5) (w 0x2a062ee8a2f03e2 0xd2a3afc3990ebd 0x108c3154a8b85f6 0x2a4e12186309523))) (q (q (w 0xb7433984cf0d61 0x97417e875a9533 0x9f6347827c84bb 0x8ba3adc45d126d) (w 0x12a40ee422f8826 0x1a0c1bd44138946 0x11cc23a83db1537 0x113c24f848e953b)) (q (w 0x134c20a89a29543 0x13fc554c837154b 0x2af63498ba09567 0x1872560c3dd1675) (w 0x159c41c8561078a 0x6fc52086310326 0x20441278071037a 0x1a5a1e2c8410d2a)))) (q (q (q (w 0x1a8c352823d0492 0x17644f586310c92 0x8f46178838847b 0xfb420a883d105e) (w 0xf142178799080a 0x1014200842f0f32 0x210426984151582 0x20da11ecab3108a)) (q (w 0x63e420823d031e 0x63c41a868f1541 0x10e45af83c30a12 0x2acc1ee8a0d047a) (w 0x63e5548a150f76 0x299211ec36108d5 0x15242a58a0d0a8a 0x20b2124caa5106e))) (q (q (w 0x30c4317831710ea 0x23ec5078b6d05c6 0x152c2768a230f32 0x210426984150a92) (w 0x21140c7883b0492 0x113c435418f9566 0x10e45af83c30a12 0x9241ee8a0d031e)) (q (w 0x127c3dd418f9566 0x151421c83c30a12 0x2acc1ee8249031e 0x1f8c27c8836831f) (w 0x63c41a80031066 0x61e0c384d3082a 0x1a2c24e844f091d 0xae3a5802a831f))))) (q (q (q (q (w 0x11d2124c60919b1 0x244a1e2c4731536 0xc84373869f09fe 0xf764228035105a) (w 0x100636d86330dad 0x27d212ec6f304b9 0x1ed44d1448f990a 0x1b9a2a4c4db0a13)) (q (w 0x9ac636454b938a 0x18ce5878c4a8acf 0x9f234bc36113bd 0xc7c39d427d8b52) (w 0x1b8c3df86a9105a 0xe9c26983f70dd2 0x145c20b877f0a6e 0x20f44178af30bda))) (q (q (w 0x15242eb86b30c46 0x2ae45e4856903f2 0x185e30b86e68a93 0x241c883a70a62) (w 0x1c643a887810192 0x2639987590e6a 0x105c37183f7074d 0xe441d440c98a2e)) (q (w 0x243a88001004e 0x263c0e580c90eb2 0x1924327855d0d2e 0x20bc4db8ab90a92) (w 0x188c38f847d107a 0x2653088431072 0x113c24f8d97126d 0x1c7c0048833124e)))) (q (q (q (w 0x123a2a4ca611086 0x20b4669813b0bee 0xd468a8269149a 0x152441b8c7b0826) (w 0x188c53088430e3e 0xeb40278390891f 0x105c29b4549874e 0x61c2a946978a2e)) (q (w 0xe645f641878aae 0x9ac37d81008e97 0x17e06e805e8203 0x2532288c5111251) (w 0x365c3ad47bf81b6 0x1d6e24f844f0cfe 0x1d6c42289a9149d 0x3e4227869317fa))) (q (q (w 0xdea3adca01093e 0x2d41ac47e396aa 0x63e0c78c0f0abe 0x1eea0fbc1f70ae1) (w 0x14a4669455f8eb6 0xddc589486b8a4e 0x63c1aa48758d06 0x63e227849d179a)) (q (w 0x882493c4171709 0x8b430f422185b2 0x4c06b8088926f 0xf941bc40898292) (w 0x17644cc43e5807e 0x3c43b9494d86ca 0x11245ae40f581ea 0x8740e24999888e))))))) (q (q (q (q (q (q (w 0x2f64471861707de 0x1c220e2c6a10a3a 0x1c4a18cc31d0632 0x8b415449c5854e) (w 0x1a440d38095045b 0x158461a886c93bf 0x33824f5c4570032 0x1a142b082e1052a)) (q (w 0x115c22986690026 0xa844f5859e85c3 0xa862b0869105c2 0x102c170c0fb0735) (w 0x64436859f0552 0x9e4150867305b6 0x27ae34286910ac2 0x271406a829917dd))) (q (q (w 0x1a4415082dd13d6 0xa6a150c6850ac2 0x6242be820b01a2 0x9e42b081a703da) (w 0xb76150801f0d0a 0xa642be85f5126d 0x2d44ef82a903da 0xa8400f868504f2)) (q (w 0xb742cf886d0816 0xa6a05ac6910ac2 0x1a140c4857d0416 0x271653d88988417) (w 0x82c0f682e113bd 0x21b42cf840b016a 0x6400f82a105ba 0x7e13c85610d22)))) (q (q (q (w 0xa6c0f6845b14dd 0xe6c5f785f50786 0x1a14008818b0afa 0x10041f0857a816b) (w 0x187c18885f11a9e 0x167c032839713be 0x9e434881ab10da 0xa862b08be30d0a)) (q (w 0xa843b980030f19 0x2fbc5b442a1803e 0x9e42b082a10316 0x2132150c7ff0d0a) (w 0x1ef216ec8a713fa 0xb7458882e194f6 0xa8615582a1055e 0xa6c302830103d9))) (q (q (w 0x15f45f783750416 0xd640c580b50b02 0x167404a81650356 0x9e42b086910b3e) (w 0x82a05ac01f0d0a 0x9e42b0818917de 0x181c15041658d0a 0x1a145d640b5816a)) (q (w 0x2d44203801c8417 0xaa416d867308a2 0x9e42cd839b00ca 0x2d1410581ed0d0a) (w 0x1a4405a81370ac2 0xabc3cf420b8c32 0xd5a150c1ab0316 0xa8416ec58113d2))))) (q (q (q (q (w 0x7c10585a30356 0x2d409b85610d0a 0x62c16e420b8d22 0x167c2ce81ab06b2) (w 0x4dc00f86850ac2 0x1e2a150c691016a 0xb740c583978216 0x277c51043e18d0a)) (q (w 0xf840d5886d00ca 0x4dc00f82790ac2 0x82c1508691016a 0x296c3cf40b58542) (w 0x7c16e818b1642 0x1ffc3428561016a 0x1a441cc8a268417 0xc0430c86048543))) (q (q (w 0xdd414d857d002e 0x15841ab80431642 0x173437142dd8d0a 0x62c1ad86730d3e) (w 0x7b44b482dd0b02 0x1bbc0d3860702ca 0x9e434885a30b3a 0xa84105801f0d0a)) (q (w 0x181216ec561016a 0x19cc0d385890d96 0x5c4b4845503da 0x15f45f783750536) (w 0x5941ac818b0b02 0x7c34282790d22 0xe4c2b082a10416 0x305200fc0b505ba)))) (q (q (q (w 0x7c00a816302d2 0x158405a82a10416 0xa6406040158d0a 0x16a415787d0803f) (w 0x11544d640b5802a 0x5c1ba879c82c7 0x1f820b2c6850316 0x1c2c3878b4b049a)) (q (w 0x1bc0368b5d0f7a 0x106421187b9000e 0x2a41af83a9074e 0x82e2198d6082d3) (w 0x82c3dc861d0f21 0x7b411585070882 0x160c0c48295127e 0x17ec04082db02d2))) (q (q (w 0xaac1578c4d0ce6 0x240407d84570042 0x1584348816302ca 0x16b42d5868504f2) (w 0x165c1be85a90ffe 0x7841c98399002a 0x25ec1d54169816a 0x11a105c7b9084e)) (q (w 0x82c3c8404781c2 0x541be85ad0417 0x19cc08986b08457 0x3ec22b80d10e26) (w 0x1a1413c85610d22 0x21742e2884e852b 0x23c408a813b0672 0x21c1de83170232)))))) (q (q (q (q (q (w 0x26404e8230822b 0xbfc1f3811511e2 0xa6c2c182e3138e 0x62c1ba80e1008e) (w 0x8ac043829506b2 0x1a1413c85610556 0x542cb85930ffe 0x2d40b483bd0732)) (q (w 0x48c0a6820a808f 0x2661518493096a 0x1054211854f0f8d 0x264154848d074e) (w 0x133c26284c90dfa 0xd7c1f280430ce6 0x62c00b858308aa 0x1a1413c85610d22))) (q (q (w 0xdf42d685ab0b52 0x2d41c980150b2e 0x10e0b480470556 0x115c32b801f0b05) (w 0x1a44021890106f2 0xe6434282790ac2 0x344644401f808e 0x7c2ba8c330536)) (q (w 0x1ffc3428279008e 0x5a41cc80150b52 0x1f0a00fc2af0f86 0x16ac3e94043855e) (w 0x7c157852c808f 0x2a24415401f8086 0x1f4c0068337049a 0x4d464f4099862e)))) (q (q (q (w 0x164c2b08337067e 0x8cc13c80150b2e 0x1941cd840d0462 0x16ac13c80990552) (w 0xabc00f85930b5a 0x2d400a85970d22 0x2663ff89c705c6 0xabc2d6824d0f71)) (q (w 0x1ee204ec0b5002a 0x29cc2594115855e 0x10fc14d84770aee 0x3ac03284851652) (w 0x1a141be85ab04f2 0x1ffc00f8099055e 0x202c1cd4065802a 0x1514052412385b6))) (q (q (w 0x24fc6d684790966 0x5ac2bb829908ee 0x1740308ae50d0a 0x10fc33982db0246) (w 0x342d586850ac2 0x4ec00f8099022a 0x1941548317067a 0x165c157809d04f2)) (q (w 0x542d686910b52 0x121409984808133 0xaa418b833d0132 0x165c1be827900ca) (w 0x19604e8691002a 0x19400a82af008d 0xaac3de82af0f8a 0xf9c00b4065855e))))) (q (q (q (q (w 0x1a1443a88df098a 0xdc428184788133 0xd6407d899f0cae 0x113c59486730132) (w 0x7c03283990726 0x1a1413c85610d22 0x1404358401f8ffe 0x133c227837108f2)) (q (w 0xaac282844080cb 0xec35883130bfa 0x126c0328021081e 0x1a6c50c8499099e) (w 0x16ac2d480fb133e 0x113c339801f002a 0x1a14348856104f2 0x1b241f38c3280cb))) (q (q (w 0x21d40c588df0536 0x103c49b40998d0a 0x6ac24c85a7189a 0x26204ec69101fa) (w 0x354032409981ce 0x19cc04e80991202 0x9e42b08691089e 0x7c00a85a90d0a)) (q (w 0xec0d3822c80cb 0x1ffc13c869103da 0x29ec415403b803e 0x1ac41e1861e8133) (w 0x29653d87d4813b 0x1ef403287c5001a 0x228a023c015008e 0x17fa032c81b0d32)))) (q (q (q (w 0x11a06ac6850312 0xe5a023c2ab055e 0x2a6406040e181c2 0x9e434887c508ae) (w 0x1a142b082af0006 0x48e07e87c481cf 0x4ec1178d990115 0xa6c2c182e31362)) (q (w 0x175c09183970316 0x181c61b862d082a 0x158434882a70b4e 0x934001801f04f2) (w 0x2d42d485ab0d0a 0x39c15780150b5a 0x169c49b82a88117 0x1ac0c980690247))) (q (q (w 0x62c0df81b9072e 0x9e42b0869102d6 0x4ce00f80150b52 0xa6c17f830d0075) (w 0x9e4073808b0266 0x22e05a824d0d0a 0x6ac2d38bc10551 0x16b4045811481cf)) (q (w 0x10e0238043002a 0x18b419b8419155d 0xaa43038317186e 0x33d402481ab0b4e) (w 0x9e434880070faa 0x22e3e1824d0186 0x22c41580e71769 0x7c13c85610d22)))))))) (q (q (q (q (q (q (w 0x542d680b5008e 0x33d2045c043055e 0x1f0c00187c501fa 0x11c02182af0116) (w 0x22e06880e08087 0x10e155804313c5 0x62c188808b0535 0x9e407e808b872e)) (q (w 0x10c00a85a90d0a 0x34629687c2816b 0x38640c80031035 0x11c15780b501a1) (w 0x3ec07880d0816b 0x35205ac047016a 0xec010830f143a 0x12d435685410a52))) (q (q (w 0x115c50c86730932 0x2d415780d102c6 0x542d5801f008e 0x158413c86850086) (w 0x6ac091403b8d22 0x3440b18165072e 0x7c02380b5055e 0x1a1402180150b52)) (q (w 0xec348856104f2 0x224c12f884a81ab 0x39e37286a71992 0x3c636a85470db5) (w 0xa6c06180e70f71 0xc5c07885d70aea 0x181c2ca82a90622 0xfb40f086b304f2)))) (q (q (q (w 0x126421f86690a5e 0x14a424880070d22 0x2d415780d101aa 0x16a402382ab0086) (w 0x542d6801f0d0a 0x169c0d5808a81cf 0x16a400f80e70117 0x9e43428043002a)) (q (w 0x39e01d86910ac2 0x39c25a896f0115 0x2d415780d101aa 0x16a42d5801f008e) (w 0x9e43428043002a 0x5601d86910ac2 0x7e3418b510af5 0x225401dc0031149))) (q (q (w 0x11e1b2899a8087 0x22e22184d919ed 0x189c1fd84b912e1 0xcdc37386e5042e) (w 0x2e241ec86b315b2 0x2d617688fb0d42 0x35627484f519bd 0x17c46478a2b0a7d)) (q (w 0x31f41ec890681cf 0x12e435088fb0d7a 0x238c1fd86a10d7e 0x1a0c5e140f19242) (w 0x14ec26b885e822b 0x1542091cc1b0a72 0x17ec01c413389fe 0x70c2a540398cfa))))) (q (q (q (q (w 0x91c01c89b71072 0x183c34f86a71252 0xc8437486e70c22 0x21ac5878d15079a) (w 0x20bc41e850b0a52 0x2ffa01cc55f1066 0x4240998135939e 0x4ce3ee80390826)) (q (w 0xbbc19b81f50d79 0x17ac1b483a682cb 0x17243ab83ff07e6 0x26ac1e98bea82d3) (w 0x3374385418980e6 0x1124494816907e6 0x24642438481088e 0x1cec39b8bf50efe))) (q (q (w 0x87448c41698e72 0x802105c8e30317 0x19d44b642018cea 0x8b607c88808457) (w 0x2cba117c14513b5 0x1bb4602423189fe 0x9e63768a8284bf 0x21f214ac4550c81)) (q (w 0x12a43df42998dda 0xb6e33e89d08537 0x235a16ec6f31941 0x19dc38b42ff89de) (w 0x25e21780968603 0x3fa186c5c70bdd 0x17245a040ff8946 0xda63788da2861f)))) (q (q (q (w 0x24a0b0c56102c1 0xd442f1409386ca 0xdc65fe8a8e86a3 0x18720a1cafb0285) (w 0x45c3a143bd835e 0x2a08bc6af05f6 0x5c1cb400b8502 0x2d34033865485f7)) (q (w 0x1d9c35084e280cf 0x137435f43e18e66 0xd641ad80ba8803 0x1a8c25c86be8177) (w 0x101e20f8cca86b3 0xc3a205c60b1095 0x289410e862507e6 0x103647189190a6e))) (q (q (w 0x2ef2220c50b0211 0x34c61444498de2 0x12362da8c1088ef 0x32ca24cc375191d) (w 0x5e42ac84b58866 0x13160a684a11472 0x239a267c2ff1b51 0x1a3429a84cf11ca)) (q (w 0x223425380e30ade 0x1bb4262889d0006 0x2232262c14d09fe 0x25a267c003001a) (w 0x53427f85591472 0x223461087ca812f 0x1f2a271c4cf113a 0x149c4aa84cd157a)))))) (q (q (q (q (q (w 0x12d2266c003113a 0x17ec1f544b5885e 0x263c23288b706be 0x23ac3538c3d0eaa) (w 0x230c43786e70dd2 0x214c19083cd0d66 0x14a465980870dea 0x12d42a885590a16)) (q (w 0x13fc29788e5099a 0xfae001889d029a 0xfac25ac4a30f95 0x15421f5c003113a) (w 0x2322266c42f0a52 0x126c04b86ed09c6 0x23da04bc3eb111a 0x1bb425388e5098a))) (q (q (w 0x25c44e800d1192 0x13fc0a683eb111a 0xfae09e89f4812f 0x317436b885305c6) (w 0x13fc2b78cb30d56 0x129c10080970f52 0x223426788c90dda 0x9e2262c89d0006)) (q (w 0x10b46af8299023e 0x13142a1811b1966 0x232425386ed0e3a 0x2274001888d099e) (w 0x9e450e837a8237 0x1564071811f0cd6 0x129c27f86ed0236 0xc44684cf1192)))) (q (q (q (w 0x16cc29a411b913a 0x97c3318623001e 0x129c08d84750532 0x223446482010dda) (w 0x13fc44e8003099e 0x80609d89f48237 0x200412fc1490f95 0xc2c1f58852898b)) (q (w 0x25c3d484c505c6 0x32cc12f856e87d7 0x46c27f826907d6 0x231c1288be684bf) (w 0x97c37a88530de2 0x46c25a80970f52 0x46e1ea88f2812f 0x9461f983f11231))) (q (q (w 0x238212fc0fd1899 0x3440c43eb8606 0x8742c843f39056 0x13e40c742198432) (w 0x131615e87d4896b 0x1e12271c39b0451 0xd3a03cc07900ea 0x11ac2338443088a)) (q (w 0x72c1ec89828a03 0x260a296c36508d6 0x1384514454194a6 0x92c5f3454389b2) (w 0x193c5bc85408a8b 0x151e2af88328a83 0x21022a5c5130415 0x15d642086310846))))) (q (q (w 0xb3a2bbc6a10df1 0x18340cc86550596 0x1d440568a470aba 0xedc3ac89830e22) (w 0x273455c83f70a5a 0x1eec3ad883306ca 0x30dc03685db0bba 0x108c04780531932)) (w 0x1c7c23e882f107a 0x2984421824d108a 0xa7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,15089819494550180372486),(3,67),(4,76473450448188500901273652),(5,120406590783635),(6,139102516093015),(7,1139536064345866327),(10,15504023733),(11,119860593524869),(13,1573027),(14,119860593524871),(15,71335183677961896652873934),(16,119860593524883),(17,8412201745201760739369),(21,14647165200672978731078),(24,3136216737647807332357),(26,16980385985),(27,9224471042172615540914),(28,626465670183971971748009091124),(29,136353804124245),(32,70126147164368727669645445),(33,136353804877944),(35,59380406648917),(37,756683909819277361),(40,1324114921604702248),(41,445695895012564030019500146729),(47,8117540287059971874949),(49,563003285440045109),(50,72543445139993318931087368),(51,2474706541639984282934696663859250),(52,609136323133350497794323972231),(57,6241755206),(60,9297848144166682435708),(65,8117526762517664243845),(68,123708816695429),(69,563001636575420442),(73,55531511914532),(74,1071984270167023791),(75,139103657795686),(76,1134999470913101864),(77,8188207151),(78,9298289548613519884462),(79,7637744768020833730696),(82,138548666359873),(85,1139537711398125655),(90,4612145421877625995317),(92,7382745135),(93,65289927088808932613865604),(94,981902380739747991),(95,117661972979867),(96,118207835963539),(100,67076719501380),(104,14363033752),(106,8302030245798761267240),(111,8855473088854506528832),(112,117661972627496),(115,76473561187227784720392404),(116,981902380739707084),(120,309518863655463425418335862844),(122,954847243776589908),(127,9445746396616157946009),(128,8892402629996791210129),(129,16107004001),(132,69823657410009289765077124),(133,80273342496881),(136,5839003670),(138,75566940564456010818404530),(139,986394433817002146),(141,563017031214538821),(144,68725986828341),(145,2535563673064706714421764238442528),(153,23112737946412617594234537871687359776309985681460),(154,609134509375722246812889915525),(155,1108013067185864867),(156,8449622214436684710036),(159,6510329873),(161,4169419075902199283748),(171,77379554490089513994952849),(172,1139534415213011092),(173,222108194734179),(174,218259904036963),(175,224307217989731),(176,9187559539626887987366),(177,76473634987712128990503090),(178,563017027993190445),(179,2150170653798176453410861072367660),(180,20771398479255693815495819495978942508),(186,55531914207237),(188,77379554463065167384281233),(189,10773132750418941878276),(190,10773348923201055662084),(191,68726725025851),(192,30830043577577798159613956),(193,9150665990447714279465),(194,454910295165706260),(195,77379554490087313092378676),(196,8389238854),(197,68725785485359),(198,810742502202318980),(199,9187478468785342161058),(200,76472970819332340091977876),(205,32038674249289998237229062),(206,1324114368627269638),(209,2535576054278599099717986134999084),(212,119860593524843),(214,62128917299292),(217,123709353918617),(224,59380540940373),(225,279807395833728110513388732462),(226,2535578531065556493629093774336044),(227,68727060881473),(228,3394583752918373408805),(229,55531042127892),(232,37480869804611960046108720),(235,134704470204557),(236,1769972931565568044),(238,117661972725812),(240,107),(241,14647097636781151133702),(243,508950742452011053),(245,1153060607123529837),(246,102266259734690),(251,486444289657118765),(256,10805059644),(257,604183958513357732669514055828),(258,463926292661051433),(261,8389378095),(262,4612172462718186045493),(268,56629546967087),(271,60480052248614),(272,860284847150874779),(274,55531042029576),(275,13825794191),(276,74357793388417197140459718),(277,1139547611097522392),(278,84122774044758),(279,990895282383364229),(280,1139543211977195665),(284,4362461201),(286,50583239761940),(288,12953485364),(290,62128917241921),(292,62129319755838),(296,8389271631),(298,277330607695589446404865884176),(301,42540427918928269018182463084981125265),(302,9335137994714264248482),(303,968378385436033159),(305,1153060609405583580),(306,1085473625552068770),(308,9445872500154771898583),(310,563003286044237904),(316,9335174023513430991036),(317,62129319977047),(318,1085494519158989007),(330,9076811514592278274183),(331,309517049787010546424902369284),(332,9335174029560744943764),(333,1013427024415604872),(336,1044962122311327879),(345,1130522268155822230),(352,67627347927078),(355,1116998271979683893),(362,623988277804270929959900577932),(365,76473450461726243993059496),(366,76473561187221734990135458),(367,563017031214342189),(368,105563317837911),(377,32038895677780574549164076),(378,1139509671972618327),(380,4612140932571314167849),(381,8855419053362740609158),(382,1139516821281816738),(383,77380587557302186171629781),(384,77380587629366377950445736),(385,139100905914530),(386,9003074085041038721123),(387,67077793366063),(388,5030646720749089049756153724919879),(390,37480722248663321169739820),(391,33854018585804027250196524),(396,1751958533525987372),(405,1035946126090641542),(407,980482667179540401472563265577),(413,88255311515560969450618884),(417,74357203020540446961614998),(418,62128917176382),(420,56631426146372),(422,80273342496835),(423,32039855016569794759639046),(424,218259367059460),(425,9482765956958927716392),(426,1121517267924459668),(427,887298196832829572),(428,68725852823612),(429,950348591616016516),(430,124804368744580),(436,626470506366910834173971660960),(439,11953940565911115702276),(440,4990042280206309504203040901742740),(444,116561924366468),(445,125358017388676),(451,1139537711398584407),(454,292763115857379348),(455,12080119860),(456,12027736550504854511622),(458,8302007728900203028615),(459,131951194325124),(461,117661570228358),(462,126457663250566),(464,119688268305299409180672066),(471,2251609936497483573855380341899308),(473,15053034108739421585474),(475,15053020595190753755202),(477,923326993851793540),(478,74962403908204791326908433),(479,37480611406061045989883948),(480,932334193106534532),(482,66498890031626630177390724),(483,986377388634980484),(484,50583239294981),(485,968382232652865668),(488,6912925761),(491,13429734148748914237484),(494,72846230253976047277817908),(496,170159960956082823346942273597896275738670),(498,14228693133),(501,9335178530960543432866),(503,6308732987),(505,6198664521646495924264),(508,4058707082415199346758),(510,562985690569449504),(511,7584014415),(512,563017030140862524),(515,53332018831392),(516,609134207402535274839065378966),(517,117661972824128),(518,20771398456974889318929187998198612012),(521,1013429225250824244),(532,62129319952471),(538,8892253978219376681096),(541,68723436593188),(544,69823436044547667759497311),(548,9335137998564702724284),(550,1751951388109856789),(556,26391030841351),(557,981902380739747986),(567,616565474747797338796618096853),(569,990910679573102740),(571,1098999269854716051),(573,9261364524272049627284),(575,9003056068993060839629),(577,123616428407584943495217161),(580,9335137996365679403184),(582,9187577559522956026071),(583,76473450448202800123027508),(584,999917878962077846),(587,76471790025011701868167220),(588,73753367390112428683010181),(602,9187491980683735900322),(605,9334710100518767632471),(607,52232909922324),(610,16913473660),(611,562979093835259945),(614,68010194893611054184792209),(615,1139537157682937943),(616,1103503969262198971),(625,609139043437913678975182946438),(626,1139532214645293120),(627,1130522268155428926),(640,3911124121526621863942),(644,454916894853079117),(648,2150175607069564678944540112306220),(662,269902968825057839341090422788),(666,9445854497302006997205),(671,1139543212379906212),(672,309517050082190010890534068230),(673,20771459326487225480858085001590751248),(674,4362412049),(675,118209580269620),(676,12027736550504988786756),(677,68725987008559),(678,9076870068535266394263),(687,118211795648564),(691,9445818439365111021713),(695,9445746396616225054880),(697,1139528366354800704),(698,8855247862693649350704),(699,68727060570157),(703,1062977070777794724),(706,8412526004923814805524),(708,74357830281905344559308966),(716,9187550532977523703905),(720,123709488275637),(722,1071984270166769830),(735,20771337609745775615891122542405337132),(743,14647178704324095262724),(744,454917444139106381),(745,8389255239),(746,68725584339004),(757,13429734148748914294828),(758,13429788193594314162220),(768,9445854497302007029976),(769,309517654729598773692503277612),(770,1135039063399170220),(779,13503566162689428013134),(783,131957436039342),(784,131407076245678),(793,255044061170305523542470934572),(794,1121523316177797284),(796,35736879661073),(797,56631426015279),(802,1153058409375523029),(803,66498890031626629103747220),(815,16107708528),(818,4612194960923569856553),(821,77380587498748243787415740),(823,9076653866060902113415),(829,562985691106377760),(843,6510313551),(856,138555311210682),(864,1139533859148005463),(865,37782916774043436552929324),(873,8486258940772507901992),(876,1153060608667254972),(878,67077793439806),(879,887308094182588581),(892,563017031214440493),(895,67077122302031),(898,1751936540138848260),(899,307042076882487434695424983106),(900,1751958533056086060),(901,1787965337157812228),(902,9187541525778134745284),(903,1823994134176776196),(904,1842008532686258180),(906,1117016417478754424),(909,9150598490336890331256),(911,1139528365549494324),(913,3219749),(915,3350821),(916,32040297616812779986280454),(918,3252519),(920,3350823),(921,14352044320389790793794),(922,14499618272979467206722),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(927,3350833),(928,508966138030858281),(930,32039855025575894637199399),(931,3350845),(932,563017030409134125),(933,8523368657784918950023),(934,3318085),(936,3252551),(938,307041169819187842248950251586),(939,14942340130748496445506),(940,14610298737421724516418),(941,968391029953863732),(942,9224493560170953719986),(943,1040450275608535175),(946,77380586962747861326274601),(948,508967237274173517),(949,9187577559523090243800),(950,80273342496875),(951,689131016330182720),(952,1026900988382969956),(953,954843394345042004),(954,864771401797632064),(957,67623992074276),(961,1157561459784024217),(962,1134987379439861884),(964,1139543212715319489),(966,963850593599782998),(967,1035908187637710950),(969,9445872508950864920789),(970,307042076661112988414421516332),(975,83572682702980),(982,7584145495),(986,55531042119757),(992,1008886589873487968),(999,1013431426019229760),(1003,68726255394893),(1005,68725181653069),(1007,391858250309730311),(1009,1026943875309674628),(1010,7932910683750807928884),(1011,990911778010693765),(1012,76473561164703736517214302),(1013,123314344747336099095494722),(1014,50583239565331),(1015,463926291520200745),(1017,1139543212245655733),(1019,140754468642997),(1020,508966138433511469),(1021,269902968640626434002379194434),(1022,486444288650321940),(1023,163),(1024,77380587521266241387331744),(1025,454900949786730532),(1026,68726255476821),(1027,7584096288),(1028,454900949786730537),(1030,454892702778163205),(1031,68727060734029),(1035,2150098844208105591415719610859524),(1042,68726724984891),(1048,2150098844208105591415721020260358),(1055,604186376475573839181181763732),(1059,76473561164703735578198178),(1060,1117012568181407864),(1067,307041170003677785039921643566),(1072,887298197302730884),(1074,1116976830361927800),(1076,68010268698600648087961753),(1080,68726725288027),(1081,563003285440069692),(1082,8449599695888791535749),(1083,77380144857964065217847501),(1084,68010268698602297355346065),(1090,7859069664260307075112),(1096,62129655119919),(1104,35738154827823),(1111,508966136890007569),(1116,35738154827793),(1117,105561505751093),(1122,16913014908),(1126,42540427881791579993145869290943520917),(1127,15301640256),(1129,6912958551),(1136,1139548160517644476),(1137,8389378110),(1138,76473450434699700238286993),(1140,59380406591524),(1141,6308913214),(1142,77379554476576516559511712),(1143,76473745650163272652611797),(1144,8117549265121833009292),(1146,563003286044147789),(1148,968358042323173508),(1149,8389361724),(1150,302091223272141173928258707500),(1151,7969961797884849471620),(1153,60480052568134),(1154,563003286044188752),(1156,9335174030110970544343),(1157,119860593524888),(1158,62129588150313),(1159,9335137996365948010692),(1160,10268180520),(1161,9335178533710396661980),(1162,10201071656),(1163,524328),(1164,8389509214),(1165,1121520016569286852),(1166,35737282355232),(1167,35738154770449),(1168,8389509182),(1169,9445872508951536042172),(1170,139104663568468),(1171,6510207008),(1172,262470492037476332793191841836),(1173,123160269398222),(1174,729663412976517205),(1175,5132068673496107380231658717814817),(1176,508967237945114662),(1177,32989308690452),(1178,53332153073729),(1180,62129319952446),(1181,1139529467276443796),(1182,10268082216),(1184,1153060607593439420),(1185,9445872508950931939516),(1186,1153060609002676412),(1187,6641553030194527731764),(1188,88520954478656),(1189,1153060607592603709),(1190,563012082606972948),(1191,6308978750),(1192,77380587593335931865440464),(1193,6308741171),(1195,486444289657053225),(1196,46733808001044),(1197,8892168410377017901201),(1198,68725986926624),(1199,454896551270359060),(1200,8389492796),(1201,2039860),(1202,16711843924),(1203,454896551270432809),(1204,74357940935341591244529842),(1205,53332153090118),(1207,1076479072627450006),(1208,2271904730338006202848682145497134),(1209,68725651284021),(1210,4362469408),(1211,6510092336),(1212,8523409190731657134287),(1213,83572547723273),(1214,62128917061673),(1215,136349710483520),(1216,16711352384),(1217,32039670540121858879045636),(1218,2150190453584585897409895756611588),(1219,623995533130310267332200071364),(1220,77380144799408472895103136),(1221,8389378113),(1222,623994323909329235074650570885),(1223,55531511914578),(1224,55531511914516),(1225,59927746158624),(1226,454917442998018089),(1227,8188076097),(1228,18777495591306578706251749383349805062),(1229,486444291267928132),(1230,136897586798653),(1232,9076897086833690337467),(1233,6510313552),(1234,16845094974),(1235,454892702644117542),(1236,14966300737),(1237,8389492828),(1239,62128917299232),(1240,508942496047636512),(1241,414377898519330836),(1242,6510313504),(1243,1026919676791791668),(1244,1044962122512515238),(1245,563017029805252677),(1246,234198726703366148),(1247,62128917102600),(1248,307043285808320561773151920194),(1249,62128917102660),(1250,1008923972664557633),(1252,68725651431484),(1253,563000536661000252),(1255,9076811514592278274198),(1257,9224480056518695862439),(1258,4169419059958408093734),(1259,382843355278901268),(1260,277331515939669825596911108140),(1262,77380587552798587014054061),(1264,136903559659584),(1266,75264524615086170844102863),(1267,9002997515050207035540),(1270,7674638263316085088398),(1271,29140346839060),(1272,563000534983155732),(1273,62128715710511),(1274,4362567712),(1275,8389402686),(1276,139104663568484),(1277,9224480056518695886995),(1279,1139529467276443801),(1280,122060220833945),(1281,35738288988177),(1282,544758907138594382882588139556),(1283,68010194893611054185111712),(1284,8188051521),(1285,8187994177),(1288,67077793439838),(1289,1121523316177813670),(1291,9076811514592278274246),(1292,118761685827731),(1293,563009333827960868),(1294,1153060606586691772),(1295,105563384447028),(1296,131957435981998),(1298,33551491928950896100589612),(1300,2271892347914856037619194541916176),(1302,563017029805056045),(1303,62129655570480),(1304,67627347927110),(1305,414377900465856583),(1306,77380144799408473029337248),(1307,9445818456959042035872),(1308,9445746396066469306528),(1309,563017031214735420),(1310,9076870067985174544455),(1311,963869284692926516),(1312,62126970511368),(1313,62126970707985),(1314,20771479621279251839931340023090495532),(1316,901257829432690476438627319828),(1317,9076811516241478590614),(1319,98966314680372),(1320,9335174030110769184956),(1322,1080990368634101844),(1323,7382507579),(1324,8892344073304956895284),(1326,9445746396616225063057),(1327,12684107808),(1328,16711581748),(1329,8892371100950437871782),(1331,563012082741321769),(1332,36875705900513246224834593),(1333,56629412298759),(1334,1080943079768596521),(1336,62129655119889),(1338,56631627538470),(1339,9335151509363249086587),(1340,9335151500565008048237),(1341,8389320769),(1342,68723637755927),(1343,26391030702085),(1344,62129320009773),(1346,9261364533069014925476),(1347,1135032458745126981),(1348,8389320766),(1349,77378373754329416970027168),(1350,77380587498711402630520873),(1352,62129789829217),(1353,508966136889843753),(1354,4612194980714644938793),(1355,6973432271944817221673),(1357,1103499020385951876),(1358,66498890031626630512935044),(1359,382843355748802580),(1361,62126769381408),(1363,6510305342),(1365,53332421550112),(1366,9445872510600199241851),(1368,604181237950323938583386914886),(1370,77380587593326032837787810),(1371,50583642480660),(1372,53332421550148),(1373,54432000286740),(1374,999917878962176153),(1375,307041169708493863709275947074),(1378,62129320009798),(1380,76473561092628545058742366),(1383,770107),(1384,794683),(1385,7584178256),(1386,1324083581899038729),(1387,563012082607071317),(1389,68727060865084),(1391,15302434957),(1395,68725651243067),(1396,68727060865116),(1397,8187682863),(1398,1013431976379072665),(1399,6308634671),(1400,91882494784757880850841616),(1401,307042983687519092713074475052),(1403,17614197983535865760865219207527497748),(1404,88859811093664354722414601),(1406,62129185644621),(1407,68725651284027),(1408,59380540940356),(1409,59380540940324),(1410,56631426277455),(1411,55531578957860),(1413,1139543212245614785),(1414,876638),(1415,6308765755),(1416,16912916604),(1417,9003002018100078477460),(1419,116561924366501),(1420,68723839295520),(1421,37782953708079925550268453),(1422,563009333827764284),(1423,53331616120840),(1424,108312969494662),(1425,4612140933121606918180),(1426,4501446957881608257557),(1427,9335137992516583030937),(1429,1135012671898681519),(1432,972895727079120967),(1433,563017029335531597),(1434,10773132750418941878293),(1435,7382483003),(1438,2271899778577775274351287710793772),(1439,2271899778577775274351287710793789),(1441,11274813480),(1442,1085495069049110703),(1443,981902380337037398),(1444,2150168177918171692144604718940204),(1445,50583642480708),(1447,7382745153),(1448,1031444175731146949),(1449,831924723608170158329017245737),(1450,15034212557),(1452,14942340134597927993410),(1453,14610298741271156064322),(1456,9076798001593969721415),(1457,70126220933327874010955926),(1458,9335178535360133865660),(1461,7382769729),(1462,68727060881470),(1464,9445818456959444689056),(1465,8117490733720645304465),(1466,53331616104480),(1467,15089670863666976956420),(1473,62127776063527),(1476,563017030878896181),(1477,62128715882575),(1479,62129655570512),(1480,563012083211083824),(1481,9335178535360133824705),(1482,76473782561672966145056988),(1484,9445872513900143747292),(1486,508942496182009897),(1487,130298906689604),(1490,609136020532996765652402487430),(1491,62129319985231),(1492,62129319977025),(1493,1139543211977121945),(1496,1121526065091354820),(1497,9076770979996407218326),(1499,1121523316177813639),(1500,139102718173331),(1501,1139534415213011140),(1503,67103352950413652806238343),(1506,68726725271643),(1507,4612194980714980483113),(1508,55531914567716),(1509,9003002018649834406021),(1510,9187469459386929922181),(1511,1031449123063652486),(1513,9445746397716005191833),(1514,130298906689572),(1515,7584096273),(1517,8302034753247350751377),(1520,14966300734),(1523,4362469393),(1528,68726859505751),(1529,1153060608667197633),(1530,262472003526792244406432153644),(1531,9335065929974743187604),(1532,66498889919009148279898245),(1534,9076770979996205965462),(1536,9482766001496598986958),(1537,1153058409308528856),(1539,1022438075987951764),(1541,9445854496203099398360),(1543,1121518367436087431),(1544,9187577559523157352663),(1545,9335137996365948010660),(1547,68726724976693),(1548,76473819383094722090934476),(1549,53332622811168),(1550,65894242622850078675615876),(1551,1139543212782297220),(1552,139102651064473),(1553,121510061416542),(1554,136903760986196),(1555,9445854485756329459865),(1559,130857387729065),(1560,62129789476881),(1563,508967236401635369),(1564,67627549253702),(1565,1121517267924459673),(1567,9335151498367663227076),(1568,9335137994716412084412),(1569,1107983376009314367),(1570,9076798003793396162710),(1571,1116976830227726456),(1572,6510092348),(1574,968378385436033174),(1575,8412679160296561352741),(1576,62129655373895),(1577,20771378196846996932004104412875571244),(1579,1153058409375604949),(1580,8892402627796626940069),(1581,62129789739056),(1582,1153060609606721729),(1585,9261364524271848161428),(1586,1008926177124515936),(1587,20605326119331164229889256190315462700),(1588,139103053660312),(1591,122060287959187),(1592,77379554481079565961142425),(1593,262472305979671137239970709570),(1594,67077793480783),(1595,5839142991),(1597,9482765963555997745204),(1599,139100905816111),(1600,1153060608667295932),(1601,887268506998317097),(1603,292763115857453076),(1605,2150158270771006118243477641109550),(1607,9003096605238333579460),(1608,9076870068535266394247),(1609,62129319977008),(1611,309521885859214903958502326316),(1612,508966136890007593),(1613,309519165997544756919495245870),(1614,122106119944511073196294188),(1617,490917101146767368),(1618,14647012043646870560774),(1619,604186074354943536044875022504),(1620,8388993063),(1621,549493036447842323),(1622,4362567728),(1623,68723839246384),(1624,9187491977934352736390),(1626,1139534415213011077),(1627,15089914069593136472110),(1629,990895282853200005),(1630,2150190453584401461496005454520324),(1631,68727060881502),(1632,68726725238869),(1633,9445872502353861918882),(1634,508942496182009901),(1635,62129789599789),(1636,2515281263158676100723159224303636),(1639,563017031214809165),(1640,6375989316),(1641,981897982156111924),(1642,68723839246368),(1643,1819512527936544812),(1645,4612194984565687418948),(1647,981897982156013608),(1649,14905446628856040955950),(1651,56631627382820),(1652,42041906573286160531337529889851080849),(1653,563012082606833700),(1654,1008890439170834528),(1655,14315123785353289572356),(1657,508958990064410672),(1658,99516004081798),(1661,106115691282594),(1662,508963388110798895),(1663,123709890871443),(1664,67077793103919),(1666,463926292661289037),(1667,490925348289396781),(1669,1157557610485874752),(1670,67074571862063),(1672,62129655373872),(1673,5111771407403501709985383521550468),(1674,9335065932723052249140),(1675,62129655259183),(1676,1135043453592985665),(1677,463924642387099655),(1678,2535563671855448907461402672087084),(1679,77380144799410672119685280),(1680,1013431426824650904),(1681,17614319690372888063741565640496234533),(1682,123314603042283878139674690),(1685,9335169517714511872120),(1686,62129319952449),(1687,2515298597341762042045660530327618),(1688,53330877685777),(1689,16711680064),(1690,2039872),(1692,77380587498685011130130452),(1693,9445872510600199495868),(1694,74357793388417197140197542),(1696,77380587606848379209236642),(1698,12684369985),(1700,1139544861982810300),(1701,302088502893881115386365616172),(1702,16711991398),(1704,454910295635566633),(1707,1153060609606852813),(1711,633901773527669425848832401617),(1713,16711483432),(1714,508960088904769543),(1715,16039813185),(1716,1121523316176986177),(1717,88859811116179601865359365),(1718,9445872502354197463202),(1719,122608030015634),(1720,62126769537065),(1721,9150665990445566754857),(1723,304565289076457720656460890156),(1724,65287897906426778783719557),(1725,1153060608063275196),(1727,9335047913926496157736),(1729,9335174032859749687509),(1731,1324114368627269641),(1733,1026904281481289765),(1734,125358352932996),(1736,2515296119950599907164331102814244),(1738,14905446628855973748768),(1741,68916446482411162749247630),(1742,1747442836317552644),(1743,378313914779222020),(1749,130299040931876),(1750,8855121781693144703012),(1752,77380587629366377950486741),(1754,15436619878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b408680c30a59 0x2bb2047c06b00de 0x2984421871f0072 0x30c2c24039908a) (w 0x1064035808f021a 0xe41be83a7044a 0xd9420980f902a6 0x1c7c2b1883d0f76)) (q (w 0x20dc5308843108a 0x151c120882d00a6 0x211453088430e3e 0x21142af871e8073) (w 0x290a029ca611086 0x1e64029883306ca 0x2f144c540398072 0x326444887d71252))) (q (q (w 0x1a842bb817f18ea 0xe42ec882f107a 0xfbc1794053849a 0x6dc1d6408f95b6) (w 0x31cc58387d70236 0x20f435089ab0a42 0xe42ec8bc5105e 0x154426989aa815b)) (q (w 0x108c41b89470952 0x10543dd85d90a16 0x33aa08dc03900a6 0xbcc0d9816f06be) (w 0x20dc56d889107de 0x774318811b0aea 0x1764311883d08fa 0x46e3dd803900a6)))) (q (q (q (w 0x5bc1db8483037d 0xc1c16482f318ea 0x13843508adb11c6 0x1764660882f107a) (w 0x20d43ad883300a6 0x2ba401c87bb0236 0x2b5c419416f8072 0x134c57441998eb6)) (q (w 0x20dc4a384130aa2 0x10540b7850b0332 0x176408d88350c62 0x46e3dd803900a6) (w 0x8bc1f787e50881 0x2b6c2698d1d05c6 0x104c3508c750d86 0x1764417883d0fba))) (q (q (w 0x90c11b80391076 0x1eec08d824f0f32 0x5be029845d03ba 0x5bc41b84dd0c05) (w 0xe402985d9107a 0x5be08d8243046e 0x26fa0cccae90071 0x15ac49481b718a2)) (q (w 0x20bc41e86490d4a 0x21c408d8243046e 0xe40cc84df0bb2 0xbcc28983ee8333) (w 0x8dc41e81991476 0x1d6c41a811b0486 0x14c3dd816f1066 0x2b404741998072))))) (q (q (q (q (w 0x20cc3ad88350332 0x46c11b824302de 0xe441e80530f76 0x14c533803880a7) (w 0x14e1bf8b1e8073 0x256a047c37308e5 0x19dc24640ad84ce 0x5be68e86ba8237)) (q (w 0x21020ccc1411369 0x13740cc41b78072 0xedc2f58cc08597 0x295c49442cf8efe) (w 0xe4c2948aec860f 0x20e424781b686e7 0x1e640a9813287ef 0x210c38f8841077a))) (q (q (w 0x3102099c67d12c6 0x34541fb813305b6 0xd407c882d06e6 0x1a444b188430e3e) (w 0x1262099c1af0f76 0x3e455e81090cba 0x1bec43b43f78be6 0x26a448c882d0c0e)) (q (w 0x1f742d483f70a16 0x128c4e7837319a6 0xfde34887bb01f2 0x1bf40c3c149030d) (w 0xfdc1c7832d1352 0x21143dd89630946 0x21121fbc8370266 0x20d4527813314f6)))) (q (q (q (w 0xfde41b87bb07ee 0x1d6c41a8a7b149d 0x20dc09988450f76 0x1c41288a288883) (w 0x26dc11283a7100a 0x1244669837d079a 0xdcc1c789a9139e 0x110441981dd01f2)) (q (w 0xfdc41c80390826 0x20f441b8133108a 0xe63dd8691105e 0x4ce01c82cb1065) (w 0x2641c8009036d 0x30dc4d786e10679 0xc1a0dbc24d0846 0x1b7c5ba81ef12e2))) (q (q (w 0x210424b853f06be 0x24742038aab036e 0x6bc2c3882f107a 0x240a085631066) (w 0x2112004c0391066 0x1eec52780090266 0x904505882c8013 0x20d438f88450d42)) (q (w 0x258c42180090eb6 0x263dd893d0f76 0x134c57f8b331449 0x280c3cc81530aa2) (w 0x2484471851f02ca 0x128c190882f1022 0x2441d82b90d42 0x124c21f89cf14b2)))))) (q (q (q (q (q (w 0xe634980f90946 0xe44228c7b030d 0x1eec29786230946 0x21141ee848e8073) (w 0x1eec294850b1352 0x7cc31940398072 0x20bc19089771892 0x20ec0a084071556)) (q (w 0x146c01c88370012 0x11740ee8039106e 0x142c57688368073 0x92449c8ba906fa) (w 0x1eec19080091076 0x117401c884103ba 0xe606b8d788013 0x157c38f8a3f1089))) (q (q (w 0x258c42180091066 0x84c10b85908013 0x1aea099c219067a 0x61e26f853707a6) (w 0x4fa004c009071d 0x178454941b78a36 0x90616d892283bb 0x2542165c4f917b5)) (q (w 0x7cc1d7438f8de2 0x2a9c5678c1b0a76 0xcf44fa8b6b15de 0x31721d7c3210282) (w 0x26ea1e9c67f18c6 0x126c47643d587aa 0x34001888a87bb 0x24a46808b3c87ef)))) (q (q (q (w 0x104e47186e507f6 0x2842220c74b072d 0x33c1cb44839872 0x12362278bf7196a) (w 0x1d2a047c4f5011d 0x34c1cb448f81ee 0xba457340d381c6 0x1ae464184728923)) (q (w 0xaac004449389a6 0x125e13a8caa8557 0x3ee07e80fb072d 0x12662ab84c30ab1) (w 0x130e44e80031119 0x22a2a3c14f16e1 0x14e40c3840d025a 0x1a8428d88e307de))) (q (q (w 0xfbe26e89ab03f6 0x103619183251251 0x2262267c4cf1139 0xfdc44d45578d82) (w 0x68e26f81a287ef 0x157e48e8ce31b29 0x1ac22bac1210011 0xf9c5d844c98992)) (q (w 0x1584020898d06ee 0x1a244fd83970b56 0x329a020c5610cee 0xa9c4b743e78c0a) (w 0xaec16d8a508aef 0x115c3ae4585802a 0x15841508b210502 0x35a469945938b56))))) (q (q (q (q (w 0xee400884e28b2b 0x18d44c38207031a 0x158433b86891762 0xadc2ca44e38b56) (w 0x1ef44ce89608b2b 0xaf45d885d7098a 0x12841344597856e 0x5c3e3859b8dda)) (q (w 0x81c0c682bd0bf6 0xe4c31a80151762 0x12843e345978b2e 0x167411485770b4f) (w 0x158434485970b46 0xf9a2bbc5ab057a 0x5c0b18a2103b6 0xa7c1538a130726))) (q (q (w 0x16ac2b086770d12 0xdd42a680fb002a 0x16ac2b0868901f6 0x273c380429f8aee) (w 0xdd400b416382c6 0x77c60086b0854f 0x115c1f18673194e 0xa9c1cb83790212)) (q (w 0x300c14e816316a2 0xadc33b82a10ffe 0x167c14f8577002a 0x16ac344859d0726) (w 0x58e15e85a70ac2 0x164c0ed8a210565 0x158433b857d194e 0x2d3a153c0150b56)))) (q (q (q (w 0x213c6328c450a16 0x8a40ed8a2086eb 0xf8c1ba86ed07ce 0x169c601896f054e) (w 0x15dc14f81630c0e 0x158433b8689057a 0x165415b80150b56 0x116c0098d1282c7)) (q (w 0xf0c14fc0410ce6 0x187c04e8bb7053a 0x76c0ef8a2102c2 0x19dc34486ed07ce) (w 0x300c00a85ab0ac2 0x22641c3870082c3 0x5861f18160854f 0x2edc1dc80411a25))) (q (q (w 0x77c510861f013a 0x15f4653804503b6 0x19dc15386ed02c2 0x16ac15e8c030ac2) (w 0x138a020c015056e 0x1bb444c4161802a 0x1ac414f42a7870e 0xee41e183e703be)) (q (w 0x16740d5829d0736 0xa9c0b080410b3e 0x19dc34482bd1806 0x10600a85ab0ac2) (w 0x77c22d86b113a5 0xf0c1bc83e70026 0x129c65884e30772 0x6ac2ce80150cee))))))) (q (q (q (q (q (q (w 0x158434485ab0b3e 0xa7e53d884e82c3 0x58615b804102c2 0x27422d829d0eb9) (w 0xf9c68981df0026 0x8a40d383b90786 0x158433b86890b46 0x27625380150b56)) (q (w 0x76c65383e307cd 0x19dc271809d1442 0x1f1c00a85ab0ac2 0x58c262804102c2) (w 0xaf40b187c50b2a 0xaf41c387c48083 0x10600a81630082 0x8ac180846f0b09))) (q (q (w 0x16ac2b086eb0be2 0x1ef453d87c4813b 0x1f1a0b0c4a1095a 0xadc0b08163857a) (w 0x4220b0c09d098a 0x1142c983cb0992 0x77c2fa870d0afa 0x8a62b085ab0cee)) (q (w 0x17cc13f896918c9 0x9f41148ca703da 0x16ac5a280150d12 0x1dac3fa809d0ac2) (w 0x213c4e2867702c2 0x27426281610ed6 0x165433b82b70082 0x30c24940418576)))) (q (q (q (w 0x2760b98a1b0ffa 0x358a0b0c4330ab1 0xac40048d35178e 0xbbc39d42298576) (w 0x8a415e87c88457 0x4d42a842298082 0x176404e8a94826b 0x1564219890a813b)) (q (w 0x13fc6d6814d02f2 0x1ef4250859b02e6 0x2406887b90f92 0xd415e82bb0082) (w 0xac411484c50dda 0x206c69c889a82f3 0xac4061800911de 0x5e414c84f7001e))) (q (q (w 0x10411484c50dda 0xaf43e841798576 0xa760b98a048453 0xa9e14e84d305f1) (w 0x11020bcc1790451 0x2ee45e6837581f6 0xe6e24e844f0a0a 0x1f145e383870fa9)) (q (w 0x8a402087c91a6a 0x1ee41588009057a 0xd521f1c2bd0576 0x116e4b284418a0a) (w 0x116a237c0c3018a 0x1ba222dc0c3018e 0x176c66b861116b6 0xbac67188e9000e))))) (q (q (q (q (w 0x1c3c3858d9f1aa2 0x116c2378173000e 0x6fa22dcbc70faa 0x1f24126817300da) (w 0x241f181e108b6 0x34d402087c90562 0xaec15e87b90452 0x1f240c2896488b7)) (q (w 0x2f1c3ea845b0736 0x1043dc87c91a6a 0x2415e82290576 0x1cda1cdc3e30562) (w 0x177454943e386a2 0x5e41cd816288b7 0xe6e176880882f3 0x11be27e84ed002d))) (q (q (w 0x22249ca7b1025 0x1f244b283650736 0xaf415d87b90082 0x1bdc15886890a6a) (w 0x34d40bc85af02c6 0x19d460880d08737 0x12b41cd84c4895b 0x1bdc3448535057a)) (q (w 0xe6e0bc85af02c6 0x126624c8d210ab1 0xd941d6806d0a81 0xadc09087bc895b) (w 0xe6c1588009057a 0x138e33a84c50993 0xd94004855b1329 0x18646348d4089db)))) (q (q (q (w 0x1f242768599168a 0xaec1cd801b0f72 0xac427182bd056e 0x13b602081790b5e) (w 0x35045a28d451af5 0x131427689648a6b 0x5e42718c0b093a 0x2784282853489db)) (q (w 0x16bc158839b070e 0x13140bc84e3057a 0x12c42d78689026e 0x13b460582bd0a5e) (w 0x4de1cd817909c6 0xe6c61280631a69 0x2409b84e31816 0xbe2031c1790562))) (q (q (w 0x14c39942f985da 0x367c065806d0e32 0x5cc149800702ea 0xbb44b382750ca2) (w 0x117417c84d709be 0x34d423e852f0962 0x1ee402087c90f9a 0x302c03182bb057a)) (q (w 0x5e4158800909c6 0x1692020c39b026e 0x15d2029c6190726 0x1bac26240638562) (w 0x10626481790082 0x297209bc1210fa9 0x1d41ad417989fe 0x336a158c10d0072)))))) (q (q (q (q (q (w 0x127423842f98bb2 0x314a1c3c679089e 0x1184106439b85be 0x8362ec82f9129a) (w 0x156217cc0f7072d 0x422258c4f71abe 0x3cc08442f985f2 0x11444f340f385f2)) (q (w 0x132606d881885f3 0x3072271c3651031 0x11b441f44ed802e 0x7417d446d8ce2) (w 0x5340b042fb8042 0x58600e84ec829b 0xf3e4ab83cf0c61 0x13b61788d070d79))) (q (q (w 0x24a223bc4f908ed 0x347457445358886 0x15363458a168a83 0x337a2bac4fd0299) (w 0x28dc66f45778a4e 0x11c65a884708b0b 0x23ea2c9c0351055 0x24a21f7c4dd07de)) (q (w 0xc9409682510116 0x14e429b818703f6 0x1a844d588e30d7e 0x22e28d8acf09ba) (w 0x245a2cac26919bd 0x2bbc3174597865a 0x30843dc45998c22 0x100459f89aa8b47)))) (q (q (q (w 0x143c35084dd0312 0x1e0430b45a58a2e 0x14c620b85310e6a 0x20541d7c51b075d) (w 0xc1f945a79046 0x396072800887e7 0x347a2d0c5a10011 0x16ae51a8cdf09f6)) (q (w 0x204a2d7c52913c9 0x13742d9c2b70332 0x27c22e2c8191056 0x137406c800905da) (w 0x30c15b88131056 0x16ca06cc7b90992 0x3642e2835509a6 0x132626b853881b3))) (q (q (w 0x18e15b80631025 0x20aa2d9c65309d9 0x1964542406380c6 0x12a406e808e8b8b) (w 0x1844575862e811f 0x1786679833c8b9b 0x1dea15fc2bf0011 0x264c19f8b8903e2)) (q (w 0x108c0ee45e385d6 0x12121f0c92907c2 0x8644cc80670162 0x2e441d183a50e16) (w 0x34042e6832f199e 0x1a840ea861115d6 0x1c037806d07fe 0x142c43488ac8163))))) (q (q (q (q (w 0x2c340818151082a 0x223c42a8ad30f56 0x1c431187cd121a 0x255c0af849682a3) (w 0x2a4c64c82f30e76 0xf5466784210c12 0x54419783e10e16 0x326c4b089ab09a6)) (q (w 0x1b41ff86a10162 0xf8a058c00700de 0x120410583a303ba 0x2c41da84470a3a) (w 0x1a0400440b180de 0x57e343800882a3 0x220eac2ad0011 0xa0c0c641dd855e))) (q (q (w 0x8661418314831b 0x2caa156c3110011 0x1fcc00442af8506 0xc463fb800885e7) (w 0x2218accf50011 0xa0c65341918322 0xb6e14182da8747 0xbd2055c2830155)) (q (w 0x2ad400442f58506 0xb5614182d4876b 0x90200ac0150011 0x2c4400442418506) (w 0xa0e14183e687c3 0x2032004c46d0011 0x36721b6c36d12b2 0x22321f1c44d015e)))) (q (q (q (w 0x6fa1f3c8950082 0x17446914447849e 0x1b9c32488eb0286 0x113637486110c1e) (w 0x1036292851f0819 0x11b612885d30755 0xc606380310525 0x15fa098c13114f9)) (q (w 0xeac32d81930612 0xd7c0b585d70c5e 0x29c421383bd037a 0x93c0388a41088e) (w 0x93e0d786230d2a 0x1a846608c750735 0xef615a87c48613 0x322a223c16d0525))) (q (q (w 0x18b45e282c915d6 0x2464490896118ea 0x11c2240c6a1199e 0x11c624d844f0d06) (w 0x1e7a115c2e70455 0x325a00dc01b0176 0x7d44b044858d42 0x15fe0b682f10372)) (q (w 0x112465a8c1f1775 0x2ff44e78b508893 0x1746227849b1776 0x328a2f7c1730125) (w 0x34ac2ac45ff82da 0x2c8c0494603946a 0x3341dd460586ca 0x1494187460b81ae)))))))) (q (q (q (q (q (q (q (w 0x18661ec85ea8c1b 0x213230ec24d1925 0x32044534627856a 0x2292319c2e305da) (w 0x50429e4635857a 0x19066a28a508a7b 0x10ec60b81730c31 0x8dc67e461983a6)) (q (w 0x114c22881608caf 0x28d44c48cde82c3 0x55437d85270936 0x238c19088131402) (w 0x147c2928c7288a3 0x208c35086bf08a2 0x1794297845d102a 0x11d4341881f163a))) (q (q (w 0x13e40a4864705c6 0x6cc1af844f01b6 0x114624d8c211056 0x1bf406a8a9d0ab1) (w 0x1d7c442848d056a 0xdf404784831042 0x14a42938bb305f6 0x280434980f90a16)) (q (w 0x209c24d844f0d2a 0x23e3dc814908a2 0x282c06ac2b51025 0x23c40d83f30d42) (w 0xcb4488408f8f72 0x120e341881e88a3 0x2072246c04f0e21 0x204a32dc08f0b4e)))) (q (q (q (w 0x94a33bc65b0556 0x1cf4494841d0836 0x132458c8319042a 0x178c33d83391836) (w 0x14541768141126a 0xfcc40a8823122e 0x85633b808f103a 0x1c245ac818b154d)) (q (w 0x1a5c3bb877d167a 0x120a0c5c6b90bd6 0xb41f184751636 0x10ec35f828f09a6) (w 0x1174174882504e6 0x206c24f86a1089e 0x94e3dc80db042a 0x289410e80c912e1))) (q (q (w 0x2af4285891911c6 0x208c4b08adb0bce 0x137c12986a1102a 0x207c239835f09ae) (w 0x113c26984750d06 0x127c047881d01b6 0x23e10a881b0f72 0xbb440981470c8d)) (q (w 0x113c269808f05c6 0x36c10a881b093e 0xbb406a408f8f72 0x1a843dc808f0d7e) (w 0x3562818b72811f 0x204a047c08f0555 0x20a047c08f0cb6 0x51e282830b0296))))) (q (q (q (q (w 0x206c04785a31055 0x1f6425a408f842a 0x23c41480d9103a 0xadc40989a90b46) (w 0x23c41485a31056 0x52e0a487b881b3 0x52c2a986ed0131 0x36440d82b71026)) (q (w 0x13e40478829094e 0x1045d488208133 0x23c41482b71026 0x3a0a5c099103a) (w 0x206c0a588270602 0x2074031850501b2 0x52e04788290132 0x52c375827b104d))) (q (q (w 0x208404c881d00c6 0x206c04788290082 0x104369406381b2 0x18c285808f1052) (w 0x18f204cc0d91036 0xc046bf8403081e 0x1bac03185b50be2 0x23c4148099104e)) (q (w 0x18e06c881b001e 0x36440d82b70925 0x23c41480631056 0x23e3048a9080c7) (w 0x207404785d71725 0x23e508869f006a 0x24ca04cc0550335 0x34b440940d985ca)))) (q (q (q (w 0x32fc415867d011e 0xb8c10085aa811f 0x1bc462084a304d2 0x20ac40d85a7103a) (w 0x20643dc898b0006 0x52e047882700c6 0x154c51a84310aed 0x1bec0aa84a318e2)) (q (w 0x209c07087b90337 0x52c4098063011e 0x856585882a8403 0x8764098b0b104d) (w 0x61c16481fb0315 0x238c20084dd1356 0x207410a818b8d42 0x209c0a588130402))) (q (q (w 0x206440a8823011e 0x27ca047c56300c6 0x1a842c9414b863e 0x85637885548403) (w 0xe3c12082230769 0x16a423f86f10912 0x204a111c67d0ac2 0xc40d819b1316)) (q (w 0x66e3dc80631032 0x20ac37882230b29 0x206c13e84a30336 0x18c40c87d90006) (w 0x66e3dc808f1042 0x62c41583af0439 0x2054411819b103a 0x188c03188190ac6)))))) (q (q (q (q (q (w 0x87621189048337 0x273c66f86fd0299 0x1acc347804101f2 0x20740a984a3099a) (w 0x1ee440c8827043a 0x23c410819b01c2 0x22e210ec32d00c6 0x1e5c025801505da)) (q (w 0x20840cd8827043a 0x8763dc8911011e 0x1fa434f860f00cd 0x5044d742238db6) (w 0x24a41718cc48483 0x254c475860f0446 0x1b9c353814b0dd2 0x2c3c1e685fb0642))) (q (q (w 0x128c1b989cf19be 0x1a3c2b188151046 0x874415867d104e 0x66c07087b901f2) (w 0x204c031808f1042 0x23c120881c811f 0xad40cd88271026 0x146c40e408f8f72)) (q (w 0x66e28d808e81c3 0x62424086110611 0x7b44d08cde843b 0x15843ec85fd0bf6) (w 0x87441542238d1e 0x209c00a80950446 0x18c40c88151046 0x15842ce839306fa)))) (q (q (q (w 0x7b210ec5d70d1e 0x1a3c2b080951342 0x8742fa85f319be 0x15842ce83930fb2) (w 0x128c3dc40958d1e 0x15f45908c6f043b 0x23c28580950af6 0x1584648819b103a)) (q (w 0x128c55e40958d1e 0x23c28587b90447 0x90632e819b103a 0x76c1414095812a) (w 0x101423f86370c3e 0x128c0a485510aa6 0x23c28586b30f72 0x2540cd881d0ac2))) (q (q (w 0xb6c62042538482 0x18ac2eb83a28507 0x154430f841503b6 0x30c43cb8153099a) (w 0x1ee425180351026 0x94c4158283104e 0x20742b0808f0a16 0x90404a86070336)) (q (w 0x24bc4154095802a 0x2d419b84e70cba 0x1b8407c84a30446 0x109c61885e10f72) (w 0x142c40a87970096 0x54c09a80f28097 0xb1c34780f90946 0x23c28587d90096))))) (q (q (q (q (w 0x2542d488270b0e 0x38440980150082 0xc40be404b811e 0x326c39282e90876) (w 0x149404d839b0eae 0x203c35082df0a3e 0x208c07080351056 0x16a44138563102a)) (q (w 0x12c00a80631032 0x1522025c095011e 0x128c43c40958e9e 0x204c37a815681c3) (w 0x1e5c07087b881e7 0x7d43178415084e 0x11142e741358c12 0x11941d683a7004e))) (q (q (w 0xecc1b0842108d6 0x4d439b873b061a 0x142c40a88231936 0x3ca09ac0631032) (w 0x109c49487970ff2 0x18ac41584150842 0x205441181350902 0x147c40e86090a16)) (q (w 0x20842b1808f0a36 0x3ce04785250096 0x12842a682950739 0x182459b41358d16) (w 0xb020a9c3231042 0x55e30485cd1706 0x345c37282011025 0x205421089210f2a)))) (q (q (q (w 0x20740e788210c12 0xc94292851f0a36 0x23c025815301e6 0x54c07981570ac6) (w 0x244a079c04b1042 0x2484372882b0d3e 0x18540798827064a 0x20720a9c04b1042)) (q (w 0xe9a0a9c1530336 0x16aa0bec361083e 0x1bc43dc84a30292 0x66c40e89130d56) (w 0x2f4a0cdc0f3104e 0x23c28587b90946 0x1c3c64e89bc83eb 0x2ccc1d68445004e))) (q (q (w 0x140459e8361083e 0x16944d5838903f6 0x143c28b84dd0802 0xe2465242018d42) (w 0x1f6c0c48445075a 0xf5c2f5846b08ca 0x2b541d542419356 0x28941fa83f10b22)) (q (w 0x90427084b91a3a 0x76439b877f0e56 0x94e17382ef0456 0x2cf44ec83fb14ad) (w 0xa5619081648507 0xd6447d84e10506 0x1bec409825312c2 0x1a84100881d03ea))))))) (q (q (q (q (q (q (w 0x209c0a9819b1056 0x206440a882301e6 0x2084047856300c6 0x14941db404b8096) (w 0x84c16040f38a3e 0x148c40d415395d6 0x4d2025c08f0096 0x772047c0410786)) (q (w 0x12c26988fb05da 0x4d602584ff1056 0x1ee20cdc6151241 0x22a09acb43026a) (w 0x18c40c88151046 0x268a0fac135103a 0x4d440e84d30846 0x78c28042018096))) (q (q (w 0x94e26989a28427 0xb060258135103a 0x204c1a9825d0c85 0x181c1608415075e) (w 0x17c440a87d91046 0x7d44158201104e 0x162a12ec135103a 0x1b8c324864b1466)) (q (w 0x94c03188190a36 0x4d440e84d304ba 0x804413827d1042 0x12c279850719be) (w 0x7d4001881b1056 0x20aa025c0631032 0x207c26984ff15d2 0x31d42a041358096)))) (q (q (q (w 0x1a8437c817f1a2e 0x1cd404a41f58bb2 0x80621189c0812b 0x1cdc0e581e303b9) (w 0xe9c0a58b8b009e 0x10646688a57075a 0x12c40f84e30c1e 0x208c40a80631032)) (q (w 0x2d2c25c86e284a7 0x18bc11d81c30d4e 0x1c420e1ca570c56 0xa4296833b018a) (w 0x1c8c2ad8bc90ad2 0x1a3c3a787530b3a 0x181c30488210a92 0xe9c027837d0386))) (q (q (w 0x206440a8823075a 0x12c40f847d00c6 0x24a4190894e8053 0x3842858b0f0296) (w 0x109c40e8797026a 0xa420a84230842 0x138c40a882304a6 0x18c31186950b86)) (q (w 0xa63dc804b103e 0x17742b881771279 0x18c27187b90052 0xa65a1804b103e) (w 0x20a209ac0c706d9 0x2dda014c0291ac6 0x11ac1db802d0516 0x17942f380931572))))) (q (q (q (q (w 0x13744d588fb0d2e 0x138c40a88231056 0x18c40c804b103e 0xeb402787048387) (w 0x5ec3da817d0e42 0xb6016844515e6 0x1a5c049898f03f6 0x15c20bdcab91336)) (q (w 0x1fac5798727166a 0x2e7c36d417d89b6 0x7da129c69f0c92 0x1ddc52441f783f6) (w 0x94c064873302fa 0x2ae435984d309b6 0x5f60a881f705c6 0x1acc0be817b08d5))) (q (q (w 0x5f60e4809282f7 0x15b457986490191 0x2bcc2b441c98ae2 0x11a4325864f0192) (w 0x5f426d81c90516 0x2ae435981f702f6 0x1924298854882f7 0x1cd40e085690e9e)) (q (w 0x1de212ec4db15e6 0x15a41c185ed03c6 0x32420b8649074e 0x2bca160c4db04ba) (w 0xb044cd86970a12 0x208c54f880302ee 0x207c55c847d102a 0xb2603188190096)))) (q (q (q (w 0x1a5c235802d131d 0x322016cab91336 0xb4269825d04a6 0xb60a88ab90d66) (w 0x25606485310129 0x15a4023864909b6 0xb2023cab90382 0x192404a402d83f2)) (q (w 0x15b46738093160e 0xb241568047005a 0x20544118ab902f6 0x12c40f84e308fa) (w 0x1acc03188190052 0x9a42d5402d8386 0x1bc43dc81490946 0x28d42c240959056))) (q (q (w 0xbb42218af282f7 0x2bca0e1ca9f08d2 0x97622184611392 0x2c6c32a84bd15e5) (w 0xa2c144825d08ca 0x1ee20e1c1f90386 0xa2459241f9927a 0x2a7c4e585650d6a)) (q (w 0x20641768b1d1006 0x12c40f806309c6 0xa4413809503f2 0x5ea025c02d103a) (w 0xa441386fb1472 0x874016881d029e 0xb440e804b1026 0x18c00188188053)))))) (q (q (q (q (q (w 0x382014c0291036 0x33445c5402d8866 0x18e27d89428097 0x72a04ac5271091) (w 0x15411240e18186 0x287460c417b809a 0x19fc27b866b0dae 0x3e03e800e83f3)) (q (w 0x333c52b831f17e9 0x1be43048b6d197e 0xb843ea407d8d42 0x9761418d4a843b) (w 0xae3ac8a290055 0x944309852107f1 0x87400680d084a3 0x543e4421d88fa))) (q (q (w 0x1b9c3e5864910ae 0x1f340a58b0f1272 0x6ac2e18b628513 0x64418a80fd0732) (w 0x29e436e4191802a 0x142c0c887cb145e 0xcf45ce813b0512 0x1a540d7824d0642)) (q (w 0x188c0a886b30f7a 0x24c20a8c4ff055a 0x269436a41918c12 0xca417e83170682) (w 0x19f401a87c70a36 0xa263db8cfb0bfa 0x14dc55f836304a5 0x108c55383450dce)))) (q (q (q (w 0x1c22e867f0a0a 0x1f4428d86b30f9a 0x2a9c22682aa84a7 0x1f4412987c315a2) (w 0xc5c3e680070de6 0x146c19487b705fa 0xa243e480350f8e 0xaac4ca891684a7)) (q (w 0xcb41b286e70c92 0x1f0c01a87c70a36 0x2f5436a42c98f92 0x5cc373869f0c92) (w 0x146c19682ab122e 0x19fc3e480350f8e 0xbf414482530592 0x94e3db8329062e))) (q (q (w 0x146c3e28a4b0f8d 0xa94471850b0a46 0x94c3ea83170546 0x1f34003808a8513) (w 0x94c3ea82890f86 0xeac1518b608117 0x242c038850b08aa 0x10b43c888e30052)) (q (w 0x4042db84150862 0x2484303863f0c86 0x1f5437d82650bea 0xc9c3db8cfb04a6) (w 0xc3e28693062e 0x22c3e382890f86 0x195422f86be8117 0x1d4413982e90a92))))) (q (q (q (q (w 0x1d64494862502b6 0x3404372839b0eae 0x149428f880f16da 0xc04587d111c6) (w 0x1a840f787cd000e 0xaac2b187d50f86 0x1edc67d82530512 0x1814404408b862e)) (q (w 0xaac48b81730203 0x1f243e1832d06ca 0x94c3ea82890116 0x10ac1b285488117) (w 0x25c43a887630472 0x147c2f287590e6a 0x238c49089ab0a4a 0x1f3400383af0006))) (q (q (w 0x2d400a415b8b0e 0x5ba11cc0070b0e 0x1dfc120416f82fe 0xb9c35c822b0e6e) (w 0xd642708b3c82ff 0x18540b7817f11f6 0x59437386e50c26 0x1f2c35087cd000e)) (q (w 0x292a0b7c7c90472 0x754014417f81f6 0x48c49385108473 0x86616982188483) (w 0xeb41d380270919 0x9c02789bc84a7 0x1342013c3ad074e 0x10a4464404f8a4e)))) (q (q (q (w 0xaec0144289914a 0xaee31a87c48547 0x113467742c98d2a 0x254c3848031051a) (w 0x12dc1998247066a 0x2c3c0a58c990c62 0x534285841505f6 0x227c2a981790ade)) (q (w 0x536311813b10c6 0x175c0a681411131 0xb4e21388ae829b 0xcdc37382eb1aed) (w 0x142c3088b0f0642 0x344420a84210aaa 0x218c44f862d0c62 0x1e8c0a684af0276))) (q (q (w 0xb2422e85d705a6 0xb6e15c8028829b 0x1174068814d049a 0x255c16d80d0829b) (w 0x228c2f8889b06ca 0x5362eb845d029a 0x226444d8365008d 0x227c45186f10be2)) (q (w 0x33a2023c5d710c6 0xd942b4864f01c2 0x74450440e19136 0x14bc15c8029049a) (w 0x188c19688630e06 0x1acc32784650c92 0xb8622e80d10592 0x1a9c32a8271006d))))))))) (q (q (q (q (q (q (q (q (w 0x218c44f84651382 0x1b402a83a8806f 0x158401b898308b2 0x34442108a2f099e) (w 0x1acc12687411932 0xb6c16488a5113e 0x49406880bf05c2 0x38422e80c3018e)) (q (w 0x1b1431182d30f46 0x4ec2eb86cd0da2 0x34ba01bc14d008e 0x24bc2218d110846) (w 0x2a7c2358469066a 0x218c44f86b3006e 0x11c36286cd0bae 0x12fc3734037829a))) (q (q (w 0xbac68889290d4e 0x345c19a833105ca 0xaa425b80bc817f 0x19464381931252) (w 0x1a4461786730052 0xe9418b84cf0ac2 0x18c419b8a2f0c0e 0x188c431889f0c5a)) (q (w 0xa3c13982711a2e 0x254a032c2c9114a 0x194199824715ee 0xa3c326827318ea) (w 0x218c44f8d17017e 0x1e8c070836108ba 0x1b14023862305a6 0x175c0a686cd0da2)))) (q (q (q (w 0x35c2032c0370276 0x32641d281bf0516 0x19406882db049a 0x175c0a68047006e) (w 0x1a7c504403788ba 0xd442686f11732 0xda41198974808f 0x1962f88035109a)) (q (w 0x10c410a850b008d 0x1aac0328b47008f 0x19637884ff1732 0xda4056813d0f45) (w 0x1aac3568047168e 0x213437887f11732 0x13fc03285f1006a 0x11c09d8a5e808f))) (q (q (w 0x3102023c035109a 0x1e8a023c04709fe 0xae4627406597ce 0x2b644d86331006) (w 0x2b42eb895705b5 0x221c1b286f103ba 0x11e023889b1756 0x31c2056c66d00d1)) (q (w 0x190a05ec4fd0862 0x5f440440bf8bea 0x1d941b2818508c2 0x6fa0a6c02901c3) (w 0x5f60b989a71b0e 0x2e3a10acaf9037d 0x2e3a123c4230bb2 0x6cc07a42b98bbe))))) (q (q (q (q (w 0x5043e340f590c2 0x8b400180f485a7 0xbee10e87c485c3 0x188c179816f07c1) (w 0xbec2d087c30642 0xb4c19689630fa6 0xf820b7c56303ba 0x1f445b6815182a2)) (q (w 0xa400a87cb02de 0xcb417d832103aa 0x7744b187d305a6 0xa40fa815082df) (w 0x1f0c3e6800703aa 0xb4c19682fb0b42 0x5bc3e489630fa6 0x14a4485415183ba))) (q (q (w 0x8c437889450a4e 0x12143e541f5855a 0x26ac57f815b0bca 0x1a843a48321000e) (w 0x9c13b865482b7 0x15240e5855d090a 0xe843a88365095a 0x14940ad854309c2)) (q (w 0xf8435088e30e92 0x1f240a887d103ea 0x4f43e1879102de 0xbec10e83210b42) (w 0xa419680070f9a 0x1f4c169814103aa 0x8c20a8c1dd12c6 0x1bc4031415b8a16)))) (q (q (q (w 0x5be2e286da80c7 0x6a600381a9075d 0xeba0eac5b7121d 0x1dc210ec76d069a) (w 0x127c05d414d829a 0x12ec3c6814d0ee6 0x8c63ff8356829b 0xf4a13bc6931885)) (q (w 0x30843c242d38a0a 0x21242558c3e85f7 0x8c417d878d001a 0xeec1e383c106b6) (w 0x1e7c3c2867f0ffe 0xb7461180be85f7 0xebc28d87750de6 0x7f43ff834d0eda))) (q (q (w 0x19f4118835d0b06 0x76c3c283970be2 0x323c0c681db0c42 0x75433e85f10b06) (w 0x1e14118835d072e 0x1dd205fc7ff0782 0xe5c0a686f3043a 0xeec1e3890b0f0a)) (q (w 0x2fe05f87ff0782 0x242c10e82c30ee9 0x1ffc1e083bb078e 0x128c05d40bf817e) (w 0x3a405f87c11216 0xf041dd83c705f6 0x129405d40bf8ffe 0xbec07480bf1092)))))) (q (q (q (q (q (w 0x1ffc1e083bb078e 0xafc50f40bb8f3e 0x45e0f48116817f 0x39a01cc1450071) (w 0x57c00440e78cfa 0x5362e389d88013 0x2cf20afc5c912e1 0x85c0a941d58b8e)) (q (w 0x7a63508d0c82a7 0x9420fec1450561 0x176c1e742178716 0x7161d881c4843b) (w 0xa2128c2c50051 0x98401442b18b76 0xb0e2dc802884c3 0xa2162c5b70051))) (q (q (w 0x16c401442fd8b5a 0x96612c80288603 0xa212bc2570051 0x1dc014407b80f6) (w 0x67e0cf802880ef 0xa20d0c1a10051 0x73401441a5834a 0x6360d7818c8053)) (q (w 0x17020e6c1af04dd 0x6bc2de426f835e 0x1fe0d7807e8613 0xb1a040c1af0101) (w 0x171c20941af835e 0x3a4251801a858f 0x1ffc1dd83c1078e 0x3a605d82bf05f6)))) (q (q (q (w 0x1dd407481a918c9 0xf041e380bb057e 0x2ee3cf87ff0776 0x3a617885ff12c1) (w 0x16042bd82070319 0x81e11881b28353 0x261414686b7092d 0xcac3c68a75197a)) (q (w 0x5d4581843b0bce 0x2ec3b6834d02e6 0x367a17dc55d0b0e 0xbec3b84315815e) (w 0xd6c11884790d06 0x1dba17dc0db0ffe 0xbec26986bf05da 0x1e3217dc0bb0d42))) (q (q (w 0x1f7c6cf431991f2 0xa4c3298275005e 0xc9e0b989671012 0xbec3c7432988ba) (w 0x8c434181a90b52 0x8c616d839706ba 0x57a17dc2fb05b5 0x57e50d85e50d2e)) (q (w 0x1ae463b864f0ad5 0x2fc40e2815f061e 0x10ec17882fb0a96 0xd3410387c10652) (w 0xc6405d810b0eda 0xb6c118877102e6 0xa2c4c840bb83ba 0xd9426e809310e6))))) (q (q (q (q (w 0x2ec49687728217 0x57e3cf80bb8ffe 0x71646d8c3710b9 0x1ba4103c5251991) (w 0x3532118c64b0d4e 0x9640f642fb8082 0x19244cb426184c2 0xc661b288b3132a)) (q (w 0x16ba04ac5290129 0x15c05143298942 0xf40c64057814e 0x7b4089815e807b) (w 0x35aa089c1a70356 0x165c058c0010162 0x1cdc39687bd06a2 0x29ec65f820b05be))) (q (q (w 0x2b3c58680030d42 0x343e1432b8a46 0xc19583318faa 0x1c3c03781bc8657) (w 0x3bc67182eb0e52 0x52c1268b9d01da 0x3b629183210222 0x1cdc39680b106a1)) (q (w 0x2174350820b05be 0x2b3c58680ed0ae6 0x35aa058c47d0a46 0x1cb41a8800100de) (w 0xb6c15a80b08003 0x2c6001832b000e 0x2c2076c2b510a5 0x13d448540b18f5a)))) (q (q (q (w 0xc8405a40ef89d2 0x82e1758cc48223 0x10434e830904a1 0xc265d28bb284a3) (w 0x922195ca9b08e5 0xd0a199c9391662 0x1a3c2478399015a 0x3f42048c0e815b)) (q (w 0x1bac3c9844f0d16 0x2ee4071815e81fb 0x113c184433b8882 0x16402e8bb28613) (w 0x18246338a2e80b3 0x155c53d88b48683 0xd0e23e82bd1166 0xedc398852300a1))) (q (q (w 0xe14028c8d30312 0x22d410b88ad10ce 0xaf4459847d0aae 0x1d642918350868b) (w 0x85c1c2818911a6 0xaf44598557116a 0xd36456886708fa 0x6fc0ca8b531251)) (q (w 0x1bc21d81bb0756 0x22b4399876102e2 0x234c0c4834d10ce 0x155c45a8217070a) (w 0xaf4459834508fa 0xd0e1a1884f057e 0x155c45a82bf053d 0xa7e15e88b308fa))))))) (q (q (q (q (q (q (w 0xa7c15a8111109d 0x155c45a834310ce 0xa7e15e88b308fa 0x8dc5c8821b134d) (w 0xd0e1748932857f 0xd160d282fd1371 0x59a0cdc31f0335 0x1b9448189190c76)) (q (w 0x59e350855d144a 0xc7e2f381770ad5 0x68618081a10b11 0x5c00e802102bd) (w 0x8627d84eb002f 0x15ec6098489162d 0x2e6416b866704c2 0x19f42f887ff1246))) (q (q (w 0x2e7c31f4261858a 0x186c0d082590ab6 0x1140c641a18602 0x2a2a162c9dd04b3) (w 0x262400b42d7829e 0xd3624d8a3507ba 0x28d451c80bd002d 0xa7c44c40bd82aa)) (q (w 0x314231825282ab 0x79e0f981e6853f 0x232a1a8c8bb11a9 0xd43ea4353812e) (w 0x83c1ef843886af 0x27e04280a7013e 0x5a053c1550f8d 0xd94106420f8862)))) (q (q (q (w 0x249c3ab855e841b 0x1c0a08aab080e 0xd8e0cb845886bb 0x2dca1b4c3891ac9) (w 0x78c40b436d828a 0x1b41c183aa8717 0x124439b43838832 0xe3e00387ed0e16)) (q (w 0x9021ccca7f0791 0x54419e424192ba 0x13840a6439b8cca 0x36421cec6bf0d7a) (w 0x2024328827306d6 0xe5a1b5c17312ce 0x5a03bc07700f6 0x38c43a407b87da))) (q (q (w 0x74c0ea8c1681c7 0x175c1828654872f 0x305c0b58171062a 0x10ec1a186a504e6) (w 0x2ee06e80ba860b 0x40c40383af10b1 0x201c3e840dd88a2 0xcf206ec00701ba)) (q (w 0x1d5c5a48cd715de 0x185c1c48d1a862b 0x7c4146864d0ca2 0xe3419f800508c6) (w 0xedc29c831505d6 0x14ec20b87570f0e 0x2c3448b84071556 0x1c06e86230a36))))) (q (q (q (q (w 0x7c644783ae81bb 0x1f0c0f884511095 0x159a06ec00701ba 0x3720f8c6f30616) (w 0x11a206ec9170282 0x260c1db8465053e 0xeb41e6838100de 0xd7c1bc8ab9074e)) (q (w 0xcfe00383ae862b 0x11418a438d83c2 0x130218ac57d0af6 0x2cdc166850f09aa) (w 0xc343ca89830d52 0x6d41d6836106ce 0xc542ad8ba70b1a 0x316c5488cc70bae))) (q (q (w 0x1c1b486090cae 0x214a0dac4230ac6 0x78406e81b51b6a 0x197c42c41b58cfa) (w 0x1a5406e826f036a 0x23140e241b5871a 0x232c46d86090846 0x1c1f780dd036a)) (q (w 0x81430e88ce836b 0x3843c187ca838b 0x14bc34a81c5116e 0x232c10288c0838b) (w 0x81445e42cd87de 0x6d416681c5118e 0x2a420dac0dd000e 0x5b410a41c59592)))) (q (q (q (w 0xcbc494872d0486 0x135426d81c50c1e 0x2b4429b859909a6 0xc2c10ac4230a36) (w 0x9c413b89528487 0xb361c1838a84ef 0xa340b687371252 0x136c01881a704ee)) (q (w 0x1664171830309aa 0x146c56882150a6e 0x1ffc211858703c2 0x37433e800701f2) (w 0xd743de4215836a 0x19f410a824301ba 0x6d42c381e1000e 0xebc42e41b581ba))) (q (q (w 0x6d41f787d5056a 0x21620dac1e1000e 0x2ff210ac35d056a 0x1f42121c467087e) (w 0x7840da80dd042a 0x192406487ea836b 0x6144ca8093053e 0xebc428421582e6)) (q (w 0x14bc34a870301c2 0xc416687ea861b 0x16641df873b0e6e 0x108c28d8ad10a6e) (w 0xc422d87c88063 0xc3419682b50846 0x6d400381e10d66 0x2a1c10a403181ba)))))) (q (q (q (q (q (w 0x108c01883ef1182 0x6d40f080dd000e 0x20240fd81c88063 0x24c58385711572) (w 0x22f4085817306ca 0x6d406e80070062 0x42e0f083ae8063 0xf94101803d02dd)) (q (w 0x19f436d812b0cce 0xc0c305812a807b 0x323c5a282a107ca 0x17dc33e85610b52) (w 0x2c5c64741b58ffe 0x14fc2f8867d036a 0xad43cd41b581ce 0x5bc63f89288393))) (q (q (w 0x1ffc33e816b02da 0x5bc0f7818c8407 0xa4c17182f7045e 0xbda0b7c67d0406) (w 0x275c54f81ef82da 0x1d1c14f816f06be 0x135426e84d30fd6 0xe04518416f89b6)) (q (w 0x5ba101c6ff0c26 0x2e4494416f8be2 0xad442e40b9944a 0x233c0e4816f042b) (w 0x65c0dd416f89ba 0xe940df41c980da 0x72400289ef13ae 0x4fc05c816d02de)))) (q (q (q (w 0x1354102851b15a2 0x78400387eb09b6 0x374101838d0062 0x84c0b681c882df) (w 0x2a9a05cc7590172 0x2e422186a714d2 0x2b4429b8539083e 0x1c101816f0a36)) (q (w 0xa4205cc1e101ba 0x2bc20b7c28f03de 0x34c40dd81bd02da 0x1403683a900aa) (w 0x1934354816f08c6 0x1cfc3c3851b0c2e 0x7843f587570e8e 0x136c26a84dd0c46))) (q (q (w 0x8540da80ec800b 0xb040fb880881db 0x135426e8365030a 0x3b607688ce82df) (w 0x105c29d813b02de 0x1c26e80050a2e 0x188c23e81e101ba 0x1605c838d0062)) (q (w 0x62c29c813b01d9 0x2e400285ef0a36 0x78406e8007071a 0x1ef2002c0310c46) (w 0x2e63ea87c91616 0x134c26e816f0216 0x7c2076c62303c2 0x1f543de87910116))))) (q (q (q (q (w 0x62c29b84250217 0x3b42f7833f0a36 0x78406e8007000a 0x16018862308fa) (w 0xc6308823718b5 0x7543a6836f0191 0x10ec4b3877d02e2 0x9cc60b82e90c32)) (q (w 0x135c26f86a103a6 0x5be16d87d281db 0x28945b5418b8546 0x74e62482eb05ca) (w 0xbac4a2807b1251 0xb8c1728d3b05c6 0x31243ff8d410422 0x7be3388c4c80f7))) (q (q (w 0x74a0f8c2b11211 0x7de26d84d510fe 0x48444a8c2111b9 0x14bc18c42378fa6) (w 0xa7e4d788d88523 0x26c419e831d196d 0x50414f85190fd6 0x2364126887f11a2)) (q (w 0x316214fc2370316 0xde40c6847f1ace 0x16a42f88c8f008a 0x22fc4fc85610a7e) (w 0x11622e88dd0522 0x62a148c3130319 0xa7c11b8121008a 0x7dc11b40459192)))) (q (q (q (w 0x25f40c54045808a 0x7de0228041118e 0x2f3432285b50fc5 0x113c0c78387093a) (w 0x1ea11bc7ff0dd6 0x19d426d886f09aa 0x10426988c30dd6 0x232c0fb823707ce)) (q (w 0x104090852f09a6 0x36c3ea407b808a 0x1f420fbc89706aa 0x134c0fb8c211752) (w 0x7dc52a8b6a83ef 0x1ec02281210082 0x136c26a81d283ef 0x7dc5d4887b03a7))) (q (q (w 0xd544b241f780f6 0x15ea11bc4d30186 0x2e643338c1304b2 0xe1c1af87ee84b3) (w 0x3f419d429f912e 0xa7c3758d3881fb 0x11403d81f7046e 0x8de269818b0242)) (q (w 0x222a07ec49d01f9 0x14bc3ea80fd0c82 0x8dc090804503ee 0x222c2da8908853f) (w 0xa7c2528c3b112e 0x11409084d3046e 0x17c412c423783ee 0x1f2437586750b6a)))))))) (q (q (q (q (q (q (w 0x19d43758d4103b6 0x74a12cc7ff09a6 0x1fba0e9c2591106 0xaf40e9818508c6) (w 0x11403d81f7046e 0x22aa022c18b0242 0x46c3e4407b812e 0xd54061895f0f8e)) (q (w 0x83a04bc7c305da 0xca437b8c27011e 0xa8a0e9cc3b1112 0x1f2a04bc1d3012e) (w 0x63c28587d1197e 0x1f0c3ff84c50082 0x18e204bc4c5012e 0x309c3e4879102e6))) (q (q (w 0x7c400b84310aea 0x46c25083290b36 0x1d520b1c6eb02c6 0x12e429282010ed2) (w 0x182443388ad1a5a 0x134c0b188b10d66 0x63e022804100f6 0x74e2a78415186d)) (q (w 0x74c0f8c50b1a59 0x1f4437684a10c12 0x200414885c483ef 0x2242fd8d5707b6) (w 0x309c07f801704a2 0x19d434581f70292 0xa8c25086ed0b36 0x134c03d8163031e)))) (q (q (q (w 0x1f1a03dc041008a 0x335207fc2bd008a 0x5c21885590276 0x134c19486f7011e) (w 0x10cc00b408f8942 0x71c3e84163885e 0x23c02087cb031f 0xaf407f807b098a)) (q (w 0x1bc408f834c80f7 0x1f4a047c1590892 0x4f419c40ff80f6 0x10c404a413d8f62) (w 0x71e37886030aa6 0x41404881db05a9 0x21c21a80570146 0x28c1198cae8147))) (q (q (w 0xc8409e88dd065a 0xbb429480950862 0x128c0a481c711ba 0x4f622a82228147) (w 0x154421684311092 0x28e25181490146 0x134c02288b301fe 0x1ec6b981db80f6)) (q (w 0x7940e6805683ef 0x2dc6b78c4703be 0x7dc17181270256 0x134c07f8149065a) (w 0x21c293871b03b6 0x1ec02288b3012a 0x2d9204ac0ff05b6 0x280c3d840b78cd2))))) (q (q (q (q (w 0x1ec190809503b7 0x4f438d40958316 0x2542a8832103b6 0x22cc07f84a30292) (w 0x62c269804500f6 0x111a03dc981008b 0x1ec3e9409585e2 0x149c294847080f7)) (q (w 0x4f63088a4481ff 0x11442d82b500f5 0x128c37d80bc808b 0x1ec15e8044817b) (w 0x140c2788016808b 0xba4178873680f7 0x110c1b081d483b7 0x7de233846b0d76))) (q (q (w 0x7b2100ca97117d 0x1ffc18141ed8ffe 0x8de3ff835a8447 0x422128c7ff04c9) (w 0x1ffc42341098ffe 0x9963ff8d6c84b3 0x330a148c7ff1a81 0x1ffc16e429f8ffe)) (q (w 0x96e3ff825a8543 0x882160c7ff0795 0x1ffc1f542218ffe 0x7f63ff81fc859b) (w 0x3d216ec7ff05c1 0x1ffc16b40f58ffe 0x44e3ff811285af 0xb8637d814f0699)))) (q (q (q (w 0x13fc04786f104c1 0xc0e4bf87d285ef 0x7f2186c2b50fa5 0x66218ac37108ae) (w 0xc664598303008a 0x71a18ec4a30729 0xc8419941c789fe 0xc643e984a301f2)) (q (w 0xc3442d88d91192 0xcbe4b988dc8653 0xc3442d8329038e 0xc640a484a3008a) (w 0xa2c04941c78fa6 0x191c34182008127 0x13e406d844f08ea 0xc643e981490946))) (q (q (w 0x225461088dd0316 0x2da100c7d311b2 0x33419b837505c6 0xb8c19b40b78946) (w 0x2242fd80b7007a 0x3e41b989cf1092 0x128c34788bf13f2 0x934100845d0292)) (q (w 0x71c19088d90316 0xc0c18c87d309fe 0x62c10080450bde 0x2260228303065e) (w 0x216c05183730e29 0x1f4c18c8089017a 0x66469a4089838e 0x6540a981bc8147)))))) (q (q (q (q (w 0x128405187c6817b 0x62e0cb85908147 0x28e04480450145 0x18020cbc2a30111) (w 0x14f43de41c78586 0x1143e88423056e 0x7c43e542018112 0x74a0f8c0890082)) (q (w 0x1f1c37681f109fe 0x80415b87bd0c12 0x1043e581970146 0x1312051c7d10112) (w 0xadc3de80a312e6 0x22415e8089008a 0x1ef415b80888147 0x46c0cc87c6832f))) (q (q (w 0x14bc07e80a28237 0x13e404b40fd8112 0x4da04bc45d0112 0x25a07ec19701fa) (w 0x65c07e87c7011e 0x8143e140978146 0xa8c3e587c9012e 0x22402080450236)) (q (w 0x22415e81970146 0x22632c847a808b 0x15840d282fd0b3d 0x28e0f383be812f) (w 0xb6a07ec24d0735 0x46e18187d30306 0xc0a05dc0cf0175 0x92c4bb40cf9892)))) (q (q (q (w 0x5840348236826f 0xdec23c8c0708a6 0x634089853f001e 0x4940958865010a) (w 0x1ec40a280d5045e 0x5bc08d8691026e 0x2294001892505c6 0x237402180db0a0a)) (q (w 0x11418180cf05da 0xf44464400f8fa6 0x1144528303001e 0x10e1be8344801f) (w 0xa2407e80ab11b9 0x3c0b783210a46 0xad442d8045114a 0xea034c8d90fa6))) (q (q (w 0x15c048403b808a 0xabc0ff808513da 0x3462048c12b05aa 0x52402288a5164e) (w 0x22cc03482b510b6 0x2252007c7d3001e 0x11d2007c00f0076 0x1a0c07a847703fa)) (w 0xf0c2088d9b0fce 0xb2c22e81490772 0xee06d81b30952 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647174213370261184553),(1,712789),(2,7933054781343073476661),(3,67),(4,71637304380335269904613428),(5,120406590783635),(6,139102516093015),(7,16643981365),(10,15504023604),(11,14631420108),(13,7969961819325326213252),(14,119860593524871),(15,71335183677961896652873934),(16,139103322218702),(17,8412201745201760739369),(19,360325357074817042),(20,8560081975006121230376),(21,152464114680003253823547980636583344226320),(22,68010268698601747398205585),(24,62128916914217),(26,16980385985),(27,5132036479801309560133410617729057),(28,972861642219069573),(29,68010194880096407011926161),(30,42041622582407463009852172294735437865),(32,2040039),(33,127008961519656),(34,14429388853),(35,76473450434696397474938945),(37,62127977652292),(39,9039918026994816311483),(40,309517050155985991635311280168),(41,8892375605649576943782),(43,7674638256168252833927),(44,9076770979996406718599),(47,8117540287059971874949),(49,1139543211977056444),(50,963849490866380848),(51,2474706541639984282934696663859250),(57,6241755206),(59,1080944184649654312),(60,9297848144166682435708),(61,14832804046),(62,37783101304556011257348161),(63,648593671881523241),(64,684622468900487209),(65,8117526762517664243845),(68,1130524467246309524),(69,12953575576),(71,1139543211977138389),(72,41875144512382976470661920173086310453),(73,3726656680788385767445),(74,562979093499682836),(75,1108016365720870952),(76,32039153918680209994088487),(77,8188207151),(78,65289853135177458309832745),(79,4868332958840008307124918316834952),(81,307043285808248488234249044014),(82,138548666359873),(83,15034138720),(85,1139537705760907317),(86,4685791280871062825118301246521479),(88,66528037494837),(90,4612145421877625995317),(91,23112715657919412285889370164668241928498440552496),(92,8892321519017231417408),(93,117108257235078),(94,56628003282952),(95,10268180532),(96,118207835963539),(100,67076719501380),(104,14363033752),(105,131955690741894),(106,7859236316688711581841),(108,35738087759892),(110,116554742538280),(111,8855473088854506528832),(112,9445872431976057053225),(113,1031445275377049733),(114,14295408692),(115,9335137995816192155860),(116,562979093499682824),(118,2535578528345141326566107820498985),(119,1013431426489106584),(120,309518863655463425418335862844),(121,1837526928459399234),(125,131955824976004),(127,8449622218285445210325),(128,37782658488103406317936676),(129,16107004001),(132,8523395679932774531204),(133,1085451081402023952),(136,563006032944046133),(137,1040426083131023492),(138,75566940564456010818404530),(139,120409476784302),(144,68725986828341),(145,2535563673064706714421764238442528),(152,8388878359),(153,463909248888594464),(154,55531041890309),(156,8449622214436684710036),(158,2535581008456939921866618655162412),(159,6510329873),(161,4169419075902199283748),(163,1139527816666292357),(165,62128715735087),(166,33853944789819433645621292),(168,4362502177),(169,6912614447),(170,123159664861280),(171,62129319837743),(172,1139534415213011092),(173,1139543211976564831),(174,218259904036963),(175,9798992004),(177,123709689569425),(178,563017027993190445),(179,2535563674878353806357027938058284),(180,20771398479255693815495819495978942508),(186,55531914207237),(188,9445872500154570506385),(189,55531041775623),(190,88859811332358983733592105),(191,74357793356887051208401028),(192,30830043577577798159613956),(194,454910295165706260),(195,563017030140936269),(196,8389238854),(197,495452588557541383),(198,774709854475821097),(199,1080947481842081857),(200,62129319690278),(205,68726389481519),(206,1324114368627269638),(207,96218475716648),(208,633899657944392071698568478760),(209,309518561313305554164122075180),(210,15503515688),(212,604184865318429929678664278057),(214,62128917299292),(215,1116998270905131049),(217,123709353918617),(218,626470506182461405086941970585),(219,794641),(224,59380540940373),(225,1248990111013183758495174549917771730457632805),(226,626471412470813042770552037470),(227,9445854497301805596712),(228,56627600588807),(229,55531042127892),(230,8855301943827497320489),(232,37480869804611960046108720),(234,277331515718263861816842534956),(235,134704470204557),(236,1769972931565568044),(237,14610384314609596538926),(238,1253428),(240,107),(241,14647097636781151133702),(244,68723839303727),(245,1153060607123529837),(246,12483674284),(247,968389931113431190),(250,76473450434696947164127284),(251,20771662165439751357913012604575776788),(252,77380587534781988810170556),(254,65289779474322297157992593),(257,6913007695),(258,463926292661051433),(259,2515281263158860590683543992549396),(261,508942496181952557),(262,563012082606972981),(263,1085491219885859022),(265,982956431121395484359301439494),(266,138548733771840),(267,68726389661775),(268,9298023809294114586677),(270,4169419066555477917737),(271,60480052248614),(272,105015240130715),(273,16980091054),(274,55531042029576),(275,13825794191),(276,16712073328),(277,15089999660526313381934),(278,84122774044758),(280,2515323357351842517655310974828564),(284,426024),(286,50583239761940),(288,309517049934530476161894809632),(289,609131789255698564513322934292),(290,62128917241921),(291,563012082741321825),(292,62129319755838),(295,9076829475107804356625),(296,132504104681649),(297,15089796977652427563026),(298,277330607695589446404865884176),(299,97318524297256),(300,9335151509363248971948),(301,5192923329947298464133601450786961),(302,1360497921723630225098650810869934575212412972),(303,968378385436033159),(304,633901773564567417596147302440),(305,1153060609405583580),(306,1153060608197533870),(308,9445872500154771898583),(310,563003286044237904),(311,1117024664621465641),(315,968365189416861747),(316,9335174023513430991036),(317,62129319977047),(318,1085494519158989007),(321,152464613262206035820603251584587484479532),(328,9445872510601608790190),(330,68727664549933),(331,309517049787010546424902369284),(332,9335174029560744943764),(333,1013427024415604872),(334,66498890031566697129222185),(335,1153060608197492910),(336,9335151512112028197038),(337,2039848),(339,65289853135170858488602665),(341,1581108),(342,16980090932),(344,136905372803112),(345,1130522268155822230),(348,563012082741149773),(349,14362280022),(351,4612194980714175127593),(352,118210721669252),(353,136904835899432),(354,42540427889220429376047691204699529257),(355,20771662158012111048373215666358403116),(356,16711860310),(357,8302034751048126169233),(358,1139548160517644462),(359,67793163363561775000773786327532978220),(361,9445872493556158439572),(363,9445746381771072995502),(365,1253416),(366,123705327018116),(367,563017031214342189),(368,1085491219684565185),(377,1139543212245655604),(378,1139494275454263349),(379,9335137994716412043304),(380,1098998720098902164),(381,2039910),(382,128108608659496),(383,77380587557302186171629781),(384,132506789404712),(386,4949482416684851237181437996507142),(387,2231327526893721222966991303065644),(388,74357424381469331945603206),(391,33854018585804027250196524),(392,140754468642868),(394,4990042280206309279019211041177745),(398,1013428127551135879),(399,563005485335617581),(403,3726634162240425992233),(405,74054823991683100345270404),(408,684615321202122836),(409,7969961796233367183422),(415,7114334273),(416,2515298596435215237769881366954028),(417,68723436593172),(418,127008962560040),(420,56631426146372),(423,32039855016569794759639046),(424,138551350878261),(425,126458937704550),(427,123708011380860),(428,68725852823612),(433,56628070391815),(436,508963389251592199),(437,2515296119950120219758071837474857),(438,8117490733720175542417),(441,1040455223410811033),(445,125358017388676),(449,62127708905479),(453,65965089436714193438302656806399295492),(455,2535563671553217339956758638018564),(456,12027736550504854511622),(459,2535578529251724983796537707946037),(460,414377898183827461),(462,2535603291679657116643798167175212),(471,58280626372673),(478,14362878038),(482,66498890031626630177390724),(488,6912925761),(490,68727664648261),(498,14228693133),(507,1139536064412590180),(510,562985690569449504),(511,7584014415),(517,117661972824128),(518,3911137627376896696364),(532,62129319952471),(541,68723436593188),(550,18777495625972224795035747974415597621),(556,26391030841351),(566,8389255176),(567,123709890871429),(569,990910679573102740),(571,1099002018633785491),(578,37782732234546205602299948),(584,68725651234869),(588,77379554463061319026475160),(600,633901773527669425848832401568),(609,126458200227942),(610,16913473660),(611,562979093835259945),(614,68010194893611054184792209),(626,1139532214645293120),(627,1130522268155428926),(630,563017027187785773),(640,3911124121526621863942),(666,2150145892881844370974055009206316),(671,1139543212379906212),(674,4362412049),(675,9445818456959444689089),(676,12027736550504988786756),(677,68725987008559),(687,14905446628855503986720),(691,9445818439365111021713),(695,9445746396616225054880),(698,1153045214162165905),(703,562979093499682854),(715,1581096),(720,123709488275508),(729,563017029201076269),(735,20771337609745775615891122542405337132),(743,14647178704324095262724),(744,76473634920157584555679894),(745,8389255239),(746,68725584339004),(774,33854018585813373099032620),(787,117658012532800),(823,9076653866060902113415),(876,1153060608667254972),(878,67077793439806),(892,563017031214440493),(895,67077122302031),(899,307042076882487434695424983106),(900,1751958533056086060),(903,1823994134176776196),(904,1842008532686258180),(916,32040297616812779986280454),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(930,32039855025575894637199399),(932,563017030409134125),(938,307041169819187842248950251586),(939,14942340130748496445506),(940,14610298737421724516418),(943,1040450275608535175),(964,1139543212715319489),(986,55531042119757),(999,1013431426019229760),(1005,68725181653069),(1011,990911778010693765),(1014,50583239565331),(1015,463926291520200745),(1021,269902968640626434002379194434),(1024,77380587521266241387331744),(1027,7584096288),(1028,454900949786730537),(1031,68727060734029),(1048,2150098844208105591415721020260358),(1104,35738154827823),(1126,42540427881791579993145869290943520917),(1129,6912958551),(1136,1139548160517644476),(1137,8389378110),(1138,76473450434699700238286993),(1144,8117549265121833009292),(1146,563003286044147789),(1149,8389361724),(1150,302091223272141173928258707500),(1151,7969961797884849471620),(1161,9335178533710396661980),(1162,10201071656),(1163,524328),(1164,8389509214),(1165,1121520016569286852),(1166,35737282355232),(1167,35738154770449),(1168,8389509182),(1172,262470492037476332793191841836),(1173,123160269398222),(1181,1139529467276443796),(1184,1153060607593439420),(1188,88520954478656),(1189,1153060607592603709),(1193,6308741171),(1200,8389492796),(1201,2039860),(1202,16711843924),(1203,454896551270432809),(1205,53332153090118),(1210,4362469408),(1212,8523409190731657134287),(1213,83572547723273),(1214,62128917061673),(1217,32039670540121858879045636),(1218,2150190453584585897409895756611588),(1226,454917442998018089),(1227,8188076097),(1235,454892702644117542),(1237,8389492828),(1240,508942496047636512),(1241,414377898519330836),(1249,62128917102660),(1255,9076811514592278274198),(1258,4169419059958408093734),(1274,4362567712),(1275,8389402686),(1279,1139529467276443801),(1280,122060220833945),(1281,35738288988177),(1283,68010194893611054185111712),(1288,67077793439838),(1292,118761685827731),(1302,563017029805056045),(1306,77380144799408473029337248),(1310,9076870067985174544455),(1313,62126970707985),(1323,7382507579),(1327,12684107808),(1329,8892371100950437871782),(1333,56629412298759),(1334,1080943079768596521),(1339,9335151509363249086587),(1341,8389320769),(1344,62129320009773),(1348,8389320766),(1350,77380587498711402630520873),(1352,62129789829217),(1354,4612194980714644938793),(1359,382843355748802580),(1361,62126769381408),(1366,9445872510600199241851),(1368,604181237950323938583386914886),(1371,50583642480660),(1373,54432000286740),(1378,62129320009798),(1383,770107),(1384,794683),(1389,68727060865084),(1391,15302434957),(1396,68727060865116),(1397,8187682863),(1406,62129185644621),(1408,59380540940356),(1409,59380540940324),(1410,56631426277455),(1415,6308765755),(1417,9003002018100078477460),(1420,68723839295520),(1433,563017029335531597),(1442,1085495069049110703),(1444,2150168177918171692144604718940204),(1448,1031444175731146949),(1450,15034212557),(1452,14942340134597927993410),(1458,9335178535360133865660),(1462,68727060881470),(1476,563017030878896181),(1482,76473782561672966145056988),(1486,508942496182009897),(1500,139102718173331),(1501,1139534415213011140),(1503,67103352950413652806238343),(1508,55531914567716),(1509,9003002018649834406021),(1511,1031449123063652486),(1515,7584096273),(1520,14966300734),(1523,4362469393),(1528,68726859505751),(1529,1153060608667197633),(1531,9335065929974743187604),(1532,66498889919009148279898245),(1534,9076770979996205965462),(1547,68726724976693),(1572,6510092348),(1574,968378385436033174),(1579,1153058409375604949),(1591,122060287959187),(1594,67077793480783),(1603,292763115857453076),(1607,9003096605238333579460),(1620,8388993063),(1622,4362567728),(1626,1139534415213011077),(1629,990895282853200005),(1631,68727060881502),(1635,62129789599789),(1639,563017031214809165),(1643,1819512527936544812),(1651,56631627382820),(1654,1008890439170834528),(1663,123709890871443),(1666,463926292661289037),(1669,1157557610485874752),(1675,62129655259183),(1682,123314603042283878139674690),(1686,62129319952449),(1689,16711680064),(1690,2039872),(1692,77380587498685011130130452),(1694,74357793388417197140197542),(1700,1139544861982810300),(1701,302088502893881115386365616172),(1707,1153060609606852813),(1719,122608030015634),(1729,9335174032859749687509),(1733,1026904281481289765),(1734,125358352932996),(1743,378313914779222020),(1749,130299040931876),(1752,77380587629366377950486741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690460 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x213a034c2a3001d 0xadc00740cf81be 0x3c1648041019e 0x95c01440cf808a) (w 0x29a014c2c3053e 0x33c034804512fa 0x33e15e80d080d3 0x1a600780690451)) (q (w 0x3460fc811f0961 0x10f42bc80770051 0x15bc2ac8d571236 0x67c330866304c6) (w 0x9e413281c7023e 0x2ee437684ff01a2 0xa614c80d3094e 0x13fc13c82ff1199))) (q (q (w 0x1f2203bc4a70dda 0x1a346c180771a72 0xa6401480c301b6 0x33c26286ed09fe) (w 0xa6007804500d2 0xbec15e818f1a69 0x20c2014c00f0052 0x5d44c2406983d2)) (q (w 0x33e69a800e80ef 0x24ec37585051281 0x312406d88cb05c6 0x1043e584ab0242) (w 0xaea020c029001e 0x2594020804507a2 0x315a020c0cf001e 0x29c01486f70562)))) (q (q (q (w 0x36c2067c00f008a 0xa743e440d18dee 0x13dc06881f905c6 0x3c25380290dee) (w 0x29c00784c5057a 0xa9c3e440d1808a 0x19e4346869d0b6a 0xadc69982ed094e)) (q (w 0xaf400780290dee 0x29c067800f01a2 0x3c4b280450082 0x3e02282bb0006) (w 0x137c26b8c750ead 0xba457485d90e72 0x145c37140298d42 0xebc48b40418c1e))) (q (q (w 0x1163e387cd000e 0x29e00780050f85 0x1ab4040809f03d9 0x5ac08a81a70356) (w 0xa3c149827104ee 0x362c07d844f0d1e 0x44c51e40818526 0xdec04289c30ac2)) (q (w 0x354095812506be 0x28c04080c31626 0x96c0e283470c0e 0x1e4426981470616) (w 0x2f5c568808b035a 0x4ec0a087bd0a36 0x1a3c053867f100e 0x1f343ea82f50f8a))))) (q (q (q (q (w 0x1143e380310846 0x16fa040c7cb0fa2 0x146c56881ad11ea 0x20435082df0082) (w 0xc421187cd000e 0x1063e880450f8e 0x28440d686a70e0d 0x80c3e680070a36)) (q (w 0x29c22e86091522 0x1f44020827b0f8a 0xc1439c40818f8e 0x32fc3e48b590d06) (w 0x117404082470572 0x9bc66387c5014e 0x161c1b4860904f6 0x1f1c21180310082))) (q (q (w 0x11400387d10f9a 0x1d4a018c00f0d2a 0x34a020c54904a6 0x2132022c1590ebe) (w 0x4bc1684081806a 0x9cc5678323010b 0x163204fc6a105d2 0x229a051c58b0132)) (q (w 0xe240c540818102 0x11624d8044819f 0x81a058c0b10fa1 0x1b92068c64b0d4e) (w 0x25c30383210462 0x1a3c3e680070a5e 0x1ef43ea80450f86 0x34e01887cb0b2e)))) (q (q (q (w 0x110c235804b0ea9 0x1f240e5836515fa 0x1f34003852f01a6 0x1f5402287c30fa2) (w 0xe9a025c0310f96 0x1494494842106c2 0x82c37286e90d4e 0xdf41088a570642)) (q (w 0x25c1a28d3d0c0e 0x1f34003856105fa 0x1f0c0d2868f0fa2 0x1f2c2cb87bd008a) (w 0x18a418340978062 0x147c29280410842 0x1a9c22640418476 0x34e1908acf0dce))) (q (q (w 0x10419b81d10125 0xd94190820b01a6 0x12c06280970f92 0x14bc3ea80450f86) (w 0x1f2c3e680070062 0x1f143e885970f7a 0x165c3de80070222 0x177c02181688083)) (q (w 0x7a418d86f90f92 0x2d43508adb12c2 0x1f443e587cd000e 0x10417a87d505da) (w 0x1742020c5970f7a 0x1a4c5dd8cb50582 0x34b406886dc8087 0x1f34003852f0642)))))) (q (q (q (q (q (w 0x1163e883570f7a 0x2643888d2502ad 0x92428f852500aa 0xc84696820b0322) (w 0x1f0c02280c5018e 0x1f3400387c90086 0xd5c3de8a570faa 0x1043e286090062)) (q (w 0xb343e140458fa2 0x1a7c32585d708ca 0x345c0a5839f03a2 0x8440ab81530136) (w 0x2a042ae8ac50146 0x1f543de8a57008a 0x1c018852f06ae 0x1043e886090f9a))) (q (q (w 0x333c16f840c808b 0x32fc3508b6d0097 0x18243e68007008a 0x245a022c0410fa2) (w 0xcc43e6800700fa 0x3c02087d10006 0x8f44944041808a 0x1b9c28f852503a2)) (q (w 0xd5c0d740458136 0x3c02080310d2a 0x3fc5e5817e80ab 0x25e43e480ef0d06) (w 0x1f4424d844f013a 0x2adc494407d8d1e 0x3cc48c860f027a 0x19a049c3430e76)))) (q (q (q (w 0x238c163852504e6 0x4f448c40678d42 0x11840338323081a 0xb7c47d89610baa) (w 0x14d432a40678d42 0xa1c0f1815d0706 0x24c03382e903b6 0x203c35082df0136)) (q (w 0x15403e87c3041a 0x1f4400380310f8a 0x2c43e580410f9a 0xc1984031801e) (w 0x2db40258cbe8083 0x1f4400386a10c12 0xc602a80310f9a 0x39c130404b811e))) (q (q (w 0xd4c45540558de2 0x171c2e5802280cf 0x2bac65481bc8047 0xef4426407d8d42) (w 0x17245f888ac8127 0x305c3fd8490812f 0x5c04380908133 0x185419289208137)) (q (w 0xd642928098813b 0x11d204cc2e9159e 0x113c24d847303ae 0x2c617087c68147) (w 0x15a205ac7cd067d 0xd943278a9f1296 0x1f0c02a87c90396 0x14c37880210096))))) (q (q (q (q (w 0x12e0188301034a 0x12c068c0b50f8d 0x34e00381108097 0x1f2c069804b0fa9) (w 0xa82025c7c5122a 0x1f1a00fc01f09de 0x1f340038159075e 0x245402580c30f8a)) (q (w 0x14c02780168097 0x1b642fc81ed034a 0x684111829100c6 0x1bc427f87c906ca) (w 0x1f0c06e87c700aa 0x1a3c01883010096 0x1f52025c7c50f96 0x2454003804b0222))) (q (q (w 0x245417a80a48097 0xb84018404b8096 0xc404780d0809f 0xce202ac7d500a7) (w 0x335c58782d1025e 0xe24109870f0e6e 0x194c32580af074e 0x1ed41ec8a9f0422)) (q (w 0x70c17182231a0a 0x2f242eb83490db2 0x15740e0813506ca 0x1bc417b84ff0f92) (w 0x1543e180dd0f8e 0x1c01886230faa 0x12c48a87c50f9a 0x24a42998b1880ab)))) (q (q (q (w 0x1a8437f84d71692 0xc8404c848480c7 0xf643e6800708ba 0x1a845c482ed11f6) (w 0x2f2458281c28133 0x352c141855d06ca 0x18c04c87c30baa 0xbb447d8b8907b2)) (q (w 0x245402a819b0d42 0x1f3400380310c46 0x157418f40558096 0x2be2e7858e814b) (w 0x14e3e280531229 0x1f240bb836519cd 0x1f0c06e87c705ee 0x1543e2803100a6))) (q (q (w 0x1a8414a40538096 0x15448a80530faa 0x1c10b805080a7 0xc19883850f9a) (w 0x12e007804b00a6 0x14635085b312d5 0x16a42f88b45003d 0x7e33f827d0ac2)) (q (w 0xa4c1af80c305a5 0x7c3e481731012 0x12c05380310de6 0x1f1c0db810a803f) (w 0x14e01887bd06ae 0x19f464780210589 0x15842d4853f0be2 0x562010c6f104fa))))))) (q (q (q (q (q (q (w 0x3843e184f7151a 0xc437880210f92 0x14c06880218096 0x32418740538faa) (w 0x6a4192891906be 0x38c56889f70a36 0x15842d4868300f6 0x1a84018862304fa)) (q (w 0x12c3e58053014e 0x1c6403e870880ab 0xbc6cf80cb00da 0xa34149880904ea) (w 0x269a017c1730876 0x1ee3508aeb1952 0x146c0be813f04a9 0x10ec03d81d90e56))) (q (q (w 0x188c02a87c902e6 0x14c02587cd0062 0x137c0a640558f96 0x23ec0f4802f0636) (w 0x15417680f11712 0xc431180a708ba 0x1a8402587cd000e 0x1262017c7cb00a6)) (q (w 0x10c42a38a630916 0x45c0de80170326 0x8cc135825112f6 0x53c0458b4505ae) (w 0x1f2413e85610b52 0xc437d87cb0096 0x40202ac02f0f8e 0x5cc02787c306ca)))) (q (q (q (w 0x1f2c029804b00aa 0x3c2017c02f0f8e 0xbc3de82ed0642 0x1f3400380310c46) (w 0x1e22017c7cb00a6 0x1f1405380310be2 0x5cc0f58b02809f 0x1f1c053804f0f92)) (q (w 0x12c01883570de6 0x13e3ea87c5005e 0x247c373815b0f21 0x1b6434f82e30642) (w 0x17c433e84ff172a 0x23c3e182050f92 0xc405a87c70de2 0x13c3de804b005e))) (q (q (w 0x1242027c7c50faa 0x1dc4d3405381da 0x13040a6864f0896 0x9543ab81a31356) (w 0x1ce448c8187025a 0x27dc28d8241027e 0x188c1018053013a 0x12c3e680070062)) (q (w 0x1f1402786a1005e 0x1f14018845d0162 0x43c65d40558f7a 0x134c075815f0166) (w 0xaa412f80a9088a 0xa140c98985071e 0x6f413f81e302e2 0x8cc1288363037e))))) (q (q (q (q (w 0xb8c2b3834b12f6 0xc4311839d0e6e 0x22c35087cd000e 0x12c01782050d26) (w 0x136429281d480ef 0x124460b8acf09c2 0x53c37d809d00ee 0x1f0c05382050f8e)) (q (w 0xc431187bd00aa 0x1f14017804b000e 0x175412e4055809e 0x18c04c87c3040a) (w 0x66c5c488fb07b2 0xc4311805505da 0xbc02587cd000e 0xbe3e2804f0d42))) (q (q (w 0x7cc0df80710215 0x1f1c05a87bd003e 0x5b43e280310042 0x7e3ea804b005e) (w 0x14145f98dab0171 0xd5c37987c7014e 0x5b43e280310f7a 0x1f2c3ea804b005e)) (q (w 0xbac656401f803e 0x7c025802f047e 0x6743098918803f 0x17a439780f3052e) (w 0x28b435e870f0e22 0xbc4036806f04ea 0x3a4263857f0d42 0xbc0e7801f012a)))) (q (q (q (w 0x7e02587cd000e 0xc3c2e98131090d 0x144c5f880530246 0x8600180070a96) (w 0xc9419180010e6d 0xcc43e68a890a46 0x3c025801f0006 0x1b40378180805f)) (q (w 0x73c074857f04ea 0x1c350802f09da 0x12c00f80030662 0x14c39c402f801e) (w 0x24a2027c0030a96 0xac1cb8071017a 0x10ec0b340538312 0x1d5c027805302e6))) (q (q (w 0xc46982170312 0x1c4015404f870a 0x13c05280e900a2 0xc46982170312) (w 0xcc4017802b870a 0x1f34025801f0006 0x3c0188623000e 0xbe0408898803f)) (q (w 0x18540ca8325043d 0xf542f28b008063 0x2a5415f80288097 0x1a2014c6a105be) (w 0xebc3de404f85da 0x156286826c80a7 0x5544538047005d 0x11e16d801e805f)))))) (q (q (q (q (q (w 0x1cea031cadf0255 0x27d4079809f02ca 0xbb435080070642 0x1be44f833e80d3) (w 0x1de20582b5003d 0xf64190806911c5 0x1a841768b8911f6 0x28d4107855880d3)) (q (w 0x128c134814909ca 0x4e203dcd0b109e 0xbe2045c44f01b6 0x14ac49580db0656) (w 0xc24008801f16aa 0x1a4c07c844f17fa 0x4a2008c01f1402 0xfc086813b14be))) (q (q (w 0x132c1e2847300be 0x7c5aa852b1256 0x2804008875f0176 0x7c07c844f17fa) (w 0xe43cd403f8d26 0x2d54495813f078a 0x1d7c05d850b003e 0x28045fe803f0022)) (q (w 0x7c07c8693089e 0x141d7884a8023 0x7840038011000b 0xe4c00b4011801e) (w 0x23fc5aa8a190016 0x43418a80750212 0x51407c80390d26 0xfb400e400b803e)))) (q (q (q (w 0x1b6c26985070a02 0x20c42f882e31a92 0x139c19980311162 0x22d40c288a90cfa) (w 0x1c6438049009e 0x6ac0564031808e 0x41444480311156 0x2c06180db19da)) (q (w 0x3e41908a030f4a 0x213c02381e1003e 0x8d4450400b8022 0x1c0024011808e) (w 0x2c00f849f03c2 0x6c40574005801e 0x26cc3f68abb02e2 0x17c4455803d09a6))) (q (q (w 0x93445a88b1036a 0x25d4034873705c6 0x784003891d13ea 0xc8450187a5028a) (w 0x22a464380d9003e 0xc60238889030a 0x22c43818aad0089 0x1c34a803d0be2)) (q (w 0xc8450187a5028a 0x213c64380d9003e 0x61445488b50cfa 0xf600780471112) (w 0x1b94494821b08b1 0x192c22183ed1306 0x119c1cc801706c2 0x134c28384f308d6))))) (q (q (q (q (w 0xbb419a88b5007a 0xc84444800705c6 0x11c4278c8701b2 0x254c1b080f2807b) (w 0x441478a9f0e76 0x3646438031007a 0x222402381e1000e 0x127c002884f0642)) (q (w 0x22a2018c01f0016 0x6ec455817b036a 0x22d403681c91162 0x1a4387828b049a) (w 0x24742af89f512ea 0x1e940a281e1000e 0x7c02383211406 0xf644480c7018a))) (q (q (w 0xe441a7807308c9 0x149428f80f30c96 0x86c3a986e90dca 0x261403687290e22) (w 0xcd414581b9037e 0x78400382eb05ca 0x31c0628321008e 0x1ce0368a6a807f)) (q (w 0x9cc3548085161d 0xd8421540858642 0x33c03983ab0c26 0xe2c3b1806d0712) (w 0x22ac042873703b2 0x22c445a88a9036a 0x2e74034823f06d6 0xf401f8011066e)))) (q (q (q (w 0x1e940a28031018e 0x78400383211406 0x222423e884f008e 0x7c005849f000a) (w 0x1c0088830800b 0x12018c047190e 0x1600f800b020e 0x17c6c6809100fd)) (q (w 0x2fdc02c8bfd0146 0x113c04584f90366 0x524251810d008e 0xdb400b400b803e) (w 0x7c0a484a3099a 0xfa432e8258807b 0x7424a81df03ca 0xc745df805d1ade))) (q (q (w 0x49401e807f0032 0x16627f8bf90256 0x1e401e837319fd 0xc8450187b3062a) (w 0x43434989cf008e 0x7c0a484a301f2 0xb8c02c82ed05c6 0x43434989cf008e)) (q (w 0x7c0a484a301f2 0xdcc67f809a80b3 0x1ecc0b1831500f2 0x273c0f0891f00d2) (w 0x128c07c810d0d26 0x164008801f0292 0x1e9a02fc047000a 0x1e84536836b1226)))))))) (q (q (q (q (q (q (q (w 0x22f2036c6b3008e 0x115c339836b0ac2 0x6c36788930502 0x1d401e88e502f2) (w 0x1b40b18039062a 0x247c2738337173a 0x128c08689cf0642 0x7c07c800b0292)) (q (w 0x11c02c80110d26 0x1402f84ff0d66 0x46413f8c4c8023 0x1bf411382670442) (w 0x15d40508057024e 0x280c3d98163010e 0x3c02386950642 0x273c00e84fd0292))) (q (q (w 0xc7425180f70d26 0x17ec05b401b803e 0xccc3d380670cfa 0x2f9c3d087af030a) (w 0x13c06d852f0642 0x1bc45368c87000e 0x1a4c4e7801d1002 0x52418e84a301ee)) (q (w 0x30c0f0803105c6 0x33406b815f0092 0x73201cc047003e 0x49c046811903be) (w 0x58c04380a100ae 0x6c40086f10072 0x273c082801d09fa 0x13c01882e30d26)))) (q (q (q (w 0x11c0038c8703c2 0x12406181490946 0x57c07b8005063a 0x7c00880cd01ae) (w 0x14a45e786728023 0x2864637828108ae 0xb64154401b8d26 0x125409286710232)) (q (w 0xc7402e805b0f9e 0x43434989cf0032 0x3e4251852f1292 0x11bc26982428063) (w 0x14bc4a484a317f2 0x3e43498011000a 0x1fc0234039803e 0x7c07c84a3021a))) (q (q (w 0x72403e838e8093 0x134c1b9828b10a6 0x945fc846f0072 0x14bc4a488550946) (w 0x3a400f80f9000a 0xb8c023801100d6 0xf429487ce804b 0x940af804918de)) (q (w 0x4344e782e30062 0x3e4005884b0946 0x7c29789490d26 0x96008885d000a) (w 0x824338821904bd 0x16c01888f1092a 0x1a4c4e7801900ba 0x252407c84a3021a))))) (q (q (q (q (w 0x134c00f80050a5e 0x217435080250d7e 0xcc47840398022 0x47404840138026) (w 0x3040b1803d099a 0xe4009815f0092 0x1a8401286bf09a6 0x128c08689cf10ba)) (q (w 0x14bc4a4869301f2 0x960028011003e 0x11c018803d00fd 0x43401284ff0026) (w 0x128c07c8693139e 0x7c002852f1292 0x160c42840318022 0xfa432e866d12ce))) (q (q (w 0x142c24a827707ca 0x17402d88f1003a 0x2c00c831d177e 0xc4189818d05c6) (w 0x9427f8013008e 0x3e434989cf021a 0x1429789490946 0x214200cc011003e)) (q (w 0x89436786c70036 0x281c00b807f0aea 0x640af8a1906fa 0x9427f80130062) (w 0x434005806b1096 0x3e434989cf008e 0x128c008852f1292 0xb3a005c01f000a)))) (q (q (q (w 0x93c03e873b08da 0x3c023800700e2 0x125418b81ee8027 0x142c030822711c6) (w 0x58c01680870142 0x61442880130f36 0x11c42a80950686 0x41406d884b0186)) (q (w 0xc7400e83cd0f9e 0x252407c8693139e 0x1425180110a5e 0x2c06b80cd02be) (w 0x14bc03d4013803e 0x88c5b2401790ba 0x284030808d0566 0x93c3cd8163010e))) (q (q (w 0x19f42fd801710b2 0x4c42e818510a2 0x212c18e8105003a 0x33406b80db02be) (w 0x3e44e7800b0186 0x3c25180470d26 0x7c002852f1292 0x1600f82b50022)) (q (w 0x1d12005c327008d 0x1442bf8a2d09ae 0x11c003802b0042 0x1d62008c54b0d42) (w 0x2ac41c2837f0002 0x60d684d309be 0x1400f802f1145 0x7c03781548027)))))) (q (q (q (q (q (w 0x7c3138017800a 0x7f40324019800a 0x27fc17c87e7045a 0x52406d81b308ee) (w 0x13dc00f84a90cfe 0x2041268887114e 0x14bc0098047000a 0x5c03b40198032)) (q (w 0x5e002801908ba 0xfc01b8a770089 0x2e7410582e305ca 0x227c003832112ea) (w 0x4c0238093049a 0x5c00c84ff0a5e 0x6e00288a70cfa 0x147c0e882130eb1))) (q (q (w 0x1c19081430a4a 0x6fc026821d0a5e 0x11c4ea824d02e6 0x229c44f801b07ee) (w 0x3c00c80050126 0x4e00b852f0026 0x213417681e900d1 0x1444f801f056a)) (q (w 0xd4419f40138026 0x340028155065a 0x5e00f800f0026 0x343d98545008d) (w 0x2d4200cc00f0026 0x23f200dc68305f2 0x1fbc17586490c9e 0x6c460829d132a)))) (q (q (q (w 0x10dc01d82cb0a16 0x13e4254835f0032 0x11c46d80170366 0x3c06d8013001a) (w 0x9140aa4017803e 0x6600f8013000a 0x6cc1af8a43008d 0x10bc01d401d803e)) (q (w 0x20c1bd402189f2 0x230414e82e301aa 0x743d980210036 0x5240d984f90952) (w 0x7c06d80170032 0x3c009800d008e 0x5c53d8012802f 0x19c4337829a802f))) (q (q (w 0x11d416e815f0cc6 0x12a4341837708ee 0x13e400f81b301b6 0x7600682148033) (w 0x7c0078013002e 0x144c0c38010804b 0x4c04b80130d42 0x7c0028155004a)) (q (w 0x1c28a80008023 0x6009804700aa 0x7c007801d0025 0x188c08184230002) (w 0x55400b86830022 0x600f80db000a 0xa200ec215003d 0x2142012c047000e))))) (q (q (q (q (w 0x4400e8025056a 0x3402380010046 0x7c0028155002e 0x1542000c00f0026) (w 0x6c18b842d17c2 0x36c0a484a90032 0xad442e84f90366 0x3400b8001003e)) (q (w 0x18a008c00f0026 0xc428800b05c6 0x93c3cd400b8026 0x44152802110b2) (w 0xad400580190036 0x11c06d81b309f2 0x40a484a9001e 0x552000c017003e))) (q (q (w 0x1400f8007075e 0x4c0018001111e 0x2ac1e884c28017 0x4c00280010a5e) (w 0x4c0018001112e 0xe0098a7b0016 0x4001800500ed 0x14bc38183108003)) (q (w 0xab447040038002 0x40ee40058002 0x3e00089628017 0x1f52008c0010471) (w 0x415540138016 0x1f340038053002f 0x10c3e340198016 0x66009800b0032)))) (q (q (q (w 0x4c006800b0f8a 0x344b188dc801b 0x1a7c4cb401b8002 0x6c2f8885b000a) (w 0xe00d8003001a 0x24ec002800908e5 0x428280e5055a 0xc17988b2800b)) (q (w 0xe000800d11ba 0x18b41a081fb1361 0x232421486090a3a 0x21fc2b1801502a2) (w 0x229400083ff049a 0x4400188d90032 0x12001c00d10b6 0x428280e50112))) (q (q (w 0x237400180350966 0x3c00c800d0016 0x40ee87c48007 0x77402987c6800b) (w 0x40f080070556 0x400285a10013 0x62458c8928800b 0xe14099821711a6)) (q (w 0xaac3de815107fa 0x1f2c00087cd000e 0x4400180150016 0xbca001c001000a) (w 0x405f40058002 0x560008014801b 0x7d200cc001004d 0x40a8401b8002))))))) (q (q (q (q (w 0x25842ea82828003 0x183200ec2cf0456 0x238c49082e705de 0x111400c401f81e2) (w 0x2ccc1ea87db03ee 0x594309801d09c2 0x66350892111c6 0xe001800b0f85)) (q (w 0x7841d7800b0f8d 0x14009401d800e 0x1400587d0800b 0x44ba4005803a) (w 0x160028011049a 0x1c0f083210031 0x5448e85630f96 0x4400580010006))) (q (q (w 0x1400880011546 0x1600587d28007 0x1ef2006c0030019 0xc0068015802e) (w 0x3600580148007 0x4200ac00b0081 0x2c3e440179546 0xbc3e240038006)) (q (w 0x6c3c840199146 0x1f4400483211406 0x4c00c80110016 0x24a2004c0090a5e) (w 0xfec28f801f0096 0x25d449088e315d6 0x1a843a48b190642 0x1c0f080010006)))) (w 0x54001c00d0012 0x14006800314f6 0x340008017001e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  intro h12 h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h91 h92 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z2799⟩,⟨⟨(R Z191 u100 100),Z4098,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨(R u92 Z601 92),Z1533,Z2372,(R Z3314 u127 127)⟩,⟨Z920,(R u36 Z1771 36),Z2591,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u36 Z2023 36),(R Z2858 u127 127)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R u92 (R u91 Z1372 91) 92),Z2255,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z715 78),(R u63 (R u15 Z1563 15) 63),(R u63 Z2399 63),Z3488⟩,⟨Z969,(R u36 Z1822 36),Z2643,Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1194,(R u57 Z2067 57),Z2908⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,(R u92 Z1434 92),(R Z2299 u173 173),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z787 15),(R u92 Z1639 92),Z2467,Z3598⟩,⟨Z1016,(R u101 Z1894 101),(R Z2698 u100 100),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1221,Z2124,(R u121 Z2935 121)⟩,⟨(R u78 Z502 78),Z1496,Z2346,(R u63 Z3231 63)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),(R u121 Z2516 121),Z3689⟩,⟨(R u85 Z1064 85),(R u101 Z1936 101),Z2768,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u63 Z2811 63)⟩,⟨⟨(R u78 Z291 78),Z4115,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1296,Z2198,(R u121 Z3027 121)⟩,⟨(R u92 Z610 92),Z1541,Z2376,Z3319⟩,⟨Z927,(R u36 Z1775 36),Z2613,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4031,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),Z2031,Z2869⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,(R u91 Z1393 91),Z2262,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z722 78),(R u91 Z1584 91),Z2413,Z3498⟩,⟨Z981,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2674,Z3911⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,Z1198,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4151,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u21 Z1449 21),(R u101 Z2316 101),Z3192⟩,⟨(R u78 Z816 78),(R u92 Z1651 92),Z2475,Z3613⟩,⟨(R u92 Z1026 92),(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),(R Z3932 u12 12)⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,Z1227,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z509,Z1507,Z2356,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1728 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3746⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),Z2773,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u101 Z1999 101),(R u63 Z2815 63)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4119,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R Z643 u5 5) u14 14),(R u78 Z1545 78),(R u15 Z2386 15),Z3327⟩,⟨Z932,Z1791,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,Z2051,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4137,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 (R u91 Z1424 91) 92),(R Z2271 u100 100),(R Z3155 u127 127)⟩,⟨(R u15 Z730 15),Z1609,Z2437,Z3506⟩,⟨Z990,(R u37 Z1879 37),Z2680,Z3915⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z491 78),Z4156,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1470 u157 157),Z2325,Z3199⟩,⟨Z820,(R u37 (R u1 Z1672 1) 37),Z2483,Z3645⟩,⟨(R u21 Z1045 21),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4090,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1235,Z2164,(R u121 Z2944 121)⟩,⟨(R u91 Z541 91),Z1518,(R u78 Z2362 78),Z3304⟩,⟨Z897,Z1755,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3769⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),Z2790,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u36 Z2017 36),Z2838⟩,⟨⟨Z384,Z4124,Z384,Z384⟩,(R u92 Z1328 92),Z2222,(R u92 Z3097 92)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),(R u15 Z2391 15),Z3412⟩,⟨Z955,Z1811,Z2636,Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1190,(R Z2058 u100 100),Z2897⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R u91 Z1428 91) 92),(R u37 Z2278 37),Z3178⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2688,(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1215,(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z497 78),Z4162,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u85 Z1487 85),Z2335,Z3208⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2487,Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),Z2764,Z3982⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R u121 (R u91 Z1265 91) 121),Z2168,(R u121 Z2975 121)⟩,⟨(R u91 Z548 91),(R Z1525 u14 14),(R u78 Z2368 78),Z3308⟩,⟨Z903,(R Z1760 u100 100),Z2586,Z3813⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),Z2794,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z2802⟩,⟨⟨(R u78 Z284 78),Z4099,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨(R u92 Z603 92),(R u78 Z1536 78),(R u78 Z2373 78),(R Z3315 u127 127)⟩,⟨Z922,(R u36 Z1772 36),Z2592,Z3821⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u36 Z2028 36),Z2859⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R u92 (R u91 Z1373 91) 92),Z2256,(R u57 Z3111 57)⟩,⟨(R u78 Z719 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z2401 15) 63),Z3489⟩,⟨(R u91 Z970 91),(R u36 Z1825 36),Z2644,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,(R u57 Z2070 57),Z2909⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R u92 Z1437 92),(R u101 Z2304 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z797,(R u92 Z1643 92),Z2470,Z3599⟩,⟨(R u92 Z1020 92),(R u101 Z1895 101),(R Z2699 u100 100),(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1222,Z2135,(R u121 Z2937 121)⟩,⟨(R u78 Z503 78),Z1500,(R Z2351 u14 14),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1724 36),Z2541,Z3690⟩,⟨(R u85 Z1065 85),(R u101 Z1937 101),Z2769,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4012,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2812⟩,⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1305,Z2201,(R u121 Z3028 121)⟩,⟨(R u92 Z611 92),(R u78 Z1542 78),Z2382,Z3321⟩,⟨Z929,Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),Z2035,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u91 Z1421 91) 92),Z2265,(R u121 Z3137 121)⟩,⟨(R u78 Z723 78),(R (R Z1603 u79 79) u127 127),(R (R Z2432 u79 79) u127 127),Z3500⟩,⟨(R u91 Z982 91),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2675,Z3912⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4068,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1199,(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4152,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u21 Z1456 21),(R u101 Z2317 101),Z3193⟩,⟨(R u78 Z817 78),Z1656,Z2476,Z3635⟩,⟨(R u92 Z1033 92),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),(R Z3933 u12 12)⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1228,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨Z512,Z1511,Z2358,Z3301⟩,⟨Z883,Z1729,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3749⟩,⟨(R u85 Z1073 85),Z1957,Z2776,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u63 Z2823 63)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z650 78),(R u78 Z1546 78),(R u63 Z2388 63),Z3328⟩,⟨Z936,Z1808,Z2626,Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,Z2052,Z2887⟩,⟨⟨(R Z429 u137 137),Z4138,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u92 (R u91 Z1425 91) 92),(R Z2274 u100 100),Z3158⟩,⟨(R u15 Z731 15),Z1614,Z2439,Z3517⟩,⟨Z992,(R u37 Z1882 37),Z2682,Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1205,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z492 78),Z4157,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u85 Z1475 85),Z2329,Z3205⟩,⟨Z821,(R u37 (R u1 Z1677 1) 37),Z2484,Z3651⟩,⟨(R u21 Z1046 21),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),(R Z3937 u12 12)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4091,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1242 57),Z2165,(R u121 Z2945 121)⟩,⟨Z542,(R Z1521 u14 14),(R u78 Z2365 78),Z3305⟩,⟨Z898,Z1756,Z2579,Z3773⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),Z2791,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),Z2019,Z2839⟩,⟨⟨Z395,Z4125,Z395,Z395⟩,Z1339,Z2250,(R u92 Z3098 92)⟩,⟨(R u78 Z700 78),(R u63 Z1557 63),(R u63 (R u15 Z2392 15) 63),Z3415⟩,⟨(R Z957 u27 27),(R Z1813 u100 100),Z2639,Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1191,(R Z2059 u100 100),Z2903⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u91 Z1429 91) 92),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z777,(R (R Z1630 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2691,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,Z2112,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z498 78),Z4163,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u85 Z1488 85),Z2340,Z3209⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2488,Z3666⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),Z2765,Z3983⟩⟩,⟨⟨⟨Z179,Z4095,Z179,Z179⟩,(R u121 Z1268 121),Z2169,(R u121 Z2976 121)⟩,⟨(R u91 Z554 91),(R u78 Z1529 78),Z2369,Z3310⟩,⟨Z904,(R Z1761 u100 100),Z2588,Z3814⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),Z2796,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z2803⟩,⟨⟨(R u78 Z287 78),Z4100,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1293,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨(R u92 Z605 92),Z1539,(R u78 Z2374 78),Z3317⟩,⟨Z924,(R u36 Z1773 36),Z2593,Z3823⟩⟩,⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R u85 Z1166 85),(R u36 Z2029 36),Z2862⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R u92 (R u91 Z1374 91) 92),Z2259,(R u57 Z3112 57)⟩,⟨(R u78 Z720 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z2402 15) 63),Z3495⟩,⟨(R u91 Z971 91),(R u36 Z1831 36),Z2645,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,(R u57 Z2074 57),Z2910⟩,⟨⟨Z469,Z4149,Z469,Z469⟩,(R u92 Z1440 92),(R u101 Z2310 101),Z3186⟩,⟨(R u78 Z814 78),(R u92 Z1644 92),Z2472,Z3601⟩,⟨Z1021,(R u101 Z1896 101),Z2700,(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1223,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R u78 Z504 78),Z1501,(R Z2353 u14 14),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1726 36),Z2548,Z3697⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),Z2770,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2813⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2205,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z613,(R u78 Z1543 78),Z2383,Z3322⟩,⟨Z930,Z1783,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),Z2045,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4135,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 (R u91 Z1422 91) 92),Z2268,(R u121 Z3138 121)⟩,⟨(R u15 Z727 15),Z1606,(R (R Z2434 u79 79) u127 127),Z3501⟩,⟨Z985,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2677,Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4069,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1200,Z2086,(R u57 Z2925 57)⟩,⟨⟨(R u78 Z486 78),Z4154,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u21 Z1461 21),(R u101 Z2320 101),Z3195⟩,⟨(R u78 Z818 78),Z1659,Z2480,Z3639⟩,⟨Z1038,Z1905,(R u37 (R u21 Z2720 21) 37),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4088,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1229,Z2152,(R u121 Z2942 121)⟩,⟨(R u15 Z525 15),Z1513,(R u78 Z2359 78),Z3302⟩,⟨Z894,Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3756⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1958,Z2777,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2011,(R u63 Z2824 63)⟩,⟨⟨Z363,Z4121,Z363,Z363⟩,(R u92 Z1325 92),Z2220,Z3052⟩,⟨(R u78 Z651 78),Z1548,(R u15 Z2389 15),Z3352⟩,⟨Z943,Z1809,Z2627,Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1187,Z2053,Z2888⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u91 Z1426 91) 92),(R Z2275 u100 100),Z3166⟩,⟨(R u15 Z734 15),Z1620,Z2450,Z3519⟩,⟨Z995,(R u37 Z1885 37),Z2684,(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1206,(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,(R u85 Z1481 85),Z2330,Z3206⟩,⟨Z822,(R u37 (R u1 Z1678 1) 37),Z2485,Z3661⟩,⟨(R u21 Z1052 21),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),(R Z3938 u12 12)⟩⟩,⟨⟨⟨Z172,Z4092,Z172,Z172⟩,(R u57 Z1245 57),Z2166,(R u121 Z2973 121)⟩,⟨(R u91 Z546 91),(R Z1523 u14 14),Z2366,Z3306⟩,⟨Z899,Z1757,Z2580,Z3774⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),Z2792,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),Z2020,Z2851⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,(R u92 (R u91 Z1369 91) 92),Z2252,Z3099⟩,⟨(R u78 Z705 78),(R u15 Z1561 15),(R u63 Z2394 63),Z3420⟩,⟨(R Z962 u27 27),(R Z1814 u100 100),Z2641,Z3904⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1192,(R Z2060 u100 100),Z2906⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 (R u91 Z1430 91) 92),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z785 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R Z2696 u100 100),(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,Z2117,(R u121 Z2933 121)⟩,⟨⟨Z500,Z4165,Z500,Z500⟩,(R u85 Z1490 85),Z2341,Z3210⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3668⟩,⟨(R u85 Z1061 85),(R u101 Z1933 101),Z2766,Z3984⟩⟩,⟨⟨⟨Z184,Z4096,Z184,Z184⟩,(R u121 Z1271 121),Z2170,(R u121 Z2977 121)⟩,⟨(R u91 Z558 91),Z1530,(R u78 Z2370 78),(R Z3312 u127 127)⟩,⟨Z906,Z1765,Z2589,Z3816⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),Z2797,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4009,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z2806⟩,⟨⟨(R u78 Z288 78),Z4114,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1294,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2982 121)⟩,⟨(R u92 Z607 92),(R u78 Z1540 78),(R u78 Z2375 78),Z3318⟩,⟨Z925,(R u36 Z1774 36),Z2594,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R u36 Z2030 36),Z2863⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,(R u92 (R u91 Z1375 91) 92),Z2261,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z721 78),(R u91 Z1580 91),Z2409,Z3496⟩,⟨(R u91 Z980 91),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2646,Z3910⟩⟩,⟨⟨⟨Z87,Z4065,Z87,Z87⟩,Z1197,(R u57 Z2076 57),Z2911⟩,⟨⟨Z479,Z4150,Z479,Z479⟩,(R u92 Z1446 92),(R u101 Z2313 101),Z3188⟩,⟨(R u78 Z815 78),(R u92 Z1650 92),Z2473,Z3604⟩,⟨Z1022,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z505,Z1504,(R Z2354 u14 14),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1727 36),Z2560,Z3742⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),Z2771,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,(R u101 Z1998 101),(R u63 Z2814 63)⟩,⟨⟨Z336,Z4118,Z336,Z336⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,(R u121 Z3039 121)⟩,⟨Z618,Z1544,(R u63 Z2385 63),Z3325⟩,⟨Z931,Z1785,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1171 85),Z2046,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z415 1),Z4136,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 (R u91 Z1423 91) 92),(R Z2270 u100 100),(R u121 Z3150 121)⟩,⟨(R u15 Z728 15),Z1608,Z2435,Z3505⟩,⟨Z989,(R u37 Z1874 37),Z2678,Z3914⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1201,(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z489,Z4155,Z489,Z489⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3197⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1666 1) 37),Z2482,Z3644⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4089,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1230,Z2154,(R u121 Z2943 121)⟩,⟨(R u15 Z530 15),Z1515,Z2361,Z3303⟩,⟨Z896,Z1737,(R (R Z2566 u58 58) u178 178),Z3765⟩,⟨Z1076,(R u37 Z1959 37),Z2778,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R u36 Z2016 36),Z2829⟩,⟨⟨Z372,Z4122,Z372,Z372⟩,(R u92 Z1326 92),Z2221,(R u92 Z3088 92)⟩,⟨(R u78 Z654 78),Z1553,(R u63 Z2390 63),Z3357⟩,⟨Z946,Z1810,Z2630,Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,Z2057,Z2893⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u91 Z1427 91) 92),Z2276,Z3167⟩,⟨(R u15 Z736 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨Z1001,(R u37 (R Z1888 u5 5) 37),Z2686,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨⟨(R u78 Z496 78),Z4159,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u85 Z1482 85),Z2332,Z3207⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),Z2486,Z3663⟩,⟨(R u21 Z1053 21),(R u37 Z1911 37),Z2753,Z3981⟩⟩,⟨⟨⟨Z173,Z4093,Z173,Z173⟩,(R u57 Z1254 57),Z2167,(R u121 Z2974 121)⟩,⟨Z547,(R Z1524 u14 14),Z2367,Z3307⟩,⟨Z901,Z1758,Z2583,Z3810⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),Z2793,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u36 Z2022 36),(R Z2856 u127 127)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u92 (R u91 Z1370 91) 92),Z2253,Z3105⟩,⟨(R u78 Z709 78),(R u63 Z1562 63),(R u63 (R u15 Z2398 15) 63),Z3446⟩,⟨Z968,(R u36 Z1819 36),Z2642,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1193,Z2064,Z2907⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1432 92),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z786 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2464,Z3551⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R Z2697 u100 100),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,Z2122,(R u121 Z2934 121)⟩,⟨Z501,(R u85 Z1493 85),Z2343,(R u63 Z3226 63)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2511,Z3670⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),Z2767,Z3987⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4097,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2185,(R u121 Z2978 121)⟩,⟨(R u92 Z597 92),(R u78 Z1532 78),(R u78 Z2371 78),(R Z3313 u127 127)⟩,⟨Z908,(R u36 Z1770 36),Z2590,Z3817⟩,⟨(R u85 Z1104 85),(R Z1983 u167 167),Z2798,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
