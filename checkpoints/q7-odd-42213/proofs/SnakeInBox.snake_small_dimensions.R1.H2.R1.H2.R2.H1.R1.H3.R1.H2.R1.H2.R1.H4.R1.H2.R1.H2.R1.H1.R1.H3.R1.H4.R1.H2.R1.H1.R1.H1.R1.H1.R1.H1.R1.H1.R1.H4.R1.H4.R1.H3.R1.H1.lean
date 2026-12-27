import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2690538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 10847144907794593103878) (lf 1044949476048404616) (lf 68727060930661)) (node (node (lf 10268778631) (lf 16913006716) (lf 10268778631) (lf 10268778631)) (lf 15906218125) (lf 14027448465) (lf 2056437)) (node (lf 117110136283283) (lf 1098977826827436180) (lf 119311441764505) (lf 141303419248833)) (node (lf 990895282853200020) (lf 1153027620231151776) (lf 9445746397716005191888) (lf 3293511))) (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 26391030841352) (lf 1925339) (lf 139104127590605)) (node (node (lf 13758505101) (lf 16912449603) (lf 13758505101) (lf 13758505101)) (lf 12819226767) (lf 5704933395) (lf 16980549845)) (node (lf 5838675991) (lf 8254906427) (lf 16846135515) (lf 3326217)) (node (lf 15100813465) (lf 55531042021381) (lf 59380406698052) (lf 3293533))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 876589) (lf 15906611405) (lf 132507192058031)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 46734747664404) (lf 16980598971)) (node (lf 18143619768329) (lf 139101174472891) (lf 12839492372788973043788) (lf 3211559)) (node (lf 1466531) (lf 56630687883271) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 14966972615) (lf 141303419347177)) (node (node (lf 1220629) (lf 16107044971) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 5839142982) (lf 141304224653501)) (node (lf 12550627475) (lf 516155) (lf 16980353237) (lf 3309875)) (node (lf 99517145063557) (lf 14564253893) (lf 15638257833) (lf 138548129792016)))) (node (node (node (node (lf 286727) (lf 12080930868) (lf 286727) (lf 286727)) (lf 15503532199) (lf 647245) (lf 68727060930605)) (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 16174948557) (lf 2056439)) (node (lf 99516071190661) (lf 16577454231) (lf 15101272277) (lf 141303352131776)) (node (lf 4228128791) (lf 1597507) (lf 9445746397715736690848) (lf 3244363))) (node (node (node (lf 2483101701) (lf 15436374118) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 1140973575) (lf 125358553464916) (lf 1140973575) (lf 1140973575)) (lf 1450033) (lf 14430150867) (lf 16443416757)) (node (lf 10256777027746147745798) (lf 16845873339) (lf 9224371956933029675162) (lf 3227925)) (node (lf 106113677861009) (lf 15369609413) (lf 59380406452260) (lf 3309923))) (node (node (node (lf 1006706695) (lf 125355600674856) (lf 1006706695) (lf 1006706695)) (lf 876603) (lf 1695823) (lf 1080995317913600174)) (node (node (lf 3422724115) (lf 15772418144) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 134704738771093) (lf 68727732019293)) (node (lf 17593863946248) (lf 106115557138605) (lf 15101305051) (lf 3162411)) (node (lf 55528357437477) (lf 14430101703) (lf 56631426072614) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 131953475846196) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 14966972559) (lf 8892402629997261095088)) (node (node (lf 29138736029701) (lf 138554572243056) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 119311441748119) (lf 9445872513900345000124)) (node (lf 10805797013) (lf 105565935583406) (lf 123160269373646) (lf 3309885)) (node (lf 125906229502117) (lf 14027382921) (lf 16175145129) (lf 98966247473176)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 15503515783) (lf 1695949) (lf 110016824881924623630434348)) (node (node (lf 10268844169) (lf 15302418532) (lf 10268844169) (lf 10268844169)) (lf 4228243471) (lf 16175079633) (lf 2056419)) (node (lf 14295408773) (lf 135252682358934) (lf 1008925627905638552) (lf 3227907)) (node (lf 34087008157710) (lf 811075) (lf 106993846205060452603936802) (lf 3178833))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 7315628109) (lf 62129856897071)) (node (node (lf 113261375774854) (lf 131955623329876) (lf 113261375774854) (lf 113261375774854)) (lf 62125695672361) (lf 14430134419) (lf 2023639)) (node (lf 118207768879239) (lf 1548349) (lf 68725718605909) (lf 3277083)) (node (lf 1008911880453030032) (lf 15369543813) (lf 9003074085041039229124) (lf 3309933))) (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (lf 1532077) (lf 7449731143) (lf 62129856946225)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 9003002018649834406084) (lf 68727664902236)) (node (lf 720660063086346376) (lf 139101174472877) (lf 123709890928845) (lf 3309867)) (node (lf 55528894341157) (lf 14430036103) (lf 9076843046387410583718) (lf 116557896908816))) (node (node (node (lf 22541666164743) (lf 14228652116) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 53331750412305) (lf 1007715)) (node (lf 10182836929063844724740) (lf 32988906012692) (lf 9076798002144061571270) (lf 8255299647)) (node (lf 14832328845) (lf 141300197744817) (lf 6510313552) (lf 3195205)) (node (lf 8412526040113757855906) (lf 14027366537) (lf 909419) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 1695939) (lf 132507057823917)) (node (node (lf 1207006482650996740) (lf 1597547) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11879702671) (lf 8855446076609906966672) (lf 1859763)) (node (lf 1237015) (lf 1531963) (lf 6241869851) (lf 3318163)) (node (lf 6509830161) (lf 1859779) (lf 59930162520133) (lf 3162451))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 15906513101) (lf 7449927727)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 106114751783081) (lf 46734814781461) (lf 8389615675)) (node (lf 963853893275631750) (lf 1423205656064114740) (lf 68725718556749) (lf 3227941)) (node (lf 417827) (lf 8412670172895966150788) (lf 9003074083391570215076) (lf 3285391))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 14027448519) (lf 62129789829168)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 9003002017000365523092) (lf 68726725247036)) (node (lf 972865490711134344) (lf 16980091061) (lf 15101305037) (lf 3260721)) (node (lf 88255274414894044026257412) (lf 127007486173319) (lf 15638257893) (lf 126453501706256))) (node (node (node (lf 9740061023700435124228) (lf 15436611686) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11611185293) (lf 12396644407632502292496) (lf 811059)) (node (lf 99516071190675) (lf 134702322458773) (lf 9076798002144061472918) (lf 901182)) (node (lf 14832607393) (lf 141300197728417) (lf 53332488618016) (lf 3342661)) (node (lf 1368103) (lf 14564335753) (lf 1958123) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 11274616867) (lf 155653) (lf 155653)) (lf 11745435815) (lf 1044953874094915720) (lf 62129722662989)) (node (node (lf 11342520455) (lf 14227767363) (lf 11342520455) (lf 11342520455)) (lf 8707709976289488437388) (lf 132506252353743) (lf 2007267)) (node (lf 10268876933) (lf 9002857884217955877012) (lf 15101272279) (lf 141304157569248)) (node (lf 990895282853150860) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3342663))) (node (node (node (lf 873787397950718084) (lf 15301640227) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030824968) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 11610988677) (lf 16913031292) (lf 11610988677) (lf 11610988677)) (lf 16040583343) (lf 6107619411) (lf 16980549813)) (node (lf 47830433718279) (lf 4501284810151336230938) (lf 14967070931) (lf 3260685)) (node (lf 12953329809) (lf 11953868503918561476612) (lf 59380406698020) (lf 3342685))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 385059) (lf 14832738445) (lf 132507191861423)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 50583239688212) (lf 16846119099)) (node (lf 18143619751945) (lf 12685107381) (lf 12839492374438441812044) (lf 3227943)) (node (lf 1859747) (lf 12027736550504854511682) (lf 61029808136231) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 16040714439) (lf 141303419314353)) (node (node (lf 29138736029715) (lf 16108052592) (lf 29138736029715) (lf 29138736029715)) (lf 1532083) (lf 5839142934) (lf 139104127525053)) (node (lf 14698111123) (lf 516143) (lf 16980353229) (lf 3178813)) (node (lf 125906229469349) (lf 15637995717) (lf 16175145189) (lf 10200834072)))) (node (node (node (node (lf 548871) (lf 1572899) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 745549) (lf 68726792429645)) (node (node (lf 10268778629) (lf 15033172035) (lf 10268778629) (lf 10268778629)) (lf 7449485359) (lf 14027432081) (lf 2023651)) (node (lf 117108257235077) (lf 16577257623) (lf 123709622493337) (lf 3162371)) (node (lf 4228079639) (lf 565315) (lf 9445746396616225063072) (lf 3260747))) (node (node (node (lf 4630585349) (lf 876579) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 7315529805) (lf 1957999)) (node (node (lf 96216999387271) (lf 126458065109076) (lf 96216999387271) (lf 96216999387271)) (lf 26941189333009) (lf 14698586323) (lf 1135041811574325428)) (node (lf 10268893331) (lf 12819325083) (lf 1810525) (lf 3277077)) (node (lf 123705863905425) (lf 13758931077) (lf 130307497681061) (lf 3178861))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 5436465223) (lf 1076488969238724782)) (node (node (lf 5570207763) (lf 131956428636256) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 121510330671253) (lf 68727732019261)) (node (lf 17593863929864) (lf 12953559221) (lf 139103053766869) (lf 3195179)) (node (lf 29139809902597) (lf 15503843527) (lf 60480052314150) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 16040714383) (lf 9445818464107209818288)) (node (lf 46730922074117) (lf 33538661834773) (lf 122610110881991) (lf 9445872513899808129212)) (node (lf 12684894363) (lf 106115691421873) (lf 122610177982670) (lf 3326269)) (node (lf 125905692565637) (lf 15638143175) (lf 1080992019110461608) (lf 12886147096)))) (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1679555) (lf 110016824868412175078228012)) (node (node (lf 11342585993) (lf 15435874371) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 15101206673) (lf 2056403)) (node (lf 14295670933) (lf 135251876954262) (lf 1794139) (lf 3252619)) (node (lf 1318945) (lf 1614019) (lf 15504023779) (lf 3211601))) (node (node (node (lf 9463472261) (lf 16107044899) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 6241755149) (lf 7584211023)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 14698569875) (lf 2056315)) (node (lf 14429659287) (lf 68723570860085) (lf 53332555767885) (lf 3293467)) (node (lf 1335331) (lf 125908377247941) (lf 9003074085041039229092) (lf 3342701))) (node (node (node (lf 4764852231) (lf 138549740404776) (lf 4764852231) (lf 4764852231)) (lf 1925293) (lf 5302181903) (lf 62129856716849)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 8117540287063797563540) (lf 68727664902204)) (node (lf 7969714099905612644488) (lf 16980123837) (lf 139103322218709) (lf 3326251)) (node (lf 55528894275589) (lf 15503777927) (lf 9076870068535266164902) (lf 117657408552976))) (node (node (node (lf 22541666164741) (lf 14362869846) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 62128917192781) (lf 1007699)) (node (lf 10182981044251920580612) (lf 29140413874196) (lf 8191327264458147414166) (lf 999534)) (node (lf 10805747853) (lf 141300197744801) (lf 6510313504) (lf 3227973)) (node (lf 8412490009117514285188) (lf 15638143173) (lf 876643) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 1794255) (lf 139104396091597)) (node (node (lf 1207006484530044932) (lf 1925315) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040468655) (lf 1728595) (lf 1728691)) (node (lf 1677910035) (lf 4228358203) (lf 549489738181656602) (lf 3326211)) (node (lf 53328528744465) (lf 1613893) (lf 59930162520101) (lf 3178845))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 14832738501) (lf 7449731119)) (node (node (lf 2951623176328392572936) (lf 14362173526) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132503030849705) (lf 51132995510293) (lf 1007707)) (node (lf 1253401) (lf 1423205656064114732) (lf 12839366271999406669900) (lf 3309861)) (node (lf 811043) (lf 1630279) (lf 9003074085041038983332) (lf 3342703))) (node (node (node (lf 2582715319200744800263) (lf 116560312827956) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1532067) (lf 14966989007) (lf 62129789599792)) (node (node (lf 12013723795) (lf 15772467302) (lf 12013723795) (lf 12013723795)) (lf 11289668610479358230546) (lf 9003002018649834291348) (lf 141304224768221)) (node (lf 972865490711117960) (lf 16980091053) (lf 16980386013) (lf 3195187)) (node (lf 99517413531813) (lf 127008023044231) (lf 128108608659625) (lf 9664552976))) (node (node (node (lf 84122371432583) (lf 1572971) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 12396716465226540220432) (lf 679987)) (node (lf 117108257235091) (lf 846776247694688404) (lf 9076798001593970114710) (lf 141304224686305)) (node (lf 14832279693) (lf 141300197630113) (lf 123710025212113) (lf 3162439)) (node (lf 56628003282983) (lf 15638143113) (lf 1925347) (lf 10201423896))))) (node (node (node (node (node (lf 286725) (lf 11275624488) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 1044953874766020744) (lf 62129722662957)) (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (lf 1433647) (lf 123709085573265) (lf 2007251)) (node (lf 12147957909) (lf 1098981675319459988) (lf 123709622509721) (lf 141304157569216)) (node (lf 2214813719) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3162443))) (node (node (node (lf 1089541) (lf 15302156388) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 13758472325) (lf 117661971955796) (lf 13758472325) (lf 13758472325)) (lf 16040452239) (lf 5839151123) (lf 16443547861)) (node (lf 5838659603) (lf 12819341499) (lf 16846151899) (lf 3326221)) (node (lf 15100813457) (lf 11953940561512599404548) (lf 55531914428452) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 15906480269) (lf 131407143362735)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 134705007239381) (lf 1135045110511911098)) (node (lf 17593863946260) (lf 139100906021045) (lf 123709890978005) (lf 3309863)) (node (lf 1351717) (lf 12027664488512300269574) (lf 60480052543558) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 13893165199) (lf 9445818464107210014928)) (node (node (lf 46730922074131) (lf 16912449643) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 47834259308566) (lf 9445872513900345131228)) (node (lf 14698373275) (lf 12953575611) (lf 123710025195735) (lf 3244349)) (node (lf 125905424130181) (lf 13356277897) (lf 132506789388457) (lf 10939990040)))) (node (node (node (node (lf 286739) (lf 1573027) (lf 286739) (lf 286739)) (lf 11745419399) (lf 745551) (lf 68726792429613)) (node (node (lf 11342520453) (lf 15033983072) (lf 11342520453) (lf 11342520453)) (lf 4228243495) (lf 132506252353741) (lf 2023635)) (node (lf 117110136316053) (lf 104465551376534) (lf 14564368537) (lf 3187075)) (node (lf 279240770828025870) (lf 581699) (lf 1859683) (lf 3293515))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 128104984289445) (lf 6241755205) (lf 7584211047)) (node (node (lf 113259362508934) (lf 14227955796) (lf 113259362508934) (lf 113259362508934)) (lf 62125695688745) (lf 14295916691) (lf 16577781975)) (node (lf 118207768879251) (lf 16845889723) (lf 53332555817045) (lf 3293463)) (node (lf 123708011454617) (lf 15369674949) (lf 128108474179749) (lf 3195245))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 7449747535) (lf 1974385)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 134705007206549) (lf 68727731888189)) (node (lf 88520954929301) (lf 139101174472885) (lf 14832853205) (lf 3244331)) (node (lf 55528894308389) (lf 13893165191) (lf 9076870068535266394310) (lf 12886081552))) (node (node (node (lf 1122313) (lf 1572931) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 1712209) (lf 9445818464106941382832)) (node (lf 46732801155093) (lf 33538661720085) (lf 122610110881943) (lf 9335178535360133824700)) (node (lf 14832378011) (lf 106115691421857) (lf 1843297) (lf 3350935)) (node (lf 125906229436549) (lf 14564253833) (lf 1925227) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 1794253) (lf 139104396091621)) (node (node (lf 11342651529) (lf 15436636262) (lf 11342651529) (lf 11342651529)) (lf 11879702695) (lf 16174948497) (lf 2056371)) (node (lf 117110136283269) (lf 135252682260630) (lf 6241869907) (lf 3260675)) (node (lf 2214797329) (lf 1630403) (lf 8634112179769926238370) (lf 3244369))) (node (node (node (lf 10000343173) (lf 16107462768) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 14027432133) (lf 7584210991)) (node (node (lf 26940249612297) (lf 123159664394326) (lf 26940249612297) (lf 26940249612297)) (lf 11215841098488869093392) (lf 1744981) (lf 1024123)) (node (lf 14429642899) (lf 68723570810925) (lf 68725987057749) (lf 3326235)) (node (lf 303139) (lf 125907840311429) (lf 8707908163813707907236) (lf 3162479))) (node (node (node (lf 2617434119) (lf 12886376500) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 7449731087) (lf 62129722499121)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 9003002018649834406036) (lf 68727664771132)) (node (lf 972865490711134356) (lf 12685058221) (lf 15101305045) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 9076870067985174806694) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 15033958496) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 53331750395921) (lf 1007667)) (node (lf 10182981059645083369476) (lf 32988905898004) (lf 9076798002144061571222) (lf 8188182590)) (node (lf 14832378005) (lf 106115557105825) (lf 53332488618016) (lf 3260741)) (node (lf 8412526037914533249156) (lf 14564237449) (lf 1007723) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 26391030841380) (lf 1925327) (lf 139104396091565)) (node (node (lf 9731940485) (lf 16107044931) (lf 9731940485) (lf 9731940485)) (lf 12819226791) (lf 5839167571) (lf 9224480056518695862450)) (node (lf 47830433718291) (lf 8254890043) (lf 14967087323) (lf 3350935)) (node (lf 10805780625) (lf 55531042086981) (lf 55531981545509) (lf 3244381))) (node (node (node (lf 13221601413) (lf 12886278184) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 50583239802948) (lf 1007675)) (node (lf 18143619768341) (lf 106115557187765) (lf 12839492374438441861204) (lf 3326245)) (node (lf 1351843) (lf 56630687948871) (lf 1892455) (lf 3252619))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 16040730831) (lf 62129655382064)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 1482931) (lf 1761367) (lf 139105067180221)) (node (lf 1269787) (lf 9298023808194401697964) (lf 139103053717709) (lf 3227955)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 16175145191) (lf 15771762704))) (node (node (node (lf 9731907719) (lf 1925312) (lf 9731907719) (lf 9731907719)) (lf 12684992653) (lf 15101206735) (lf 67076786634802)) (node (lf 12147925139) (lf 1098981675319574692) (lf 123709622509781) (lf 141304224686273)) (node (lf 846764701211852940) (lf 869299194305052832) (lf 141302345474265) (lf 3211591)) (node (lf 56627600613383) (lf 1044953874766020804) (lf 2056427) (lf 15771828248))))) (node (node (node (node (node (lf 155655) (lf 12080021539) (lf 155655) (lf 155655)) (lf 11342766215) (lf 1044953874766004360) (lf 68727060930637)) (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 15101206733) (lf 2007219)) (node (lf 14295441557) (lf 12819161239) (lf 14564384921) (lf 141304157438144)) (node (lf 4228128795) (lf 1153027620096835744) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 128104447402149) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 102157552558725185994768402) (lf 16443547829)) (node (lf 5838659591) (lf 12685107355) (lf 14967070875) (lf 3178773)) (node (lf 15101075617) (lf 14295867589) (lf 486444291670442020) (lf 3228003))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 483363) (lf 8707854109071898083468) (lf 1080995317913796814)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 121510599237781) (lf 2072701)) (node (lf 13745371906056) (lf 16980091067) (lf 139103322218715) (lf 3326247)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 60480052543526) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 15772057652) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 16040845519) (lf 9445818464107210014896)) (node (node (lf 46732801122323) (lf 16913358972) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 5839044630) (lf 9445872513900345131196)) (node (lf 119859250946194) (lf 12953575599) (lf 123710025162959) (lf 3277117)) (node (lf 99517413499013) (lf 15638077639) (lf 15638241449) (lf 92369177608216)))) (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503581351) (lf 12175328519692063703106) (lf 110016382146554406048989228)) (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 123709085556881) (lf 2023603)) (node (lf 12147925125) (lf 135252682358950) (lf 15101272217) (lf 3195139)) (node (lf 17593931055118) (lf 680003) (lf 6913040483) (lf 3342667))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 7315497029) (lf 62129856897103)) (node (node (lf 113261375783055) (lf 15772319828) (lf 113261375783055) (lf 113261375783055)) (lf 26941055115281) (lf 14698602707) (lf 2023655)) (node (lf 10268893319) (lf 9224227824150620029082) (lf 68725987057755) (lf 3244315)) (node (lf 123708011454609) (lf 14295801989) (lf 130307497435301) (lf 3244397))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 5436465167) (lf 62129856946257)) (node (node (lf 5570224147) (lf 126459138850916) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 134704470204565) (lf 68726792364093)) (node (lf 119307817394327) (lf 12953559213) (lf 16980353243) (lf 3260715)) (node (lf 55528088969221) (lf 15503909063) (lf 9076870068535266394278) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 1597632) (lf 13745036271623) (lf 13745036271623)) (lf 3984766962290204639244) (lf 62128917192783) (lf 9445818463007429755056)) (node (lf 46732801122309) (lf 32988906012708) (lf 118211661586583) (lf 9445872510601273245884)) (node (lf 12684845197) (lf 106115691323553) (lf 53332555735073) (lf 3178821)) (node (lf 6641602578041397330052) (lf 14564335813) (lf 893035) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 1925325) (lf 132507057823949)) (node (node (lf 6198790635083801870468) (lf 1925187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 132506252353681) (lf 1859795)) (node (lf 7822230218758660702340) (lf 1107989973884518550) (lf 8255152219) (lf 3293443)) (node (lf 6509830169) (lf 1728707) (lf 1876069) (lf 3342673))) (node (node (node (lf 11074084997) (lf 16912449571) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 14832771277) (lf 7449927759)) (node (node (lf 44533509398537) (lf 125358687682646) (lf 44533509398537) (lf 44533509398537)) (lf 11216124826914795126800) (lf 51132995624981) (lf 8389615707)) (node (lf 14429642887) (lf 1423171021246464044) (lf 68725987057741) (lf 3178789)) (node (lf 319523) (lf 125908377182341) (lf 9003056068993060733092) (lf 3211631))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 495439944778039310) (lf 62129789829200)) (node (node (lf 14161191059) (lf 138553766936676) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 9002984002601856041108) (lf 563017030879117372)) (node (lf 972861642219094152) (lf 139100905971885) (lf 139103322218701) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 132506789404901) (lf 125353990062096))) (node (node (node (lf 9739988966106397196292) (lf 15302393956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992677) (lf 62128917192721) (lf 811091)) (node (lf 10268876947) (lf 103915996881045) (lf 9076770979996205891734) (lf 999486)) (node (lf 14832377997) (lf 141300197728433) (lf 6510215200) (lf 3293509)) (node (lf 8412526040113556504708) (lf 15638143185) (lf 1941739) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 22542538801160) (lf 1794243) (lf 132507057627309)) (node (node (lf 11611021453) (lf 16107724912) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 6107603027) (lf 16980549861)) (node (lf 1677910023) (lf 4228341811) (lf 14832853203) (lf 3178761)) (node (lf 12953329817) (lf 55530505150469) (lf 59930162274341) (lf 3277149))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 13758931085) (lf 132507192058063)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607919) (lf 50583239802900) (lf 16980599003)) (node (lf 13745439023113) (lf 12953559227) (lf 12839492374438441861196) (lf 3162407)) (node (lf 1368227) (lf 47834057990151) (lf 61029808365639) (lf 3187075))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 14027448463) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 47834326425623) (lf 141304224653533)) (node (lf 1270064576834265106) (lf 1564735) (lf 14832804045) (lf 3277107)) (node (lf 125905692598437) (lf 14027382981) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 92919001325703) (lf 16107700336) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 16174948559) (lf 2023669)) (node (lf 14295408787) (lf 1098981675319574676) (lf 14564384981) (lf 141304224555201)) (node (lf 990879889287708812) (lf 1153027620231151792) (lf 141302345441441) (lf 3227975)) (node (lf 10846892702916925472774) (lf 972891882010476680) (lf 1941613) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bb2475c3bd09c1 0x1a3c18a48ed8ac2 0x1a1c182430d861a 0x79c1aa82fb85f6) (w 0xb741884315821e 0x43c0f082fa91df 0x23ce35a86f691e3 0x12f247ac49d09c5)) (q (w 0x1bda47bc6d10ce6 0x178420048f98ce6 0x23f621f80a691f7 0x23fe35386a90771) (w 0x1bae37786810dd5 0xbfa377c0ed05e1 0x14dc2b949018696 0x16d434185ba9207))) (q (q (w 0x1a3c34c85ce8b6b 0x60c19381668b77 0x19ec271417f82fe 0x136c34284d2864f) (w 0x1b9434984d489a7 0x127425f44db8d42 0x241e35a86d4920b 0x13ce279868d09f1)) (q (w 0xbfa27cc5670792 0xebc26b49098cfe 0x139a486c1151217 0x1854454490f8242) (w 0x1712488c8b11166 0x143442d49138b1e 0x245e08684d4922b 0x229a48cc7c10f0d)))) (q (q (q (w 0x22d248dc50f0a1a 0x21da48ec50f0a0e 0x21c248fc83d0bce 0x179c2d849218a1a) (w 0x1ab410485d09247 0x20f443c8925879e 0xf3c2e8492790e6 0x1fcc49287e69253)) (q (w 0x178443c49258ff2 0x2492493c83d124e 0x24963fc87e70bc2 0x1bca495c3cf09ed) (w 0x19cc379492d8d6a 0x1342498c4e1125f 0x12742604933874e 0x24de2878874926b))) (q (q (w 0x13ca48bc6a9122d 0x4140a8493987a2 0x24f6160825e9277 0x54249fc3a709a5) (w 0x12442c54941833e 0x251636f85b09287 0x251e29585ff0dd9 0x1cb24a4c6150dd5)) (q (w 0x1a8448847198e32 0x216a396c6e90dd6 0x1e324a5c6a30d42 0x92c20787510f4a) (w 0x253e1038312929b 0x4044a8c2e105fd 0x114c22a893092a7 0x1156165837e88a7))))) (q (q (q (q (w 0xc42498c3d10045 0xd34374495586be 0x1d4a4acc6a312af 0x5623a9c24b0e3a) (w 0x12a426a495b833e 0x257e034823492bb 0xc424b0c2070619 0x19e42d2496385ca)) (q (w 0xd6435186e892cb 0x25a61dd84e092cf 0x216a4b5c6c104bd 0x1be24b6c105020e) (w 0x1a8426a496f8c5a 0xbfa4b9c56112e3 0x10d4202497585ba 0x9c412f49778806))) (q (q (w 0x158c30d86ea92f3 0x25f61e884f692f7 0x174a4bfc2e50045 0x260e10489818d5e) (w 0xc324c2c35905fd 0xb744c249878406 0x20024c4c6a10226 0x6b442a498b8a6a)) (q (w 0xe54498498d90be 0x229c0d688709263 0x264634d84f6931f 0x264e0d0819f10e9) (w 0x26560de81bf0469 0x24e24cbc5ff0dd5 0x6840a949398aca 0x266e35d86f69333)))) (q (q (q (w 0x2676346869b0625 0x14a24cfc6750ded 0x17a441a49a18d7e 0x19ec26049a3932a) (w 0x1d463a8824a934b 0x8da4d3c55b0b15 0x196a4d4c5e10416 0x118c32549ab8c5a)) (q (w 0xf4c4bf8312935b 0x108a4bfc2090d5e 0x162c230851d0876 0x58c29449af8b12) (w 0x76c11c49b18966 0xb0c33749b38582 0x23e427149b58c3a 0x67c082815a936f))) (q (q (w 0x26ee35883129373 0x26124dec1bf0382 0x8da4c2c2dd0d46 0xe1a4dfc5e90596) (w 0x24fa4e0c19f06a6 0x2440a949c38abe 0x11b40368406938b 0x272635a86d2938f)) (q (w 0x40c0ad49cb8bfe 0x273e1d685b6939b 0x27460e281cd0fee 0xbc2361c6c30d39) (w 0x24643db49d38cf6 0x1c4248cc63d081e 0x3c3a689d58f7a 0x16dc13d862693af)))))) (q (q (q (q (q (w 0x9ec11c49d98b62 0x97a4edc62704ea 0x1e224eec34506ae 0x2756207800f13aa) (w 0x168a4efc7bd0f11 0x18842d849e18ce2 0xd1c1ad825e93c7 0x279e0e685a493cb)) (q (w 0x168238dc71d0e35 0x254238ec4bd0cee 0x3f44c2495181fa 0x27ae35986f693d3) (w 0x73410e49ed86be 0x27c6171825e93df 0x1b424f9c10f1309 0x1afc34e49f58d6a))) (q (q (w 0x27e60e685a893ef 0x15da4fdc3650701 0x19cc25f49fd88ee 0x1c4c388800e93ff) (w 0xa7414a837e8e23 0x280633d84be8e27 0xa541c14a0385e6 0x10e43144a05853a)) (q (w 0x522503c6670cda 0x12bc3614a0980ea 0x283608c81449417 0xc42507c42f0da1) (w 0x27c60df820f13e2 0x219a508c2dd05f9 0x81412f4a1385ba 0x275e4eb824a840b)))) (q (q (q (w 0x92a50ac1e91421 0x19cc368474d8e9a 0x19c42d04a17897e 0x1e263c4840e9433) (w 0x97a19ec33d04bd 0x1b521a1c3550686 0xc0a50dc4bd0ce6 0xbca50ec9670d2a)) (q (w 0x9dc17f4a1f934a 0x288e07682f29443 0x15da512c09d0305 0x188c2d94a27832e) (w 0x28ae1cd84c09453 0x1c2e386870b001d 0x512386c1970295 0x12742704a2d8242))) (q (q (w 0x28c608c84e6945f 0x28ce0da81b91445 0x52251ac39b0979 0x72c10f4a37832e) (w 0x28ee171832e9473 0x28b251ec0e10289 0x14ac26a4a3f8326 0xedc2db4a4181c2)) (q (w 0x291607089009487 0x52a523c6010da1 0x68c0c14a4981d2 0x29360e6821e9497) (w 0x134a527c6750da9 0xb9434e4a51876e 0x82441e4a53895a 0x1b5e35a86d694ab))))) (q (q (q (q (w 0x2fa52bc1930aed 0x4640a84a59810a 0x29762b084d494b7 0x1b4a52fc4a909e9) (w 0x2962530c609066a 0x4642724a59813a 0xcf61a4833c94c7 0xcfe19f834f04bd)) (q (w 0x13021a7c6350de5 0xe6c2694a658ce6 0x29a622c858294cf 0x135a535c037080d) (w 0x19e42d14a6d8952 0xbf2538c2f314df 0x9d4373869504e2 0x29d631686f294e7))) (q (q (w 0xffc20184910bd5 0xd9c12f4a778a06 0x69c1c24a7986ca 0x12bc2b284f094f7) (w 0x29fe25884f694fb 0x1b42540c6b1026a 0x2a162d08a838ce2 0x2a1e1a688e70679)) (q (w 0xbf23b8c7c10ee1 0x2a2612882df03e6 0x2a2e03380690625 0x1922546c1c505f5) (w 0x9e40c14a8f88c6 0x18dc31c894c9523 0x2a562c985ce9527 0xc4454bc29d0425)))) (q (q (q (w 0x56254cc69b133a 0x2a2c54b4a9b80be 0x4cc27b83130622 0x2a7631685c4952f) (w 0xe141c38367067d 0x97c19f89fa953f 0x2a8654f82c7057e 0x1712551c62d0cb1)) (q (w 0x121c2c54aa58ce2 0x4cc4de4aa78aae 0x162254bca971553 0x162a555c4830ace) (w 0x15242c24aad8ab2 0x22c4e64aaf8aca 0x2ace30086d29563 0x18ac55ac3bb0ba9))) (q (q (w 0x2ae61af88f2956f 0x2aee0fc81190625 0x55255ec6710ded 0x134a55fc159006a) (w 0x1a5417f4ac18a56 0x14ac0708ac38dd2 0x97a562c4bd0982 0xe1c1b28367058e)) (q (w 0x83c1874ac78702 0x2b2e2ad86e89593 0xd9412f4acd8dfe 0x2b461cd85a4959f) (w 0x2b4e01a803705f5 0x1b9a546c0e11519 0x18b44554ad58c2a 0x18b42e34ad79162))))))) (q (q (q (q (q (q (w 0x25e614b897895b3 0x25e256dc0610ba1 0xe1c17f830505be 0x2b7608684d6860b) (w 0xe1256fc6ad0ba9 0x10e42c54ae18536 0x1c6e38d800e95c7 0xcf2572c56509e5)) (q (w 0x23d445e4ae7857e 0xc4a574c1190266 0x23d44604aeb8422 0xcf2576c1190266) (w 0x2bbe1c3838506ce 0xc021b4c32506d1 0xc3a578c6a703da 0xa741894af3853e))) (q (q (w 0x97c14ec2dd11de 0x171a57ac6890d82 0x1abc5644af78b1e 0x2be635788ee9593) (w 0xda6477829d06d1 0xc0257dc3d30809 0xd7c1864a219442 0x2bfe37c8afd83f2)) (q (w 0x60a580c2950619 0x163c2e44b038076 0x2c1e35986e6960b 0x17fc584c6b30dd9) (w 0xb741b482fe9617 0x1f0c15987fe86d3 0x1f4415988b0961b 0x2c462a984d4961f)))) (q (q (q (w 0x2c4e1a8834104bd 0xe1258ac5930b99 0x21fa580c3671602 0x1dca58bc7cd0566) (w 0x277e1d2840f13be 0x2b1a58cc6010c0e 0x16e2573caef15ce 0x2c6e3728aef8d22)) (q (w 0xc1434a85f70dcd 0xc161a6838105fe 0x2c7601d827903e5 0x2c7247ec03d11f9) (w 0x17f43624b1d837a 0x192e2fc864a8d8b 0xf72323c5f90c8d 0xe642ca43dd872a))) (q (q (w 0xee61c983b88b2b 0x13e247fc39311fd 0x6fc10944f98a06 0x19262fc86488427) (w 0x189a312c5f70c49 0x17dc31446278bee 0x7ce0de81f28c53 0x7d20f7c1bd03dd)) (q (w 0x6f40fb41f5837a 0x7c60de81f083ef 0x25e24d6c5f91359 0x17e45474979837a) (w 0x2c7e0828900951f 0x1842309c5ef0c25 0x17bc30746118bde 0x242634789088c1f))))) (q (q (q (q (w 0x8020ffc1b703fd 0x6e416d4201836e 0x129e1c784a685b7 0xf121d2c38b0749) (w 0xe341e143c5871a 0xf1e1c683c68787 0xe8a0eac1b503a9 0x17c431e43a38716)) (q (w 0x16462f985908c7b 0x7620ebc1b503ad 0x20c4d441d9836a 0x273e35289ce9353) (w 0x2962514c69f1451 0x1a945214a59833a 0x2b763548adc9487 0x29ca58dc69f1635))) (q (q (w 0xe4c4d74a7386ae 0x1cb6363872c935f 0x276a4f8c6af13e1 0x96c54449db8bee) (w 0x2a663468a989513 0x2c624bfc39512fd 0x17c45494b198bde 0x2b163518ac49527)) (q (w 0x3a38bc717001d 0x1c54007470f8e1e 0x1c563a4824a801f 0x92a3a4c74b0495) (w 0x1d7416d424b8e9e 0x1d3e3af82da8e97 0xb6a3adc75b05b5 0x1e1420742db8ec2)))) (q (q (q (w 0x1d7e3c3840e8ebb 0x103a3b0c78b081d 0x1e3c20747858f1a 0x129e3cc84a6881f) (w 0x16423c3c7a70b21 0x1efc39f45918f52 0x1dee3df877a8e7f 0x1c523c5c7bf0f69)) (q (w 0x1efc3ae47158f7e 0x129e3df84a68ebb 0x1c3a3c6c7c10f59 0x1f043a4470f8f82) (w 0x1d6e3e0875a8e93 0x1ca23afc7c10ebd 0x1ef439c47298f7a 0x1d0e3de87428e73))) (q (q (w 0x1dfa3b9c7bd0ee5 0x1ef43a5477f8f7a 0x1e1e3de87868e97 0x1c8a3bac7b90ee9) (w 0x1ee43ac47238f72 0x3e3dc800e8eb3 0x1d82125c7b90495 0x1e9439947618f72)) (q (w 0x1dde3d287768e67 0x1e823c0c7a50f01 0x1e9438b478f8f4a 0x1e163d287848e2f) (w 0x1cd239ec76d0e79 0x1db43a347358eda 0x1c863b687208e8f 0x1c923b5c76d0ed5)))))) (q (q (q (q (q (w 0x226c01147258eda 0x106620c80228edb 0x8a1cbc3970045 0x204401143938726) (w 0x1e8644c80228f33 0x8a1c4c3890045 0xe640114395872a 0x104e20980228733)) (q (w 0x8a20fc41f0045 0x224401147a59082 0x1ea644280228f4f 0x8a3d6c86f0045) (w 0x227c01147b59146 0x1ef644480228f73 0x8a3dfc8950045 0x223401147c18fde))) (q (q (w 0x204642c80228fdf 0x108a011c7cf0045 0x205421140218042 0x5e00b84228f9f) (w 0x1f3a00ec01d0845 0x20c43b644239062 0x16560e185948edb 0x1e823ccc1b30f31)) (q (w 0x204c1c447a1905e 0xe660e183988713 0x1e1a2c8c1bb0b21 0x20143d247878376) (w 0x1e9e41287a68f4b 0x1eb23d4c8190f51 0x20e43da47ad901a 0x1ee641a87b88f6b)))) (q (q (q (w 0x1efa3dec81d0f79 0x1f943e047bf9052 0x1f3e41087ee8f83 0x8a3f7c8091021) (w 0x1a8c53940238f8e 0x20464f8830c8f8f 0x2a5a40ac38b1631 0x73453848318d62)) (q (w 0x4bc09587ac9083 0x21be2ff85b890b3 0x259417748858db2 0xebc1cb4889839a) (w 0x154c26a84d3095a 0xb5c4eb488d8d42 0xbc40e5889185b2 0xdc0f9489585ea))) (q (q (w 0x101a44cc3011442 0x226e2f184910762 0x227e097812b0725 0x1742451ca6f05dd) (w 0x27c610489658d5e 0x29c63168aff15ed 0x29ce312827f0dd1 0x1354269843d0d26)) (q (w 0x136e2a984db0d42 0x7da169c29705a5 0x17844d4823504e2 0x42c3d249a98416) (w 0x17a42024a9781f6 0x10bc4a64aff8922 0x168c2d285ef04ce 0x21a431688629633))))) (q (q (q (q (w 0x227c1ca84029643 0xc02591c12b025e 0x81c1cb4b2583c2 0x29cc3724b27933a) (w 0x2ca6256839294e7 0x2cae097812b0f49 0x2cb6097812b0fdd 0x88a597c2090b9d)) (q (w 0xbba598c2b300ea 0xb145674b33839a 0x2cd61c38381057a 0xaf459bc3670709) (w 0x15ca59ccb351626 0xe6c26c4b3b8a56 0x2acc33a8b32967b 0x2d0601f82fc967f))) (q (q (w 0x97c544ca8905be 0xe1c1c087c7052e 0x1dbc1d14305860a 0x16843ae81cf0f8f) (w 0x2c740c14b438b46 0x168a5a3c2fb168b 0x127c4ea4a839506 0x11cc2bc4b498942)) (q (w 0x2d360e285a49697 0xbc25a7c27b0c49 0x9d44b54b51934a 0x275a4b5c6eb0dd2) (w 0xc124ebc1fb03fa 0x15ca182c34d0d46 0x9ec0f94b538326 0x1a5417e82ff007e)))) (q (q (q (w 0x14ac5aac6eb0dd2 0x21c41a6830516a6 0x22bc40c86a3042a 0x7140fc821c96af) (w 0xb74508830f16b3 0xb7c54482fe96b7 0xb1415e825e9513 0x2d7e1af837c96bb)) (q (w 0x97a5b0c0e112e9 0x30c1508b63813e 0x2d9610a8a89018a 0x2d945b3c46d0aed) (w 0x1d43e88b5d06fa 0x20645b0814b00da 0x1a8c1a68a89115e 0x2d964388197042a))) (q (q (w 0xdcc5ad81a3161d 0x21c41a686a316ca 0x2d5e3588b570c9a 0x2d962378473081d) (w 0x1bca5b4c0fd0f51 0x1a543764b6b8d76 0x27c05083030c4a 0x1a8c5b6c183163a)) (q (w 0x2dc6301865696df 0x2d925b9c69309ed 0x1d4a5bac65316d6 0x194c5b286f50d7a) (w 0x251c32e4b779336 0x2d5c45249478af2 0x17bc2f8865896af 0x6dc0da821c96f3)))))))) (q (q (q (q (q (q (q (w 0x1a8c3588b5a96f7 0x1ec43094b5b86be 0x127c25f4b7d8f0a 0x2e065b2857696ff) (w 0x1c6a5c1c633081d 0x52407580e5023e 0x7241374b858296 0x18d432787530672)) (q (w 0xe9437b86f90d7a 0x1dcc04c8b490982 0x11dc23784730f12 0x394392876b1336) (w 0x46c0a240998e36 0x1c438d826f81ca 0x266c5c08b8500e6 0xce65ab8b5b032e))) (q (q (w 0xb7417f80e10981 0x1a8c19c838f0716 0xce65ab8b7916f6 0xc34392c1931419) (w 0x87413881f906fa 0x71401f81f301c2 0xd7c16e8a1105fe 0x1a244a34a0d842a)) (q (w 0x2e0408c80990626 0x1c40fc8197028a 0x384111821d00e6 0xb7450882ff038a) (w 0xce44438a0d1336 0x1b1c1748b7b16f2 0x12f204ccb570d46 0x14b42b943398a5a)))) (q (q (q (w 0x1674100821c941b 0xd3c33e862d16b7 0x1ba42ff86b30cb2 0x33429583a50dd6) (w 0x3940a284bf0982 0x1cc0388b490e22 0x1e243a38b850ee6 0x2834239846f1702)) (q (w 0x87455d8144970f 0x2e2629589969577 0x19f25c5c5790cba 0x2a342d245998b32) (w 0xe2c1c8888f0982 0x9bc3884a8d871e 0x2d945c2807300e2 0x11cc2378a0d0f12))) (q (q (w 0x3840e28302970b 0x13042d28b8d85ba 0xe3c1c58391111e 0x2e3c5c38b8a971f) (w 0x2dec5bc8709032e 0x2d5c351864d0ada 0x1b411140998132 0x2e2e5068b80970f)) (q (w 0x23f25c8c5331695 0x60c26c8b6f0502 0x1a8c2b081130dda 0x64c32682150d2a) (w 0x2c741814b938952 0x1a8c2b081130306 0x2e4e0c982151726 0x1f4c2b0811316dd))))) (q (q (q (q (w 0x8540c9819b1726 0x3c3954b6f8c9a 0x2e5613881f29727 0x16842d181cf0745) (w 0x7140708aba972f 0x150255dca1105fe 0x2aea5ccc75d0f36 0x2bda55dc6b105ba)) (q (w 0x13fc26a4b9b8c5a 0x25f25cfc113173b 0x132c203497d8232 0x1bb42f5846d098e) (w 0xc4c34486af128e 0x5140fc806d0232 0x38410e822304f6 0xbfc0e2803f03e6))) (q (q (w 0x1a8c32682151422 0x26604c82dd16de 0x13524a3c3cd07fd 0x15744994ba18226) (w 0x2e962c78a9c9747 0x5c00e80210f59 0x2661ac8098974f 0x195c585cb0b0de5)) (q (w 0x1af4299894c9753 0x1be437b85710c66 0x21c0624bab9336 0x14ac25f4bad813a) (w 0x1be25d8c6ed175f 0x15dc3298bb396be 0xd8437b4bb58552 0x2e2c3a98bb78d7a)))) (q (q (q (w 0xab45da880b10f6 0x2ee63518b8f0562 0x2eee038811f0291 0xd7c1b98b070de9) (w 0x7cc08c827b0622 0xbfc070803f028a 0x194c35882dd1422 0x2c1e35182150aee)) (q (w 0x1d4c2bb836116ed 0x202c15882ad1716 0x2e3c5dc8b0710f6 0x168c4114b078d46) (w 0x2625c5c1b50376 0x2c1e0cb8b57160e 0x1f4c0d18bb510e5 0x2641598b0710e6))) (q (q (w 0x2c1e5b78359032e 0x223c2d281c51421 0x1d4a5abc38b0722 0x2dd45bb86f30642) (w 0x195a5b7c5770ca6 0x17d43794b758c5a 0x194c5ab8b8b16de 0xac415685770caa)) (q (w 0xd6404c8b070d46 0x2c1e29a89f48133 0x22845abc6010b41 0xaa40c98386971f) (w 0x2ed62b6864d0e06 0x1bd45c585f516ed 0x2a342bb86530caa 0x220c4568b6e951b)))))) (q (q (q (q (q (w 0xdfc1af8a8d102e 0x2e3c4474a8d8552 0x2a325b7c38b0722 0x1c0c15882ad176a) (w 0x15e2546c56d0c9a 0x1ad45594b778a6a 0x2a361a58a8c971f 0x21c4583c601160d)) (q (w 0x2a36546888110ee 0x1c545dac763066d 0x1d4c5b24bb9863a 0x1b442bc86b7063a) (w 0x1c0c1c34bbd8db2 0x180429a8a82977f 0x2a3604c8a8c9783 0x1adc18e875d1769))) (q (q (w 0x1b64368846f08e6 0x2f0430081c90cba 0x15da18ec53516f2 0x2e165bc8b7b170a) (w 0x2e125c0cb791701 0x2a3404c819716de 0x19c435b8b42970b 0x2f0618d88f29687)) (q (w 0x7e410e81c9066e 0x22ac35683cf0baa 0x1dbc5cb858d0b1e 0x14bc5b2875d0ed6) (w 0x18ac5a18ab30da2 0x197432c846f08e6 0x2e1445988a90c02 0x2de404c8b6f05d2)))) (q (q (q (w 0x244c46f4a8d951a 0x5125c2c3bb079e 0x13dc08c85731482 0x1ac42bb8653170a) (w 0x1aa446b819709fe 0x17d45dc4a418952 0xc0a5c2c6d90da2 0x2acc1988b9785ba)) (q (w 0x16842d48671038a 0x1aa408984d90736 0x2e1429586010952 0x2e2c15882ad05d2) (w 0x1b425dcca410c02 0x2e7a5decbbd0bea 0x1bd25cfc4a90d52 0x19542bc4bc38636))) (q (q (w 0x14ac5d04bbd977a 0x208c0cb84ff177a 0xab41588a411772 0x12a4354809916de) (w 0x25f43da4a41951a 0x3840808115028a 0x65c2b9852b09aa 0x12a435486b109fe)) (q (w 0x16a403983a292fb 0x2f043a94bb98446 0x2ef41228336977b 0x1dac3b78bb90392) (w 0x14bc2b78b810eba 0x11cc5a18ab30da2 0x2dec300865d08de 0xd2c55d4b4396f2))))) (q (q (q (q (w 0x2e0643b86a916f3 0x2e025dcc6b90da9 0x29044be8b43032e 0x2645b78a8d096a) (w 0x2ac061497d85d2 0x97c3de83ef07ea 0xb7c17084d509b2 0x27404f83030d36)) (q (w 0xd2c0d18183163a 0x14d445286a90226 0x1f4c4398b850a56 0xaa415982ad0562) (w 0x207445e821505d2 0x2ae45b86011036 0x2304055831d1685 0xba45b7897d116e))) (q (q (w 0x38426b40998132 0xc76354890c8157 0x171a486c60113e9 0x1bd24bec63103f6) (w 0x12f2520c2890516 0x1be2546c38f0716 0x52a5a1c2890516 0x15410f4b8181c2)) (q (w 0x15ca5dec0710292 0x1e343ab4bc1832e 0x99c21582b70c22 0x1d743d58610978b) (w 0x17bc133842b178f 0x2f1e2f78bc69793 0x163c5e5c63d0de5 0x8fc1318b190ce2)))) (q (q (q (w 0x1d7c3ab87b7056e 0xadc38a8754979b 0x2f4601785a8979f 0x11ec5e9c75d0f21) (w 0x1ab41e784f097ab 0x2f66133861097af 0xbc1d1871b0ef1 0x13fc27a4bdb8716)) (q (w 0xbc0a54bdd8952 0x2f862f985a297bf 0x1d2e18f874b0e99 0x2f8e09b81350f69) (w 0x2f960db81b5043d 0x2f9e305839d0e39 0x2a1630584271509 0x17225c9cb9301e9))) (q (q (w 0x3ac0a54be980ae 0x163c2d14beb80e6 0x130c1ce8b4897db 0xbea5a4ca8d097e) (w 0x2f7a5f7c9bd150e 0x1545f44bdf80e6 0x2fa621383a280ab 0x16a45f8c42b17b1)) (q (w 0x1c6c3d7877917d2 0x2f145c547af8e22 0x163c2d04bf38486 0x2f460e78bd097eb) (w 0x21f435189dd0605 0xb745f78881101a 0x1a8c1a68a1097df 0x2fe6472887b17ef))))))) (q (q (q (q (q (q (w 0x52c08c80e117dd 0x102c23d4bef8292 0x10c45e34bfb881a 0x8fe58c85a3047e) (w 0x2c6621684310b51 0x1c443cf80e50a81 0x21b25fec7890ec2 0x2ffe450889d0dfa)) (q (w 0x12dc28a80cb094d 0x19f42c7863c9803 0x1bdc379874b089a 0x1af4063878b1802) (w 0x2f3c0a4814b0eaa 0x98c10d8bf9056e 0x1d2e5a182e9038a 0x1edc296877117d1))) (q (q (w 0x1bcc226863d179a 0x16a433885f317be 0x2fcc3a58bed0b46 0x15dc2148b43178a) (w 0x1ac414e8bee8e97 0x1dc603a81490232 0x266c37b8671047d 0x87c0fc831706be)) (q (w 0x2f9408c8771038a 0x1d2c03a84710292 0xb745a181970aee 0x2645ff8bc10d62) (w 0x1ede34a86e8847f 0x2f442d484bb0f5d 0x266c1b087148f5f 0x17bc5f88bc90f56)))) (q (q (q (w 0x1dc40e28bbd0f5e 0x31c5f28471055e 0x1d2c03a81490296 0x2f0404c8b430aee) (w 0xd344cb474b832e 0xe44450886d0b42 0x14ac11f874b0716 0x1d4c3d9423f9782)) (q (w 0x1bca3a5c5ef17b2 0x2f6a3b8c5f50be2 0x2e7c43847af8976 0x2f361a582fa9793) (w 0x28725f7c4310b41 0x1aa44594a1d8d46 0x2fce24a866897e3 0x1525fcc3cf0b99))) (q (q (w 0x12542004c038b1e 0x301e2c685a2980b 0x51a604c5ff0dc9 0x19f42538c01019e) (w 0xc7c18d86d30b36 0x23cc3b88755179e 0x14bc29a819b056e 0x129e13186b51482)) (q (w 0xadc05d84711795 0x1e2c39187590136 0x14460187270e56 0x52c0638b9301ea) (w 0x86c0e784a70292 0x290429b853504c6 0xd84479409b8d6a 0x163c10087410e92))))) (q (q (q (q (w 0x2f442d285ef04ce 0x52c0638b9317be 0x1ad4520821f0292 0x113437940f5977a) (w 0x17bc5f044a78aee 0x183413286d28b37 0xadc03a80f48e47 0x65c253875d0eaa)) (q (w 0x14d4174809b0b36 0x1c8c520852f0a6e 0x2e7c441409b8d6a 0x12a40898b3c81eb) (w 0x6ec40b85a50d52 0x28643694759836a 0x113e22785768f17 0x19f250cc0430725))) (q (q (w 0x27843914bbd8b1e 0x1d6404d47238c1a 0x14ac11f853501ea 0x13ea04dc0991782) (w 0x2e7c45440f58ad2 0x8fe295809b0a6a 0xfc375861d03e5 0x21dc5fb89850dfa)) (q (w 0x235c1ac852b042a 0x26404d88d5047e 0x8400e87a68137 0x26c5e0423f802e) (w 0x73c03982228137 0x12a427f892a8eb3 0x3840e28bcc93c3 0x4640fc8145043a)))) (q (q (q (w 0x2ae416e88ef061e 0x2e7e2958bc90d62 0x23ba5e5c6a317e1 0x4640a44bd18d62) (w 0x2f2c5bc8bc897bf 0x2f260e2822296f3 0x2a1e1a68839150d 0x14ac04d8b9f16f1)) (q (w 0x17141b1820096f3 0x113422586710df2 0x1c3c3c48741094e 0x8742bb826f0e22) (w 0x14b42998b97038a 0x1a8c43d880b10da 0x1cc29a888106b2 0x84418b4b9f80e2))) (q (q (w 0x1be42e2835f10f2 0x129c226844b0ce2 0x46c38887890aee 0x3f40a287ad0232) (w 0x1c45cf80e1021e 0x21b4296853300e6 0xb74358887b1016 0x52c5c68222973f)) (q (w 0x22043518359173e 0x2d8a5c6c5350136 0xdf4062836706ca 0x68c24a82cf16c7) (w 0x23a441c88e70fc2 0x2e7c3518aba973f 0x2aee1a5806d00ea 0x52c0708bc91799)))))) (q (q (q (q (q (w 0x26c04c8b8d1576 0x136204dcb790a6a 0x26a55dc4a90226 0x2d145cb409b832e) (w 0x2de61af86f6968b 0x2e9a50cc1bd1431 0x7142d44b8d90fa 0x2e7e1988906972f)) (q (w 0x2e9e213842b0e39 0x15ca5e4c34b12e9 0x1bd204dc1970136 0x7e418b4be18d7a) (w 0x3006010839497e3 0x1012605c7bb0c79 0x83c2e74c0d88da 0x26c43946418c82))) (q (q (w 0x5c00e87bc981f 0x25d2608c8bd0042 0x304e354834b0226 0x303c2b98535114a) (w 0xd9c1bf4c158136 0x30660d180c2982f 0x1b0412f82bf182d 0x14ac37586e90c3a)) (q (w 0xd34351881d117a 0x305446085730dfa 0x26c04c88bf181e 0x4dc27b4099832e) (w 0x1bb204dc6b107a2 0x12a45eb4c0f8d82 0x18ac3794bd789fe 0x306e3c183c4982b)))) (q (q (q (w 0x15a260ec35f06fd 0xf3c2024c1f8822 0x1b9a611c5dd1843 0x18743734c258d82) (w 0x1c424eec25f13ba 0x2eee5dd826f17d6 0x17325f5c01d1431 0x1b3c2b94c278d22)) (q (w 0xce624f83389853 0x15e2615c5350ae5 0xafc12f447588ea 0x6f417e4c2d858e) (w 0x68c1c34c2f8382 0x14d4300871c9863 0xf241e88c008e3b 0x8400e87b89803))) (q (q (w 0x4041ca4c3391c6 0x30de1d58406986b 0x165261cc6b70da1 0xe41fe45958bf6) (w 0xee41fe4c3b880a 0x30fe08084d6987b 0xffa5a0cb4105fd 0x310604383ab0916)) (q (w 0x1962290c5210d89 0x310e2d18af7042e 0x31161e8813709e5 0xffa623c4b1072d) (w 0xd0c17f4c498772 0xb841814c4b8226 0x163c3168c42989b 0x313e08983029887))))) (q (q (q (q (w 0xf12628ca8d1105 0x1ddc3d84c5380b2 0x183e30787b1874a 0x171262ac3d1072d) (w 0x15dc62bc44d0896 0x316e16a867c98b3 0x75262ec203061d 0x78411c41d584d6)) (q (w 0xe8407584c298bf 0x318e06c816698c3 0x1622632c3ad03e5 0x18b44964c6788fa) (w 0x31ae300865898d3 0x56407c80810f49 0x4240ad4c6d82aa 0x1bec3724c6f8116))) (q (q (w 0x31ce2a984d298e3 0x2cda63ac6150dc9 0x2b1c1a08b13185a 0x2bae3578aea98ef) (w 0x2b6a63cc13302a9 0x185c3374adb80be 0x31f609984f498f7 0x31da63fc20d0619)) (q (w 0x2140ad4c818dfa 0x4cc4ce84f69907 0x321e0408396990b 0x7ca170c2e10f49) (w 0x56a644c0430b5a 0x3192645c15500ba 0x11b42004c65875e 0x1c2c3b783a4991b)))) (q (q (q (w 0x324651081f2991f 0x114431a86bd1299 0x324e27086f90dee 0xbfa64ac4ab09b1) (w 0x16ec1874c978d52 0x326e2c985b29933 0x2bca64ec49b09c5 0x12a427b4af38546)) (q (w 0x319663284d2993f 0x1bca650c0650425 0x9ac5e34ca38c66 0x114c22b4ca58b4a) (w 0x115e031813888a7 0x2a0a653c4a909a1 0xeb42684ca9838a 0x14246324cab8a12))) (q (q (w 0x32b627e895c98cb 0x23d2657c36512f1 0x32bc5084cb18242 0x32ce2a986ea995f) (w 0x2ce265ac4910cdd 0xd5450a4b39835e 0x32de0878af086ab 0x1bd265cc52f0ae5)) (q (w 0x69c5734cbb8d6a 0x204c29a888b0e02 0xe2c1c784bd112e 0x3b42604cbd9142) (w 0x215a65fc38b071e 0x2b3a65eccbf197a 0x2b12567c37f182e 0xe3c65e86fd069a))))))))) (q (q (q (q (q (q (q (q (w 0x2b1665f88570716 0xe1c1c0832b12f1 0x2b16562889c982f 0x135265ec6b50cf9) (w 0x2a32660c4d10082 0x13044414a8d8a6a 0x331608789009987 0x1302663c19913f9)) (q (w 0x245a664c38b071e 0x140c2c049178a16 0xebc2694ccb8922 0xe2c2d04ccd8222) (w 0x125c2c34ccf8722 0xf2c2e64cd18df6 0xe3c1c684e099a7 0x29a62b38a6899ab))) (q (q (w 0x160a66bc0a502fd 0x2fe266cc56708fa 0x5c1c44cdb8d5a 0x1ab427b4cdd8042) (w 0xe441c589e699bf 0x338e13d81ee99c3 0x1ba2672c3530dd5 0x2702673c3530cfe)) (q (w 0x67c0ad4ce98596 0x33b604a815699d7 0x56a677c09519d5 0x13944434cf18116) (w 0x24ae356892a99e7 0x135a60bcc1705f5 0x2c144494cf5875a 0x33e61a5830299ef)))) (q (q (q (w 0x30f2476c6a111d9 0x1244281861b1876 0x1a845884c3d996a 0x33ee2b08cc09623) (w 0x40c0c1803302a5 0x1216242858899fb 0x33fe27a846109ed 0x161a680cce1107d)) (q (w 0x19c27a4d03834e 0xf5c2794d0589e2 0x1b2e36585a087af 0x2a761c8838d1539) (w 0x33d2683c3ad0b61 0x1a845d14cf58d4a 0x342625484ff1747 0x2972685c19b13f9))) (q (q (w 0x101a686c6a1020e 0x33544434d0f88fe 0x2d4e2958b529a23 0x15c2677c50d19dd) (w 0x1a7c63a4d1388da 0x2b8e57186ea98eb 0xffa68ac55509a9 0x32ea68bc4870752)) (q (w 0xb2c3374d198c5a 0x34761d684d29a37 0x24e400e4d1f821a 0x12b426a493989f2) (w 0x337600e8cdc9a43 0x3372612c6151849 0x4c41eb4cdd912e 0x22c44d43d78ace))))) (q (q (q (q (w 0xf4468b89389a47 0x54a49cc0810262 0x12b467a4d1781c2 0x349e2b289a09a4b) (w 0x2b524abc6ff12ad 0x34141ca4ad58d3e 0x134434986e49a53 0x34ae35084350872)) (q (w 0x174a696c08b07fd 0xe222e9c6ad079e 0x9c45144d2f81f6 0x34ce258892a9a63) (w 0x2262697c10b1a5d 0x11743334899812a 0x34de39487649a6b 0x271e0a589c70af1))) (q (q (w 0xff269cc56109a1 0xf2423f85e3075a 0x34f60e285b49a77 0xffa69fc6430ccd) (w 0x20420c4d4188b6 0x35166898c229a87 0xe226a3c08102a5 0x6026a4c07f0112)) (q (w 0x347a6a5c19f020a 0x14044ae4d1f8a1a 0xeb4653495d821a 0x2a046a18402994f) (w 0x225c4098c0119ba 0xb9407b80de9a87 0x13d404d85270712 0x4cc3588d43095e)))) (q (q (q (w 0x307e20a8c1e9a87 0x353609986b109ea 0x35326a7c35f062d 0x121c1e883890962) (w 0x350e6a184070806 0xb94258892b1061 0x350c04a80810712 0x12bc27a4d438266)) (q (w 0x22c08181569a9b 0x330a6a1c1331a86 0x1a5c2d84cc3821a 0x16dc67185b09aa3) (w 0x101a671c6850d2e 0xe345314d538922 0x350c6884d55871e 0xe3c0708cc29a87))) (q (q (w 0x3ec6924cc38716 0x355e04081589a4b 0x2a744494d59825e 0x350c2ec85e3113a) (w 0x4640998cf29a87 0x222a679c38f071a 0x141c4434d5b8342 0x21b26a1cd4319aa)) (q (w 0x357e0a88d5d833e 0xc5a6b0c6fb1291 0x82467b4d638d62 0x14742af8cdc99ef) (w 0x13d427b846109a6 0x140435881330952 0x15a266eccd5110e 0x1a1c2688d658a3a)))))) (q (q (q (q (q (w 0x118466e8d2f1516 0x140425484f509ee 0x221c09986b10ada 0x2546804cdd99aa) (w 0x22844c288569a03 0x13045468ce101c2 0x2a36441838b071e 0xe345468cf7107d)) (q (w 0x3846af4cf783f2 0xc4c1728d490982 0xe3c5468cf7107e 0x1ac466e88830716) (w 0x223c66a88870266 0x34044474a8d9a86 0x2a346ad4cdd9a86 0x33dc66e815899ef))) (q (q (w 0x134267bc13319bb 0x3372680c5530d42 0x143c67b88871aaa 0xc4a546ca8d1116) (w 0x1aa41804cdd8412 0x33cc14e4cf7821a 0xbec180867f0686 0x204c66185a5038a)) (q (w 0x223c1c8838b112e 0x2a3442b82dd1a86 0x17c0308c84951b 0x1ac452f4cc38d62) (w 0x5640408d2e94bf 0x3442697cd5d02aa 0x2612697cd2f0a02 0xebc44f4d43821a)))) (q (q (q (w 0x34be54688131a5e 0xc026a4c52b0dd9 0x5426aac2dd0d4e 0x2a341fac15507ea) (w 0x33cc26080e11aba 0x34bc441838b071e 0x33ce04a8158951b 0x22640ab4d2f8a1e)) (q (w 0x356e3a182009133 0x3552688c4ff1a21 0xb745224d5d83c6 0x32fc42b86a71992) (w 0x2a343f68d111106 0x2d345fb4a4590da 0x32fc562885716de 0x2a343f683910716))) (q (q (w 0x34444414ac5911e 0x2916522886d158a 0x2b162f0808d0469 0xee2664c08707fd) (w 0x34461fe8c3b087a 0x7400b80210f51 0xf6c6234d5f915e 0x311e35684f309ea)) (q (w 0x359e07b81030f51 0x24f214dc29b0c91 0x1abc187493d8572 0x35ae24e84e49ad3) (w 0x101c231806107b9 0x132c1dc4d6d87fa 0x1ab44f044cb8082 0x35be02181ee93c3))))) (q (q (q (q (w 0x17142e4828f03fd 0x35ce2c989f09ae3 0xc6c12587670675 0x1bf4375424b8526) (w 0x27946074d7586a6 0x3bc38d4c0f84be 0x14d450d4d7781ce 0x7401087c09af3)) (q (w 0x349a6bdc7fd002e 0x72693c547095e 0x97a6bec47d090e 0x15844584d7f864a) (w 0x5c6194d8181da 0x157c2a68c3391c6 0x224644882f09b07 0x1b52653c6a5194d))) (q (q (w 0x14340ad4d85866a 0x4245104d87812a 0x362e09084e29b13 0x13ca6c6c09102a1) (w 0x35ca6c7c1330a0a 0xd4c3734d738bb6 0x364e34186911b23 0x1b62499c5511265)) (q (w 0x1b6619a82ef04d6 0x1e626cac44b078d 0x365e0aa8abf01ee 0x1e626ccc1331035) (w 0x2bc26cdc2ff01a2 0x4ac3cc8d9d8212 0x1e626cfc2dd025e 0xd2c4054da1821e)))) (q (q (q (w 0x31761b38c5c9b47 0x30606181730181 0x5ce41186011715 0x13da6d2c2dd163d) (w 0x2b644134da78266 0x178c2ec88331b53 0x206a6d5c1bb036e 0x177440b8831093a)) (q (w 0xe6c4198add0bd2 0x208c5c585a50c02 0x126c16e81b51b56 0x6e40dd86b50cfa) (w 0x36b655c88ee95bb 0x19f424e881b0d62 0x367c0dc81bb0d6a 0x136429589069b3f))) (q (q (w 0xbfc2d68daf8662 0x367c40b810d19ee 0x19f424d82dd0d4e 0x16b60dc81bb0d6a) (w 0x1aa40868daf05fd 0x1274283881a9b3f 0x16941cd8d9f102e 0x19f424d85ad1046)) (q (w 0x6ec0da81b915ba 0x29da2d6c6b505ba 0xeec40f806d0736 0x209c2e48099043e) (w 0x20cc2f485dd1006 0x208c5c585a50c02 0x19f424e881b1b56 0x6ec0da81b9036e))))))) (q (q (q (q (q (q (w 0x128c1e24add8d6a 0x171c2e486370eba 0x1dbc2ee877b104e 0x182c30083a31066) (w 0x19f44118b8b0b4a 0x140dc81b71b56 0x203c0dd81b50012 0x2b746cfc6b51056)) (q (w 0x2c922d6c5ad0fc6 0x253a56ec6a9022a 0x81c3cc494f826e 0x366e5a08d9a9b5f) (w 0x6ec0db85e11b51 0x20cc37e8ace9b53 0x2fdc0ed822d1b52 0x20dc41681b3069a))) (q (q (w 0x36a4419422d8b5a 0x2c7c4054acf8bd2 0x16b441b86a305ba 0x2f1452b4da98fc6) (w 0x20b40d9864d1902 0x90e40588370486 0x15c4379852b1611 0x90c41986550ca2)) (q (w 0x1d42ff880b069a 0x208c5bd821f0b46 0x2b3c4018da91b56 0x1a8c0dd81b5036e) (w 0x2dea121c5ad106e 0x6b43f14a578566 0x87c41980751902 0x1f140da81b714ae)))) (q (q (q (w 0x20b40d986ff1672 0x20dc116880314af 0x202c121881f0b5a 0x4bc0958798845b) (w 0x11b42bb881e8487 0x544200850f0326 0xe6c1dd80951132 0x6d40db85a50b92)) (q (w 0x19fc11682dd0376 0x357441186af104e 0x42459245ad820a 0xb7433f85ad0486) (w 0x2b7447a88168b5b 0x46409982431036 0x9cc6bf489985ba 0x78404482fb0472))) (q (q (w 0xbea139c82d0366 0xa7441681b30686 0x37a1a1c5ad1132 0xd9419583690d0a) (w 0x1e641a181db04be 0x8b441681b304e6 0xc4c10388ef053a 0x9ce2d682dd1132)) (q (w 0xd0e07c81090f31 0x2264189820704e6 0x52a139c2dd0b5a 0x3f46d045ad80da) (w 0x226616e8313040e 0x2b3e0f080350469 0xbe417b8caf1015 0x1e6402e8235046e))))) (q (q (q (q (w 0x8b44168307159e 0x1946d042f781a2 0x226406882f7061e 0x2b6441942f785ba) (w 0x17411b880b0596 0x3441858acf0f32 0x209c11681bb036e 0x15da17cc2f70d5e)) (q (w 0x1f1440f830b8336 0x19a423684950922 0x18ac31688330596 0x6dc5c585c70bfe) (w 0x8b40f188998376 0x1abc41382730fc6 0xd9c4c34acf85ee 0x2b3c17e833d1613))) (q (q (w 0x19fc16e882d0366 0xbde40582f905ee 0x205c41b849d1979 0x6ec0dc86a90d46) (w 0x2b3e56884d885f3 0x23bc18780d91b5d 0x76c12f8365065e 0xbec33f868103c2)) (q (w 0x20b40d9833d05fe 0x2b4640582f705ba 0x80c6b48899104d 0x35744058ad106ce) (w 0xb7413987e305ee 0x19fc4804273845a 0xbfa17bc80b05ba 0x143418e48999b46)))) (q (q (q (w 0x90c47a8817063b 0x4643f181331036 0x46464e82f7053a 0xa743f181331036) (w 0x1244334490185ee 0x2fb42ff86011066 0xc3c1078295104e 0x202c4c28367106e)) (q (w 0x208c579822d036a 0x1e645788099103e 0xa7440d8137026a 0x9cc40182dd05ee) (w 0x83c54a42959202 0xbe416e889885ef 0xd9c4054295852a 0x1abc107830f1133))) (q (q (w 0x8346d0490185ba 0x34416e8899061e 0xa9a54ac295053a 0x171c154862b08ae) (w 0x6dc18480d116f6 0x240441382950376 0x1ac409d82731006 0x22641864309952a)) (q (w 0xeec03543098612 0xa8410f85c900da 0x4241218799061a 0x6dc18487e301f2) (w 0x209c14a81bb036a 0x90e13988031202 0x1f1420084951065 0x1d41cd83bb0c5a)))))) (q (q (q (q (q (w 0x13042e485c700da 0x6d40db849d043e 0x4043cc43098376 0x1f8c1848817022a) (w 0x206c121820d0686 0x24044138a950d62 0x200c116829501c2 0x17fc2d1420d84e6)) (q (w 0x261447988368487 0xa56477835f020a 0x202c14a867f1b49 0x171c3158bf2852b) (w 0x25d2184c1bb036e 0x206c405833d05f2 0xa5409781330686 0xa56106882d0366))) (q (q (w 0x208a1a1c92f09c5 0x101c1cd83ad0b4a 0x6d424e88170a12 0x32f441b44578376) (w 0x6e4249845714ae 0x68c1be44578376 0xaa437b835f1133 0x1f8c03a87c516f6)) (q (w 0x6d40db821f052a 0x20b419e82731006 0x1bb2480c1b3041a 0x138c41b81411676) (w 0x1acc33986b505f2 0xcf422b881f1202 0x8b441681b31016 0x1d43e2806d041a)))) (q (q (q (w 0x6dc10f82950fc6 0x295e1398803036a 0x5042d78c8d0aed 0x13842718a110776) (w 0x24043398b8b05f2 0x6cc19e8457103e 0x1b4106822d105a 0xa543f180750f8a)) (q (w 0x200c0da81b7043e 0x202c52b85ff04e6 0x23bc09b8d9a85f3 0x28440f4825f06ca) (w 0x6cc353880b067a 0x1ac410682dd105a 0x124c2818406841b 0x2642d2881f0736))) (q (q (w 0xbe440d820d1046 0xa543f180750f8a 0x6d40db821f00da 0x9cc401822d0376) (w 0xf3c5828826841b 0x8b620281b70776 0x562139c0750295 0x1b45f242959986)) (q (w 0x74010879885f3 0x13fc67a4457802e 0x164c5fc45af8952 0x295e0ed82309203) (w 0x6ec0dc849d0cf9 0x6ec0db8ad8952b 0x2b6629a890495a3 0xe8a54ac6b51529))))) (q (q (q (q (w 0x142d285a30c16 0x1dd4592c1bb036a 0x6e417980f30e56 0x201c0da800d000a) (w 0x33d4411813b041a 0x1cae40b81070a1a 0x2cee097807f02a1 0x1caa5e2c21f1005)) (q (w 0x6e40dd867d0936 0x68c24a8b628e57 0xaa403680750f8a 0x6cc0db8b7b043e) (w 0x15ca5b1c1b5105a 0xc243e28b7b8336 0x17fc2d88593104e 0x1424295881f0da2))) (q (q (w 0x1a941d68cf509b2 0x153422b43098936 0x139a5f9c82d0abe 0x15c42b9844b027a) (w 0x2fcc2698509103e 0xe6c3b7875d0892 0x16943058b250d9e 0xb2c18488231716)) (q (w 0x20ac4078b631006 0x202c0dd867d0946 0xbcc177833101c2 0x83440381b50372) (w 0x1cac3f188171b3e 0x1cae315892c8613 0x171c407c64f0ae1 0xeb42d88593104e)))) (q (q (q (w 0x17fc30088230d4a 0x14ac2aa86d1103e 0x1362415c1bb036e 0x5cc5b1c6a5075a) (w 0x367c18488331056 0x3840dd867d0936 0x6d40dc881705e6 0x8e2184c20d100e)) (q (w 0x1ad4184482b83ba 0xb2411b4309952a 0x28cc4034a958412 0x14ac51a4bf3841a) (w 0x27ee4fd893c946b 0x6844a1c50f1285 0x265e198899697f3 0x323622282810c49))) (q (q (w 0x544657c11911e9 0x5426aec095197b 0xbe465e4d7f812a 0x2fcc3f18d5d1006) (w 0x32f60cf880a85f3 0x201c0da81b905e5 0xbe40708d9b841a 0xbe65f987e3197a)) (q (w 0xcec1d287750ecd 0x32f62b086e88eeb 0x299a6d0c69309b1 0xcc41774a6781c2) (w 0x1a4c2868d0c9b47 0xcec69b80f29b4b 0x91c11e800d000a 0x3622d858a800b)))))))) (q (q (q (q (q (q (q (w 0x1617c83090009 0x6e425186bb0cf9 0x10a42a04d378376 0x366c00282ee9b53) (w 0x83440381b50372 0x1244284858a800b 0x205c2a986ff1b5f 0x36c6184883705f2)) (q (w 0x18944138dab0b99 0x18b43448691088a 0x1bac14083bb0c56 0x60c27383430dd2) (w 0x20cc6cd80e106a6 0x154c37f86a11b62 0xc2441b82f9102e 0x36ae0d380050242))) (q (q (w 0x202c6d58bc1103d 0x36a45134db1800a 0x8f419d87690f1e 0x8f617c8309048e) (w 0x129c225867309c1 0x34dc11e82ee848f 0x83440381b50372 0xbda002cdb1000a)) (q (w 0x36ac405423d8d5e 0xd0a002c005103e 0x46434c84e7156e 0xbde357830d061e) (w 0x20c217cc0e114b9 0x115a184c6850d0e 0xcc45c44457905a 0x2ade0968d3294bb)))) (q (q (q (w 0x6dc03680951789 0x146cc4b89836a 0x12bc22d8456978b 0x25dc5e2892b09e6) (w 0x206c1e78b89080a 0x20cc5688827000a 0x19bc22e864a9713 0x67c63b4d338cce)) (q (w 0x202c5c4882d0366 0x2e26002881b0a0e 0x158463bca33102d 0x115a69bc20d100e) (w 0x199c3378643086a 0x16c402181ef0576 0x1afc1ad89e50b66 0x185463a89490d22))) (q (q (w 0x1a7c106882d0366 0x6d40dc8da2886b 0x17326ccc20d100e 0x97c22b83d50c8a) (w 0x366437586230c42 0x1b0435f8ad1104e 0x20b40d986890d22 0x10d441980051036)) (q (w 0x10d65c487e31a6e 0x1a7c21a8d990dd1 0x10d65c487e31a6e 0x1a8426c839b0b4d) (w 0x38407688170952 0x206c0dd81b51b36 0x17fc1068807000a 0x10d44118d990dd6))))) (q (q (q (q (w 0x10d65c487e31a6e 0x115e30d848d0cdd 0x27022d3c5e10869 0x8744058b898552) (w 0x24aa6ccc1b5036e 0x36644014da38a0e 0x1a845ce45a78b4e 0x36662b08b9d8952)) (q (w 0x169c3f180ed102e 0x1440d8d9b01c2 0x20ca2d3c20d100e 0x169e2d3882715a2) (w 0xf12568c55715c5 0x171c3d584510ef6 0x16942178bd90b92 0x208c5c58827043a))) (q (q (w 0x17a42f185dd1006 0x6ec0da8009036e 0x169c3268435000a 0xd4c4bd4435906e) (w 0x33d411688228b4f 0x125427f80051036 0x1b403a87c51b3e 0x126c002881b17ca)) (q (w 0x6e435a81bb0cfa 0x8344038a33102e 0xb2c60e88f2845b 0xcc4405822d1006) (w 0x83440381b505de 0x2a82116c1b9086a 0x67c405882d0366 0x366c070822d0fc6)))) (q (q (q (w 0xcfc4fd422d9016 0x20b40d98b01153e 0xaa419883868367 0x6e40db821d05de) (w 0x20b61068807036a 0x67c41681b31005 0x1f8a0d9c80b178a 0x83440381b31466)) (q (w 0x13fc67a81728367 0x12a421a822d1066 0x1440d81b3102e 0x8b61e78d728367) (w 0x6ce6cd80e10365 0x1f8a21ac4410c4d 0x206c28384ff18ee 0x20b61068807000a))) (q (q (w 0x67c0ac8cc31b2d 0x1440d8133105a 0xf143bd876e93f7 0x2bdc5828b2508a2) (w 0x260028009036e 0x4d44df808d0f31 0x2441389e10412 0x20b467a809b1046)) (q (w 0x1440d88170952 0x1f8c6cd80e101da 0x28ce106880713f6 0x5cc2aa86a509a9) (w 0x20dc51988330e06 0x2fcc40b84a9105a 0x366c07080051036 0x5ce4fd87e30366)))))) (q (q (q (q (q (w 0x3840b98d3712e1 0x2fcc40b84a91b36 0x1440d89fb0fc6 0x4cc67f4173905a) (w 0xbe635082f88367 0x2eb20b9c1731015 0x1f143cc81a50926 0x1f8c03a8137026a)) (q (w 0x2f94002881b178a 0x200c0db821d0552 0x209a3ccc1b502e6 0x13dc1dd85c9079e) (w 0x1440d81bb036e 0x206c3588799105a 0x3844cc41b7800a 0x1e645f282f300da))) (q (q (w 0x12a440b8bf30fc6 0x206c0da81b9036e 0x5cc401882d000a 0x55a0dbc20d100e) (w 0x2f94036882d178a 0x5cc40182f301c2 0x6d410688070372 0x209c6a288328377)) (q (w 0x20dc00486010d9e 0x33d44b988231716 0x1f8c5f988170952 0xbcc03680e10376) (w 0x6d40dc8be505de 0x200c41680051036 0x207c106880702e6 0x2a343f64005836e)))) (q (q (q (w 0x5ce1c885908013 0x132a0dac3910f0d 0x32fc00441b78876 0x6ee27f8ca68373) (w 0x2572106c50d1a49 0x141c55b43918d52 0x164637e85a68997 0xd522d3c6a91575)) (q (w 0x1a9465543558d4e 0x1e6621b8d2a8f0f 0x30923e2c50319b1 0x143c69147e38d3e) (w 0x200e35189568fdb 0x352a403c6b1129d 0x13fc69d480b8696 0x206e284888c902f))) (q (q (w 0x321240fc53917cd 0x141c49c48238d62 0x20b600889a8904f 0x312a419c5ef16f9) (w 0x1a8c5aa48378d52 0x24e637f8b38911b 0x1c8a4a7c6a313b9 0x1bec61e472384c6)) (q (w 0x20b6041882c92af 0x2a124aec429174d 0x34453f49718852 0x13dc4de8b269333) (w 0x2fda4d4ca810d62 0x14cc20749dd83b6 0x163c4f349fb8a5a 0x28ce0108bea93cf))))) (q (q (q (q (w 0x158408983591585 0x32340c14a7f8d42 0xbca546c6eb150b 0x1c410f4ab783a6) (w 0x146474abb83fa 0x2b8e2ca869c9587 0x162a592c43d0dd5 0x4742724b398926)) (q (w 0x12442c34b55894a 0x1bcc38d8b8296fb 0x1433984a3094a 0x8fe469823e9707) (w 0x2e2e24885090b01 0x2f6a5d3c04d03fd 0x140a58149018e 0x2f6608e84e2978b))) (q (q (w 0x14242aa81a70b15 0x8d25f2c7010922 0x27525f3c07f040e 0x23d4270811d077a) (w 0x45461a49d5800a 0x13641f084d497d7 0x283c25e4beb97d6 0x1c9c0784bf38a72)) (q (w 0x762078c0050e16 0x424641472784c6 0x4b407c8154983b 0x1aa46488cf6984b) (w 0x6b40ad4c35821a 0x19dc2714c3d8a16 0x31de35489749897 0x15ca641c10d0696)))) (q (q (q (w 0x9ac3084c858332 0x323633b85a50b42 0x7400b80210045 0x342c24c8f8fba) (w 0x12342ac8586801b 0x329e28a85709923 0x32ae143828f0cb5 0x340265fc6731945)) (q (w 0x3b44204cd989fa 0x210425d89f89a47 0x34960e686011506 0x195c32d82671065) (w 0x10bc302894c9a57 0x34de00285a50b46 0x34ee35683cf14f9 0x3122664c3af1991))) (q (q (w 0xd0a624c01100fa 0x1e0c1e34d458242 0x365e16b86ee9a97 0x366e341869709b1) (w 0x367e2bb84290ae5 0x2eaa549c0051525 0x1444a4bab800a 0x275e00289d6912b)) (q (w 0x3a385c0050e15 0x14387400f800a 0x1c6e002871a8e1f 0x1c5a388c0050e21) (w 0x143a84717800a 0x1d4e00287528ea3 0x1c523a6c0050e99 0x143a44715800a))))))) (q (q (q (q (q (q (w 0x2d260028b488e93 0x25325c2c0051709 0x145e7494d800a 0x2eee0028bba979f) (w 0x2ff23d7c0050f5d 0x145c94bfd800a 0x2f6e0028bda9727 0x324a3a5c0050e95)) (q (w 0x141254c93800a 0x224600288908497 0x8da002c0051aed 0x23726bbc07f040e) (w 0x2a4a6d5c6330c6e 0x4642714db183a2 0x36a43b0879e9b67 0x24062ec89009b6b))) (q (q (w 0x173a6dbc7170ea1 0x36e62c982090bb6 0x36ee45b81cd1089 0x19a26dec005081d) (w 0x80c1894dbf8c96 0x1bb460786890d2a 0x9ec13886689b83 0x1c7e385871e9b87)) (q (w 0x1d0c0ff4dc580f2 0x743e74dc78e9a 0x37264648021002e 0xe0a6e5c71b081d) (w 0x4d427a4dcd8346 0x2c926e7c4b10d62 0x734179443b8876 0x8dc01b8230964b)))) (q (q (q (w 0x6b4282858a9ba3 0x1a3c2f085ce9ba7 0x9fc0c14dd58d32 0x6fc1024dd78502) (w 0xc426ecc981040b 0x376e34d868d0266 0x14ea52fc13314bd 0x16d26eec75d0f36)) (q (w 0x141c4e241eb83d6 0x3c606380f0938b 0x134a66ec6af19b9 0xebc0858ddf8a1a) (w 0x134c01a83fe9bc3 0x8242ea4de3875e 0x336c48288bc9bcb 0x17ec2fc85e11bcf))) (q (q (w 0x37ae0e68a029bd3 0x5f26f4cde9109e 0x1db404880d9014e 0x2ac4645815b02aa) (w 0x94c07080ed0ffa 0x23cc4734ded882e 0x37a429586eb1bdf 0x37b41b8835f0bee)) (q (w 0x162a6f8c36f06d6 0x37b41b88493175e 0x19925d7c36f06d6 0x37ce2fb85f90922) (w 0x16c4112867f0b9d 0xb44260839b0b6a 0x22f424e8baf1be6 0x94c2ec8ded19b6))))) (q (q (q (q (w 0x17ec2fb82590bf2 0x234c1b5837106de 0x1a7c37342259be2 0x36e25d7c5f70bfa) (w 0x1bac4734df18d5e 0x37d62fb852b0a6a 0x37a446985d91bcd 0x8946e48ded1bea)) (q (w 0x108420e84170bf2 0xdac1b8836f0bf6 0x1a942ec8d06844b 0x1b9a683c5fb0bee) (w 0x379e2fb85fd0d42 0x379c6fbcab911cd 0xdac11288af1bcf 0x16d4469422586e2))) (q (q (w 0xf8410e81c5039a 0x17e42e785cd03f2 0x37e635785fb0bee 0x2fa414787150edd) (w 0x197432c802b0976 0x27bc11188410b52 0x2cfc19a83331506 0x1ff26fdc1cd0c02)) (q (w 0x3b418380e102a2 0x19fc45785d51bd2 0x1bac37386a10a56 0x8fc4718dfb11ce) (w 0x17642ee83eb07f6 0x17e42fe884f1bf2 0x17b4210841d082e 0x2cba6f4c5fb0bee)))) (q (q (q (w 0x17dc2fe86e70cfe 0x37dc2fc85fb0bc2 0xdac1b782a91bd2 0x2cba112c371044a) (w 0x37a62fd85f90d5e 0x17e41088a8b0ba9 0x35c3b64df98bf6 0x17f45a082ff0d3a)) (q (w 0x1a8c6f74dfd8bf6 0xdac1af8df91bfa 0xf1a6fcc22510ce 0x37e26fec7890efe) (w 0x8945094df98d5e 0x42463b42259bf2 0x19fc3478b4098ef 0x37fe47a88ae9bf3))) (q (q (w 0x4cc6084c7798ee 0x4240a8811918ee 0x108420e841715a6 0x3806099831298ef) (w 0x17dc2fe86a30dcd 0xdac08289749c07 0x23d41158a5a9c0b 0x22bc08282fb03e6)) (q (w 0x22f470286a90d4e 0xdbc63b82530a0e 0x8ac0f94a5b86d6 0x94c08282fb02b6) (w 0xdbc1b58a5b18ee 0xbfc06d876c9c0b 0x1a9c0828c8b02aa 0xdac52d8c771c0a)))))) (q (q (q (q (q (w 0x73411f40db86de 0x239c5d7822314b7 0x4bc0ac806d11e6 0xd7c210841d082e) (w 0x1fc097815898ef 0xdbc1548c77109e 0x36c433836b06e2 0x381607b815498ef)) (q (w 0x3440ad4e078256 0x381c3b64e0982b2 0x1db263bc36f18ee 0x33c2703c12b025e) (w 0x46447a88af0216 0x2afc09988bd157e 0x296a63bc36f18ee 0xb5434382f30b66))) (q (q (w 0x17dc210841d082e 0xf046de4a5b8bf6 0x8fc1ce8a2f1336 0x239c5d784bd11d6) (w 0x225c2f68ab9120a 0x37246fa849d06be 0x143c2108417083a 0x3042678cde7115e)) (q (w 0x107420b8cf10a0e 0x236c1b583710842 0x31dc06d8867044a 0x14ac6f5823e81b7) (w 0x107420b86eb175e 0x1a7263bc5f70842 0x167c5514cf185ba 0x213c16584c311c6)))) (q (q (q (w 0x219c0768c771406 0x380c29588af047e 0x1bac37386a1175e 0xdc42fb85fd0552) (w 0x108406d8d7b06d6 0x89446d8417083a 0x1a942d840db9bee 0x8962fd85f7075a)) (q (w 0x35ec6fa819b0af1 0x372445789b90696 0x37cc11283ef07e2 0x16cc3328d6f08da) (w 0x17dc2fc82530b62 0x10741678c8f0bf6 0x5221b5c4170842 0x178c1b543ef832a))) (q (q (w 0x14d45b084c286d7 0xe6c6b783ad115e 0x372447385b10b66 0x1c0437e866306ee) (w 0x17ec2fb825306d6 0xdae20b8421083a 0x1db21f8c5e30b61 0x3b40a34b619502)) (q (w 0x372429a85709b7b 0x178c3328df308da 0x108420e84170bf2 0x7e41874de78bee) (w 0x16d41cd84c29bd7 0x37ac10e81c505da 0x198c6e48535120e 0x22bc4738de70e02))))) (q (q (q (q (w 0x1a9c352869f10ce 0xaa41b5867f0d0e 0x17dc210841d082e 0x238a1b5c84f01b6) (w 0x1a7c473866398d2 0x1db26f3c8d306d6 0x37ce70481590262 0x172438d862f1835)) (q (w 0x130433b84a10b8e 0x30446f98d7b00e2 0x108420e8417126a 0x219a60dc06d112e) (w 0x306c0708ded05f6 0xeb41f983b1115e 0x16e41cd88e3109e 0x8840e280290b66))) (q (q (w 0x213c2fd85f7043a 0x304409b8b609837 0xec44578ded126a 0x219c1d683e307e6) (w 0x105c1298c891422 0x2d861cd8421083a 0x22f41128935115d 0xb740708deb0d62)) (q (w 0x2d842d98d6f12ea 0x17ec2fb82530736 0x3512112c1f9061a 0x1ac445e8b618c5a) (w 0x381c16e8d7b1bd6 0x107420b825303de 0x32260fc830d0842 0x5f25e9cbd308f1)))) (q (q (q (w 0x322401f803b18c6 0x7e4186842104ba 0x17ec2fb82250b72 0xaa46f38c1b11c6) (w 0xddc469836b01b6 0xd4c5d7422586f6 0xdac4718c6911ce 0x2532112c22511a6)) (q (w 0x330c109425d8c12 0x256c2de8259061a 0xdae283813301b6 0x296c51180e317b5) (w 0xb3c6f585eb05aa 0x10bc03a87dd0d62 0x2aec2d18223043a 0x219c0f889e7039a))) (q (q (w 0xaa41b58d7b0132 0x165c2de80db04a6 0x1084608884f0b1e 0x7c61128417083a) (w 0x17ac20283bb1749 0x1f74167849311c6 0x213c2de806d00ea 0x37aa1b5c2250b2e)) (q (w 0x73443386b105ba 0xdaa1bdc2230442 0x4cc0ac436b8a06 0xdac3fe8505035a) (w 0x7c4464837b00da 0x304442780db0552 0x89420b841d0842 0x219c0768c7683e3)))))))))) (q (q (q (w 0x17dc6598e03115e 0xc3c650831086d7 0x296e1a582fc86f7 0xb744778ca1061d) (w 0x31de6fc81f29837 0x37e2644c31d1869 0x7cc52d4ca18696 0xb7460d867f1942)) (q (w 0x16f406d825904a6 0x2f6a52dc2250b2e 0xc9c27182f3094a 0x7f4186811911ea) (w 0x2fb4217821d03f2 0x7c406d82a913ce 0x219c4278225039a 0x42c61e41f194b6))) (q (q (w 0x364252dc08b044b 0x30f647385f70bfa 0x3724650c4770cb5 0xb2464782a90dfe) (w 0x18b420b8421083a 0x323e0f882cb11c6 0x1a7c11f8deb15ed 0x323c61e867f0d0e)) (w 0x105c210841d01b6 0xb2c47188e70c5a 0xc3d83e2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(6,9445746396616225054880),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(42,56631425687559),(76,8412530502476195242009),(77,118761685926023),(85,9002984002601856040981),(96,7674638250120938897544),(109,129205569839281),(120,19949194593124084025966596),(122,609134207218054320003948789910),(185,222108194734179),(191,8117549265121833009292),(217,9076770979996205965465),(218,218259904036963),(219,125359158239381),(220,5704802357),(221,125908847091925),(234,10773389459995748507652),(235,10773348923201055662084),(236,10773348927599370608644),(245,8707908163811694452869),(247,810742502202318980),(248,1058452027183792231),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(255,1324083581899038726),(256,1324114368627269638),(258,8634116660276118233255),(262,125908376821907),(265,1035923583082487942),(274,8301994206003068993669),(278,127008962699433),(286,1071984270167023791),(287,1026940575633997924),(289,130298906689572),(291,436896998047211552),(293,4575292488116951556140),(302,20771479616327491572077834781940203566),(311,46731391868947),(313,184665178586120209),(330,7969961801733610061959),(333,131957436039345),(334,135252078354582),(361,8855301951524280041616),(365,1819486138784964626),(368,6678527591384127406120),(379,127006345052247),(380,1139529467276443669),(381,103366241058964),(386,5192923326925279062997258722361504),(388,9039940542793661087897),(389,53331682861073),(390,12752044182),(394,12148121733),(398,959382181498790021),(403,5838888982),(412,53332421550148),(414,8633945525140149616802),(415,1053948428361777314),(417,7382687766),(423,8188207151),(426,15369412781),(436,9076897068139441995924),(437,77380587566307184321306649),(445,9076834016644946051240),(452,80273342496835),(456,990910129817165977),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459212463857246212),(466,1459221259950268420),(476,1026937276964839556),(481,1468229559387799623),(482,1468220762757849094),(483,1468229558850871302),(491,8302007728900203028615),(494,1035945575865442438),(503,13745371881480),(504,9003096605238199337156),(506,887297097791094932),(519,15053020595190753755202),(521,923326993851793540),(524,932334193106534532),(527,986377388634980484),(529,119860593524899),(538,1135039063399309484),(541,1153060606586691772),(551,53331615809551),(553,495443793135919174),(554,9445818439365111021737),(555,77380587593332632860598448),(570,436899746557460497),(578,77379554490087314904318097),(595,67076719501344),(613,127008022667411),(617,990910679573102740),(621,633901773527669425848832401556),(633,999917878962077846),(636,123709488226454),(656,138555311235258),(712,139104395829441),(714,15436906723),(716,4501496501875354673202),(717,7181475876),(723,990910129817288885),(726,75318694191124),(727,125908511531156),(730,1062977070777794724),(733,1071984270166614182),(745,1071984270166909094),(775,33853944789819434383802372),(776,13429788193594314162220),(777,13429788191944442740780),(786,1080994217999302828),(787,1135039063399170220),(788,1135037413527748780),(798,13503521126143398363182),(800,9076883579334148505775),(803,131957436235982),(804,131957436039342),(805,131407076245678),(817,131957166940263),(865,74357940935341590908985522),(866,138555311210682),(869,4612240016713468903485),(875,68726725247036),(876,563000534513369133),(885,1153060608667254972),(887,382838957232504857),(901,1751936540138848260),(902,53327991832584),(903,1769950938648330244),(904,1787965337157812228),(905,1153027620096827559),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,4612194980717128228932),(911,1193490186344906756),(912,3350793),(913,68726255132717),(914,88520819679252),(915,10773348927599706152964),(916,3252501),(917,1958013),(918,633901773896568258178059108436),(921,3318043),(922,3350811),(924,3252517),(926,3350821),(927,3186983),(929,3252519),(931,3350823),(932,1769972931565568044),(933,307042983687456031321362907180),(934,1783483730447679532),(935,1801471740275482642),(936,1819512527466643500),(937,1842030525603495980),(940,454889953395154949),(941,1769946542883889170),(942,14352044320389790793794),(943,14499618272979467206722),(944,14794766178158820032578),(949,3350845),(950,129202415255684),(952,107),(953,3252549),(954,307039355692480555021488193540),(955,3318085),(957,3187015),(959,3252551),(960,3318087),(962,14942340130748496445506),(963,1031448024491663570),(964,14610298737421724516418),(965,563009333827764284),(966,3219821),(967,3318109),(972,9445872495206566863053),(976,80273342496875),(978,756685010740740136),(979,1026900988382969956),(980,954843394345042004),(982,105562915258500),(983,3431436709216217350150),(984,1643868844672458756),(986,1134987379439861884),(987,9445872510600199241907),(988,1080944183911415920),(990,963850593599782998),(991,1035908187637710950),(992,684627416702812184),(994,1013430876867518624),(995,1747442840008957956),(999,1008886589873487968),(1009,9445872508951535780027),(1014,1085493419378417797),(1015,810728206269186100),(1025,9335178524913699397813),(1027,118209446748295),(1029,990898033041555609),(1031,508967788103868508),(1032,1053969319149797526),(1034,37783101318059662709923844),(1035,1085493418707820751),(1037,9335065928322052685958),(1039,68726255427661),(1041,972895730300928153),(1043,8634107674520225783943),(1045,8560081978854747472005),(1046,1040456870329131143),(1048,69521204589670400624230553),(1049,307042076661112988414421516332),(1051,8634035592734449189026),(1056,486444288650321940),(1068,105563385159812),(1079,9003042556542897651821),(1090,604183958513249628683049336892),(1092,454900949786730537),(1094,77380587534779238151790760),(1096,2150098844208105591415719610859524),(1098,2150098844208105591415721020260358),(1100,869299194305052817),(1101,8892362091552226476165),(1103,887298197302730884),(1105,486444289120182308),(1141,56630687973455),(1142,1139548160517644476),(1143,135252682383510),(1144,103366241099909),(1145,1024062),(1146,5839167510),(1147,563009333223923780),(1148,679998),(1149,8523332619641111781512),(1150,108313439240333),(1151,1103494072113733764),(1152,1108016365720871127),(1153,68725986926624),(1154,50583374045204),(1155,8389361724),(1156,135802303979668),(1157,9002984002601855647877),(1158,68727060865116),(1159,5839044633),(1160,8744711522236567945300),(1161,60480052568134),(1162,977380085454241844),(1163,8302025742199402438809),(1164,2271904730338006202848682145497134),(1165,119307280056404),(1166,119307280056406),(1167,128105990357032),(1168,119309897769044),(1169,9003074083391570215081),(1170,8338612924540942352408),(1171,1017919075747807272),(1172,9076843046387410722982),(1173,1040450275608510614),(1174,1024110),(1175,901203),(1176,968383332164452484),(1177,9003024536647971258573),(1178,47834460618772),(1179,119309897769056),(1180,9335106467317849276561),(1181,815239503753166984),(1182,8633945523490613698722),(1183,990910679573176468),(1184,869278850789572744),(1185,9445818456959310102681),(1186,636377653753832155586510954692),(1187,7969930302377627287687),(1188,9445872508951536042172),(1189,139104663273524),(1190,262470492037476332793191841836),(1191,5192923331761462141452026243301538),(1192,134153036538003),(1193,1098995419684708499),(1194,135251876823103),(1195,5132046386948918436925387528782000),(1196,9445872513898734166197),(1197,972883632652992648),(1198,55531042119757),(1199,8560185559446818193543),(1200,104464947265671),(1201,135252682129555),(1202,1044962122311188646),(1203,1153060609606779061),(1204,13355376722),(1205,5192923329947815094563755007525026),(1206,84122639433780),(1207,7584145470),(1208,68726255394893),(1209,1139529467276443796),(1210,134153036538004),(1211,1044953874564694152),(1212,1053947328648847525),(1213,1153060609002676412),(1214,508963389318750249),(1215,8523292071299264987268),(1216,1071984270166769830),(1217,1071984270166769833),(1218,16980025492),(1219,104465350074518),(1220,16980287669),(1221,9297843613625530097688),(1222,810736453881167924),(1223,954851641957023828),(1224,9076770979995400429718),(1225,10805780576),(1226,127554691555464),(1227,1153060607592603709),(1228,9076770979995400183955),(1229,745534),(1230,14161330326),(1231,507955),(1232,9335052421375286984858),(1233,92919672406128),(1234,46733808001044),(1235,9445872500154570506400),(1236,7969961822625404731524),(1237,62129319837744),(1238,131407076188334),(1239,633896030576569881606447734944),(1240,1126021967399051411),(1241,8560158544446727987336),(1242,77380587593332631719485609),(1243,5838979094),(1244,972883634532065416),(1245,118209446723734),(1246,14429741206),(1247,1085473624411127944),(1248,1153060605781213337),(1249,118761551667348),(1250,7932820611758193541265),(1251,574469467454236214166309511188),(1252,8389492796),(1253,15905824828),(1254,972865490711019653),(1255,1044961022799683748),(1256,4949482415781403805668914317533208),(1257,45633759518740),(1258,144296839210555930888519739538871465066500),(1259,2150190453584585897409895756611588),(1260,5111771407403575510474127448834244),(1261,76171182140357687318487176),(1262,1139516820744937641),(1263,262473514794756239832709087236),(1264,127008023158934),(1265,76473561146694288360972484),(1266,1139539361270186146),(1267,463926291520200745),(1268,16980025491),(1269,2056254),(1270,2056383),(1271,454892702644117542),(1272,1044962122311188649),(1273,16980025477),(1274,8389492828),(1275,76473634987712128990462130),(1276,486444289657053225),(1277,123314344747336099095494722),(1278,62128916791313),(1279,67626139820052),(1280,50583239548948),(1281,414377898519330836),(1282,9445602263833211363488),(1283,5192920853161189796119410466226348),(1284,184665178586136593),(1285,74357940935341591244529842),(1286,53332421550112),(1287,563017029805252677),(1288,134153036538020),(1289,15772049460),(1290,1099004215777730733),(1291,563009333223923732),(1292,108312969494662),(1293,563000536661000252),(1294,77380587498732848476881044),(1295,382843355278901268),(1296,1098977826827509908),(1297,382835108740366361),(1298,8117414157133011886213),(1299,6510215193),(1300,9335097462319832473764),(1301,108307600261140),(1302,47830903496724),(1303,5839167558),(1304,10134151238),(1305,8634058124478226407589),(1306,121509256011858),(1307,53327991848968),(1308,238713322789208069),(1309,1126004373065261210),(1310,81915763957782),(1311,88516524711956),(1312,8187682863),(1313,8560320698775009263749),(1314,1777731),(1315,563017031214735452),(1316,238708374114467845),(1317,8117436690524311527564),(1318,454892702174330888),(1319,68725651243059),(1320,8449599696438547349637),(1321,9224480056518695886995),(1322,127006479278120),(1323,8560104498502420471974),(1324,936832844864536709),(1325,1013427027099984005),(1326,1153060600143388733),(1327,999917878962200729),(1328,563017031214342189),(1329,83018967040070),(1330,67625669918740),(1331,990910679572062229),(1332,68010194893611054185111712),(1333,8560262142083107954821),(1334,9002984003701568995476),(1335,59380406312996),(1336,82470956228709),(1337,633901773896676373164203933900),(1338,8188207207),(1339,569521335144996176270544142472),(1340,1053948428495978658),(1341,1153045212618539184),(1342,9076811514592278274246),(1343,140754468642997),(1344,118761685827731),(1345,563009333827960868),(1346,72544293960510362747142292),(1347,869298644079460476),(1348,9003038032051945513128),(1349,135253286338695),(1350,633901773527669423098173849748),(1351,131957435981998),(1352,8117414164280978440340),(1353,33551491928950896100589612),(1354,8560329687829369200776),(1355,7859069664260307075112),(1356,8486452625797618516102),(1357,7969745628951496278151),(1358,7584145475),(1359,9445786914166779691168),(1360,9445818461905300504736),(1361,62129655570480),(1362,67627347927110),(1363,9445872500154570481824),(1364,14429741209),(1365,77380144799408473029337248),(1366,9445746394416664912032),(1367,9445746396066469306528),(1368,118757994471557),(1369,563017031214735420),(1370,9076870067985174544455),(1371,454892702778163205),(1372,1564797),(1373,463893304023654407),(1374,811070),(1375,972865490711134341),(1376,972894630654935133),(1377,30225949706249592599789572),(1378,1040424433796546693),(1379,77380144839928223479644320),(1380,127006345150639),(1381,9445872513900345041084),(1382,9335178535359395406012),(1383,604181237950603191448037507108),(1384,77380587521266241387331744),(1385,103366240837765),(1386,9445872513900143747260),(1387,1080990368634101844),(1388,563003285574426644),(1389,9076843046387410083975),(1390,959366238378991749),(1391,8781690634858913120422),(1392,9445809432165856174240),(1393,75566940623003356736667826),(1394,8302021240249378193558),(1395,77380144839928223009882272),(1396,129202885156949),(1397,127005539614855),(1398,1134991228871344213),(1399,9261364533069014925476),(1400,1031423832416747653),(1401,135255970693295),(1402,76473819410092127646138518),(1403,60480052568102),(1404,127006345175190),(1405,8560329700476370092167),(1406,10066845735),(1407,8892344072204706979976),(1408,1153027619224289430),(1409,8117414159882596286597),(1410,56631627399206),(1411,563012082607071317),(1412,106114617516182),(1413,9335151500565007941741),(1414,8855121781692070961176),(1415,8855391997672062066729),(1416,9335065929974743187604),(1417,9335106449725394895010),(1418,9076870068535266418886),(1419,1080969473349263401),(1420,55531578957860),(1421,77380587570812985120686244),(1422,125355601207437),(1423,1098984424098644121),(1424,1080990366486618164),(1425,70125667260755597067354244),(1426,454892702778335252),(1427,7785287196512965771396),(1428,7859263343234412232836),(1429,756688860172288040),(1430,810732055700734004),(1431,9076870068535266394281),(1432,508929300297359377),(1433,454896551270432809),(1434,77379886400860856299815057),(1435,1153027619291521184),(1436,9445746396616224669841),(1437,761196308224704647),(1438,9003002017000365129797),(1439,4612194980714644938793),(1440,1098981675319574661),(1441,401455),(1442,604183656060397776692957151380),(1443,68916889132202542184530068),(1444,262473817100029646078455365636),(1445,508960090381459488),(1446,90716488089668),(1447,1080994217999302821),(1448,382843355748802580),(1449,14832377953),(1450,47833453633555),(1451,563012082607079492),(1452,91820294275113),(1453,5963280993770635033587318106955782),(1454,8633945523490613641361),(1455,869298093987987519),(1456,62129319895065),(1457,1031445275242807444),(1458,123314603042287727034376258),(1459,14026547232),(1460,7822234720708013883476),(1461,901211),(1462,344406301646204036991230573809203959464081),(1463,138553766846531),(1464,508967237811044429),(1465,9261373529272213880982),(1466,62129655570512),(1467,563003285440167968),(1468,1564794),(1469,53332488167441),(1470,9445818456959444811936),(1471,50583642480660),(1472,81915763957768),(1473,279806488622823039180736610308),(1474,4612172457768168833068),(1475,75319768064036),(1476,1153060605781024817),(1477,9445818456959444811989),(1478,119860593524928),(1479,68727060865084),(1480,508960089911697440),(1481,25389877416323669033009156),(1482,1026918033095172228),(1483,90716957876292),(1484,307041169708493863709275947074),(1485,62129320009766),(1486,1139531666433941652),(1487,12684599388),(1488,9003002018649834406069),(1489,1139529467276443853),(1490,62129320009798),(1491,1324083581899038729),(1492,76473561092628545260077136),(1493,2292174757820554690995864354537516),(1494,936845490254913669),(1495,1153060608600219836),(1496,626473226745202394264494555156),(1497,869298093987987566),(1498,1747430194417139756),(1499,59),(1500,68725651243067),(1501,14647097636780345917465),(1502,549495786166698034),(1503,76171182081789450612244640),(1504,6510313497),(1505,67077591769147),(1506,25390246427772384673071110),(1507,307042983687519092713074475052),(1508,134153372082324),(1509,134702322122836),(1510,106115020128404),(1511,33853833920188962826453008),(1512,118210252152982),(1513,262472305868950137102397882384),(1514,277330608654923736974124138512),(1515,127008492937429),(1516,47834258939923),(1517,3099395315889445421062),(1518,1108007568553975958),(1519,83015275585544),(1520,7382483003),(1521,1135025313731870844),(1522,132506252386497),(1523,1044928033289609351),(1524,1459212464192790532),(1525,604181237950603219490953248902),(1526,59380540940324),(1527,454917444675936324),(1528,1107989973884387367),(1529,563017029335531597),(1530,59380540940356),(1531,139101174407332),(1532,1153054010859290777),(1533,1513271053555212304),(1534,168797668150216573936684183442075429158916),(1535,141295566585923),(1536,70730204196258027511496836),(1537,56631627014151),(1538,8892375587506359509128),(1539,124801818337316),(1540,9445872513900345000045),(1541,15053047628335000698926),(1542,1044953874094424145),(1543,626471413061316077540284399778),(1544,981902380337037398),(1545,14295769269),(1546,1958010),(1547,633896029395852145253445492884),(1548,7674714826158011170952),(1549,9076834016645147377832),(1550,7969808679346279424133),(1551,15034212557),(1552,8560329700476840444040),(1553,8892371093803612373128),(1554,7969961813278951940243),(1555,9261373541367982907590),(1556,563009883315085344),(1557,68725986992160),(1558,8892384591956164354210),(1559,134153036538019),(1560,1153027620096835729),(1561,1080983771162443888),(1562,68916630846258663591714948),(1563,8560262142083711697029),(1564,68726725247067),(1565,1044953874766020741),(1566,1058452027183431783),(1567,73752444949314404689027219),(1568,972890232742617221),(1569,508966138433806377),(1570,122060287959175),(1571,69823657410009289765077124),(1572,564565947730748943468252504199),(1573,6644490262),(1574,9002857884217016221843),(1575,9002970478057132277924),(1576,14227832899),(1577,1468220762757849127),(1578,7933050320628762165380),(1579,56631426162767),(1580,463924644199129120),(1581,98414478770258),(1582,1107991623152033961),(1583,8560104498502151766149),(1584,454914145603756037),(1585,119859250946199),(1586,68010194880076613185478804),(1587,9445746397715736682656),(1588,8389533799),(1589,563012083211083824),(1590,534844807063448509556072677416),(1591,972877036053012613),(1592,76473782561672966145056988),(1593,9335065929974743072916),(1594,9445872513900143747292),(1595,74659581923277210385711269),(1596,972895727750684820),(1597,77380144830940816776732848),(1598,9076798002144061571225),(1599,104465349918855),(1600,9335137997463043195040),(1601,117110941851801),(1602,6510313489),(1603,7785255666367503343748),(1604,68916630976864702724112537),(1605,972865490711117959),(1606,110016824881920224040419396),(1608,9445818456959444689056),(1609,2292174755705008302659255218454572),(1610,9003002020299101733012),(1611,959370086871089300),(1612,9076870068535266099366),(1613,9003074085041173471396),(1614,14160683030),(1615,9076770979996407218326),(1616,508967237542346769),(1617,8188207183),(1618,20605305834443262574221866140749561922),(1619,53332421533776),(1620,743162665241452636),(1621,62127776063527),(1622,9003024538847128756372),(1623,10134151253),(1624,5839167513),(1625,9445872506202488479932),(1626,9445818463007429894320),(1627,125906229543045),(1628,68725987041312),(1629,8389509182),(1630,9445872513900344942780),(1631,7583981647),(1632,9003002018649834406021),(1633,972895727280791687),(1634,1098984424098644101),(1635,7584096273),(1636,7969952820925654245509),(1637,9445818456959444811991),(1638,120960776315013),(1639,7248584771),(1640,76473450434700800018350225),(1641,9076870068535266394319),(1642,712771),(1643,66498963782546636447826053),(1644,9335065929424987373764),(1645,1071984270166999255),(1646,127005539770518),(1647,8523368657784919343254),(1648,55529833930793),(1649,70126147096801536703266948),(1650,1153060608667254977),(1651,9445872513900546326721),(1652,9445872508949119705241),(1653,972883632652976264),(1654,972870438513459348),(1655,959372834844647572),(1656,9224480056518695862453),(1657,972870438983245974),(1658,1031443076219551892),(1659,959366238378950809),(1660,9002880402216092729492),(1661,9335151498367663227013),(1662,66498889919009148279898245),(1663,9076770979996205965462),(1664,9335065929974743187652),(1665,9445746397716005126337),(1666,9076798002144061571207),(1667,129208120287445),(1668,139102651064525),(1669,62128916733969),(1670,1139529467276443801),(1671,8892375597402702774408),(1672,71637415128356456358346950),(1673,14026547292),(1674,9003024536647971258516),(1675,7969714099905612546069),(1676,68727060881470),(1677,77380144848956864553558185),(1678,1031445275444158612),(1679,1031445275242569881),(1680,9003002018649833898131),(1681,3984951630216428855321),(1682,4612194980716322660393),(1683,1139534415481462938),(1684,4990022473165680938140083596443780),(1685,2515298598550835422096582739853378),(1686,7969930297429825101957),(1687,1013402835629580438),(1688,9335097462319832506541),(1689,77380144848956866029813934),(1690,77380144848956864620781744),(1691,18777495625973433720823837405930176548),(1692,9335151498367663227076),(1693,1040455223679320279),(1694,1062977070777794597),(1695,77380144848956864486310063),(1696,8228220748206714683528),(1697,139102516584601),(1698,7382687769),(1699,7969714099905612644487),(1700,9335178535360133562461),(1701,1837524728295251974),(1702,9076798003793396162710),(1703,1107983376009314367),(1704,9003074085041039106244),(1705,8892375602351109079176),(1706,125906229428372),(1707,972865490711134343),(1708,118757994471559),(1709,1787985130246430726),(1710,6235720156976780075093),(1711,981901280825409620),(1712,9335137994716412084412),(1713,968378385436033174),(1714,123160269398222),(1715,954847243642388564),(1716,127006345150630),(1717,47834460635158),(1718,72241878047170970334658756),(1719,887308094182588581),(1720,10847149439983603220486),(1721,127008962560169),(1722,1139543212715376833),(1723,1044931881915850887),(1724,563003285440069692),(1725,981897982155882520),(1726,1053966022494265479),(1727,761196308224721044),(1728,76473413523137769741950997),(1729,1080985420899663984),(1730,563017029805056045),(1731,959359640101134484),(1732,9002826357370961207429),(1733,5839142937),(1734,720660063086346385),(1735,1013431976379072665),(1737,1153060608667312321),(1738,1468229559052197894),(1739,382838957635182617),(1740,139102651064468),(1741,1022438075987951764),(1742,1031423832416788613),(1743,6510190624),(1744,9261364524271848161428),(1745,1040449725516685462),(1746,139105066983577),(1747,9076770979996205891737),(1748,12839492372788973043793),(1749,131956831281231),(1750,135252078149757),(1751,9445818456959310536864),(1752,2251602512182125906907287949582373),(1753,10134151250),(1754,2515281262251981731508037960171586),(1755,262463237744553761983627837444),(1756,1108016365720871081),(1757,8412679160296561352741),(1758,382835107062530056),(1759,596758434119235748101247860910),(1760,42041784859019684308727450701277708438),(1761,8892402627796626940069),(1762,19948751844240868136501252),(1763,32038674249289998237229062),(1764,1008926177124515936),(1765,262470492037476332790507159556),(1766,9445602264933595480209),(1767,122060287959187),(1768,1044931881915957381),(1769,77379554481079565961142425),(1770,1071983716921057446),(1771,1067474069577007252),(1772,589330189420618157237992784041),(1773,118211661512857),(1774,262472305979671137239970709570),(1775,990909029164458132),(1776,120960574496901),(1777,8117540287063663362181),(1778,9076870067985174806697),(1780,129208187412649),(1781,135252682358823),(1783,16913358910),(1784,130857387729065),(1785,71032361864161197623935108),(1789,37783101304554909463871529),(1790,262474119257666047147430658054),(1791,129206844055574),(1792,1108003717779865753),(1793,1153060608599883957),(1794,972865490711134355),(1795,129202885156996),(1796,972865490711109768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690538,get4 s2690538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f425486b10d39 0xb2c3314c8f8bf6 0x35a20f8cc3d03e2 0x88c0fc81cd1426) (w 0x6bc2c546638442 0x219c4f7823e9427 0x46445788ef1a0e 0xeec42784e7145e)) (q (w 0x173c2e681f90412 0x107420b82a90d5e 0x336c45e80db0842 0x7c446d85f90bf6) (w 0x30f635785cc945f 0xb426c8c4a51725 0x352a6f3c5e10bba 0x27d44734d4b8e36))) (q (q (w 0x17526f6c52b0aa6 0x17ec2fc86ad079e 0x2e3a6fac1f111b6 0x28446fbc8e70662) (w 0x27bc0e2886717ee 0x7e417b4df9843a 0x7c446d82a91bf2 0xeec5184e0b81b6)) (q (w 0x1abc2ea8a31862e 0x23bc65788ae9c1b 0x7e44f788670d52 0x8fc70586871c1a) (w 0x17742ec884f11c6 0x107420b82a90bc2 0x236c35785fb0842 0x32be2fc80db03e2)))) (q (q (q (w 0x8fc04c89ef10cd 0x7e4114884f0bb2 0xaa46578c111bea 0x236c210841d082e) (w 0x37dc1c04caf83e2 0x27bc6fc88670d46 0x17640d788e3047e 0x88403a87dd0bba)) (q (w 0xaa40fc8229109e 0x236c210841d082e 0x32bc46480db03e2 0x22bc3018dec9beb) (w 0x1384091849d1706 0x8fc2c5875909ce 0x17641f583e7117a 0x108420e8417079e))) (q (q (w 0x6bc1dd88970bda 0x94c15488e305a2 0x175465788c904b2 0x236c35785fb1bea) (w 0x177442785f903e2 0x10846bd81f111b6 0x17845178417083a 0xf9e0f888db145e)) (q (w 0x28be0f885e111b5 0x73445780ab05e5 0xf8c45e823f1ad6 0x213c1e785d907d6) (w 0xb7408c8867145e 0xeec16a86870d36 0x17e42ea8d69061a 0x107421080db0bf6))))) (q (q (q (q (w 0x7c446d86af082e 0x344087876c8157 0x27bc43382fb11de 0x8740e285d9047e) (w 0x7e41148211109e 0xddc15486af0156 0xf9c06d81f111b6 0x2ae20b841d0842)) (q (w 0x17b4298853517a5 0x113450b8229912e 0x180440f865d0cb2 0x1aa435188af11ce) (w 0x14ac4828098945f 0x17f437f86ed1b92 0x17dc210841d082e 0x32be35785ce9707))) (q (q (w 0x236c2fc85fb0156 0x1abc46d4df583e2 0x7142d94df783e2 0x219c16a86871446) (w 0x35ac08c88ef0622 0x22f42fb8d07115e 0x17e42e683bb19b6 0x3845174df98bf6)) (q (w 0xb3c50882fb11c6 0x7140e687dd10ce 0x8fc331821d00ea 0x37d40fc8df71bf2) (w 0xf9c1bb82a9109e 0x7c446d80ab01b6 0x105c20e84211af6 0x17e42fd8b2e86ef)))) (q (q (q (w 0x2ac6f4837687cf 0x22ba055c1f111b6 0x2a1c70143779a0e 0x16c220bc8e704b2) (w 0x236a331c5b31ade 0x22f2517c1f11bd2 0xc4408c81331ad6 0x1a942e688af0776)) (q (w 0x234c2d9867f0d0e 0x7e410e89ef038a 0x17e42fd884f0bee 0x17e41548a2f195e) (w 0x7c446d80db0bf6 0x129433e4a2f8156 0xeec27388bc965f 0xc342ea81190266))) (q (q (w 0x36c2fd85f90d5e 0x32be05581f111b6 0x258e3b68e0712c5 0x28bc0f885d911b5) (w 0x213c10e81cd11a6 0x32be65782a903f2 0x32ba6b7c52b0af1 0x7c446d8a2f0bc2)) (q (w 0x56c2868dfe945f 0x94c6f380910352 0x4cc45e811904b2 0x1abc4778e070212) (w 0x2ac06d81f111b6 0x139a657ca2f10ce 0x22f465785cd0776 0x1abc47781190266)))))) (q (q (q (q (q (w 0x236c06d85fb0bf2 0x28bc43380ab03e2 0x36e0328a9a8157 0x127434e86a9115d) (w 0x7c62fd85fd0936 0xe52055c0ab10f9 0x6740a9810301ee 0x2a6e16e8c34945f)) (q (w 0x17dc2fe86a10dc9 0x32be2548cd8986b 0x154c35084a91981 0x17e43578de499b3) (w 0x14ac25e4de58bf6 0x37d616e830e9bcf 0x37de134826d0b45 0x37e601e804102fd))) (q (q (w 0x10126ffc687061d 0xb644eb4e038122 0x18e43a64e0b85ae 0x380e2838e029c1f) (w 0x1b4203bc71f00ed 0x345a38fc6b70a62 0x127447a84bf0232 0x19fc34782fc9a2f)) (q (w 0x384e3a987ba9c23 0x1d12318c6311299 0x14bc5494e158e2e 0x38660e282f49c2f) (w 0x30743b6807b1be5 0x171a03dc1a9184a 0x2ac53d4217842e 0x307618d894c94f7)))) (q (q (q (w 0x25326f9c10702a9 0x2b0270dc6050c06 0x27e454180e10736 0x38760e6860105e6) (w 0x11b424a830b0fb9 0x17dc2fc866b0617 0x387e47188c90156 0x387a710c03f03dd)) (q (w 0x17dc2fc866b0922 0x387e3fe88e30156 0x17b43c4852f0ae1 0xc2c3344e23912e) (w 0x23242fb85f90156 0xc2e471887d0e02 0x7562d281d50b41 0xbba647c6a5191d))) (q (q (w 0x7c46d94e2585ae 0x7c616e86af0622 0xe8a713c6370de5 0x288c1798e2981d2) (w 0x38b65208bce9c57 0x1cc52487590336 0x38ac16b82d90e22 0x73444b85ed0ee6)) (q (w 0x11ec2978b7a9c57 0x38ac3ca8e230f12 0x2fb455d860b0c1a 0x225c2f681cd13ce) (w 0x38425bdc6b51c4e 0x23cc1af8c1b18ee 0x236c5bd88670696 0x17a42ee88d3109e))))) (q (q (q (q (w 0x2324473830b0bc6 0x21f470f87010dfa 0x238c3fe825904a6 0xc2e38a87aa84a7) (w 0x2c125bdc5c3043d 0x2d4260dc1fd0782 0x32fc2704c7781da 0x1ab44804e118896)) (q (w 0x1bfc1a9836a9203 0x213c2f68dfa86d7 0x2d7c4794dfb84a6 0x2acc19881930156) (w 0x21f41b588e70d6a 0x94c42787fd1192 0x14c41b0894c9c3f 0x1ad436a88970bda))) (q (q (w 0x388e12986330c6a 0x253424f81870a35 0x22bc711831b0d9e 0x197430486071a0e) (w 0x18d447988970bda 0x94c35a86f30c66 0x88c03a82289c57 0x17b4298894d04d2)) (q (w 0xddc114c429112e 0x193c36886d30636 0x1bcc31a86331c56 0xdac47386b511e6) (w 0x213c12988c910fa 0x236c70f88d30ffa 0x38be0a182229c57 0x22f41cd81c5126a)))) (q (q (q (w 0x176466d85b10b66 0x24d62fd85f70bf2 0x239c35a8a751c55 0x94c464887d06d6) (w 0x307266dc7fd109e 0x1b4436985310a72 0x23cc37986330ca2 0x307635a88970bda)) (q (w 0x1b42678c6ad19e1 0x30744734e2b8a72 0x1ff4464887d06d6 0x307612982b1055a) (w 0x29d446988db06ee 0x21f41b588e70d6a 0x336c70f87fd1192 0x23ca1bbc253109e))) (q (q (w 0x239c35a86f31c46 0x1d3266dc7fd06d6 0x182466d831b1776 0x18d447988970bda) (w 0xdac47386b50de6 0x8a2304c2530ffa 0x1b44369865d0636 0x1822114c2530ffa)) (q (w 0x18d431982290c0e 0x239c35a88f30de6 0x8a63fe825306d6 0x11e2304cbbb0f11) (w 0x8a443e4cdb80ea 0x341c46942299192 0x387e12986011a0f 0x1c543b18dfb066d))))))) (q (q (q (q (q (q (w 0x14242694dfb8bda 0x16a4433839b0226 0x213c6fd81c9066a 0x1b4c6f6831b1a0e) (w 0x1bcc46d86351c3e 0x239c35a88f314ea 0x213c129887d06d6 0x236a6f6c8af0ffa)) (q (w 0x8a46f64dfb9c3e 0x8a61bb884f1192 0x239c35a86510de5 0x94c464887d06d6) (w 0xdde42782290ffa 0xbae42082eb1c39 0x234c0da8c5b191d 0x362c45e84fd05d6))) (q (q (w 0x1d343688515066e 0x1b4c18d87150ec6 0x21f41b588e70d6a 0x17b43fe884f04a6) (w 0xcdc4fc8d06836b 0x1d8c0da8785085a 0xc6c46d87510e2a 0x225c2f688f314ea)) (q (w 0x1b4465182b1055a 0xdac47386b50da6 0x1ff4427825310fa 0x8a460e88af06ee) (w 0x219a0dac8c9109e 0x1bb44a686a31b2e 0x193c2b8852b0a5a 0x17dc2f685fd0c6a)))) (q (q (q (w 0x180c30287fd112e 0x167c717422984a6 0x15bc33984bd097e 0x8a2175c65b0de6) (w 0xd4c12982eb0c66 0x277a114c87d0ffa 0x1aec25e84bf01d6 0x11bc32786f30ce6)) (q (w 0x225c2f6857108e6 0x14ac19bc7fd04a6 0xdae469869f0dda 0x17dc2fe83530452) (w 0x11bc304422990fa 0x283444b85ed0aee 0xdde12986030ffa 0x14ac60ec3530dd9))) (q (q (w 0x1a7c2fb85fd0ae6 0x239c114837711a6 0x92c5d5422990fa 0x17b417586350c9e) (w 0x8a41368253112e 0xcc41b583770ffa 0x239c2fb85fd0452 0x1ff40cb81b48453)) (q (w 0x8a432a81b50aee 0x8a6129884f036a 0x17f443e835311d9 0xbae473824b8bee) (w 0x22ba1b5c5610375 0x23d2114c22905d6 0x2643518b83027a 0x165c6918867082e))))) (q (q (q (q (w 0xbae473887d06a6 0xbac469869f1269 0x2834304437791ce 0x225c2f683770c13) (w 0x19643198aa311b6 0x94c3fe865d08e6 0x1aec35e894c86ef 0x11cc23786530de6)) (q (w 0x1bb232ac8970bda 0x14ac46983530d3e 0x19542bb857105d6 0x239c3fe85f70bfa) (w 0xddc43e82b1055a 0x92c45742eb84a6 0x6d411488e705d6 0x14d419b4229909e))) (q (q (w 0x37ea125c2530c02 0x22bc35a825314ea 0x68c3ee424b8496 0x9a443e8b310706) (w 0xd3c1af831b129a 0x2ac44b85ed11e6 0x19342b686c70e06 0xcc429b852f1946)) (q (w 0x1ff412586d10da6 0x6d411486b504a6 0x4f448241b5909e 0xc9c179422991ea) (w 0x474091871a8497 0xcde039871085d7 0xdde35c83330da5 0x154c61a4655929a)))) (q (q (q (w 0x2e0e2f08de8926b 0xdfa5d5c62d11b6 0x1bfc0558c3586a6 0x316e473835f10fa) (w 0xbc429583310dd5 0x3b447c899f097e 0x105c49a8867115e 0x17dc62d887d0dfe)) (q (w 0x105e47388c90ffa 0x24d60da8bab0df1 0x6d45c18c6911b5 0xf9a20bc253082e) (w 0x2e0c0da43e78bc2 0x2e0c5b088da9707 0x6d23fec2530ffa 0x99c32b43e787ce))) (q (q (w 0x1d1c5c1cb650cb6 0xa3402c8dc703fe 0x1aec35e85c70b8a 0x236c53a862d0ce2) (w 0x1ff445e86b107ce 0x6d410a88970bda 0x25320dac253082e 0x6d449a43e78a66)) (q (w 0x1e7c29f41b584a6 0x12745f942538ec2 0x1e7e1a5837c882f 0x6d23fec1050369) (w 0x3dc0da49358a1e 0x316e0e389d69757 0x134a647c0a70305 0x2eac3b64d078072)))))) (q (q (q (q (q (w 0x1bfc2ad8ce49757 0x2eaa6f4c5f71a47 0xc3455f815501b6 0x44452840db836a) (w 0x2ba470388af14a3 0x14ac469893501b6 0xcc447186d51566 0x2ae453d837d0e02)) (q (w 0x239c35a81ad0156 0x232443e81b51bd2 0x6d43518b1e9193 0x19fc1bd493585ba) (w 0x1ff41a581f112ea 0xb7449a88e71572 0x35fa0f8c87d04b2 0x23d408c819f020a))) (q (q (w 0x7c443e8c83115e 0x19c42e341f1836a 0x1ff63168a7504b3 0x29ee38a87630675) (w 0x238c46981cd1a6d 0x225c2f685dd0bb2 0x225e1a987028bdb 0x1f72574c37d070a)) (q (w 0x6d40c981a913fa 0x2ac3268ae91192 0x36a574c8c90ada 0x22bc2868de11c0e) (w 0x239c483852b0a6a 0xdf41c283310dfa 0x36e0da88c90156 0x36a5d5c6fd11cd)))) (q (q (q (w 0x6d457488e3033e 0x17b42e640db90fa 0x25bc31a88db0d5e 0x17b637c85fb0bf2) (w 0x238c574c6fd1381 0x11440da80ab0bda 0x138433886bd0776 0x1be44cd86f711ce)) (q (w 0x36c1af8ab911f2 0x21f40f88867109e 0x17a437e866683e3 0x379446d896f11c6) (w 0x23e447384e10776 0x7c406d835f1572 0x2ac2fb85f910fa 0x7c629b847481b7))) (q (q (w 0x11d614682930b8d 0x55a2f6c2d517e1 0xf8c27b4bf18216 0x234c2dc85b30a0e) (w 0x17dc17781c5039a 0x36c45e81b50bf6 0xc4443382d50d0e 0x4cc3588ddb17a2)) (q (w 0x213c06d88bd036a 0x2ac0c9879e8bf7 0x19ac29a8baa8f3f 0x11dc1c888e3115e) (w 0x15cc2bb852b08da 0x2ac2fb85f90f3e 0x17ea1c8c8c9036a 0x141c03d45f986be))))) (q (q (q (q (w 0x22f41af83910fba 0x1ee43e81b501b6 0x22417880e11281 0xc4410382d512c6) (w 0xd7c09986b1061a 0x6d42fc80db117a 0x1ee03d886710fa 0x1ec43e89351bdd)) (q (w 0x17e60cf81b48723 0x6d43cfc50702a9 0xdb41b98bae8fbb 0x3840e688d30fba) (w 0x239c4cf82f105de 0x36c45e85fb11e6 0x219c427807b10fa 0x22f40da81330722))) (q (q (w 0x2544ad407b81b6 0x36c45e81b50a0e 0x6d4099887d00f6 0x2ec203dc0db117a) (w 0x17dc2fe86850936 0x17de35389748723 0xe443b683db09f5 0x6d4070810301ee)) (q (w 0x238c4b788db0f3e 0x15a447988e70dfa 0x17e41be838706be 0x2ac210841d0d62) (w 0x36c45e856d036a 0x232443e807b0662 0x2ae23683fe80f7 0x108420e856914bd)))) (q (q (q (w 0x6d428088c90ada 0x36c45e807b115e 0x36c45e81b50266 0x36e2838cf280f7) (w 0x241a0dac19f1be5 0x1a7c2d943918a6a 0x10860778710883b 0x51a2fcc4510cb5)) (q (w 0x8822fdc0710246 0x17f61e3804f00b2 0x1384078c05701e1 0x1db6004849d11ea) (w 0x2dac33e863516b5 0x1d7c3a380cd0d76 0x17f43be87830e1e 0x17e23eec0570716))) (q (q (w 0x1c6c3c185fd1b2a 0x127447a84e100ae 0x1c6c1e084e48bf3 0x2fbc25e45fd85d6) (w 0x1d3c33e484f873a 0x19f2124c5f50492 0x1144496474f8a2e 0x144243ec4e110cf)) (q (w 0x22be20184010922 0x1e245ec40d0a7d 0x183436940798e42 0xb6e18f82da8e43) (w 0x87c11182870401 0x15242ac8b8c9193 0x236e02c821e91a7 0x238e1a686ff1119)))))))) (q (q (q (q (q (q (q (w 0x1bfc2ad8b7d1519 0x1acc37948e7834e 0x1ae436949358dda 0x88411d82008d73) (w 0x766464872703b2 0x114420787471191 0x1c9c11049418b86 0xac5614727843e)) (q (w 0x258e36782f492b7 0x23225adc5c30df1 0xd4c4734b7d8b86 0x124c00b80a691cf) (w 0xa0431086bf08fa 0x1a7c37485870306 0x1bfc2ad8d2306a6 0x2df25d5c07b034e))) (q (q (w 0xe342078d2b0e8e 0x17744574b7d843e 0x25ac5028316975f 0x1bfc37483830d12) (w 0x1eb2502c07b0d3e 0x60c0408b1d189a 0x1a8c1ac8cfd02a6 0x220449b81a1020a)) (q (w 0x14c43f5885510ea 0x14ac47a81191962 0xd7c37c4bb18b2e 0x114435788ef17df) (w 0x127427083bd10f2 0x24092871b081e 0x138402b81191962 0x250a626c3a1093a)))) (q (q (q (w 0x10b46264cfd8df6 0x2ef41e34c4d91ea 0x1e2438d877f019a 0x24b435a8451081e) (w 0x313442a4bbd80ae 0x127426084bf1762 0x177424883fc9763 0x84407c87ce989b)) (q (w 0x1fd447188009a57 0x1ed26edc5970fd2 0x5540ac80f90102 0x6b4471850f18de) (w 0xc4c5a08d2a91c7 0x231416e89750d5e 0x223437e88cb14e2 0x238c46686a3069a))) (q (q (w 0x238e2cb88f50232 0x196c228862d0fb9 0xe8424e84e111ea 0x11b424987cb0566) (w 0x33f437f88690b16 0x217c435898d0a1e 0x1f766588ddb11c6 0x238e082834b168d)) (q (w 0x2ec43ee85311779 0x138447a8cb10012 0xe8425f842d0a56 0x9223eec49d0982) (w 0x17cc33e80cd001e 0x241d087dd0bea 0x138402b84c11962 0x19f2007c8f5093a))))) (q (q (q (q (w 0x145c5b583c70b7e 0x1dec3ce853f081a 0xe94066876f0ee6 0x15c21680091586) (w 0x92647a849d09c2 0x17ce30a85e30cdd 0x17d610e85c30401 0x1acc37b835f11dd)) (q (w 0x37f23bdc8030d12 0xac01887dd96f6 0x14c4496845113be 0x243bd88011007) (w 0x15c216852b0232 0x1fa447a849d09c2 0x12fc26087f50fd6 0x494561477b893a))) (q (q (w 0x2ef608289849763 0x376e4408d2b90aa 0xd7c3578b5b10f1 0x7e416e830d0626) (w 0x1274270811910aa 0x9240158031043e 0x10b4004880311ea 0x23d424e84e100ae)) (q (w 0x3c24e84bf0982 0x170439342499962 0x145c3bc867d0e7a 0x2b0c4ef83a5019a) (w 0x2a1a393c057085a 0x23a2401c3871602 0x6b440186ff0e02 0xd3437e89489007)))) (q (q (q (w 0x200c46188cd1196 0x2df415984789007 0x33f44344b5b8446 0x200c42f886b131a) (w 0x1d743c88b5b1007 0x87c15485c316d6 0x46439380310446 0x23d402b842d0a56)) (q (w 0x1c9e24e84e1077a 0x145c33e85bf16d5 0xac4ad89df019a 0x15c21683bd0e4e) (w 0x33647a849d09c2 0x1de439f873d03b1 0x195a0ecc3a50ede 0x114440182b10c26))) (q (q (w 0x1e343c083c71b2a 0x232415487410e8a 0x4640ec80310446 0x76602b842d0a56) (w 0x3340ec812512b5 0x12742708057085a 0xac464940cd91ea 0x33600480cc83b3)) (q (w 0x1dfc0188b7b078d 0x24b4228878913be 0x23d424e84e100ae 0x334298842d0012) (w 0x219c4ef45179962 0x33429885170056 0x32c4004877b0492 0x138425f84c1085a)))))) (q (q (q (q (q (w 0x3e3b8800f093a 0x2532066cbbd1101 0x1d32124c3bd03f6 0x14d46ed45179ab6) (w 0x37f2393ccb10fd6 0x1ffc49a8a7108a2 0x22340f986fd04f6 0x165c0048bf713e6)) (q (w 0x1fa4400834b0d46 0x14b402b852b0232 0x49438d473f8a6a 0x238a3bdc05713f6) (w 0x1dec22585770326 0x165c295849d09c2 0x1a1c13a89348f1b 0xd7c188837d1022))) (q (q (w 0x114443186f90d5e 0x138408c877b11d6 0xd4c0cf852b093a 0x1e3403d853510d6) (w 0x138465880090e7e 0x238a39fc8f5093a 0xe8439f477b833e 0x2ec239fc727085a)) (q (w 0x29e4186478d8012 0x1e34015821f03f2 0x20045fb8355038a 0x4643f287e90fee) (w 0x15c5d8435580f6 0x200e004878d89c2 0x37f2471c19f06f9 0xd7c37c84510b86)))) (q (q (q (w 0x88c10f82a911c6 0xd2c401802b0062 0x138402b800906aa 0xd7c0ec88689007) (w 0xaa44e0837d0dfa 0x1e3401580310446 0x200c435819f06a6 0x138402b800906aa)) (q (w 0x23d465887270e7e 0x14d4296842d093a 0x21945de88e483b3 0x3c29a81d90ff6) (w 0x32c424e84bf0982 0x1ff457e896e801f 0xd5606687ea83b3 0x2bd2393c71b13f5))) (q (q (w 0x8442e8473f80f6 0x1ba44f683808f1b 0x1acc5bc83109007 0x6fc12f49ed8d12) (w 0xc44189836506ce 0x17fc5cb4a7980f6 0x88a50ec6eb143a 0xd5257ac027005a)) (q (w 0x1f725adccb10d8e 0x1db42288027005a 0x220429c8531125a 0x32c4004887b16b6) (w 0x12742708057001e 0x250449647dd91ea 0x1fec40085390a62 0x250610f80570012))))) (q (q (q (q (w 0x3841a585f70ef5 0x9c01689410a56 0x1384174800f0eda 0x261465888f5093a) (w 0xba43ee800f01c2 0x112c22886568bef 0x1b449b8d168fbb 0xaae155874c9283)) (q (w 0x12f4270802f01e1 0x3c6004849d11ea 0x17dc174800f1962 0x2d6e65887ea8bef) (w 0xbd25bdc5f710a9 0x1d325bec1c704ca 0x103a5cbcb7d1686 0x1be437b84510d76))) (q (q (w 0x19e46fb895a9763 0x71c17982f50446 0x2e5c5d883630e9a 0x13042168b97976e) (w 0x15c38d8711097e 0x2447a849d09c2 0x23d409287711927 0x356e53a88c89a2f)) (q (w 0x35843a6887f0e86 0xb5c1988265050e 0x87c43a88770cea 0xac17982f50446) (w 0x14ac68b81cb0742 0x138402b84bf0982 0x37963b888f5093a 0x1be46b0863510fd)))) (q (q (q (w 0x1d34142836313ca 0x20340e681c710ee 0xcea142c07b0ab6 0x37a62d4888904da) (w 0x1d341778363133d 0x19aa6f6c7650676 0x21fc24b86fb0c2a 0xaa415782b10f9a)) (q (w 0x17d611d862b0bea 0x195c1988d6110fd 0x19d4218842905de 0x17d45b586f30a7e) (w 0xa146f488771bda 0x138402b84bb176e 0x1dc436388f5093a 0x21fa2fac55b0eca))) (q (q (w 0x37b411182b119fa 0x17d44a08bb7050a 0x1dc436389930ab6 0x1d0400287a30e22) (w 0x138402b80e70e1e 0x379407788f5093a 0x2d6c5bd88750012 0x2e2457a42859962)) (q (w 0x17d637f87e90eda 0x143c24885e307f9 0x3c2fa885e8ecb 0x17d614285f71962) (w 0x2438d8711172d 0x1fec47a84e100ae 0x127425f84c1085a 0x281434f87b69283))))))) (q (q (q (q (q (q (w 0x1ffc3a08d5a8f6f 0x9941438d610e92 0x1fdc33a82d70662 0xbcc17a8223043e) (w 0x25040e583a10056 0x23d42708057024a 0x12fc29584c10ff6 0x1b45d74941893a)) (q (w 0x2fb454687f91192 0x2e2625a8597039a 0x1a543598b791409 0x1f9437f869f0dd2) (w 0x16a41cd8b88940b 0x1bfc50287f7039a 0x156c1a981a701c2 0x39c077870f0e82))) (q (q (w 0x250469185ff0012 0xeec08c8cb109ba 0x23d424e84e100ae 0x23544128ac69283) (w 0x1a5453c4a0580f6 0x1a7c31186e90d12 0x1bfc37581ad140a 0x2e260928c92940b)) (q (w 0x29d41004b9791ea 0xa1c3a48a050e82 0x19d416b833104ca 0xbcc17a8223043e) (w 0x345c0e583a10056 0x138402b81190ee2 0x12fc29584c111ea 0x6b40a84baf893a)))) (q (q (q (w 0x170c5b5840e99fb 0x1b4464821f077a 0x222267ec39d19fa 0x33f425e89f914ba) (w 0x297637f849d039a 0x1ec4128c8111a9 0xd4c2ad8a0499fb 0x109c2178d4b16ea)) (q (w 0x39c07783a50812 0x28125bac0050ef2 0x18d437c4a0586a6 0x1d346adc3631a2f) (w 0x12f42958a05176e 0x297438881c716ea 0x3bc38787410ee2 0x15c070800501ce))) (q (q (w 0x23d408c849d09c2 0x1dc452e8b749ac3 0x39c077870f0e82 0x138402b80e1000a) (w 0x2dd647a8119093a 0x2a8c5b584310a7d 0xac410e82010b86 0x28145db8ded0476)) (q (w 0x35845ba84bd0a56 0x1b1c08c877114ba 0x143d1871101c2 0x15c077870f0e82) (w 0x39c47a849d09c2 0x32c44a08009175e 0x324a29fc5f5050a 0x7341d082f305b2))))) (q (q (q (q (w 0x2e224a0c49d0982 0x281646388f50396 0x256c10f8afd133d 0x250450282f305b2) (w 0x138402b81190012 0x130421688c711ea 0x17e24adc49d097e 0x2edc111822118b6)) (q (w 0x1b446587d50566 0x240a88c811b1a 0x208446388f50232 0x264c07380ef01c2) (w 0x14fc03d87f512b6 0xa1665882850bea 0x38429fc50f02a9 0x1fa442f8b7b035a))) (q (q (w 0x4642fb8cb1001e 0x24b447245f591ea 0x24b419d45f78be2 0x1d0c3b188c90b86) (w 0xa1c5be874d0e2a 0xbd410f822305ae 0x15c0e5802b05e6 0x127426088f509c2)) (q (w 0x256e2fb8b970bf3 0x11443c485310a35 0x23cc4968bf30316 0x17dc440818b8d6a) (w 0x15c07780e70e22 0x6b429f4a058012 0x28140c588cd1002 0x38407780e70e22)))) (q (q (q (w 0x15c08c800912b6 0x17dc47a849d09c2 0x62e65882850bea 0x1fa2142c35510a9) (w 0x11443c24355930a 0x19d44cf86f305b6 0x1d0c46442db8ee2 0x14fe10f874d0492)) (q (w 0x1be42fac1890aed 0x17de47585c317aa 0x17d65d8844b0be9 0x23243a087470ebe) (w 0x14fc15882af0bee 0xce45a18533176e 0xb457a821f097a 0x243b68027005e))) (q (q (w 0x127427080570ee2 0x62c658800f11ea 0x1af418d86f6801f 0xb641788775005b) (w 0x13040e581c71926 0x12fc29a89410a66 0x324a29fc771093a 0x14fc17982d90bf2)) (q (w 0x17d44fd453f8ee2 0x2ec22fac7710a66 0x15c42fbc189084e 0x142fa84bd0ae6) (w 0x15c3b880090a7e 0x3c47a849d09c2 0x1d32007c18b1962 0x1e220c5c2b1055a)))))) (q (q (q (q (q (w 0xaaa29fc5390a62 0x178c2da42ab855e 0x156c43a45f98c2a 0xa1c03b821e8edb) (w 0x24388874d0556 0x1dd61998e248557 0x1fac43f876510ed 0x102445e476590ea)) (q (w 0x275c155821c917b 0x10b456142ab8012 0x1b42464c4bf0982 0x33f443b49418cea) (w 0xcc470c8b1a92b7 0x2fe2502c6151292 0x13c46d4a5d8ab6 0x21d2272c12709ca))) (q (q (w 0xc3a57ac6fb0dfa 0x88257ec1c1037e 0x7ec2e54b7580da 0x217c37d886896f7) (w 0x2e2609787b496fb 0x16c25cbc6910b61 0x188c0f74baf8bae 0x2ebe2c98bae9763)) (q (w 0x26ba12fc07b04bd 0x1ec40849af80f6 0x281e03d8a069023 0x27624f2c07b13c9) (w 0x1ec19e49d980f6 0xcfe03d833e867b 0x2b9a54fc07b153d 0x1ec4bc4ae780f6)))) (q (q (q (w 0x2b1e03d8ac692f3 0x5a589c07b1625 0x1ec182401780f6 0x2cd603d8b34860b) (w 0x2d724b5c07b12d5 0x1ec00e4b5d80f6 0x8603d8020803b 0x20da4a7c07b129d)) (q (w 0x1ec616483780f6 0x2fe603d8c8097e7 0x3002550c07b1541 0x1ec4134c0180f6) (w 0x305e03d8c16904f 0x24f249cc07b1271 0x1ec6be493d80f6 0x303e03d8c0e985b))) (q (q (w 0x3702519c07b1465 0x1ec6ec4c5b80f6 0x1ee03d82049903 0x2c7a007c215001d) (w 0xaa41be42058d4e 0x358600b87ee9927 0x35f6147828d1975 0x2ed22ccc6c90b31)) (q (w 0x30bc18246c98e2a 0x2a325dac34d0d46 0x375c3124dc186a6 0x1ed26ecc6ed088a) (w 0x843da4de58256 0x37666ec81829bd3 0x5c010801d0f7d 0x3c65887e69bdb))))) (q (q (q (q (w 0x37ce04983fe9bdf 0x12fa6fdc5e107f9 0x746b04e0781da 0x221270cc0211ac3) (w 0x843d248858736 0xd9449e4e1d802e 0x2cda70fc3870702 0x387c1a08b13127a)) (q (w 0x2cde02a8d708683 0xbba711c09d0089 0x746f44e258cea 0x3b442f4de9802e) (w 0x25457f4e2f8fea 0x163c2d24aff8a1e 0x1ffc07688689c63 0x218407687f69c67))) (q (q (w 0x27c05086249c6b 0x32d271bc1830dda 0x18042d44e398bd2 0x38f659581549c77) (w 0x52271fc50f18de 0x4bc4b04e4180de 0x3dc08187ce92c3 0xaec161825e9c87)) (q (w 0x33ce49b8cf29c8b 0x391e35381e31421 0x3c2724c1a70681 0x3c656c8c2b0452) (w 0x2ae2bb806d0155 0x275443c42298296 0x127448f85e10742 0x2542f4840093ab)))) (q (q (q (w 0x392e236839b0776 0x3842b981931afd 0x393647a8119120a 0x393e07e810f0f81) (w 0x19b2728c6b70a35 0x2322729c4910bd2 0x390c6bf4e558062 0xb9466e4e43833e)) (q (w 0x387600e8e1c9caf 0x393272cc36504bd 0xb7466e4e5b8a6a 0x337434c89f09cbb) (w 0x3c2730c5e11cbf 0x6b471f40f18a6a 0x261442980f1108e 0x384007883b1bde))) (q (q (w 0x22c04082e09c7f 0x4140cf8151163e 0x23d442981190d46 0xb860078def15b2) (w 0x31bc47a811918d9 0xb8442381ad0a1e 0x3c41d8def1c7e 0x2002170c00f107a)) (q (w 0x112c2074c6d86aa 0x15dc5068d9f05d6 0x38fe1c6813d01d6 0x38471f80f118d9) (w 0x3c624e84e111ea 0x90a71fc12118d9 0x277462d858f038a 0x1fe43fb86a317ee))))))))) (q (q (q (q (q (q (q (q (w 0x391c72e87e51002 0x23d408c81210696 0x100c04187ac98b7 0x22044ea89f301fa) (w 0xe6c0078c5b0fd6 0x13742b685111c7e 0x15c1dd838d096a 0x10b456c88f509c2)) (q (w 0x12fc296852b0982 0x3c6170849d01e2 0x3c456cc1210fd1 0x2fdc41c40f191ea) (w 0xcf44844c5b837a 0x1f9418688ef0406 0x23cc1af80e10242 0x31b271fc8f50232))) (q (q (w 0xb8471f80e11962 0x19f42df81729c7f 0xb435c831f0b32 0x37f20b9c6b50de6) (w 0x49416d867d0b7e 0x1bcc228838b00ae 0x14c4260849d09c2 0x1ad448288f50a72)) (q (w 0x1bfc72442db893a 0x16fe3f288010b33 0x3c41708cb10fea 0x3c65ad8e3f05b6) (w 0x3c60788cb10fd1 0x3c235cc3671cb1 0x8ac1be4cb1833e 0x4640a8834b05f6)))) (q (q (q (w 0x32c447988f506be 0x29e20a8c2e101e2 0x261416e8b3b1bca 0xbec0f081db1212) (w 0xd9c57689868457 0x544115834d150e 0x41417080f11962 0x396c4c9415181e2)) (q (w 0x3c406680f105c2 0x396c14240cd82a2 0x33ca115c13b10ea 0x8ac2b688f50232) (w 0x3c41708151019a 0x5460cf8854819b 0x33417080f11aba 0xd7c4b788628457))) (q (q (w 0x2fe44b08e6110d2 0x1fbc27083bb1012 0x23d408c810301ee 0x3c40a88855093a) (w 0x38416d886b05c2 0x3562066c0cd0456 0x143c6a340f18a1e 0x394075871a82a3)) (q (w 0xb6e31a86f48457 0x36e2170c58f109d 0x2a1e3578d73151e 0x1302576c26b05dd) (w 0x161a658c2e91c5e 0x2a822c3c6fb0906 0xd7c4b04aa18e02 0x1c0437d888099e7))))) (q (q (q (q (w 0x357631a86589a8f 0x39c07787110a7d 0x390a6dcc4c1097a 0x37960cf89611a5e) (w 0x69c19f8701158d 0x1f943fa87ff130e 0x1b4c30687651bca 0x1d4463483350242)) (q (w 0x1e143bf8173078e 0xd7c298853f0a6a 0xeec35a84170232 0x11446dc839b0526) (w 0x6e42708057125a 0x3bc6db4173893a 0x12fc6c2802d01ce 0x15c1498173120e))) (q (q (w 0x6e447a84e1125a 0x33424e86b511e6 0x70466e882882e7 0x1d962ef8e5e882f) (w 0x35fc38d85f51325 0x38407380ef00ae 0x23d408c84c109c2 0x4ec00480cd093a)) (q (w 0x1f942cc87ea9b6f 0x13046dcc0ed1002 0x36dc0b980cd093a 0x15c38d85f49bcb) (w 0x130427080e701de 0x33424e81b911ea 0x17d46f28cb08beb 0x17d6066849d1b6e)))) (q (q (q (w 0x21fc43c8a71123d 0x25457f8e610806 0xeec69781ad126e 0x127447a811909c2) (w 0x15b42fa839b001e 0x185434f8b96923f 0x1faa49bcc750bca 0x4844004a718242)) (q (w 0x27b46738a789963 0x1bfc2cc824f0382 0x14ac08c8a711962 0x247e48f817311ea) (w 0x29c66e881f70461 0x2fe24bfc97f1cc1 0x237c46e8cb1833e 0x339e20b8e6110f2))) (q (q (w 0x1f32674c6fd19d1 0x15dc20084950332 0x21d443f8e4b0bd2 0x34be04a83bb0736) (w 0x2fe401f80f70f69 0x11b42bb81931afe 0x17a411c8d770802 0x2a4a6bbc0950596)) (q (w 0x2edc37c825f04c2 0x25841af836506ce 0x35fc08180f70f72 0x268c1298d77033e) (w 0x2fe44654253812a 0x94c29688cd033e 0xef404a89a31a5e 0x10b41c5839b19ce)))))) (q (q (q (q (q (w 0x1efa129c1190776 0x40c07b86f919e6 0x67c6fe8d7f08a2 0x398443c88c50a5a) (w 0x15c12981d90776 0x127447a811909c2 0x17d4216838b02e6 0x4843fa4253923e)) (q (w 0x66c04987cc92c3 0x21fc4ea8229115e 0xe6c26e84b50fd6 0x138402b83bb0716) (w 0x2d9a114c8f5093a 0x2fe430a8d110326 0x1f943ff8d750bd2 0x8a429581211002))) (q (q (w 0x13841dd89610a5a 0x14440b988f5093a 0x94c48f84b509ba 0x3c2fa84bb085a) (w 0xdf458987028453 0xd7c1548987070a 0x15dc37c865b0326 0x37f420b844b08a2)) (q (w 0x8a43268b5b03b2 0x10b41c589610a5a 0x127427080570232 0x17d448f825311ea) (w 0x3844c98d7e8453 0x23d44828e4d0232 0x76423d42538452 0x66422584271b2a)))) (q (q (q (w 0x36e43fa85730ae2 0x15c00287830f2e 0x241408c84bd09c2 0x381c004817311ea) (w 0x94c24e80cd0452 0x2afc07b87a482e7 0x20f40d680f102aa 0x23d408c8def0a1e)) (q (w 0x75a114c00f02e6 0x324a129c2f104d2 0x105e37c865b06be 0x7646fe844b08a2) (w 0x67c1a98bf910a2 0x14cc2968853107a 0x37bc402883f0a6a 0x23d427080570232))) (q (q (w 0x5cc24e8229108e 0x142fb447b801e 0x12f425f85730ae2 0x334114884708f6) (w 0x12742708057107e 0x3e007817311ea 0xe0a066cbab11cd 0x1dc4007417397e6)) (q (w 0x2a7c15c833e801f 0x2a3c2e742299c3e 0xc341518a8e88f7 0x8247308cdd1baa) (w 0x121c1d583fe8a23 0x288453c83688beb 0x9b436445f785ba 0xcf2473c293115f))))) (q (q (q (q (w 0x2ae4187490598ba 0x241616e8904923f 0x28a24b0c0250e2d 0x190c33549a383be) (w 0x28a637d8c7493ab 0x16ca552c62d1549 0x97a5adc6150bca 0x17a44af4bab8c46)) (q (w 0x30a4afc09515fe 0x15ac2c0406380c6 0x1b9420884150872 0x29046ae40c394e6) (w 0x34be131865899cf 0xbec16f81db04bd 0x181c12e4d7785fe 0x15242ac802084bb))) (q (q (w 0x36de3388d369aff 0x2f4a6dcc35310a9 0x2f4e32e8659089a 0x20326eac1a70451) (w 0xea42da4de598b6 0x35fc6b04def8c2e 0x155c70c4d618a92 0x11641ee45578a8e)) (q (w 0x16d2703c403080e 0x38fe2f381e50762 0x16da721c03116a1 0xe52724c67f0d16) (w 0x11941ff4a8b9516 0x14e4298894c88cb 0x16762ce84c09c97 0x15e25afc33116bd)))) (q (q (q (w 0x19ba726c19b08ee 0x15646bd4e598912 0x32d66888cb49cb7 0x8c2688c1d11299) (w 0x372a72fc1bd037e 0x1302730c3c1077a 0x398e17988c90062 0x2d465a88e5505e9)) (q (w 0x18841d48b970dc9 0x9a453d4b978d3e 0xdfa732c31b1cab 0x399e165861d0d72) (w 0x2d6e0de8b5b1069 0x25aa734c533097d 0x27e214bc381052e 0x2a7a735c6eb0bfe))) (q (q (w 0x4640ec4297852e 0x1a544f641d989c6 0x39b6553862493db 0x9ca504c19b1411) (w 0xcc417a4e6f8336 0xc3c389837a9ce3 0xbd44cb884086f7 0x39ce16c8a22932f)) (q (w 0x260273ac4810801 0x9dc0f74e778c7e 0x39ee31f866c9cf3 0x348a73ec3531595) (w 0xe041c386b904ea 0xe1c69886b89cff 0x2b8411e4d318702 0x34c41a88b130d72))))))) (q (q (q (q (q (q (w 0x36da570c5d90b26 0x1be437b86350c66 0x2ec42db4d31976e 0x26ca5d8c69f0b62) (w 0x7b42db4db7812a 0x11fc3374e818762 0x1afc5f983a91466 0x35a2519c5b30b62)) (q (w 0x24f411b4e8385c6 0x1a445194995932a 0x185434f8ad50fc6 0x25403d89949467) (w 0x11ee23d85d080f7 0x35a256ac0d11021 0xb7410489dd0d72 0x28ce2f18a329d0b))) (q (q (w 0x17ca4eec9dd0d71 0xb644644e878922 0x80c53848c98372 0x3a263f18bf294e3) (w 0x278a73bc3cb1ced 0x11fc73d49e38752 0x3a2e30e825e9cf7 0x1a4436086410dd6)) (q (w 0x18fc6694e8d8dd2 0x1afc2a786ec99a7 0x1b04320825e9d1f 0x175c64d4e918d22) (w 0x2eae3608baa9937 0x3a4e31085630dc9 0x198e37286910cc5 0x80274ac0710291)))) (q (q (q (w 0x10e45394e979c2a 0x1ba45d586ea9d33 0x3a643724bab93ca 0x3a6e2ad8baa9d33) (w 0x111a318c62f0c61 0xea42b1848b0142 0x71c1774e9d8c42 0x28960818a249d3f)) (q (w 0x34ea6b3c1071acd 0xb7456e4d3b8a06 0x297e2808a5e95bb 0x33626cec2dd1b39) (w 0x178c6f74cd989fa 0x39de2ee8e769bdf 0x115a3d7c42d0f5d 0x1bec52e44578df6))) (q (q (w 0x2d6e0e18b5a94bb 0x3a1a740c6a71d01 0x1abc3204e878df6 0x334e2ee8cd28c83) (w 0x1d2a749c69f1d25 0x128c6c5474b84ce 0x2b0e1c58ac29d43 0x352a03bc00900ed)) (q (w 0x69c5504d4b871a 0x1ee2f0807a9543 0x2eaa6bbcc2f1aed 0x1a7c74d4bab8d3e) (w 0x2fae3548bea9d37 0x37f24efc38b13bd 0x17bc12e4dfd871a 0x386e2f78e1a84bb))))) (q (q (q (q (w 0x399a730c38d1cc1 0x17c43184e678dfa 0x255e74389568c63 0x34da124c38d0491) (w 0x1a7c5ad4d378b36 0xd642ad888c96b7 0x1bac3608e8a9d0f 0x27964f28e8b8dd2)) (q (w 0x3a8e23f86430cd9 0x1992752c3cd0801 0x151c0614d6d9ada 0x2042024ea78d7e) (w 0x18cc3168d4a9d53 0x3ab613686589d57 0x3abe243847d002d 0xffa758c1cb05e5))) (q (q (w 0x2db20dbc15b036e 0x2140a94b6d86b2 0x1a2c34c83109d67 0x3ade1e983949d6b) (w 0x1a643158bef062d 0xeec08c85d11302 0x2fbe35784e109c6 0x1ba2727ce4f1309)) (q (w 0x1ffa75cc6910d06 0x2f542bb4ebb812a 0x3afe16b874a9d7b 0xbca4cbc1cd132d) (w 0x14542704ec185b2 0x3b0e3c087851b2a 0x802762c12309c5 0x1afc3724ec7809a)))) (q (q (q (w 0x2ec401f8c729d93 0x17641d689cf0a12 0x12b44b94ecb8b26 0x15846724ecd81fe) (w 0x2ec401f8b0299cb 0x15842ec83ad139e 0xfc2694ecf8b26 0xe0c15e896a9da3)) (q (w 0x108a769c36712d7 0x17747468cd30c36 0x1afc3758eb90d5e 0x1c6c5b24e8d8dd2) (w 0x352c270838f0946 0x3b563b8857708de 0x1ea276bc4a309c1 0x7c00a801b0ac2))) (q (q (w 0x279415f83829db3 0x65c5164edb86a6 0x7040df83129dbb 0x3b8612385769dbf) (w 0x352a771c2d5062d 0x83c7714ee588a2 0xd4458982f10d72 0x97a771c6af0662)) (q (w 0x1fdc18b8623041e 0x17fc37b884106be 0x1bac34a86b30d82 0x1abc3f287e70dd2) (w 0x17fc32789349dcf 0xb642728ed49dd3 0x2ec417980250cf6 0x164c1d685d913a2)))))) (q (q (q (q (q (w 0x1ffc77488410fee 0x15dc2958ee70dfa 0x3b8c3f886a10ae6 0x3c2de87e70fd6) (w 0x3b9a4e8c7e90fca 0x1f9477186a10ac2 0x1fc25d8c00f0fe2 0x1c52773c00f0ac2)) (q (w 0x267c49a87630526 0x17fc302802d0676 0x73442082f505e6 0x3b3c3fb47638d8e) (w 0x1a843fd87e70ec6 0x464771800f0fe2 0x3b9c0c987e90fca 0x27445d886fd0ffe))) (q (q (w 0x3b743f587e90232 0x18ac2ec85cc93a3 0x7343fb85930686 0x139c19383bb05e6) (w 0x1fa43f386af13a2 0x142459c49d19dba 0x2ec600788709673 0x3b2c43b81cd0495)) (q (w 0x4844e88bb110ea 0x26ba125c83d10aa 0x196431585cd07c2 0x16cc2db85ff1222) (w 0x22a434f85930bb2 0x124c0e281cd0436 0x1d419387d105e6 0x28b40c98121028e)))) (q (q (q (w 0x216c42188a70dfe 0x26be357800f0d8e 0x2ec62c985d9139d 0xbcc0e281cd1186) (w 0x211c42f8121064e 0x3b8e4e8824b135e 0x73459c8ecb0fad 0x51c03a832705e6)) (q (w 0x3b9e37f85530242 0x51c03a8b390f95 0x1bfc2a98ee70242 0x23e41af896a9dcf) (w 0x6543e484e306a6 0x3b9c4028121028a 0x28fc37f85530d42 0x92c4e889af1dc6))) (q (q (w 0x38324d7c7eb0497 0x97c6bd820f0c8a 0x1fdc31186210d72 0x1a5436086bf1082) (w 0x32cc75c86e90bfe 0x1a8437f87e70fd2 0x1fc43fa85530fca 0x92c4d78353001e)) (q (w 0x399c337424b93a2 0x79452146458596 0x16ec51849af8b26 0x1bcc1af862b1302) (w 0x1abc5f7867311f2 0xe641ca89f093a3 0xbd40e8889093e3 0x28fe01585a49463))))) (q (q (q (q (w 0x2fbe10485e113a1 0x35a2771c2d705e1 0x18ac1af85d50d32 0x139c1a188f90776) (w 0x1382773c6af09c6 0x1be447c862b156a 0xc34189835f0d32 0x92a775c119156b)) (q (w 0x3fc3f7424b97de 0x34762848d1c9ddb 0x1a543598c151c19 0x2de63598b790d22) (w 0x165c706c50909b5 0x1a4c3c34eef81c2 0x21da779c5531de3 0x92c0708eef1a3a))) (q (q (w 0x14245884eef8aa6 0xeec6404ef58d26 0x4846a284e70c56 0x3bd4374835b068e) (w 0x3bbc2ef85530d42 0xd1e43a824b01c2 0x33421adc1cd1145 0x46477348a3834a)) (q (w 0x3832668c20f1903 0x841c94e0d81c2 0xedc1d98423003a 0x38367658e0c8767) (w 0x3b9c765c20f13c9 0x154c3508121101a 0xd1c43a824b1c1a 0x27421a3c00f10e2)))) (q (q (q (w 0x37f2706c5df0412 0x5246cf8451009e 0x65c4878ea11a8a 0x3bbe3b885bd0242) (w 0x3b9a765c1bf1d95 0x3bbc1a34ef58242 0x352c531899c868f 0x126c2de80470422)) (q (w 0x2c4425687ac94c7 0x298a777c0e10a12 0x12ac777801d0892 0x134c58883a7075e) (w 0x38c07480e10a12 0xd1c12587090ab6 0xd1c57a800f10e2 0x11440278d4a868f))) (q (q (w 0x3a409f84e70686 0x3b5c6d44a6381c6 0x36a63c187a31b2a 0x16f45318121146d) (w 0x3bd21a3c24b068e 0x2de43744eef8412 0x3b2e1a985611d96 0x3b5277ac3e10b99)) (q (w 0x38c0748123027a 0x18ac1f98ef49dab 0x1acc26c89730de6 0x158475c86e90d26) (w 0x1a8407086af06a6 0x2a3277ac24b068e 0x119c2e68cd30bb2 0x149c2228d5f08c2)))))))) (q (q (q (q (q (q (w 0x33475c81810306 0xd4c2ad81a71a46 0x298c76a8a369def 0x13842728ee49df3) (w 0x168c33886770de6 0x1b1c2ff8911039a 0x14ac5e04911801e 0x22c44888d751dcb)) (q (w 0x229c77788431df2 0x3c77a86af1dee 0x38c07480e10b7a 0x25aa488c3470496) (w 0x60c6eb88fd0d72 0x293446148fd86a6 0x3aac1d6807100b2 0x138c273849b09b2))) (q (q (w 0x3bbc42381211a8a 0x229c46586a10ac2 0x38c07480e1001e 0x244437e86ff0496) (w 0x309c3764a4d868e 0x25cc5b18a8507e6 0xeec315819309b2 0x139c1a181490936)) (q (w 0x16f476a8a6309c6 0x309e2b086a101c2 0xbac2b98da90aed 0x298c51b8123027a) (w 0x1b1c3578c27113a 0x1bf407485bd001e 0x3be44584a3786a6 0x16f40078a4d146e)))) (q (q (q (w 0xd1c48886fd0496 0x24460918e94868f 0xd0c22884a317a9 0x28de2738a0909c6) (w 0x217a526c34710a9 0x23f46d04a63832e 0x1bfc0d38d230dd2 0x298c47ec56106a6)) (q (w 0x3c42d88091296 0x2de61078b7894c7 0x27c5428e37181e 0x303e0d181831d9e) (w 0x217c53189fd0f96 0xd4c2b08eef11fa 0x216c12580e110d2 0xd1c007894b1012))) (q (q (w 0x38447e4a63949a 0x298c37e8eca984f 0xd1c42d894b149a 0x157470c4347801e) (w 0x128c271494b8a96 0x38447e87ea949b 0x1fc435087e50496 0xd1c3fa8347001e)) (q (w 0x7345d887f691fb 0xd4c6074a63838a 0x1f9412580e10ac2 0x3c1a387f10d42) (w 0x2fbc66387c30fd6 0x23f647e83470ffe 0x152c2ae8e7b1af5 0x2c4c10e8e8d0552))))) (q (q (q (q (w 0x177435087e50dfa 0x1fac3f487e714c6 0x17744e881f9041e 0xd1c00787f11c1a) (w 0x303e08388fd91fa 0x1aa6d0c12b1cad 0x2c4c401446b88d6 0x6b437f8b011dbe)) (q (w 0x11ac2ea4da98f5a 0x2041d3801d07b2 0x36a21ecc6af0422 0x1abc35083d91bc2) (w 0x12b434b8c730aa6 0x36cc2858b110956 0x142c6078b110936 0x1abc55a43d991fa))) (q (q (w 0x3ec08587ce88d7 0x88415987d4956b 0x5540ab81a900da 0x8444238ab51236) (w 0x232c23581f90412 0x126c48d890a88d7 0x4ac55a87cf09c6 0x21d42358119025e)) (q (w 0x1a8447e800f07b2 0x11ae198888887b3 0x250e37d85531285 0x303e47e83d90342) (w 0x1b9446185ff06b5 0x38459e4da998ea 0x1a844cb88891c1b 0x222453382f49caf)))) (q (q (q (w 0x302e3a98c0a94cf 0x204273dc6b91021 0xdb41a88b1319a2 0x23f4658887499a3) (w 0x303e1ec8c0f1042 0x3c37f88191cfd 0x20641a04e7f8662 0x56a746c6ff001e)) (q (w 0x88c070806d1236 0x2b844544ecb85ea 0x24e45878ecb039a 0x39fc45386ff1032) (w 0x23f44538e8d1086 0x21c45fc800f10b6 0x6840078c0f1032 0x3c60788a711fa))) (q (q (w 0x41c2b08a8c95c3 0x39fe07d84d4961f 0x31fe589836d18fd 0x2c4c371837513a9) (w 0x19bc30e86b88dc7 0x1a3c64449d586fe 0x354467a4c898d1a 0x1a8430a83ad0bc6)) (q (w 0xbd416c8bda9aa3 0x152c25584d09d1b 0x3ec3dc4ecb8d42 0x3b7e0e68bec9d9f) (w 0xc3a777c095137d 0x135c77ac68d0d36 0x3be633b84e09def 0x2b3a706ce0d13f1)))))) (q (q (q (q (q (w 0xbf2567c49b0cee 0xd4c65e4efb83b6 0x19ec2704cbd8d42 0x3bfe1438bce9dfb) (w 0x31d449b86bf0765 0x3c0635f8c32926f 0x36a2781c1ad1285 0x36a63508e570d26)) (q (w 0x1364782c39b13f1 0x1bac783c6930bfe 0x3846d483310dd2 0x3b6a6d4c6a1132e) (w 0x31c24f2c9e506ce 0x2ccc34986790486 0x7342a986a11cae 0x32cc78386e88487))) (q (q (w 0x265c07082430662 0x1342121c5530d42 0x3845024c718d26 0x136276dc6a109b2) (w 0x28f2710c5b91c42 0x14246d78b110326 0x2cf450e4f078aa6 0x2564349834d0d42)) (q (w 0x31cc0218cf6943b 0x43428582dd1536 0x3a2e5898e8a967b 0xd4c784ce671ae9) (w 0x117c3714f0b9042 0x80c35c8455054e 0x190c12682cb0682 0x20842ae854b1b92)))) (q (q (q (w 0x17a423f89d488bf 0x117c58988210596 0x15742a58dc91042 0x152c2ae8dc888bf) (w 0x97a371c9370c87 0x1b044d18e451a7e 0x268e2f286150d22 0x93416585e914e1)) (q (w 0x3ec4af839493ab 0x15ac0fb84ab09aa 0x257e2848aff1bc2 0x2e8a4d1c9a3126d) (w 0xe4c2684ba38a1a 0x3ec3cc8423003a 0x162c75386930216 0x142c0d680c309b6))) (q (q (w 0x29ca061c5530d42 0x69c6e047999e02 0x34fe46a899701c2 0x214469f8a7f10d1) (w 0x6b40064d3f8aa6 0x3bc43744dc18a16 0x3a9e1a985530d42 0x16026e5c4a31b95)) (q (w 0x37040614ef188fa 0x18946594f018aa6 0x29cc34a834d1df6 0xe5a34ac6a10aa6) (w 0x3a4c00e8cb38846 0x34047668a510d26 0x2fe21d9c5530766 0x15846d44e938352))))) (q (q (q (q (w 0x29fc41d4da9908e 0x28745a98bb49df7 0x29fc42f4a1d821a 0x54c2568c8696a7) (w 0x39fc3d24f0d89aa 0x2cac6688c7f1532 0x14345fc8de106fe 0x1a847458367057e)) (q (w 0x36c254cc83d100a 0x2fb43798bb71d42 0x339465e85ff0d66 0x2a6447e87e71096) (w 0x20fc6cf85730a56 0x2fe254cc83d1076 0x201454c8c7f8326 0x39aa54cca7f107a))) (q (q (w 0x367c2b98bdb0a56 0x2f6c2354cd1801e 0x138c27280c719a2 0x14ac4cb80e1159e) (w 0x1a840078d9f0ae6 0x378478640c7839a 0x1a844f2446b8a1a 0x14340aa49e58326)) (q (w 0x46409e89e50fca 0x265c0708acf09c6 0x15840c981cd0d42 0x378442c49e5818e) (w 0x1fac2b0810708d6 0x20340c986a1032e 0x4f423587ea99a3 0x38456784e30232)))) (q (q (w 0x64c0e686a1132e 0x31c4f28561101a 0x279653f8854818f 0x39ae50e88091961) (w 0x1fa451bc121146d 0xd344464e7f8ee2 0x33543268e6b1cfe 0x15cc29585771b3e)) (q (w 0x28744048c7e9cd7 0x31b408987e8943b 0x39ac3638197143a 0x2a6a50eca99018e) (w 0x28744f24a9b9bc2 0x33f2063ca99018e 0x50ec64d033e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(6,9445746396616225054880),(7,712789),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(22,499771),(42,56631425687559),(49,62870636594533626085965959),(59,885524789128048197636),(60,15089616805076205092868),(61,8523265059048020844697),(76,8412530502476195242009),(77,118761685926023),(85,7969885260327395000329),(96,7674638250120938897544),(97,42540427909027167736238370999454146713),(99,5192923329040899337387701003100247),(102,1139534415682609300),(109,968366839355875478),(120,123705796796551),(122,609134207218054320003948789910),(168,8301755493232384573575),(185,633898145016045481903791554720),(191,8117549265121833009292),(197,14610330271413866733609),(217,9076770979996205965465),(218,972894630453649558),(219,564567459035597411043312345224),(220,5704802357),(221,125908847091925),(234,88255311515560969450618884),(235,10773348923201055662084),(236,62129319895122),(245,8707908163811694452869),(247,810742502202318980),(248,563003284902903825),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(255,1324083581899038726),(256,1324114368627269638),(258,1031430429688086681),(262,125908376821907),(265,1035923583082487942),(267,4058747620857078947877),(274,8301994206003068993669),(276,1153027618821652640),(277,15089819494548301324294),(278,127008962699433),(286,1071984270167023791),(287,1026940575633997924),(289,633901773564549396592580796457),(291,436896998047211552),(292,17614360255194815450199064448174727207),(293,9335092931777203462164),(297,722987208043732520057752944644),(300,67627347927078),(302,309519165997544756919495245870),(303,102266259734690),(311,46731391868947),(313,184665178586120209),(322,105561438191640),(330,7969961801733610061959),(331,633901773675207332047424340128),(333,131957436039345),(334,135252078354582),(341,17614360175953655691944139750933315588),(361,8855301951524280041616),(365,67077793103919),(368,463926292661289037),(373,15089828501747556081668),(379,127006345052247),(380,1139529467276443669),(381,103366241058964),(386,633901773084789917900367741088),(388,9039940542793661087897),(389,1643872141999194156),(390,12752044182),(394,12148121733),(398,959382181498790021),(403,5838888982),(411,119988322751631005075972102),(412,53332421550148),(414,869298644079460514),(415,106115557081250),(416,9445872482559229968544),(417,7382687766),(419,9335092931777203462169),(423,8188207151),(426,1139494278540984344),(429,486444289120182313),(436,9076897068139441995924),(437,139103590605013),(443,68726724976693),(445,633899657538392573543294845096),(452,80273342496835),(456,68725986992188),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459212463857246212),(466,1459221259950268420),(473,633901773121827541580049457358),(476,1026937276964839556),(481,1468229559387799623),(482,1468220762757849094),(483,1468229558850871302),(491,8302007728900203028615),(492,76473413568229299876266071),(494,1035945575865442438),(499,17614238568165740802326436309092384812),(503,13745371881480),(504,9003096605238199337156),(506,887297097791094932),(519,15053020595190753755202),(521,923326993851793540),(523,7121289977150347001936),(524,932334193106534532),(526,9335115478367811158180),(527,986377388634980484),(528,119989023840511190087385094),(529,119860593524899),(538,1135039063399309484),(541,1153060606586691772),(551,53331615809551),(553,495443793135919174),(554,9445818439365111021737),(555,9335137996365679403184),(559,5192923329040751799488653531881568),(562,7969930302377627345032),(565,604181237950387025266483576980),(570,56631426015279),(573,74357793388417197140197542),(578,77379554490087314904318097),(595,67076719501344),(613,127008022667411),(617,990910679573102740),(621,633901773527669425848832401556),(626,391858250309730311),(633,999917878962077846),(636,123709488226454),(648,131956898865302),(651,32040297616812779986280454),(656,138555311235258),(671,119688268305299409180672066),(683,9335065932723052249140),(707,76473450434700800018735264),(712,139104395829441),(714,15436906723),(716,1139534413736255650),(717,7181475876),(718,3726688205987186515988),(723,990910129817288885),(726,75318694191124),(727,125908511531156),(730,1062977070777794724),(733,1071984270166614182),(735,8301904120816314843160),(745,1071984270166909094),(758,1107989972004528167),(761,9445872508951535943856),(762,8302007723402040770693),(763,1108019660899664020),(764,1139543212245418148),(765,391835709247488007),(766,1012666085185398941849200246788),(772,2150175604047250129907966034575385),(775,33853944789819434383802372),(776,13429788193594314162220),(777,13429788191944442740780),(786,1080994217999302828),(787,1135039063399170220),(788,1135037413527748780),(792,279808000370424893023302664236),(798,13503521126143398363182),(800,1085495069049110703),(801,9335061429123894853728),(802,5192923329041046888836042277068962),(803,131957436235982),(804,131957436039342),(805,131407076245678),(810,20771378196846996932004104412875571244),(817,42540427918933106160482617329886527656),(842,42540427909027167736233862451151937705),(860,106115691282594),(865,74357940935341590908985522),(866,138555311210682),(868,3910984495093021786156),(869,4612240016713468903485),(875,68726725247036),(876,563000534513369133),(881,5192923329040936280440190381924448),(885,1153060608667254972),(887,382838957232504857),(901,1751936540138848260),(902,53327991832584),(903,1769950938648330244),(904,1787965337157812228),(905,1153027620096827559),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,4612194980717128228932),(911,68726725238869),(912,563017030409093165),(913,68726255132717),(914,88520819679252),(915,2150175606465360032561454028734468),(916,3252501),(917,1958013),(918,633901773896568258178059108436),(921,3318043),(922,3350811),(924,3252517),(926,3350821),(927,9335183004320849477782),(929,3252519),(931,3350823),(932,1769972931565568044),(933,37480832969660160073408558),(934,1783483730447679532),(935,441403896880578610),(936,1819512527466643500),(937,1842030525603495980),(940,454889953395154949),(941,1769946542883889170),(942,14352044320389790793794),(943,14499618272979467206722),(944,14794766178158820032578),(945,42041784819391696456697147685259780116),(946,1085494517078237334),(949,3350845),(950,139103053545568),(952,107),(953,3252549),(954,68723436593188),(955,3318085),(957,8412706195644597207193),(959,3252551),(960,3318087),(962,14942340130748496445506),(963,1031448024491663570),(964,14610298737421724516418),(965,563009333827764284),(966,9076843046387410583687),(967,3318109),(972,5192923329948036491539030673555568),(975,968361891083763860),(976,80273342496875),(978,756685010740740136),(979,1026900988382969956),(980,954843394345042004),(982,105562915258500),(983,418872699906048006),(984,1643868844672458756),(986,1134987379439861884),(987,348491185207636623302928506920387826942102),(988,1080944183911415920),(990,963850593599782998),(991,1035908187637710950),(992,684627416702812184),(994,1013430876867518624),(995,1747442840008957956),(999,1008886589873487968),(1006,62129655373895),(1009,9445872508951535780027),(1014,1085493419378417797),(1015,810728206269186100),(1022,7584145446),(1025,77380587606836832525320352),(1027,118209446748295),(1029,990898033041555609),(1031,508967788103868508),(1032,127006345101462),(1034,37783101318059662709923844),(1035,1085493418707820751),(1037,9335065928322052685958),(1039,68726255427661),(1041,972895730300928153),(1043,1031448024155627655),(1045,8560081978854747472005),(1046,1040456870329131143),(1048,69521204589670400624230553),(1049,307042076661112988414421516332),(1051,959366238379032738),(1056,486444288650321940),(1063,454917444139106381),(1068,105563385159812),(1075,8389255239),(1079,9003042556542897651821),(1086,68725315878991),(1090,604183958513105492052281958460),(1092,454900949786730537),(1094,77380587534779238151790760),(1096,2150098844208105591415719610859524),(1098,2150098844208105591415721020260358),(1099,1157557060663517373),(1100,869299194305052817),(1101,8892362091552226476165),(1103,887298197302730884),(1105,9335137992517187502225),(1111,4021867623168180912174),(1118,1567320846489067599),(1124,247613700556247612757293187076),(1129,123709890871488),(1133,319778115947659271),(1137,869299194305052825),(1139,33551713361930227492012084),(1141,56630687973455),(1142,1139548160517644476),(1143,135252682383510),(1144,103366241099909),(1145,1024062),(1146,5839167510),(1147,563009333223923780),(1148,679998),(1149,8523332619641111781512),(1150,1139537711398584407),(1151,1103494072113733764),(1152,130857387729111),(1153,68725986926624),(1154,9076667382909178814626),(1155,8389361724),(1156,135802303979668),(1157,9002984002601855647877),(1158,68727060865116),(1159,5839044633),(1160,391835709717291015),(1161,60480052568134),(1162,977380085454241844),(1163,8302025742199402438809),(1164,2271904730338006202848682145497134),(1165,119307280056404),(1166,119307280056406),(1167,135251876954237),(1168,119309897769044),(1169,9003074083391570215081),(1170,8338612924540942352408),(1171,1017919075747807272),(1172,9076843046387410722982),(1173,1040450275608510614),(1174,1024110),(1175,901203),(1176,968383332164452484),(1177,9003024536647971258573),(1178,9335151509363249086574),(1179,633901773564567414846898421929),(1180,1139534413736198289),(1181,815239503753166984),(1182,869296994543542434),(1183,990910679573176468),(1184,68726725247027),(1185,9335137992516583030937),(1186,636377653753832155586510954692),(1187,7969930302377627287687),(1188,9445872508951536042172),(1189,9335047913926496256052),(1190,262470492037476332793191841836),(1191,633901773896662832675353378978),(1192,134153036538003),(1193,1098995419684708499),(1194,135251876823103),(1195,626470506219336878835851903152),(1196,9445872513898734166197),(1197,1139536060788637796),(1198,55531042119757),(1199,182604492959478580309968307056614553914589442865381529),(1200,1824030971037630470),(1201,4612176961917619044372),(1202,1044962122311188646),(1203,1153060609606779061),(1204,13355376722),(1205,42540427918928269018182463084981125265),(1206,84122639433780),(1207,7584145470),(1208,68726255394893),(1209,1139529467276443796),(1210,134153036538004),(1211,1044953874564694152),(1212,105015844151461),(1213,1153060609002676412),(1214,508963389318750249),(1215,1040424433527996548),(1216,1071984270166769830),(1217,1071984270166769833),(1218,16980025492),(1219,104465350074518),(1220,16980287669),(1221,9297843613625530097688),(1222,810736453881167924),(1223,954851641957023828),(1224,9076770979995400429718),(1225,10805780576),(1226,8560158547195238596744),(1227,77380587498685011130130452),(1228,9076770979995400183955),(1229,745534),(1230,14161330326),(1231,507955),(1232,9335052421375286984858),(1233,5192923332063693573856379245240482),(1234,46733808001044),(1235,9445872500154570506400),(1236,7969961822625404731524),(1237,62129319837744),(1238,131407076188334),(1239,8560329707623531487365),(1240,1126021967399051411),(1241,8560158544446727987336),(1242,77380587593332631719485609),(1243,5838979094),(1244,972883634532065416),(1245,118209446723734),(1246,14429741206),(1247,1085473624411127944),(1248,1153060605781213337),(1249,118761551667348),(1250,7932820611758193541265),(1251,574469467454236214166309511188),(1252,8389492796),(1253,15905824828),(1254,972865490711019653),(1255,1044961022799683748),(1256,127558852329559),(1257,45633759518740),(1258,8892357570357997461673),(1259,2150190453584585897409895756611588),(1260,623995533130310267332200071364),(1261,76171182140357687318487176),(1262,9334921801040624165026),(1263,32040223973969267557703684),(1264,127008023158934),(1265,9335151507164830122189),(1266,1153060607123521588),(1267,463926291520200745),(1268,16980025491),(1269,2056254),(1270,2056342),(1271,454892702644117542),(1272,70126220694607953212260484),(1273,16980025477),(1274,8389492828),(1275,76473634987712128990462130),(1276,486444289657053225),(1277,123314344747336099095494722),(1278,62128916791313),(1279,67626139820052),(1280,50583239548948),(1281,414377898519330836),(1282,633901773564567414845756317716),(1283,633901471333153050184327233708),(1284,436871705521209361),(1285,74357940935341591244529842),(1286,53332421550112),(1287,563017029805252677),(1288,134153036538020),(1289,77379554481080115716956305),(1290,1099004215777730733),(1291,563009333223923732),(1292,108312969494662),(1293,563000536661000252),(1294,9335137994164508237924),(1295,382843355278901268),(1296,1098977826827509908),(1297,382835108740366361),(1298,8117414157133347430533),(1299,6510215193),(1300,9335178533710396661980),(1301,108307600261140),(1302,47830903496724),(1303,534850247008244319655849689222),(1304,2150185501824502583400235148558340),(1305,77380587593330981445533858),(1306,121509256011858),(1307,2271892348216976812057309395361817),(1308,238713322789208069),(1309,1126004373065261210),(1310,81915763957782),(1311,454917440850173957),(1312,8187682863),(1313,8560320698775009263749),(1314,1777731),(1315,563017031214735452),(1316,238708374114467845),(1317,8117436690524311527564),(1318,6107619350),(1319,68725651243059),(1320,1031445275444158597),(1321,9224480056518695886995),(1322,127006479278120),(1323,8560104498502420471974),(1324,936832844864536709),(1325,1013427027099984005),(1326,139104395993241),(1327,122060220833945),(1328,563017031214342189),(1329,69823325080296518278488088),(1330,67625669918740),(1331,544758907138594382882588139556),(1332,68010194893611054185111712),(1333,8560262142083107954821),(1334,9002984003701568995476),(1335,59380406312996),(1336,70126110063690805383889065),(1337,633901773896676373164203933900),(1338,8188207207),(1339,569521335144996176270544142472),(1340,1107991623152009366),(1341,4575269945379467411500),(1342,9076811514592278274246),(1343,140754468642997),(1344,118761685827731),(1345,563009333827960868),(1346,72544293960510362747142292),(1347,1080990919531282601),(1348,9003038032051945513128),(1349,9076694398458353827972),(1350,633901773527669423098173849748),(1351,131957435981998),(1352,8117414164280978440340),(1353,33551491928950896100589612),(1354,8560329687829369200776),(1355,7859069664260307075112),(1357,8412706206639713484953),(1358,7584145475),(1359,1153027619291414688),(1360,132506252222626),(1361,62129655570480),(1362,67627549253702),(1363,9445872500154570481824),(1364,14429741209),(1365,77380144799408473029337248),(1366,9445746394416664912032),(1367,9445746396066469306528),(1368,118757994471557),(1369,563017031214735420),(1370,8265100695865148883040),(1371,454892702778163205),(1372,1564797),(1373,463893304023654407),(1374,811070),(1375,972865490711134341),(1376,972894630654935133),(1377,3689691126247949647876),(1378,1040424433796546693),(1379,9445818439364976591008),(1380,127006345150639),(1381,9445872513900345041084),(1382,9335178535359395406012),(1383,73752592523232903128834084),(1384,77380587521266241387331744),(1385,103366240837765),(1386,1040435979071168659),(1387,1080990368634101844),(1388,810731501649297431),(1389,9076843046387410083975),(1390,117110136447109),(1391,8781690634858913120422),(1392,1139537711398125655),(1393,75566940623003356736667826),(1394,8302021240249378193558),(1395,9445818439364506828960),(1396,1139543209829335193),(1397,127005539614855),(1398,490925348289396781),(1399,9261364533069014925476),(1400,1031423832416747653),(1401,135255970693295),(1402,141304224686176),(1403,60480052568102),(1404,127006345175190),(1405,8560329700476370092167),(1406,16510337187),(1407,1085491218543354009),(1408,1153027619224289430),(1409,8117414159882596286597),(1410,56631627399206),(1411,563012082607071317),(1412,106114617516182),(1413,9335151500565007941741),(1414,8855121781692070961176),(1415,633901773527669419249883152537),(1416,9335065929974743187604),(1417,1139516821281816738),(1418,9076870068535266418886),(1419,1080969473349263401),(1420,55531578957860),(1421,77380587570812985120686244),(1422,125355601207437),(1423,1098984424098644121),(1424,1080990366486618164),(1425,70125667260755597067354244),(1426,454892702778335252),(1427,7785287196512965771396),(1428,7859263343234412232836),(1429,756688860172288040),(1430,810732055700734004),(1431,549493036447842323),(1432,508929300297359377),(1433,454896551270432809),(1434,9445602263832338890897),(1435,10847149439983603220503),(1436,9445746396616023343249),(1437,761196308224704647),(1438,76472970819349933150503065),(1439,4612194980714644938793),(1440,1098981675319574661),(1441,401455),(1442,604183656060397776692957151380),(1443,68916889132202542184530068),(1444,262473817100029646078455365636),(1445,508960090381459488),(1446,90716488089668),(1447,1080994217999302821),(1448,2028451434957260099604201764700166),(1449,9445872499604612448308),(1450,47833453633555),(1451,563012082607079492),(1452,91820294275113),(1453,1139536611148849264),(1454,869296994543485073),(1455,869291495843684413),(1456,62129319895065),(1457,1031445275242807444),(1458,123314603042287727034376258),(1459,14026547232),(1460,7822234720708013883476),(1461,901211),(1462,42041784868921391234249543559689699473),(1463,138553766846531),(1464,508967237811044429),(1465,9261373529272213880982),(1466,75319768064038),(1467,563003285440167968),(1468,138004212867159),(1469,495452588557590569),(1470,9482765963555997745204),(1471,50583642480660),(1472,81915763957768),(1473,1010193228270035548700827729965),(1474,4612172457768168833068),(1475,75319768064036),(1476,9297848146915528573052),(1477,9445818456959444811989),(1478,119860593524928),(1479,68727060865084),(1480,508960089911697440),(1481,25389877416323669033009156),(1482,1026918033095172228),(1483,9445872504003733717197),(1484,307041169708493863709275947074),(1485,62129320009766),(1486,1139531666433941652),(1487,12684599388),(1488,9003002018649834406069),(1489,1139527817807634585),(1490,62129320009798),(1491,1324083581899038729),(1492,76473561092628545260077136),(1493,9445872502353861918882),(1494,936845490254913669),(1495,9003096605238333579460),(1496,127008962683044),(1497,869298093987987566),(1498,77380587534764394274947232),(1499,59),(1500,68725651243067),(1501,14647097636780345917465),(1502,16980025497),(1503,76171182081789450612244640),(1504,6510313497),(1505,67077591769147),(1506,25390246427772384673071110),(1507,307042983687519092713074475052),(1508,134153372082324),(1509,134702322122836),(1510,106115020128404),(1511,33853833920188962826453008),(1512,118210252152982),(1513,2292179712301200800060995304554512),(1514,277330608654923736974124138512),(1515,127008492937429),(1516,47834258939923),(1517,3099395315889445421062),(1518,1108007568553975958),(1519,83015275585544),(1520,7382483003),(1521,1135025313731870844),(1522,132506252386497),(1523,1044928033289609351),(1524,1459212464192790532),(1525,66498779337645340180627590),(1526,59380540940324),(1527,15503532119),(1528,7969952790685863182469),(1529,1085473625552068770),(1530,59380540940356),(1531,139101174407332),(1532,1139543209829220512),(1533,1513271053555212304),(1534,168797668150216573936684183442075429158916),(1535,141295566585923),(1536,8043748802220791185540),(1537,56631627014151),(1538,8892375587506359509128),(1539,124801818337316),(1540,9445872513900345000045),(1541,277332120402588641210264829996),(1542,1044953874094424145),(1543,9335092949921024442455),(1544,981902380337037398),(1545,14295769269),(1546,1958010),(1547,77378373745324965554774164),(1548,7674714826158011170952),(1549,463926292795170823),(1550,9335178535360133824705),(1551,15034212557),(1552,8560329700476840444040),(1553,8892371093803612373128),(1554,7969961813278951940243),(1555,76473561115160292661411861),(1556,563009883315085344),(1557,68725986992160),(1558,123709689569415),(1559,134153036538019),(1560,1153027620096835729),(1561,1080983771162443888),(1562,1153060605781328048),(1563,8560262142083711697029),(1564,68726725247067),(1565,1044953874766020741),(1566,1071984270166999238),(1567,73752444949314404689027219),(1568,972890232742617221),(1569,508966138433806377),(1570,122060287959175),(1571,69823657410009289765077124),(1572,564565947730748943468252504199),(1573,6644490262),(1574,8892371098751481725124),(1575,9002970478057132277924),(1576,14227832899),(1577,1468220762757849127),(1578,7933050320628762165380),(1579,56631426162767),(1580,463924644199129120),(1581,106115020120188),(1582,1107991623152033961),(1583,8560104498502151766149),(1584,454914145603756037),(1585,119859250946199),(1586,68010194880076613185478804),(1587,9445746397715736682656),(1588,8389533799),(1589,563012083211083824),(1591,972877036053012613),(1592,9261364524272049627332),(1593,9335065929974743072916),(1594,9445872513900143747292),(1595,382843355748802585),(1596,972895727750684820),(1597,77380144830940816776732848),(1598,9076798002144061571225),(1600,127004734316631),(1601,117110941851801),(1602,6510313489),(1603,7785255666367503343748),(1604,9113718510237695410329),(1605,972865490711117959),(1606,110016824881920224040419396),(1607,544755279439118145865087320196),(1608,9445818456959444689056),(1609,869299194304921649),(1610,9003002020299101733012),(1611,959370086871089300),(1612,9076870068535266099366),(1613,9003096605238333579428),(1614,14160683030),(1615,9076770979996407218326),(1616,508967237542346769),(1617,8188207183),(1618,20605305834443262574221866140749561922),(1619,53332421533776),(1620,743162665241452636),(1621,62127776063527),(1622,9003024538847128756372),(1623,1139534415213011140),(1624,1139543209829220505),(1625,65894242622850078675615876),(1626,42540184500304883287636205883685912752),(1627,125906229543045),(1628,68725987041312),(1629,8389509182),(1630,1153060609606721729),(1631,7583981647),(1632,9003002018649834406021),(1633,972895727280791687),(1634,1098984424098644101),(1635,7584096273),(1636,7969952820925654245509),(1637,9445818456959444811991),(1638,120960776315013),(1639,7248584771),(1640,1139527816598790177),(1641,1108018014988288207),(1642,712771),(1643,66498963782546636447826053),(1644,1139534415213011077),(1645,831924723608170158328480210953),(1646,127005539770518),(1647,8523368657784919343254),(1648,55529833930793),(1649,70126147096801536703266948),(1650,1153060608667197633),(1651,67077793480751),(1652,1139543209829277849),(1653,972883632652976264),(1654,972870438513459348),(1655,959372834844647572),(1656,75566866777478066846974133),(1657,92919001309247),(1658,1031443076219551892),(1659,959366238378950809),(1660,9002880402216092729492),(1661,9335151498367663227013),(1663,9076770979996205965462),(1664,9335065929974743187652),(1665,9445746397716005126337),(1666,9076798002144061571207),(1667,8117540287059636330629),(1668,139102651064525),(1669,62128916733969),(1670,1139529467276443801),(1671,8892375597402702774408),(1672,17614319690372888063741565640496234533),(1673,14026547292),(1674,9003024536647971258516),(1675,7583809583),(1676,68727060881470),(1677,77380144848956864553558185),(1678,1031448024491663508),(1679,1031445275242569881),(1680,9003002018649833898131),(1681,139104060448961),(1682,4612194980716322660393),(1683,1139534415481462938),(1684,4990022473165680938140083596443780),(1685,139101107068980),(1686,7969930297429825101957),(1687,508967238280519717),(1688,34156065568769945427755044),(1689,77380144848956866029813934),(1690,77380144848956864620781744),(1691,2292162378722577750530310229311524),(1692,9335151498367663227076),(1693,127008694296791),(1694,1062977070777794597),(1695,5192923328738667936551984424091760),(1696,8228220748206714683528),(1697,139102516584601),(1698,7382687769),(1699,141303419248764),(1700,9335178535360133562461),(1701,3763487110841554223108),(1702,9076798003793396162710),(1703,1107983376009314367),(1704,9335137994715808047252),(1705,8892375602351109079176),(1706,125906229428372),(1707,972865490711134343),(1708,118757994471559),(1709,925743),(1710,62129655119919),(1711,981901280825409620),(1712,8302030241950336450612),(1713,968378385436033174),(1714,123160269398222),(1715,84122639843412),(1716,127006345150630),(1717,47834460635158),(1718,5192893616968946864282996160725188),(1719,121502545084448),(1720,10847149439983603220486),(1721,127008962560169),(1722,1139543212715376833),(1723,9002857884217687482516),(1724,563003285440069692),(1725,981897982155882520),(1726,8388993063),(1727,123709890871443),(1728,76473413523137769741950997),(1729,1080985420899663984),(1730,563017029805056045),(1731,959359640101134484),(1732,9002826357370961207429),(1733,5839142937),(1734,720660063086346385),(1735,1013431976379072665),(1736,215426957340324857445020123140),(1737,1153060608667312321),(1738,1468229559052197894),(1739,382838957635182617),(1740,139102651064468),(1741,1022438075987951764),(1742,125906229338245),(1743,6510190624),(1744,127004935659667),(1745,1040449725516685462),(1746,139105066983577),(1747,9076770979996205891737),(1748,5192923329040751763435111326679093),(1749,131956831281231),(1750,135252078149757),(1751,9445818456959310536864),(1752,2251602512182125906907287949582373),(1753,10134151250),(1754,2515281262251981731508037960171586),(1755,8560158544446727987353),(1756,139100905963572),(1757,8412679160296561352741),(1758,382835107062530056),(1759,596758434119235748101247860910),(1760,77379554481078466382405785),(1761,8892402627796626940069),(1762,19948751844240868136501252),(1763,32038674249289998237229062),(1764,1008926177124515936),(1765,2150150844642001512495151921020932),(1766,9445602264933595480209),(1767,122060287959187),(1768,1044931881915957381),(1769,77379554481079565961142425),(1770,1153045212618367138),(1771,1067474069577007252),(1772,5132068673496845767985538316632212),(1773,105563384938548),(1774,262472305979671137239970709570),(1775,990909029164458132),(1776,120960574496901),(1777,8117540287063663362181),(1778,12148039804),(1779,121501739794500),(1780,1135026966690889852),(1781,135252682358823),(1782,1035947774888738918),(1783,132506520756388),(1784,130857387729065),(1785,7969930297429825233041),(1786,135252682383526),(1787,55531914371117),(1788,8117549285463603429509),(1789,8523368653935823323305),(1790,32040297760945562395926534),(1791,135256373444774),(1792,1108003717779865753),(1793,8560257638483614703761),(1794,972865490711134355),(1795,70126184012817578937352326),(1796,972865490711109768),(1797,2150190453584401461496005454520324),(1798,4949452701291341164198335143550997),(1799,14610321264217631965228),(1800,62128246104143),(1801,1652879341253935148),(1802,1328598175166021636),(1803,2535576054278599099717986134999084),(1804,981897982156111924),(1805,279807395833728110513388732462),(1806,981897982156013608),(1807,9445602263832808669344),(1808,332154806985943009991273135773549839351976),(1809,7231862348606625349765),(1810,67623992074276),(1811,8188125263),(1812,97926090784100854744162325),(1813,563017030879060045),(1814,36876370046332150395273232),(1815,8264952076524132671509),(1816,56631627382820),(1817,8855247886883912065045),(1818,8412526029114077519893),(1819,42041906573286160531337529889851080849),(1820,9445818463006959730857),(1821,563012082606833700),(1822,65288193085858804795473960),(1823,129757741392005),(1824,144128933447737351),(1825,3136216737647807332357),(1826,1085469776657326242),(1827,125906699329705),(1828,1112516666678870180),(1829,2535563671855448907461402672087084),(1830,508960090381033489),(1831,1139510221728694296),(1832,563000537063768090),(1833,9445818464106471358633),(1834,4575269945379467411493),(1835,5192923322693485368541051275878441),(1836,9445818463007429730480),(1837,8302030248547540205592),(1838,127005741097110),(1839,127555161366691),(1840,262474421489161483201370275844),(1841,2028451434957260068077355105665030),(1842,4575269946479180365861),(1843,76473450488728050480783522),(1844,436895898602676244),(1846,5192923328738999991462708691435680),(1847,436871705521192977),(1848,103907405889556),(1849,382835107800752147),(1850,8560221604188903317640),(1851,132506654990502),(1852,851279296895164548),(1853,1040437628338716822),(1854,9445872513900345041089),(1856,1044961022799421573),(1857,127006345224358),(1858,9335092938925975871650),(1859,9445872501804441706664),(1860,633901773564567400001813487778),(1861,633901773675301922483341738146),(1862,207996898736437491427413622790),(1863,1139544861982810300),(1864,626473529050466816413817733282),(1865,9335137974920974377105),(1866,184665178586136583),(1867,30830043577577798159613956),(1868,633901773896676373164203933905),(1869,9445872502354197463202),(1870,139103590523025),(1871,270245118056177705),(1872,6107619353),(1873,9445818460806728515759),(1874,8560226112736332939399),(1875,9445872502354197782721),(1876,8560262142083242074247),(1877,4169464099250867585028),(1878,508967235126427693),(1879,123709689569413),(1880,238718270792957957),(1881,65287897906426778783719557),(1882,15235268758),(1883,1040440926202380420),(1884,1153060608063275196),(1885,1080956828496298008),(1886,2271892348217087479010952770486288),(1887,307042983687456028572718080046),(1888,29139474219027),(1889,67294317474597231892442090324395311110),(1890,47834258939911),(1891,1324114368627269641),(1892,9445872510601273245915),(1893,1139531116745236676),(1894,139102718173331),(1895,72543408178985816348983408),(1896,8117540287062857785477),(1897,42540427918928269018173448738900803729),(1898,279805280065956307777127374869),(1899,6107619398),(1900,139103053307988),(1901,5192923329040936262425792141099061),(1902,53332152623124),(1903,486445391383273513),(1904,53332153065504),(1905,32989308690452),(1906,14831853593),(1907,127004733792278),(1908,76473561092628545260068945),(1909,1108012513066934295),(1910,7859123705255805616180),(1911,1085473624411127961),(1912,9445746397716005191887),(1913,1139548709803794645),(1914,14161526950),(1915,73752444949306707704856724),(1916,6644490310),(1917,9445872493554278236200),(1918,5839044659),(1919,33853833920188962692194320),(1920,5192923328738667936552535522287769),(1921,9335137992516583301273),(1922,887268506998317097),(1923,633901773564549396599895433238),(1924,76473450412166856815485090),(1925,76473450430196099067486304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc50e8a370fed 0x223c468864d1b3e 0x23440c9895a91a3 0x31c43b88490c9a) (w 0x31c6d488c2818f 0x3aa2063c0c716a6 0x294c3d248d18a1a 0x2876672883c92b7)) (q (w 0x31d434983ad1db5 0xd442f186629533 0x252430a86a1069a 0x198c1ac88548cc7) (w 0x31c2b089491532 0x198e1a9883c818f 0xd6c54cc35310ed 0x3b1c10e435b8662))) (q (q (w 0x198c1ad8db896a7 0x2e8c47e435b8bfe 0x387453a884b0cc7 0x395c54c4c6d90a2) (w 0x198c5904a998662 0x1bcc6368a991c32 0x1b9434986b30d7e 0x31c1ac86a106b6)) (q (w 0x2a64672885486b7 0x29cc36e8693143a 0xd6c1ac86a10822 0x25aa1adc561018e) (w 0x64c58746638352 0x1a8433187c913fa 0x23f236ec851100a 0x212c36e8a1d94fe)))) (q (q (q (w 0x1acc37b8a7506be 0x158442886a10dd2 0x38344cb46dd907a 0x198c47e4a738d42) (w 0x29d44fe88cf0fae 0x1ba4359882511aa 0x23f433187ca9533 0x21a44048b2113fa)) (q (w 0x1bac2ff8a9914e6 0x1bdc1af86f30d26 0x198e35086e90d66 0x1a8433181931005) (w 0x31c1ad86dd14fe 0x29cc4f246638ac2 0x1bac37485ff0d26 0x198c2b088770d42))) (q (q (w 0xd6e063835b0dba 0x24424d896907fd 0x36e2331cba30a1a 0x13403b46dd86b2) (w 0x29ce3598c0893cb 0xffc3d683cd1719 0x8343318de11d96 0xeb400789210122)) (q (w 0x29d433981d89533 0xba447e8879161f 0x11b43e68a990dba 0x15cc2bb89fd0a56) (w 0xd6c1a9887f19a2 0x126c6d94a99818e 0x1434125884a9813 0x2d8c2688a7501c2))))) (q (q (q (q (w 0x14ac37486930d66 0xeb435082e90ae6 0x1342125c8511df6 0x1a4c636c3ad0a1a) (w 0x15cc2958c758dd2 0x367c51b4c7f8d42 0x1ffc470889d0aee 0xd6c54c824b18fe)) (q (w 0x1a8463a424b818e 0x2d8c0708a2c946f 0x1a8437486930ff2 0x29d451b8a1d146e) (w 0x15cc29586e90d66 0x2a641ad86a10496 0x21a46a187fe8497 0x28de1088d68943b))) (q (q (w 0x64c3508561052d 0x31d60cb87fe852f 0x31c63508c710dd1 0x3c14b8ed91005) (w 0x92c54c81930d42 0xa5e61788088497 0x29d412f8b7910f1 0x1ba431186b30d82)) (q (w 0x158440686a10dd6 0x31c54c824b10fe 0xf3470e424b86b6 0x198c76587a507fe) (w 0x14341068de10122 0x15dc295846d075a 0x143467a435b8ae6 0x200e08684d88cc7)))) (q (q (q (w 0x29ce53a8a731545 0x2a66125835310e9 0x303c5bcca751189 0x232c35086e90d66) (w 0x29fc54c80c70496 0x137c1a140c78ac2 0x7663168ba503b2 0x92e5428da511d9)) (q (w 0xd4c2b08107033e 0x212c4c488fc89bf 0x214426f87e716c2 0x15b4063883d0dfa) (w 0xe6c44482849533 0x3c363892109a6 0x41c2b0813b10ee 0x234433088ec981f))) (q (q (w 0x3b3468687ad0d26 0x303c19889211bc2 0x36d425184e10776 0x15cc2bb846d048e) (w 0x21ec5ff800f1b3e 0x158454c86c70c9a 0x19862b680c70dfa 0x11aa476cb191731)) (q (w 0x73456784e30232 0x41c33081931a56 0x2a6440686a10ac2 0x15b406386fd10ee) (w 0x91c7508b988cc3 0x91e6cf85730aee 0x21ec33087eb001e 0x1bf432686c717fe)))))) (q (q (q (q (q (w 0x1fac0cb856d018e 0x15b406386fd0cc2 0x1354604846a8cc3 0x3a344444acf8a1a) (w 0x1c22607c1cd1666 0x19842b680c709be 0x334603982ea98ff 0x244a672c0731491)) (q (w 0x18be3178cfd877a 0x2f525b6c11316d9 0x2e642b985710336 0x1a845b64d0d99aa) (w 0x36ac67e4b6d8ac2 0x1f7c5b688fd11ba 0x1ffc77081930336 0x279c2178bec99fb))) (q (q (w 0x23f443488dd039a 0x64c0cd87df16da 0x31fc3ff8a991b3e 0x3afc4f74b6d8cc2) (w 0x163c5f685c30cfa 0x23f443488dd039a 0x2dac27082931826 0x343425186bb1336)) (q (w 0x1b1c3ff8cfd16da 0x1dc454c8c7f001e 0x2c2c6214b6d8cc2 0x262447e87f90c5a) (w 0x2c2e350856106a6 0x1d8c4fc80e917d1 0xd4c7748c4310c6 0x1a8400788fd0ac2)))) (q (q (q (w 0x15c43b789890ee2 0x3c3638b990eba 0x2db4585877119aa 0x1e6a67eca9918fe) (w 0xab415886bd0e2a 0x15c432d86f30a82 0x1b1c67e846f0c66 0x2db43b88a99001e)) (q (w 0xd4c76a876299fb 0x1a8447e8b210ac2 0x128c2718b6b0ee2 0x2c2c4c486bb14ea) (w 0x2a643308c7f16da 0x15c08e8eaa8ec7 0x168433b84e109c6 0x195c476842d039e))) (q (q (w 0x102423986030ae2 0x2db4585876319fa 0x31fc00786c70ee2 0x31c3848cd51532) (w 0x233a3b1c6610ada 0x1fdc4c488fd16c2 0x198463f876311aa 0x8743a38ec68cc3)) (q (w 0x23b60ce8ace8ec7 0x1a8408983591689 0x304c47e4a998ac2 0xd6c35d8a751096) (w 0x15cc2bb87c91b6a 0x3c3638ee113fa 0x2144426883f0cc2 0x20f42b680c70dfa))))) (q (q (q (q (w 0x24846a8435b9b3e 0x1bf4330800f020e 0x36d2567c56d018e 0x15dc56787eb1d42) (w 0x2ffc43d8ee10ae6 0x3c363864d0dfa 0x18f2567c56d018e 0x37f231ec6f30526)) (q (w 0x2c2e27084e300ae 0x11ae083819f08d5 0x20d423581210ffd 0x134a235c1190d42) (w 0xeb45a2c50d020e 0x7145c3840096db 0x2e1e1d68bb10bb2 0xbac10080730441))) (q (q (w 0x1e0c5b68b870ff2 0x194c76183c70e8a 0xeec02b846b14ea 0x2dac27084e30526) (w 0x36d425186bb1336 0x11b43b88ee10e12 0x33542b985770a56 0xd6c567800f0d8e)) (q (w 0x367c2b680c70cc2 0x11ae2b08b6c86b7 0x1bf463a46618cc2 0xd0a384c56d018e) (w 0x1fe4316896f0312 0x1c240cb8c1311fa 0x1faa1a1c35b0cc2 0xd6c3308343032e)))) (q (q (q (w 0xd6e10889808687 0x30f2330c3ad1bbd 0x1c261dd85930bb2 0xd0a567c1bf1ddd) (w 0x18b45b54b6d99d2 0x2db65b684de970f 0x3b3a5ffc3630df1 0x128c6d84c3d8216)) (q (w 0x163c27089130b4a 0x101c43c83bb0736 0x2542f48bef080a 0x4ec00488771242) (w 0x2edc2bb846d1b3e 0x2fbc6a1885497df 0x2fbe5b68343001e 0x3564704810b0f59))) (q (q (w 0x64c49080951b0e 0xd0c0078bef18eb 0x227c0ab4bef96da 0x37840838c7f89a6) (w 0x4ec41a8ebb0a1a 0x20bc47687da99d3 0x4642868cec8fb7 0x1f6c5cc84a309c6)) (q (w 0x41c295813b0012 0x15dc674846f08ee 0x1b1c2b9852b1b3e 0x2fbc1a186a1001e) (w 0xd0c0078b6d18ea 0x23b637e8d1a8fb7 0x143404a85e7080d 0x11ac3ed4b6d875a))))))) (q (q (q (q (q (q (w 0x11746b789368fb7 0xb2c476866708da 0x199e30a85e50dfa 0x278a49bc89f09a5) (w 0x38c38d4bef8d2e 0x26d45384c7581d2 0x1bf416585e91d16 0x1ffa333c6a10cce)) (q (w 0x14ac3338a71961e 0x1fe42bb857308da 0x1fac3f282e911fa 0x2872333c7db0686) (w 0xc3402e81d9137e 0x391c3e087f7040e 0x277456e81010ff2 0x1fa41aa8e85069a))) (q (q (w 0x1f6c1a187eb0fca 0x1fe45fc8a7083b3 0xba433388fd0326 0x1f6c3f287eb03b2) (w 0x179c1d6840083b3 0x243c1de8db48687 0x15dc2b98d9f1d42 0x3c3638cd50ee2)) (q (w 0x224c123435583b2 0x3c363835511b2 0x91e3ed88fd03b2 0xd56041808d0f71) (w 0x199e52481d3147d 0x11523edc3531925 0x28761a689dd0dfa 0x16a251fc5e7139d)))) (q (q (q (w 0x91a56ec0290056 0x7660ec81971312 0x8341d68eb70805 0x6f44d7850d012a) (w 0x2fbc5d142479762 0x100c22c83dd003a 0x143404a8b6d1d96 0xe5a1eec3ad0d42)) (q (w 0x3847384b6d802e 0x1a443508d9b0dda 0x26541b28e829747 0x91c0f188fc97df) (w 0x90c43b42479762 0x250c781898d107a 0x90c3f4494395ea 0x2bd44a187e70fee))) (q (q (w 0x250e37d8a7e8487 0x324e0908c9d1e0d 0xf342b542438486 0x245c40d84ab11a2) (w 0x154c5c58491021a 0x2bd4063481b8df6 0x76412148d183b2 0x35b2121c8d10df6)) (q (w 0x245e30a83ad0bc6 0x124448b8a7f0485 0x137446886fb0a12 0x43428584da8487) (w 0x245e01d81ee91a3 0x387406183ad1d95 0x1bfc0d68dc1154e 0x211c41e85090aa6))))) (q (q (q (q (w 0x30e26e824303b2 0x30c3f38b6110a1 0xc6c60740c38486 0x350c124885f17c2) (w 0x2bdc5b586050c06 0x3c3168c43174a 0x76460d88cb118e 0x76446180c30486)) (q (w 0x1fd423581d90fea 0x7644658b6103b2 0x336c111446b8486 0x20cc3af826b0f26) (w 0x2a8c32d842b1c22 0x232a64ec62d16d6 0x33a60ec8cdb96c2 0x1ffc676c6ff1e01))) (q (q (w 0x1fda67ec4dd10fe 0x343626e88771e02 0x346e2a986a114e5 0x23463f588d110a9) (w 0x2c34695c1af1671 0x265c4688d1b1e02 0x137426d80e11a1a 0x234667e85090aa6)) (q (w 0x2f8418d8c0f10a9 0x2bdc5b58249167a 0x18143018c1b174a 0x1fac43b862d1886) (w 0x33f446886ff10f6 0x90c23580c3001e 0x2d8469f887e8493 0x2346121846b0492)))) (q (q (q (w 0x1bfc59ecb6110fd 0x11ac12188d119fb 0x1841fe42498492 0x1bfc75348d1880e) (w 0x85c5394d0d90fe 0x18b417a82f10cf2 0x1a8463883310dba 0x34740708509075a)) (q (w 0x1faa10bcd0d0aa6 0xeb410b86ff168a 0x33f410b4a738aa6 0x30c235824914e6) (w 0x29fc43140c38486 0x1bfc26d80e1132e 0x233c28485531096 0x76406188c50486))) (q (q (w 0x32f210bc0c310f2 0x85c3c386930dfe 0x76406188c50aa6 0x3c2a061c0c310f2) (w 0x85e43a8af508be 0x208463f424383b2 0x2ad4679896e8493 0x76412188cb0492)) (q (w 0x92628680951bc2 0xa346e381d11a6d 0x2dac4b78bb70782 0x163c3168ba515ee) (w 0x924321844908bf 0x320c42f82431196 0x231c46188750fea 0x24061821503b2)))))) (q (q (q (q (q (w 0x26d4230895e8493 0x12445c58aff1036 0x1374781880d0bd2 0x76457a85530d42) (w 0x1f944ea8e8a88c3 0x2bd450e85530d42 0x11843f587e503b2 0x117a230c2490186)) (q (w 0x21ec22fc2150c5e 0x1374676887710fe 0x21540868c7e88d7 0x3784676880d08d6) (w 0x30c26e850b012a 0x118412485530012 0x1fec004845e88d7 0x31c222fc7ff0fee))) (q (q (w 0x1fa434a834d074e 0x1fac37f850908be 0x9242a9846108d6 0x85c06142498186) (w 0x2bd4649421783b2 0x85e124821703b2 0x117e10b8ce90491 0x2a9c0068b610f31)) (q (w 0x14242a986a1034e 0x85c124845f0dfe 0x85e1248217167a 0x92623f8489002d) (w 0x48e09183c109cd 0x28a222fc4a517b1 0x19345ad85531346 0xf762f383dc88c3)))) (q (q (q (w 0x30c0ec84dd0fea 0x2bd4230446b842e 0x85c26e83dc89b7 0x11ac26d8a710186) (w 0xf760ec80c3042e 0x1b8a230c6fb08c1 0x2bd416588ed1a6a 0x336c43a85e50c2a)) (q (w 0x166443f446b83b2 0x11ac2308b61106a 0x85e061821707ba 0x231406188290b31) (w 0x85c43c821703b2 0x76426f87f48187 0xd1a10bc0c70dfa 0x85c1a3c13b1312))) (q (q (w 0x85e0ec88750186 0xf621eec3651475 0x30c3fa82431906 0xd1c10b81d910ea) (w 0x2b8406142178186 0xd1e5de824383b2 0xf663768b4f0605 0x11861218943042d)) (q (w 0x90c53f857f1531 0xa3c100446b842e 0xf6421e86ec8403 0x31cc349869b06b2) (w 0x90c2a986a11622 0x44c10b846108d6 0x320472e42178486 0x85c12180c30412))))) (q (q (q (q (w 0x8243578df4842f 0x37241e98e7486b3 0x12b4255839715b6 0x44c5b143d98d1a) (w 0x1b7c59887d507b2 0x31c42388cb0fea 0x91c0e281bd03b2 0xeb42d8861513c6)) (q (w 0x7b42c985d90d42 0x85c0618bb10486 0xf4c1fe40c7868e 0x3b2c0808397185a) (w 0x154c2848c650f0e 0x188c12181ed018e 0x17640de85b1048e 0x85c2c98bb1075a))) (q (q (w 0x1d52061c6a10186 0xd7c6b440c78e2a 0x85e4cd8d3083b3 0x368a121c96d02b5) (w 0x17842e842478266 0x22c5f84347879e 0x118608a8af087b3 0x11ae25484fd09e1)) (q (w 0x2c5226dc6151a45 0x1c0468144df8c7e 0x179634284f08aff 0x12fa317c5f11259) (w 0x3b40a2464393a6 0x12243258dc28d2b 0x315a325c24d0822 0x5a402246df9df2)))) (q (q (q (w 0xfa41ca828104f6 0x13c4682862507be 0x1ba4375867f0d3e 0x3a621efc0d902d6) (w 0x151c35f84910f0e 0x21ca371c6a10956 0x3c2a38585034e 0xf7c33f84f48f33)) (q (w 0x69c0b5880d0dd2 0x10543cc84af1a4e 0x160424885850d7e 0x30c439416b8a8e) (w 0x69c43843df90e2 0x16142c0816b0dc6 0x334438416b8a8e 0x2294090814501c2))) (q (q (w 0x1fc43e881950a06 0x47c38d40cd82d6 0x21c2371c40f0236 0x2c405e479986a6) (w 0xa0408b8011006a 0x1894546824d04ea 0x1e6437486eb0d3e 0x106c06681a51146)) (q (w 0x151c4b389b1082a 0x32f41ef40bd8d7e 0x5ac35f80bd09fa 0x19ec16c8b50817b) (w 0x7040e1869c819b 0x189603483168503 0x159437f850302d5 0x216c007885c8f33)))))))) (q (q (q (q (q (q (q (w 0x228e33f8dfe9037 0x30c476c00f0f51 0x257e00788189287 0x9d435c8967903a) (w 0x26261a989c10702 0xd0407688411089 0x3c40e88b70fe6 0x26244ac881b0bfe)) (q (w 0x151c1a986e90d3e 0x348c0d386bf197a 0x21024d1c6ff0f32 0xd040c0884301c2) (w 0x2f440c88a90a4e 0x206c34f89891346 0x69c65e86e90bfe 0x25643cc83531a46))) (q (q (w 0x2f637f86bf0a8e 0x7345f685ff1a45 0x23f440d85479156 0x30c26e86ff12b2) (w 0xc161a083048f33 0x39b24acc0c310b5 0x1b942848daf06a2 0x1bfc2a986a10dd2)) (q (w 0x22a42ad87988dcb 0x1bfc1a086e51086 0x1b9434f8e7c8dcb 0x1ae41c046e58dfe) (w 0x1e665fb834d03d2 0xaa47448c9d1161 0x220c2cb86c70706 0xd4c1a08843115a)))) (q (q (q (w 0x22ac56b86f506be 0x23f477987f109b6 0x1acc37f856d0f32 0x151c45444db8dca) (w 0x256447e83411086 0x30c37f84db060a 0xd060618818860b 0xc161a081a70609)) (q (w 0x1c4c18786891599 0x1ae41bf8e8905a2 0xb741a686ff03d2 0x1b1c62d893917ee) (w 0x1b1c5e58e870683 0xf2427844db8dfe 0x10ec00684228a8f 0x32bc2a98353034e))) (q (q (w 0x1bfc40e881909fa 0x300454083928877 0x32bc66c8d090136 0x1b9605e84a909fa) (w 0x265c389c6a1184d 0x1b9442e8845116e 0x161a372c6ff0aa6 0x2a142228d5f0ace)) (q (w 0xd4c69181a70306 0x22a437f899701c2 0x2294421885b0ab6 0xc1426d843b0dca) (w 0xd4448b4445817a 0x188422386eb1636 0xd4637f84870752 0x357c2c3c5671de1))))) (q (q (q (q (w 0x156c28186ff06a2 0xc1426d88a5017a 0x373c6944351888a 0x33641d9856708d6) (w 0xece35884a909fa 0x1f4c1a98ed31d35 0x1a7c37f814b032a 0x136c0c9814a89b7)) (q (w 0xecc3f987130aa6 0x1f4a26dc6ff017a 0x211426d80751a56 0x154c05e83b30fe6) (w 0x10ec22283510dfe 0x16621a8c305017a 0xd4418280bd0876 0xdb44c38b12860b))) (q (q (w 0x8bc036814686a3 0x5121b6c1bf037a 0xdb41648023032a 0x20244de80ed0232) (w 0x7c00a801b1bca 0xdb618286c70b32 0x16fa1d9c2590de9 0x37521b6c6c706da)) (q (w 0x3c37f836d103a 0x261442e436d860a 0x10ee00780e101da 0x2ed43e9819304e5) (w 0x1bfc35183411272 0x10ec1b68845103a 0xd06182800f0fe6 0x11e2222c2cf0be5)))) (q (q (q (w 0x14ac32e84c3084e 0xd4c1c1896b0552 0x30442248bbb0f2a 0x17fc31186210d72) (w 0x1a7c22288bf1a46 0x6bc44380bd0ada 0x1d43e98493103a 0x21143f9843b0296)) (q (w 0x1bfc182800f06da 0x10ec2958a02888b 0xdb42228dbb0fe6 0xc14007834110ba) (w 0x1bfc22288b7132e 0x1fcc21d836d108a 0xc14007834110ba 0x46403a8146888b))) (q (q (w 0xd4c4b587b70fa6 0x1a7c31186b90ab6 0x211440e8841116e 0x17fc222819310ba) (w 0x1fcc21d83411a46 0x1bfc182836d001e 0x159c2818546860b 0x10ee2958a008683)) (q (w 0x31146e78c3b072d 0x140c23e83c90682 0x319a222c5670d62 0xfba26dc5030ace) (w 0x124c4d343ef80ea 0x13dc08c83ef0046 0x8400b8c01072e 0x136c70e8423003a)))))) (q (q (q (q (q (w 0x2f437f81a7154e 0xc1428186b106da 0xe4c6008c4c86db 0x8400b8c331bda) (w 0x2a9a27ec503003a 0xc1428186ff034e 0x35ec2ad85868a8f 0xc14281836d0a8e)) (q (w 0x369a182c0bd0dfe 0x3c608836d8d62 0xe541cb8d011abe 0x108c01080170726) (w 0x3c4553855b001a 0x6b405e86ff0a1e 0xacc32d400d860a 0x159c24240bd8c5a))) (q (q (w 0x5ae2b2816a890b 0x2dca2a3c67f0bc9 0x1c9427c45538d12 0x148c2b4459989b6) (w 0x1be2291c4f309ee 0x4d41c945bf8c66 0x9c0a245e5826e 0x11a405740278292)) (q (w 0x52c0258b48815f 0x1f2a234cc61028a 0xcd474f45f38122 0x10a4134894c8dcb) (w 0x1b22389c65d043a 0x103a389c7130562 0x13c2e447258a5e 0x1e566018149009a)))) (q (q (q (w 0x1e6635481131959 0x12c4172813501bd 0x1a3c34d84f08f6f 0x169e2d387a88d1f) (w 0x21ca48bc52b0a6a 0x1ecc3094939801e 0x11cc5b849598ea6 0x262666387d092d7)) (q (w 0x8ba4cbc2e317e5 0x34409c49a383ba 0x2f9c04489f0934f 0x26c66d08209046a) (w 0x26d600780c3114d 0x17424dec33d1aed 0xf3c4e0c1bf0386 0x206a4e9c81d0d5a))) (q (q (w 0x108a4eac85d0186 0xb2c72f4a018a92 0xf143bf874c9453 0x2fb455187dd04c6) (w 0x2fb4133821c9477 0x6fc56f4a738392 0x1a841404a7f8386 0x15645004a8d8952)) (q (w 0x5400f87ac9403 0x4cc2794a998036 0x29fe1e78a7e959b 0x167c269852b0dad) (w 0x18842dc4adf8736 0x1a7c0e181bd0752 0x1086073842095c3 0x39c57fc4a1097d))))) (q (q (q (q (w 0x2c563b5833a9623 0x70c0de85e3139d 0x20e455c8afc9637 0x6c554881d1286) (w 0x2bf600a801f0fca 0x279c1cd8d6709ad 0x7c00a87a90f4a 0x31a441a4b3d8036)) (q (w 0x250c41c8b3d159e 0x2bf4346867f0a1a 0x2aa440e800f0f52 0x1f9400d801f002a) (w 0x10d42dc4b3d9532 0x209458d83ad18da 0x2bf433f868d167a 0x250c0e181bd049e))) (q (q (w 0x2aa440e800f0f52 0x6c00f80150fca 0x3c55487bc886b 0x7040de8cf71032) (w 0x7c00d80150fca 0xa5a21ac4351012 0x2bf6404834d0d46 0xad259ecaa90fc9)) (q (w 0x2d2614580c7818e 0x1804199865d0cae 0xddc6278808969f 0x1b441988537129a) (w 0x204c0de81c10da6 0x119c5eb4b51905e 0x1aec70d4b5b94fe 0x1bcc4b78bb7051a)))) (q (q (q (w 0xe6c2c787fd0b42 0x14ac0dd84d10f4e 0x13fc40981970ae6 0x18b421a84490952) (w 0x5400f8b5b0f7e 0x250c3de86a10036 0x2d6e00d801f002a 0x108c35f86b11519)) (q (w 0x250c3de8d0916b6 0x2a3600d801f002a 0x2c946e3826b1475 0x19d435e847505e6) (w 0x3b402c86f312de 0x1fbc2c78ba515ee 0xa0434f86a30f4e 0x20bc25786bf0d62))) (q (q (w 0x7c00a89430f7a 0xa0631684350036 0x28ec70d819718b1 0x1aec21a882f1026) (w 0x1644b784750d7a 0x18b437986710b8a 0x8ac7344b5b8ffa 0xf143bf87830f12)) (q (w 0x209457084230892 0x1aec2e2805916b6 0x1bcc3fe86710ce6 0x6c4a1882f1026) (w 0x18b421a8015003e 0x314c2e242818502 0x19d43794ae18b8e 0x1fbc0e68a2316b7))))))) (q (q (q (q (q (q (w 0x1ef453f862b0132 0x17643d385e10f4a 0xa04414894313a6 0x2dc600d8015003e) (w 0x2dc43f285071045 0x20641408829079e 0x6fc4a187bd151a 0xa0600d801f002a)) (q (w 0x2a0c1cd852b1689 0x34940e689f90f52 0x10d4414807b0f4a 0x96c3f2824f1532) (w 0x180400f801b002a 0x2ec44af89d2951b 0x1fba4afc1bd0bb2 0x6f419882fb151a))) (q (q (w 0x1e9c07082811072 0x7c21a882912be 0x2062546c01b002a 0x2cfc4048cf70722) (w 0x1e944af87a7151a 0x2a6421a882900f6 0x6f40e0824f0fca 0x6c00f801504b6)) (q (w 0x33e21c8c2811072 0x26400787a90d52 0x6c00a81c1003e 0x6f45e64a8d837a) (w 0x1de41d14b7181c2 0x545b887ac96e7 0x2dc6404801b003e 0x1de440e82eb09c5)))) (q (q (q (w 0x19dc26983a309fe 0x168c29585370736 0x1ea44098a830b52 0xbae00d801f002a) (w 0x1ebc27f8ec51039 0x2acc36b8adf0ce6 0x1ea417582ed0f16 0x2dc407680e901c6)) (q (w 0x5414088390c02 0xe44070801b003e 0x1e2e2978c3885d7 0x126c47585fd081e) (w 0x189c212844116c6 0x20743df85b90bfe 0x16bc5d886a5075a 0x3b407480e30f52))) (q (q (w 0x6c00a801f049e 0x20bc40981c3037a 0x16e22fec0e11072 0x20e40e183ad1396) (w 0x70435383030662 0x221450d48eb837a 0xcc447588190a6a 0x17f440486a70606)) (q (w 0x3841c882eb104a 0x70c0de81c10c9a 0x1b42175c2811072 0x130c339839b10de) (w 0x70c0de8535097e 0x1ea408988ea8723 0xa0441c86a70722 0xbac00d801f002a))))) (q (q (q (q (w 0x19d436682f08723 0x11bc1568b508bfb 0x298431886570cb2 0xddc4fa852f0bfa) (w 0x16e42ff8627084a 0x28fc1d687bf0f4a 0x93c3268bb10d4a 0x20e440981c3037a)) (q (w 0xe443f782eb0502 0x18c600d801f002a 0xc44ef846f0ae1 0x280c25f84c3093e) (w 0x14d450b8607105e 0xe443f786311032 0x7c00a82eb104a 0xe4614088390036))) (q (q (w 0x33dc40c8535142d 0x1ec3d288411012 0x1f9454c84351052 0x540e0801f049e) (w 0x1ee12d81bd0036 0x3c3d481131519 0x6c00f80150132 0x1e9442088090f5a)) (q (w 0xe44300807b0b2e 0x54140883905d6 0x8ba127c01b003e 0x6fc0de80230592) (w 0x93c00d801f002a 0x51212dc06d101a 0x1ec08d825b0336 0x20e417583910c02)))) (q (q (q (w 0x1ec08d81470502 0x20e417583910c02 0x178441446318502 0x1340278233160a) (w 0x1b40118dc50592 0x7c0a281470336 0x6fc0de801b002a 0x96a437c2151026)) (q (w 0x18c4437814113fa 0x180403d824f101a 0xbac1c882811072 0xe44300807b0e1a) (w 0x93e140883905d6 0x1ec1278add0e19 0x20e417583910c02 0x29bc55b407b8502))) (q (q (w 0x1554269424f83a6 0x9543248a7e84b7 0xa06342867f0682 0x30bc3538b8f0f4d) (w 0xd2c00d801f002a 0x1a9c61742eb901a 0x20a21c8c2eb0662 0xd7c37a862d0502)) (q (w 0x20840df864d1146 0x38450b86cd00f6 0xba40de829705f6 0x543d386010662) (w 0xbac1c8801b003e 0x6f45fb42819032 0xa0441c87ad052f 0xa0600d801f002a)))))) (q (q (q (q (q (w 0x1e62175c6ad068d 0x1ec41082810aaa 0xc0c1a587ac8503 0x3c3d486a90226) (w 0xa0440e81bd0382 0xa0600d8015003e 0x14ec38b84a31d89 0x1e3c07480ed01c6)) (q (w 0x70455c8d68868f 0x544a18839037e 0xe46414801b003e 0xe422c1c5090b05) (w 0x544a1883918d2 0x108a1c8c01b003e 0x1ef2318c5510a8a 0x7c00a8391167a))) (q (q (w 0x15143c3470d8036 0x1e6663487be8f1f 0x2084182883912be 0x6c386813b00f6) (w 0x28ea437c015003e 0x2e9457b836300b2 0x29fc3df862d1a32 0x20bc12a87c50c92)) (q (w 0x291c295860106ee 0x1ef443787a7034e 0x1fbc32686b50722 0x5418288390502) (w 0x1c3409d801f0036 0x1ee54c807b1042 0x37ca140cb6707fd 0x14142b443058926)))) (q (q (q (w 0xe4603d841f0832 0xe5c1ca86b109ed 0xe461c8813300f6 0x4cc1c886b109f5) (w 0xe4603d8397072a 0x1c3607280eb0e2d 0x1922437c00d0f69 0x22162e885cd053e)) (q (w 0xb5c0c58071066d 0x2c944f7821f05b2 0x14c42d34337839a 0x2acc651852b0e26) (w 0x1ed435a8601148e 0x37241b08363001a 0xe243d087ef0132 0x107c5c684dd0726))) (q (q (w 0x8243d281f90826 0x17643d383910f82 0xe5420c86b1110a 0x169e326839900f6) (w 0x134c1ff857b0ad1 0x1b43d484ff17ae 0xcdc10f80e101da 0xe243d085a7039a)) (q (w 0xe443e08393083e 0x1ac444285d90f4e 0xe6403d83950832 0x8243d281f90c9a) (w 0xfdc1fd8c18866f 0x24b443785688af7 0x2cc4011857b09e2 0x2e341cb87a5039a))))) (q (q (q (q (w 0xe443e08413083e 0x1924152829b0c56 0x17643d383370baa 0xe5420c86b1110a) (w 0xa96326839900f6 0x372449686ff0f69 0x5240c98197070a 0x261c117811900da)) (q (w 0x104c20f8b8d054a 0x18ac1c887c106be 0x176417481f70536 0x1754324824d110a) (w 0xe643588395066e 0xa96326807b0832 0xcdc1528df50fdd 0x1ed2152c6b106be))) (q (q (w 0x10645c6800d125a 0x18b403d8413083e 0x1e6219bc2a50f7e 0x1dfc570457b854a) (w 0x345c645a78f12 0x1ec209841f0832 0x31640138bfc8e27 0x65c0a285731b3e)) (q (w 0x19c435d85c500b2 0x13ec08c87fd14ea 0xe5c1ca83890f42 0xe443e0862d0d62) (w 0x37242bd82a50f7e 0x107c2098419066e 0x107c19b856900f6 0xe1a152c07b0832)))) (q (q (q (w 0x23ca19bc38112f2 0x1c4c1c8c7b5054a 0x1c4e15286f68af7 0x1acc4b78cf10f7d) (w 0xa941cb83990e26 0xe4603d83910d46 0x1a521f3c26907cd 0xf9c1784713832e)) (q (w 0x1af425f86351446 0x1bdc47c86f9133e 0x1fbc1c487a101da 0x37244cd85bf0722) (w 0x107c20984190af6 0x3d21c8c2a500f6 0x10641cb83950266 0xe446bd807b083e))) (q (q (w 0x104c20c841f0af6 0x1ed207ac6b100f6 0xe4c4798569195e 0x3d43d4841f0832) (w 0x13c2152c07b054a 0x3d43d482a509fe 0x1ec1cb83950d62 0x464055814881eb)) (q (w 0x359c67a40ab89ee 0x38456042a58f52 0x7344208a830723 0x1ea415287a70c02) (w 0x30441cb8393001e 0x107c209841901ea 0x15543c342a580f6 0x30441cb800f0f52))))))))) (q (q (q (q (q (q (q (q (w 0x107c209841901ea 0x142412d43e780f6 0x349442087a901c2 0xf9c3d386010726) (w 0x250c3da43e780f6 0x106407a8c1107ce 0xf9e03d841f0826 0x250c3da850d0549)) (q (w 0x3d4608800f0f52 0x1ec20f84130832 0x15ee3008840854b 0x134c35280e10f4e) (w 0x1ed41cb839309a2 0x304400787a91286 0x107c209841901ea 0xa943e08ee500f6))) (q (q (w 0x104c20c83e71b92 0x1efa3ccc07b083e 0x1c442ec874d12fa 0x3a407184e513b2) (w 0xbcc3388673047e 0x25043688a830db2 0xe64326852b098a 0x1ea41c983890f42)) (q (w 0x1e6415287c1001e 0x30444a187b506ee 0x107c209841901ea 0x13945ed44c580f6) (w 0x168c21680e30cee 0x1e9c71d857b1506 0x1ed41cb84c516c6 0x304400787a91286)))) (q (q (q (w 0x107c15287c101ea 0x131603d84130832 0x21be11f8ee516c5 0xf9c6e48397039a) (w 0x3d4608800f0f52 0x1ec20f84130832 0x21ba475c2a50f82 0xe5c47584c50c02)) (q (w 0x250c3da83e71b92 0x3d4608800f0f52 0x106420f82a50f82 0x302262c07b0826) (w 0x93413880c18162 0x302437ce210b72 0x21bc3138275049a 0x8fc4ec83f707f6))) (q (q (w 0x131c737857b0046 0x1e6426280e10992 0x1ed43d482a50f82 0xf9c6e48943001e) (w 0xe4c1cc864d042a 0x107c07a8c11072e 0xba403d84130832 0x179c4a189d88183)) (q (w 0x9d61cc86a5049b 0x12640cd85ad0801 0x1c8c5a442a58046 0x100423686570cba) (w 0x193415280b30126 0x1e941ca83930f42 0x1ed430083771b92 0x106407a8c111286))))) (q (q (q (q (w 0xa9603d841f0826 0x5143ca811d1b89 0x65c08ec58f0296 0x93c6e483890166) (w 0x1e9415285e10f7e 0x250c3da86010182 0x104c20c80f51822 0x472127c07b083e)) (q (w 0x199c5e28dc501c6 0x1efc2c78bf50f2a 0xe4c236847311f6 0x342c0118093072a) (w 0x30444a187b50c02 0x106420f838901ea 0x3043d2807b0826 0x744712411d8aee))) (q (q (w 0xbba152ca61066a 0x168c2b78679169e 0xf9e15286011506 0x19cc2fe813d09c5) (w 0xfde3008ab30dae 0xf9c1fb82ed049d 0x1ed46858023023a 0x14346e487c11286)) (q (w 0x3d460887a10a12 0x1ec2098419083e 0x8a08ec4b50182 0x10646e48d0b049e) (w 0x93e03d841f0826 0x2e46fd8aa30f7d 0x1ec1ca839308da 0x1efc2f0888487cf)))) (q (q (q (w 0x19341f386570c5a 0xc1401184190732 0x28b403d8393072a 0x180406087a5049e) (w 0x104c20c80f51822 0xc16070807b083e 0x1ed41828b451af5 0x1344269867f0d42)) (q (w 0x193413a87a7023a 0x3d460883970726 0x1ec2098419083e 0x35ea13ac0c10f4a) (w 0xbb41278b8d19de 0x18042aa8a830dae 0x1a8426687a70f6a 0x104c20c841f0d4a))) (q (q (w 0x14ac06087a500f6 0x24c24c430584ea 0x1e9a1f3c3fd0806 0x41c3e085e7049e) (w 0xe541c9864d07ce 0x1e9403d84130832 0x135c2aa80e10182 0xc1413a83970726)) (q (w 0x93411f424f80f6 0x1934182824f023a 0x3d460883930732 0x1ec2098419083e) (w 0x3042060c0c10f4a 0x107c07a80c111da 0x30603d84190826 0x3043f78c130f59)))))) (q (q (q (q (q (w 0x3d4608800f0f52 0x1ec20f84130832 0x16e413b8a908183 0x142c12d411d9bae) (w 0x9363548802847f 0x3252127c5651a09 0xdc200425b8d52 0x9ec21c81ef04eb)) (q (w 0x24b213bc9d90b62 0x125c50943058c66 0x4243de43e78e02 0x4bc3de43f781f2) (w 0x43464b43fb8256 0x12665278b32892f 0x15e2262c58f18b1 0xf5426f44c78a6e))) (q (q (w 0x10e0218ed08993 0x97a15ec2bd067d 0x13ca266ca7905c6 0x153400b44df9a82) (w 0x151400b456f8abe 0x30fa021c0430aa2 0x164c4b245458d52 0x34406c817c8b5b)) (q (w 0x1e6609083ee8bfb 0x35322a2c4ad0a89 0xb2c11848038aca 0x23ae1e78c4c90df) (w 0x1b2a47dc54d09a9 0x12946e546cb8ce2 0x25062d2867d039e 0x160a11fc107047d)))) (q (q (q (w 0x121c4ed45838aaa 0x261e1d88e3f080e 0x276e132826305e9 0x56c26a80391651) (w 0x6842aa823f1916 0x187e30f8e589427 0x5a50bc12d09ed 0x386250dcc010792)) (q (w 0x116e28e845b086e 0x28b620a855919ad 0x392a51dc5591c31 0x4b43f74a4f8c66) (w 0x119452c4a6f8262 0x1d7a232c08b0902 0xc5a52cc77d170e 0x17140fc83bb1322))) (q (q (w 0x31642d349918b8e 0x123470c45a79722 0x35842c244838906 0x120a53fcaab1922) (w 0x120e2c2858b0aca 0x29fc24185651475 0x1fba51dc1a71556 0x1e643e54a7f9876)) (q (w 0x1e660d681af0fd2 0x21a2546c6011885 0x21ac548c86318d2 0x21aa560c4dd13aa) (w 0x13744ea8b29925a 0x36ba59ec6650c56 0x2cf42ff89f50a56 0x216c3cc8ac10922))))) (q (q (q (q (w 0x2754435883b001e 0x1cac7294b3d89ba 0x21ac59e8ac10596 0x218a59ec4dd13aa) (w 0x2b025a4c86b18d2 0x1b42560cb3d0e02 0x21aa29dc25d0a76 0x28ea548ca91001a)) (q (w 0x2a44380885d0a06 0x161c70c4a3b9582 0x2a8c1318bec9523 0x6642ba42638c0a) (w 0xf3c5d288628aeb 0x265c1bf4ac18776 0x2cf652c8ae0932f 0xaf654f82bd1669))) (q (q (w 0x3a2254fc48918f5 0x37a5a7c2bf1626 0x149434e42e785ce 0x35606880d509ea) (w 0x2eba264c6ad0991 0x66c0a54b518c2e 0x2dc66f08a6e96cf 0x216a5c5c96d02ad)) (q (w 0x142c40d4bb5801e 0x79451f4bbd8a0a 0x2f2e2ad885e947f 0x15e25ecc6b118f9) (w 0x141c5ec4be788da 0x11f469d8e1897e3 0x30460cb85789803 0x2fc260cc1210291)))) (q (q (q (w 0x10dc4048a1b0a3e 0x116c2838acd08b6 0x14ac2368c1088b7 0x358222dc45b0fd2) (w 0x10dc22d885f08fa 0x147e0cb87e888b7 0x216c2b8855510bd 0x11b422d885d001e)) (q (w 0x2eec41d445b8a56 0x184431d830a959b 0x18d470d430b978e 0x1694135830b0b7e) (w 0x32bc42f430b8b42 0x109c1ce857110b6 0xe6c43589d5085a 0x1bf45898a329823))) (q (q (w 0x2d3e37e8b4e984f 0x3b22617c80910aa 0x19bc7518e1908b6 0x215437e8c27153e) (w 0x202430a85e3185e 0x24045904a9f8d3e 0x1b745d48c2f8c56 0x2a7c43489d50d3e)) (q (w 0x116e236845b1873 0x1bfc0b58b971521 0x21a2548c9d50a06 0x20ea5cbca9f198e) (w 0x218c32c822d0562 0x1bb42d3894d0bfe 0x1acc33883630dba 0x28345db86f30df2))))))) (q (q (q (q (q (q (w 0x137443288571722 0x2a7c4348449185e 0x2154548885f0d3e 0x65c4ea81bb10b6) (w 0x2e5c3e58e030fd2 0x116c4048e191436 0x21544ea8a9110be 0x278c3488c1c987f)) (q (w 0x20ea621c69f0c42 0x2b841588863045a 0x2edc5a18671129a 0x1d7c3be84dd0de6) (w 0x11cc237885710ca 0x17fc6178c390cb2 0x2a7c43486dd0dda 0x1afc4ea85130d3e))) (q (q (w 0x2a4442f8c43187e 0x30e62a78a9190aa 0x380c61fcbc10fd1 0x158c50d8b970f96) (w 0x30e440489d50a56 0x2a445e58a9108b6 0x2a46006885488b7 0x2ea433884731679)) (q (w 0x109c52c4b978de6 0x14ac57084bd0ae2 0x1bcc5cb86710ce6 0x1374432885706a6) (w 0x116c2ec88630d3e 0x11244348a9110be 0x275454f8c2f10aa 0x12f41b5885a897b)))) (q (q (q (w 0x4cc28f44bd93aa 0xd7c35885a71322 0x29d437c86710d76 0x1374432885710b6) (w 0x252c0dd499193aa 0x218c25e899113aa 0x2a4442f845b0bb2 0x275454f8c2f10d2)) (q (w 0x2b8433886f2897b 0x289c239846f14b2 0x30bc25e85070fd2 0x17644318a9110be) (w 0x1374432885708b6 0x116e54f886913aa 0x164c2ec829f0ba1 0x191c32486ad079e))) (q (q (w 0x12f60458c86853f 0x2754258880902b2 0x147a323c51f0326 0x191e4ea86470a0e) (w 0x1b742328a351449 0x147c5378c411c32 0x13a427781990f96 0x12bc24d81930c8e)) (q (w 0x13be4ea84a910b6 0x12041ff8ab10771 0x35bc6ec451f833e 0x191e342869308b6) (w 0x40c1dc8a6f09bd 0x147c3e584770c8e 0x193422d8e191436 0x141c27784a9095e))))) (q (q (q (q (w 0x20244ea84b1097a 0x137e42a819f06a6 0x10e40818c5507fd 0x158c3768a85087a) (w 0x116c1a9819f09be 0x1a1434988550c9a 0x275425884bd0a0e 0x13bc2b944df9012)) (q (w 0xdc427483108a3f 0x1040438bad07fe 0x11b40d18e37022e 0x2b044fe85770f96) (w 0xd4c28f852b0dd2 0x116c43084ef09be 0x1a4c34688550c9a 0x12a4258869b0d0a))) (q (q (w 0x1b74565411793aa 0x1a1408b885f0dfe 0x169a08bc8550d26 0x1b7452544df941a) (w 0xa04295803d0082 0x21c3f481970ae6 0x2a0427b80c10266 0x331c3e586b10136)) (q (w 0x116c43089d51582 0x2a4442f8855022e 0x283459085a6822f 0x215c431858f032e) (w 0x116c43084dd10ca 0x216c548885f0c9a 0x45c28387e909fe 0x215c566428193aa)))) (q (q (q (w 0x2a52274c7e9032e 0x1e2427485e10126 0x15dc663846f0f96 0x215c0cb8b91141a) (w 0x2a4442f885510ca 0x141c3f484ff10b6 0x45e14089d5022e 0x2961d580a5088d)) (q (w 0x124428185570b01 0x21a44ea885f16fa 0x57c0c74281822e 0x2cdc00384ef8152) (w 0x2152003c5c903fe 0x7242d185ff1aea 0x1e243988743000e 0x367c31c8a930ec2))) (q (q (w 0x14744898c59176e 0x15b40cc85690a26 0x45c434886510ae 0x218c2c783c90776) (w 0x1f2c22d8861079e 0x2a4442f400793aa 0xa9a003c0070a3f 0x172431581f90d72)) (q (w 0x18745f9825f1226 0x153c4d086eb02ca 0x1b742c88a1b095e 0x218c2c783bb1012) (w 0x2b422d8861079e 0x27541e4800707a2 0x45c43488550dfa 0x2b62748788800f)))))) (q (q (q (q (q (w 0x144c42d839d1d26 0xf8c5fa8a1b1d96 0x17fc30d85e907d6 0x1bf4167866b0cda) (w 0x1254404886510ae 0x21a43158637000e 0xf241408913022e 0x218c1dd845b10c2)) (q (w 0x59642a89d5079e 0xb342f48b4d0465 0x7e458242338126 0xe6c2c782330503) (w 0x21842f48093080e 0xf3c43183bb08b6 0x45c4348007092a 0x5964ea816509d6))) (q (q (w 0x45c43482cf10a9 0x1bf442a4233800e 0x2a4a153c11710d2 0x72428982cd976e) (w 0x2fd42d18a1b1822 0x18ac33585ff0c36 0xeec40488571226 0x27541e788630b1e)) (q (w 0x125422d88610d8e 0x20ec08b8869000e 0x1e153823302ca 0x59650684c51d79) (w 0x10041cd8c8d0981 0x11e02380830456 0x20ec4318a0902c9 0x30ec42d85e90bba)))) (q (q (q (w 0x367c295846d1bc6 0x1fbc0cb85730aee 0x46409981370fd2 0x215c3588a810a46) (w 0x21a443089d510ca 0x147c2b68007022e 0x65c28f416588b6 0x1f2c1678dcc8467)) (q (w 0x1ae4274878908e2 0x1b746ba861d1cce 0x15dc6cf8a0d0a56 0x216c3f482330ae6) (w 0x215c0b284ff0a0e 0x1bf44ea880910ca 0x147c08b886910aa 0x394277822a82cb))) (q (q (w 0x10041cd8c8d0982 0x1eac27485e9011a 0x2f543ae87890e6a 0x15dc6cf8a0d13f6) (w 0x216c3f78bb70ae6 0x46409a8137032e 0x13c427d87e909fe 0x219442b86b117e2)) (q (w 0x1b1c22d886113aa 0x11fc224851f000e 0x39608b886902ca 0x8ae0d883511e11) (w 0x1fbc0468df90801 0x18743708c8e8467 0x58472286690cda 0x1b45c080130f6e))))) (q (q (q (q (w 0x8cc00983b90802 0x13a42f480470456 0x1d743c480b30f56 0x216c50689fb17aa) (w 0x219442b84ff09da 0x15b400388611012 0x11fc224841b0822 0x4ec233811710d2)) (q (w 0x15cc2958d9f0aee 0x5944ea819708b6 0x1e22115c51f0d8e 0x17a442d84e9141a) (w 0x26c3f78c3b1bc6 0x367c295822b1502 0x215c09d81970ae6 0x11fc224800710ca))) (q (q (w 0x2754072811710d2 0x6ca072c51f02ca 0x1ac407287e90a0e 0x2fd2072c16513aa) (w 0x10041cd81b3994a 0x1eac02387ef011a 0x219442b875d081e 0x1e4c5fd40478b1e)) (q (w 0x66c18f80c90eb6 0x283433e8571097e 0x32635d852d1336 0x3243c4804709d1) (w 0x1c432885705c2 0x12c424d847f0892 0x147c4ea84a910b6 0x334c431858f0d8e)))) (q (q (q (w 0x59408b88690d2e 0x116c43080e50d1a 0x215c05640478fd2 0x126c170844910ca) (w 0x216c02385e910c2 0x116c28f89d50952 0x21a434b8cd310c6 0x3943468165022e)) (q (w 0x163c24d87e90192 0x1a5c669886310c2 0x1a340b2811710d2 0x394254885b08b6) (w 0x6ca023c51f13aa 0x12f41ff839b0672 0x163c17080470a0e 0x12a4669885b10c6))) (q (q (w 0x1a3424d86970962 0x594224847f01ca 0x45c43480070a3e 0x202442b845b10c2) (w 0x1322003c6c713aa 0x18f437b40478bae 0x1b44473892c815b 0x1ad447989070636)) (q (w 0x216c4b68d868193 0x45e55c830c81cb 0xc4a0b2c3db19bd 0x6ce35882e5026a) (w 0x8ae04183cd0685 0x2f7406f85271435 0xe9c4048b71142e 0x1354343867f09a6)))))))) (q (q (q (q (q (w 0x26a119c4a909fe 0x341a153c4ff0952 0x157c50d43518216 0x8cc52f8a810a3a) (w 0xa9c04587ef01f6 0x2e2a119c5011012 0x4cc2808233096a 0xf8e0888eec8467)) (q (w 0x8cc61f43eb854e 0x154470c445b8a56 0x147422d885f0ace 0x159c1d38e1888b7) (w 0x132622d84d30aca 0x1b4c274c2690b51 0x129c297894d0c1a 0x65c1b085731206))) (q (q (w 0x217c479892d0526 0x21ac43086b50992 0x134c35086a50736 0x219442b845b09aa) (w 0x116e11987e90952 0x19fc27a83af0bc9 0x12a440484d509a6 0x373c3f744c988b6)) (q (w 0x13ae22d82a7075e 0x217c2758ee509a5 0x1bd2275c2330fd2 0x155427544ed88ea) (w 0x14a406c841e89d7 0x34142548a1b075e 0x19fc340854709ea 0x202427584d509a6)))) (q (q (q (w 0x132222dc45b0952 0xfae1f5845b0abe 0x11612f81dd0089 0x19221f5c4ff07d5) (w 0x17944f0445b8546 0x40c51644c9875e 0x1b7a26ac1a10026 0x4ac3d444eb8896)) (q (w 0xa4c70944ef825e 0x2dac47980ad005a 0xac1d145018d6a 0x46c08f87108a27) (w 0x150c205853c8a3f 0x1abc1e9878c8a53 0x16cc13f8a108a7b 0x1764353859303d2))) (q (q (w 0x97c25986c28a87 0x189c66986411bd2 0x2042259c6af1072 0x35c06e8975064a) (w 0x155e16e86af0d3a 0xca41968ad512e9 0xc5a2abc25f0aae 0x1b14151869d01ba)) (q (w 0x155c12b820f047a 0x1abc41c84b3082a 0x3a043da86a705ba 0x150c2ec85930a7a) (w 0x8f415183168967 0x25d211ec6af041e 0x37457c42a3864a 0x35e35380d70546))))) (q (q (q (q (w 0xcb44ba80d115f1 0x1abc06b869d0652 0x35e35382dd0b26 0x16cc13f80fd0605) (w 0x164c107825f03d2 0x35c00f86a705ba 0xb7406883128547 0xc0a194c6af0546)) (q (w 0x1a9c0f485b304fe 0x278c35f802084ff 0x22cc6b588c0865b 0xcb42908beb125a) (w 0x46409a80dd0d3a 0xca413f825f047a 0x173c1dd84630c56 0x7c06b82a312ca))) (q (q (w 0xb742c986af0032 0x164c29e40d78d4e 0xa8e00788a681bb 0x16dc020853d0725) (w 0xb742c981e904fe 0x1ef213fc0d70d4e 0x35c06e87a9001e 0x20d206ec5931d02)) (q (w 0xe4a194c07b1636 0x7b4196c5b71486 0x173c2e68211072a 0xca406b86a70b26) (w 0x1ee2290c6af01ba 0xcb40f685438182 0x8f4547432d8d4e 0xcb4108896500ce)))) (q (w 0xca406b82dd0b26 0x12ca11ec52101ba 0xeb42d88615125a 0x374290862b047a) (w 0x6ec6a70b26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089819494550180372486),(3,16980017204),(4,548888),(6,16980385985),(7,712789),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,17593863946245),(22,499771),(33,8302007727800624390277),(34,3975812848604850446953719545266309),(35,1085494519158989007),(42,56631425687559),(49,62870636594533626085965959),(59,885524789128048197636),(60,15089616805076205092868),(61,1335409),(76,8412530502476195242009),(77,118761685926023),(82,1062970472298815621),(85,4990007617582793537187541258862617),(86,1648384541343924302),(87,122607224619151),(94,508963388110741521),(96,80273342496881),(97,16980287575),(99,32038674262801896899411984),(100,68726591029300),(102,247613699965983328697571246086),(106,4990076945549871644891738849583251),(107,1044962122512375955),(109,968366839355875478),(110,1044962122512646325),(114,6641589062843662762036),(120,123705796796551),(122,968354193227153521),(139,11141300349),(142,604183958513357732669514055828),(145,56630687506439),(168,8301755493232384573575),(178,8523368657784918950023),(181,9445872500154771898583),(185,633898145016045481903791554720),(191,8117549265121833009292),(197,14610330271413866733609),(217,14429765779),(218,972894630453649558),(219,564567459035597411043312345224),(220,5704802357),(221,125908847091925),(234,88255311515560969450618884),(235,10773348923201055662084),(236,127005539745855),(245,8707908163811694452869),(247,810742502202318980),(248,563003284902903825),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(255,1324083581899038726),(256,1324119320187691014),(258,1031430429688086681),(262,125908376821907),(265,1035923583082487942),(267,4169441597748626833444),(274,8301994206003068993669),(276,1153027618821652640),(277,8449568166842706763911),(278,127008962699433),(281,968391029953863732),(287,123709353918617),(289,7969714099904672596020),(291,127008023134361),(292,132505782591621),(293,5132043909859618844586986777550996),(294,8117526774614708363417),(295,74357239927539943622721671),(297,722987208043732520057752944644),(300,67627347927078),(301,8117553797861740028052),(302,309519165997544756919495245870),(303,102266259734690),(305,62129320009773),(311,46731391868947),(313,184665178586120209),(314,8560226107788530851973),(315,343045172178530189379176481680781819052197),(319,8560329707621384036514),(320,91816133959750),(322,105561438191640),(330,7969961801733610061959),(331,139101174407331),(333,131957436039345),(334,135252078354582),(335,1080995317578129614),(337,123159530176599),(338,563012082606710829),(339,14430150791),(341,17614360175953655691944139750933315588),(350,1153027618351874193),(358,4095641104608263684140),(361,8855301951524280041616),(365,67077793103919),(368,463926292661289037),(371,7748474768760792842387),(373,1040455773166313638),(379,127006345052247),(380,1139529467276443669),(381,103366241058964),(386,8389533775),(388,9039940542793661087897),(389,168798499181412505082586394165698686861370),(390,12752044182),(394,12148121733),(398,959382181498790021),(403,5838888982),(404,15369674915),(411,9445602263833949544608),(412,53332421550148),(414,869298644079460514),(415,106115557081250),(416,1108009217821393103),(417,8449568166842102784136),(419,8214613602077204696530230297436181),(423,8188207151),(424,8117540287059971874949),(426,1080956829100482672),(428,127006345175209),(429,1071984270166769799),(436,9076897068139441995924),(437,139103590605013),(438,972895731106496665),(443,68726724976693),(445,633899657538392573543294845096),(452,80273342496835),(456,972894630654484501),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459212463857246212),(466,1459221259950268420),(473,60480052248614),(476,1026937276964839556),(481,1468229559387799623),(482,1468220762757849094),(483,1468229558850871302),(491,8302007728900203028615),(492,972894627769270405),(494,1126006022332702874),(495,139102583783508),(497,959365686676734004),(499,8892344074404938391697),(501,118211795648564),(503,22541666271249),(504,9003096605238199337156),(506,887297097791094932),(507,7896021699202881994838),(509,963854443031330902),(519,15053020595190753755202),(521,923326993851793540),(523,7121289977150347001936),(524,932334193106534532),(526,9335115478367811158180),(527,986377388634980484),(528,14647097636781151133702),(529,119860593524899),(538,10939588632),(541,121501739540500),(546,1044958823038181538),(551,53331615809551),(553,495443793135919174),(554,9445818439365111021737),(555,9335137996365679403184),(557,131957436039359),(559,5838675987),(560,1031441424804364421),(562,7969925792727800356997),(564,262473817100029646079260827668),(565,9076811516241478590662),(570,56631426015279),(573,74357793388417197140197542),(577,5192893613643958075434050079948852),(578,77379554463065167384281233),(587,959370086871089305),(588,4612140932571314167849),(595,67076719501344),(606,950348592085876873),(610,463926293466570784),(611,563003285104599072),(612,1040449725718372514),(613,127008022667411),(614,9076667374662237569174),(617,990910679573102740),(618,123708816695429),(621,1153045214095073440),(623,18777576767992760172867338799596191776),(626,391858250309730311),(628,486444289657118765),(629,56630687965263),(630,549499634591744047),(631,954847243776589908),(633,999917878962077846),(636,123709488226454),(638,557138912068617926374031491174),(640,309518863655463439163103617068),(648,131956898865302),(649,1459212463857246217),(651,32040297616812779986280454),(655,1787965337627713540),(657,74357203020540446961614998),(660,1567320846489067604),(669,3880499826000807981575817840424163371890720814),(670,127558852821127),(671,119688268305299409180672066),(673,131951194325124),(674,972894630655205523),(675,1103503968993730758),(681,1130522268155822230),(695,121510330744965),(698,53332488618001),(701,4612194980714175078420),(703,8892344075504718577857),(705,1013431976244936864),(707,9445746396616225120463),(714,15436906723),(716,9445746393866840514580),(717,7181475876),(718,3726688205987186515988),(726,1044962122512515238),(727,125908511531156),(730,1062977070777794724),(733,1071984270166614182),(735,7583948862),(745,1071984270166909094),(754,968382232652865668),(758,1107989972004528167),(761,810732054760554512),(762,8302007723402040770693),(763,1108019660899664020),(764,1139543212245418148),(765,391835709247488007),(766,846764701010518156),(772,2150175604047250129907966034575385),(775,33853944789819434383802372),(776,13429788193594314162220),(777,13429788191944442740780),(783,9445818460806594298029),(786,9076694405056497369223),(787,1135039063399170220),(788,1135037413527748780),(791,1024107),(792,1013431426489106595),(801,414377898989232148),(802,5192923329041046888836042277068962),(805,8892375605099149762725),(810,20771378196846996932004104412875571244),(816,1031445275242340500),(817,1031441426750316692),(819,3726683684792017559557),(839,999917878962077875),(842,382835107532316694),(860,106115691282594),(866,138555311210682),(868,3910984495093021786156),(869,563017580164972605),(875,68726725247036),(876,563000534513369133),(878,16980090932),(881,262470492037476332790977060868),(882,562979093835259945),(885,1153060608667254972),(887,382838957232504857),(900,130857387728967),(901,1751936540138848260),(902,14942245541958624911366),(903,1769950938648330244),(904,1787965337157812228),(905,436895896656093206),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,4612194980717128228932),(911,68726725238869),(912,563017030409093165),(913,68726255132717),(914,1010196854899879905402200621122),(915,2150175606465360032561454028734468),(916,3252501),(917,1958013),(918,633901773896568258178059108436),(921,3318043),(922,3350811),(924,3252517),(926,3350821),(927,9335183004320849477782),(929,3252519),(931,3350823),(932,1769972931565568044),(933,37480832969660160073408558),(934,1783483730447679532),(935,441403896880578610),(936,1819512527466643500),(937,1842030525603495980),(940,454889953395154949),(942,14352044320389790793794),(943,14499618272979467206722),(944,14794766178158820032578),(945,123616428407584943495217161),(946,1085494517078237334),(949,3350845),(950,139103053545568),(952,107),(953,3252549),(954,68723436593188),(955,3318085),(957,8412706195644597207193),(959,3252551),(960,3318087),(962,14942340130748496445506),(963,1031448024491663570),(964,14610298737421724516418),(965,68726725288027),(966,9076843046387410583687),(967,1031448024424554706),(970,3800484196624749502471),(972,68009198607271792415768617),(975,968361891083763860),(976,80273342496875),(978,756685010740740136),(979,1026900988382969956),(980,954843394345042004),(982,105562915258500),(983,418872699906048006),(984,1643868844672458756),(986,1134987379439861884),(987,118207835963539),(988,1080944183911415920),(990,963850593599782998),(991,1035908187637710950),(992,684627416702812184),(994,1013430876867518624),(995,1747442840008957956),(999,1008886589873487968),(1005,1139516821348810801),(1006,62129655373895),(1009,9445872508951535780027),(1014,1085493419378417797),(1015,810728206269186100),(1022,7584145446),(1025,9076811514592278274198),(1027,118209446748295),(1029,990898033041555609),(1031,508967788103868508),(1032,127006345101462),(1034,37783101318059662709923844),(1035,1085493418707820751),(1037,117661972725812),(1039,68726255427661),(1041,972895730300928153),(1043,1031448024155627655),(1045,8560081978854747472005),(1046,1040456870329131143),(1048,69521204589670400624230553),(1049,307042076661112988414421516332),(1051,959366238379032738),(1056,486444288650321940),(1063,454917444139106381),(1068,105563385159812),(1075,8389255239),(1079,8892375584755768672420),(1086,68725315878991),(1090,74357793388417197140459718),(1092,454900949786730537),(1094,77380587534779238151790760),(1096,2150098844208105591415719610859524),(1098,2150098844208105591415721020260358),(1099,1157557060663517373),(1100,869299194305052817),(1101,8892362091552226476165),(1103,887298197302730884),(1105,16443228326),(1111,4021867623168180912174),(1118,1567320846489067599),(1124,247613700556247612757293187076),(1128,1044953874766004359),(1129,123709890871488),(1133,319778115947659271),(1137,869299194305052825),(1141,8892371098751481864388),(1142,954843394345042007),(1143,135252682383510),(1144,103366241099909),(1145,1024062),(1146,5839167510),(1147,563009333223923780),(1148,679998),(1149,9002997515050207035540),(1150,1139537711398584407),(1151,1103494072113733764),(1152,130857387729111),(1154,9076667382909178814626),(1155,8389361724),(1156,135802303979668),(1157,9002984002601855647877),(1158,68727060865116),(1159,5839044633),(1160,391835709717291015),(1162,977380085454241844),(1163,4361203391989789400602839052197981),(1164,2271904730338006202848682145497134),(1165,119307280056404),(1166,119307280056406),(1167,135251876954237),(1168,119309897769044),(1169,9003074083391570215081),(1170,8338612924540942352408),(1171,1017919075747807272),(1172,9076843046387410722982),(1173,1040450275608510614),(1174,1024110),(1175,901203),(1176,968383332164452484),(1177,9003024536647971258573),(1178,9335151509363249086574),(1179,544758907138869153593725976708),(1180,14362869845),(1181,815239503753166984),(1182,869296994543542434),(1183,990910679573176468),(1184,1360489753617433827893051737927245455358763014),(1185,1139490979067232343),(1186,636377653753832155586510954692),(1187,7969930302377627287687),(1188,9445872508951536042172),(1190,262470492037476332793191841836),(1191,633901773896662832675353378978),(1192,134153036538003),(1193,1098995419684708499),(1194,135251876823103),(1195,626470506219336878835851903152),(1196,307042076882518952194490089516),(1197,5071211541165059897254848165347368),(1198,55531042119757),(1199,15504023715),(1200,1824030971037630470),(1201,4612176961917619044372),(1202,1044962122311188646),(1203,14363033763),(1204,13355376722),(1205,508967237811183693),(1206,84122639433780),(1207,7584145470),(1208,68726255394893),(1209,1139529467276443796),(1210,134153036538004),(1211,1044953874564694152),(1212,105015844151461),(1213,1153060609002676412),(1214,508963389318750249),(1215,1040424433527996548),(1216,1071984270166769830),(1217,1071984270166769833),(1218,16980025492),(1219,5111761501465225089229584767975557),(1220,954842293423841364),(1221,9297843613625530097688),(1222,810736453881167924),(1223,954851641957023828),(1225,10805780576),(1226,8560158547195238596744),(1227,77380144655278989490151586),(1228,9076770979995400183955),(1229,745534),(1230,14161330326),(1231,507955),(1233,6494033129601170997381),(1234,46733808001044),(1235,963853893275656326),(1236,7969961822625404731524),(1237,62129319837744),(1238,131407076188334),(1239,8560329707623531487365),(1240,8560329674634894262425),(1241,8560158544446727987336),(1242,139103254085719),(1243,5838979094),(1244,972883634532065416),(1245,118209446723734),(1246,73751596254952032952402068),(1247,1085473624411127944),(1248,1108013067185733795),(1249,118761551667348),(1250,7932820611758193541265),(1251,574469467454236214166309511188),(1252,8389492796),(1253,15905824828),(1254,972865490711019653),(1255,1044961022799683748),(1256,127558852329559),(1257,127558852304982),(1258,139102583685172),(1259,2150190453584585897409895756611588),(1260,623995533130310267332200071364),(1261,29140346839060),(1262,9334921801040624165026),(1263,32040223973969267557703684),(1264,127008023158934),(1265,9335151507164830122189),(1266,1438954134037080383492),(1267,463926291520200745),(1268,16980025491),(1269,2056254),(1270,2056342),(1271,454892702644117542),(1272,70126220694607953212260484),(1273,16980025477),(1274,8389492828),(1275,76473634987712128990462130),(1276,486444289657053225),(1277,123314344747336099095494722),(1278,62128916791313),(1279,67626139820052),(1280,123709890871459),(1281,414377898519330836),(1282,633901773564567414845756317716),(1283,633901471333153050184327233708),(1284,436871705521209361),(1285,74357940935341591244529842),(1286,53332421550112),(1287,563017029805252677),(1288,134153036538020),(1289,73752777004220177328578708),(1290,1099004215777730733),(1292,108312969494662),(1293,981902929958592674),(1294,9335137974922249576610),(1295,382843355278901268),(1296,1098977826827509908),(1297,382835108740366361),(1298,8117414157133347430533),(1299,6510215193),(1300,1085495066498506915),(1301,108307600261140),(1303,534850247008244319655849689222),(1304,2150185501824502583400235148558340),(1305,77380587593330981445533858),(1307,127006345150599),(1308,238713322789208069),(1309,8560325201823538774068),(1310,81915763957782),(1311,1031448573777354885),(1312,8187682863),(1314,1777731),(1315,563017031214735452),(1316,238708374114467845),(1318,6107619350),(1319,20771479621279251839931340023090495532),(1320,1031445275444158597),(1321,9224480056518695886995),(1322,127006479278120),(1323,8560104498502420471974),(1324,98833855195094783976112194),(1325,1013427027099984005),(1326,139104395993241),(1327,122060220833945),(1328,563017031214342189),(1329,69823325080296518278488088),(1330,67625669918740),(1331,544758907138594382882588139556),(1332,68010194893611054185111712),(1333,8560262142083107954821),(1334,9002984003701568995476),(1336,1080947480365555736),(1337,463926289976598566),(1338,8188207207),(1339,569521335144996176270544142472),(1340,1107991623152009366),(1341,4575269945379467411500),(1342,9076811514592278274246),(1343,574469467897412983883866095668),(1344,118761685827731),(1345,563009333827960868),(1347,1080990919531282601),(1348,9003038032051945513128),(1349,9076694398458353827972),(1350,563012082741321769),(1351,131957435981998),(1353,33551491928950896100589612),(1355,7859069664260307075112),(1356,1573027),(1357,8412706206639713484953),(1358,7584145475),(1360,132506252222626),(1361,62129655570480),(1362,67627549253702),(1363,9445872500154570481824),(1364,14429741209),(1365,77380144799408473029337248),(1366,9445746394416664912032),(1367,9445746396066469306528),(1368,118757994471557),(1369,563017031214735420),(1370,8265100695865148883040),(1371,454892702778163205),(1372,1564797),(1373,463893304023654407),(1374,811070),(1375,972865490711134341),(1377,3689691126247949647876),(1378,1040424433796546693),(1379,9445818439364976591008),(1380,127006345150639),(1383,1085473624411103385),(1384,77380587521266241387331744),(1385,103366240837765),(1387,1080990368634101844),(1388,810731501649297431),(1389,9076843046387410083975),(1390,59380405968901),(1391,534854477731978009061391564837),(1392,12027772588649064611918),(1393,75566940623003356736667826),(1394,8302021240249378193558),(1395,9445818439364506828960),(1396,1139543209829335193),(1397,127005539614855),(1398,490925348289396781),(1399,9261364533069014925476),(1400,1031423832416747653),(1401,135255970693295),(1402,141304224686176),(1403,60480052568102),(1405,8560329700476370092167),(1406,139101174259764),(1407,50583239294995),(1408,1153027619224289430),(1409,8117414159882596286597),(1410,56631627399206),(1411,563012082607071317),(1412,106114617516182),(1413,32040297760950510600962124),(1414,8855121781692070961176),(1415,7584145495),(1416,50583239565331),(1417,1139516821281816738),(1418,1842040421409570860),(1419,1080969473349263401),(1420,55531578957860),(1422,125355601207437),(1423,1098984424098644121),(1424,1080990366486618164),(1425,70125667260755597067354244),(1426,454892702778335252),(1427,7785287196512965771396),(1428,138550545596468),(1429,756688860172288040),(1430,810732055700734004),(1431,549493036447842323),(1432,508929300297359377),(1433,454896551270432809),(1434,9445602263832338890897),(1436,9445746396616023343249),(1437,761196308224704647),(1438,2292184664061616232033422217412674),(1439,4612194980714644938793),(1440,1098981675319574661),(1441,401455),(1442,120960574849177),(1443,68916889132202542184530068),(1444,1135033562015080500),(1445,508960090381459488),(1447,9335137994714264248482),(1448,9003096602489420095684),(1449,88859811093664354722414601),(1450,47833453633555),(1451,563012082607079492),(1452,91820294275113),(1453,901171),(1454,869296994543485073),(1455,869291495843684413),(1456,62129319895065),(1457,1031445275242807444),(1458,123314603042287727034376258),(1459,436862909092601864),(1460,7822234720708013883476),(1461,901211),(1462,65894242622850079749456006),(1463,138553766846531),(1465,1837514832556367876),(1466,75319768064038),(1467,563003285440167968),(1468,1035951067785732192),(1469,495452588557590569),(1471,50583642480660),(1472,81915763957768),(1473,1010193228270035548700827729965),(1474,4612172457768168833068),(1475,7584145499),(1476,9297848146915528573052),(1478,119860593524928),(1479,68727060865084),(1480,508960089911697440),(1481,25389877416323669033009156),(1482,1026918033095172228),(1484,307041169708493863709275947074),(1485,62129320009766),(1486,1139531666433941652),(1487,12684599388),(1488,9003002018649834406069),(1489,626468994877572400713564594212),(1490,62129320009798),(1491,1324083581899038729),(1493,9445872502353861918882),(1494,936845490254913669),(1495,9003096605238333579460),(1496,127008962683044),(1497,869298093987987566),(1498,116560312852532),(1499,59),(1500,68725651243067),(1501,14647097636780345917465),(1502,1013429225250824244),(1503,76171182081789450612244640),(1504,6510313497),(1505,67077591769147),(1506,25390246427772384673071110),(1507,307042983687519092713074475052),(1508,134153372082324),(1510,106115020128404),(1511,33853833920188962826453008),(1512,118210252152982),(1513,2292179712301200800060995304554512),(1514,277330608654923736974124138512),(1515,127008492937429),(1516,999917878962176153),(1517,3099395315889445421062),(1518,1108007568553975958),(1519,83015275585544),(1520,7382483003),(1521,1135025313731870844),(1522,132506252386497),(1523,114905475416096),(1524,1459212464192790532),(1526,59380540940324),(1527,8560329687829369372808),(1529,1085473625552068770),(1530,59380540940356),(1531,139101174407332),(1532,1139543209829220512),(1534,168797668150216573936684183442075429158916),(1535,901167),(1536,69823768085966836678950964),(1537,56631627014151),(1538,8892375587506359509128),(1539,124801818337316),(1540,14161207383),(1541,277332120402588641210264829996),(1542,1044953874094424145),(1543,30528476340580330452099078),(1545,14295769269),(1546,1958010),(1547,77378373745324965554774164),(1548,47830903496712),(1549,463926292795170823),(1550,9335178535360133824705),(1551,15034212557),(1552,8560329700476840444040),(1553,8892371093803612373128),(1554,7969961813278951940243),(1555,9335137994714264223906),(1556,563009883315085344),(1557,68725986992160),(1558,123709689569415),(1560,1153027620096835729),(1561,1080983771162443888),(1562,1153060605781328048),(1563,8560262142083711697029),(1565,1044953874766020741),(1566,8855396506223854534768),(1568,972890232742617221),(1570,122060287959175),(1571,69823657410009289765077124),(1572,564565947730748943468252504199),(1573,6644490262),(1576,14227832899),(1579,56631426162767),(1580,463924644199129120),(1582,1107991623152033961),(1583,8560104498502151766149),(1585,119859250946199),(1588,8389533799),(1589,563012083211083824),(1590,9003042553245503996057),(1591,972877036053012613),(1594,15089733919008555704326),(1595,382843355748802585),(1596,972895727750684820),(1599,544758907138869153593524551812),(1600,127004734316631),(1601,117110941851801),(1602,6510313489),(1604,9113718510237695410329),(1605,972865490711117959),(1608,9445818456959444689056),(1612,9076870068535266099366),(1613,9003096605238333579428),(1615,9076770979996407218326),(1616,508967237542346769),(1617,8188207183),(1619,53332421533776),(1620,743162665241452636),(1621,62127776063527),(1624,1139543209829220505),(1625,65894242622850078675615876),(1626,42540184500304883287636205883685912752),(1627,125906229543045),(1628,68725987041312),(1629,8389509182),(1631,7583981647),(1632,9003002018649834406021),(1633,972895727280791687),(1634,1098984424098644101),(1635,7584096273),(1636,7969952820925654245509),(1637,9445818456959444811991),(1638,120960776315013),(1639,7248584771),(1640,123615875086324775648419849),(1641,1108018014988288207),(1642,712771),(1646,127005539770518),(1648,55529833930793),(1649,70126147096801536703266948),(1650,238713322386694149),(1651,67077793480751),(1653,972883632652976264),(1658,1031443076219551892),(1659,959366238378950809),(1661,9335151498367663227013),(1663,9076770979996205965462),(1668,139102651064525),(1669,62128916733969),(1671,8892375597402702774408),(1672,17614319690372888063741565640496234533),(1673,14026547292),(1674,9003024536647971258516),(1675,7583809583),(1678,1031448024491663508),(1679,1031445275242569881),(1680,9003002018649833898131),(1681,139104060448961),(1686,7969930297429825101957),(1687,508967238280519717),(1689,77380144848956866029813934),(1691,2292162378722577750530310229311524),(1692,9335151498367663227076),(1693,127008694296791),(1694,1062977070777794597),(1696,8228220748206714683528),(1698,7382687769),(1699,141303419248764),(1700,9335178535360133562461),(1701,3763487110841554223108),(1703,1107983376009314367),(1705,8892375602351109079176),(1706,125906229428372),(1707,972865490711134343),(1708,118757994471559),(1709,925743),(1710,62129655119919),(1713,968378385436033174),(1714,123160269398222),(1715,84122639843412),(1716,127006345150630),(1720,10847149439983603220486),(1721,127008962560169),(1724,563003285440069692),(1725,981897982155882520),(1726,8388993063),(1727,123709890871443),(1728,76473413523137769741950997),(1729,1080985420899663984),(1730,563017029805056045),(1732,9002826357370961207429),(1733,5839142937),(1734,720660063086346385),(1735,1013431976379072665),(1736,215426957340324857445020123140),(1737,1153060608667312321),(1738,1468229559052197894),(1739,382838957635182617),(1740,139102651064468),(1741,1022438075987951764),(1742,125906229338245),(1743,6510190624),(1749,131956831281231),(1750,135252078149757),(1751,9445818456959310536864),(1754,2515281262251981731508037960171586),(1755,8560158544446727987353),(1758,382835107062530056),(1759,596758434119235748101247860910),(1761,8892402627796626940069),(1763,32038674249289998237229062),(1764,1008926177124515936),(1767,122060287959187),(1768,1044931881915957381),(1769,77379554481079565961142425),(1770,1153045212618367138),(1773,105563384938548),(1774,262472305979671137239970709570),(1776,120960574496901),(1779,121501739794500),(1781,135252682358823),(1782,1035947774888738918),(1783,132506520756388),(1784,130857387729065),(1787,55531914371117),(1792,1108003717779865753),(1794,972865490711134355),(1795,70126184012817578937352326),(1796,972865490711109768),(1797,2150190453584401461496005454520324),(1799,14610321264217631965228),(1802,1328598175166021636),(1803,2535576054278599099717986134999084),(1805,279807395833728110513388732462),(1806,981897982156013608),(1807,9445602263832808669344),(1809,7231862348606625349765),(1811,8188125263),(1812,97926090784100854744162325),(1813,563017030879060045),(1814,36876370046332150395273232),(1815,8264952076524132671509),(1816,56631627382820),(1817,8855247886883912065045),(1818,8412526029114077519893),(1820,9445818463006959730857),(1821,563012082606833700),(1822,65288193085858804795473960),(1824,144128933447737351),(1825,3136216737647807332357),(1827,125906699329705),(1828,1112516666678870180),(1829,2535563671855448907461402672087084),(1830,508960090381033489),(1831,1139510221728694296),(1832,563000537063768090),(1834,4575269945379467411493),(1837,8302030248547540205592),(1838,127005741097110),(1840,262474421489161483201370275844),(1841,2028451434957260068077355105665030),(1842,4575269946479180365861),(1847,436871705521192977),(1849,382835107800752147),(1851,132506654990502),(1852,851279296895164548),(1853,1040437628338716822),(1856,1044961022799421573),(1861,633901773675301922483341738146),(1863,1139544861982810300),(1864,626473529050466816413817733282),(1866,184665178586136583),(1867,30830043577577798159613956),(1870,139103590523025),(1872,6107619353),(1874,8560226112736332939399),(1878,508967235126427693),(1879,123709689569413),(1880,238718270792957957),(1881,65287897906426778783719557),(1882,15235268758),(1884,1153060608063275196),(1888,29139474219027),(1893,1139531116745236676),(1894,139102718173331),(1899,6107619398),(1902,53332152623124),(1903,486445391383273513),(1904,53332153065504),(1905,32989308690452),(1906,14831853593),(1907,127004733792278),(1909,1108012513066934295),(1911,1085473624411127961),(1914,14161526950),(1915,73752444949306707704856724),(1916,6644490310),(1918,5839044659),(1919,33853833920188962692194320),(1922,887268506998317097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f635783db0f19 0x5c1a2863f0c4d 0x28641da83030b66 0x1a9c2c983930082) (w 0x1f3c48b89f4865b 0x1ee430a87b509fa 0x17fc07a84130832 0xcb42db85b103da)) (q (w 0x83c13f825f1416 0x16f42e885cd1382 0x35c35382dd0d5e 0xf3c2c980dd047a) (w 0x1ec41a40d781ba 0x3d625789f681bb 0x116a06bc5d901ad 0x1574376420f88ce))) (q (q (w 0x1ae419e8a1484ff 0x43c2a1432d8d4e 0x12ce09b8aea876b 0x116e2ea845b062d) (w 0x1fca1dac0fd0769 0x2112290c7f1001e 0x16464218557801e 0x95e54782570d89)) (q (w 0x169e24f85311ca1 0x16a607d810b0831 0x8dc2eac2e312f1 0x26c404a8cdd061a) (w 0x14341ec461b8bc2 0x150c2ee840287b3 0x101a313c3950726 0x82430d463d8912)))) (q (q (q (w 0x18fe18d88ae8c37 0x21844348b5710d5 0x191e0d784848c83 0x6f430a85e30839) (w 0x1ee03d88350386 0x70e47982931259 0x26ba057c2a1015d 0x2b3c06e42a18bb6)) (q (w 0x192651480dc883b 0x254a1fdc13307f5 0x44c1f146c38d52 0x1b7e0ce8a2487c7) (w 0x2772374c69f13c5 0xa5c50e4731852e 0x1d6e3528c6c852f 0x161a3c6c5091265))) (q (q (w 0x12bc12745878a06 0x12be28188ea849f 0xcb213fc6a104fd 0x1bf4519432d86ce) (w 0x1f2e37e8e8a8f73 0x256241acd1f1535 0x4bc14a48af8bde 0x239e2438c00852b)) (q (w 0x302a2f7c5ef0c7d 0x1a24748463f8be2 0x13f621184fc91d7 0x1912481c0e31d81) (w 0x10a46da46458dfa 0x24ce04689869227 0x24fa10bc59b042d 0xa64058493f81fe))))) (q (q (q (q (w 0x295a058c0c5017e 0xd641b286b9127a 0x1d4205fc6490412 0xea45a840c585b6) (w 0x15fe2a4857e8533 0x150a4a5c3b10801 0x1ad429d4953802e 0x1b5229dc75d0f36)) (q (w 0xea427e479b8a6a 0x16f425780471a76 0xe5c1b640478c9a 0x279c462436d872a) (w 0x1ae418744af9186 0x24e649c887089fb 0xa4c327844d0c7d 0x23cc49685711526))) (q (q (w 0x17641d885b692b3 0x164c2ec8928930f 0x42417d49298d5a 0x268607f8d209323) (w 0x26be03980eb028d 0x26c600780c31155 0x22e24e0c6ff10f1 0x161c6f649b19362)) (q (w 0x2b440d3887893bb 0x278c1a9887893c7 0x26c42ad816b13ba 0x27064d885031382) (w 0x10a4207852f08f1 0x2776226892c8853 0x103a4f1c1371ac5 0x30c42149f78ed6)))) (q (q (q (w 0xa4c2e54a0b90a6 0xb7465b4a15851a 0x28762aa8ccc942f 0x20aa3c7c4ab0f1d) (w 0x3e43da482b811a 0x79411c41098212 0x28a65588b88944b 0x9da516c54d16c5)) (q (w 0x9de2c98bb1075a 0x9da519c1970289 0x2c7c44042778d4a 0x355a51ac6a905ba) (w 0x26ea521c1310a0e 0x24ec02f89bb85ba 0x22cc00788c10262 0x4cc3cf493b946a))) (q (q (w 0x3c460893b0212 0x2202084ca351166 0x2fba084c109033e 0x24f44d1479f8412) (w 0x52a49dc3650d72 0x131a4d1c14519a2 0x41c0ad44c796ca 0x183431c86c8946b)) (q (w 0x27d436a892d176e 0x1ad40d384830a56 0x21ac281870110ca 0x120e2ee8863000e) (w 0x120e2418be51035 0x292e3068df71391 0x164c5d88b590b9d 0xe6c3204a578bb2)))))) (q (q (q (q (q (w 0x2c2c5a286610cee 0x2194295852f12da 0x21a4237847310d6 0x19cc35b8b0a8cc3) (w 0x11cc23786610da2 0x21ac43488650cba 0xf4c1ad4661801e 0x21aa1adc62b1642)) (q (w 0x1d743e34a6f800e 0x73c35b86cb0f8f 0x18045418a470dae 0x14d40ca84788d6f) (w 0x11343ae8791121a 0x215c4328c6b0cba 0x29bc300871f103e 0x1b5e5db86c88d97))) (q (q (w 0x1d7615682b1171e 0x1b2e53788650d96 0x1ad45dd8ca30f11 0x1b2c38f885710ca) (w 0x1b2e5378601103e 0x73c10d8b930295 0x268c3bc85128f23 0x268e4888bdb178a)) (q (w 0x2d544d18ef90b41 0x10243ee83eb10ba 0x29bc42d860110ae 0x25c43c8865c8813) (w 0x2d5476b871b081e 0x1b2c300885710ca 0x1e465378911039e 0x24443c8845f1a95)))) (q (q (q (w 0x10260e786cb0812 0x38ec58c845f1345 0x180442b84091506 0x216c1f5885d14de) (w 0x1e460cb84098d96 0x1c5c11087450401 0x3b5c27180570282 0x113435b8ddd0a2a)) (q (w 0x1d64635865d12e2 0x1e44300885710ca 0xfac42e8a6f08be 0x1d74365885b0812) (w 0x5063f48a6f10ca 0x38ea100c52b13e9 0x1b2411f81c90736 0x217c5c78d5d005a))) (q (q (w 0x219426e881b0cc2 0x29bc30086c70c9a 0x1d8c11144098282 0x1b2465181c9081e) (w 0x2e3c479834f0636 0x215c43285390d6a 0x8cc42d86010e3e 0x29bc0a0840910ba)) (q (w 0x392a204ca6f121a 0x328c5c28b8f005a 0x180442b88650d6a 0x102415882ad14de) (w 0x1ade4868a6e8cc3 0x16842d1891515bd 0x180442d86710d9a 0x198453786b712da))))) (q (q (q (q (w 0x1b5c55946618282 0xac415688650cc2 0x29ba204ca6f0812 0x216a204c409151a) (w 0x19862958535168a 0x25343bb871f17d1 0x2eea35bc4270ea2 0x23461b46cb832a)) (q (w 0xf440488a2e8d9b 0x338c01b89ce8daf 0x774562475d8d2e 0x63c0298d948ec7) (w 0x1e2439a877f02be 0x243c2538a27081e 0x16f41b0812108be 0x14bc43288570d6a))) (q (q (w 0x4ec47e886b0a6e 0x4ec47e886b11e6 0x17bc36a40538ae6 0x14a2f7c6b513ea) (w 0x18ac6a24053832e 0x8242ef85bb0e6b 0x21ac3578209123e 0x1e46434813b11fa)) (q (w 0x216c38087991b5d 0x217c41d8869001e 0x216c2aa879110aa 0x338a3c8c85f001e) (w 0x2764208878d0086 0x164c5d883ad0bb2 0x20ec0a088610d4a 0x506284864d0b7a)))) (q (q (q (w 0x14f412b8a530fdd 0x37c41508d730f1e 0x178435786a50b26 0x17841ad8d4484af) (w 0x217c007885b0282 0x23f402987910c9a 0x48462542a18276 0x134c1cd864106b7)) (q (w 0x95c2aa82a107c6 0x1e4432685090282 0x14c42f800f10b6 0x1ada029c13b11fa) (w 0x1bd432b836306c2 0x190465183a11496 0x163435a862b0c02 0xbac435898310c2))) (q (q (w 0x1c1e7822d0bc2 0xfac42d885710ca 0x14c434820910ba 0x4dc1ed87648283) (w 0xb2c0d98dd10fde 0x50442a85df0412 0x2ca20a0c05310ba 0x2184480862b000e)) (q (w 0x2f02116c05310ba 0x2a0453f42578a6a 0x322150c50311ce 0xa8442f82eb8a6a) (w 0x24b431589810422 0x102443488650bba 0x21741f5885b079e 0x50441d822d14de))))))) (q (q (q (q (q (q (w 0x159c6c7405380a6 0x2ae4188414187aa 0x2afc3f7822d85ca 0x4cc357898d052a) (w 0x217c02987e90a0a 0xf56003886b0543 0x3ec3f78211022d 0x1fa42858b2d02aa)) (q (w 0x302426b43db80a6 0xf6c08583b7157e 0x216c28586a5131a 0x1fa41ea885d001e) (w 0x217c003886b00a6 0x2cb41a8822487ab 0xb1c36a8e7b0a56 0x1c0456383850662))) (q (q (w 0x23cc42a898d06be 0x1fa435a885f1012 0x14c3f48bbd00a6 0xf54430840910d2) (w 0xd4642f800710d6 0x21ac1a882a11035 0xbac43542a1800e 0x216c1508865000e)) (q (w 0x8441ec87ee800f 0xd7c188830d05ca 0x275443586af11e6 0x14c3f480070466) (w 0x24b41df863e8543 0x12943a6871109ce 0x23cc271836106c6 0x215c43288610812)))) (q (q (q (w 0x136429580c885d7 0xedc43284e30936 0x2754435885d0d4a 0x168a1a8c10b0466) (w 0x138c30681c90cee 0x941a8886105d6 0x16f41508119165a 0x8cc4ea886b10ba)) (q (w 0x1e02987e9000e 0x186a0e4cab905ed 0x20240e4885d0266 0x20ec10480530fd2) (w 0x25fa003ca6f000e 0x3aca029c2090ec6 0x17b433e41c98206 0x2872119c58f15ee))) (q (q (w 0x9c73042a18a12 0x1fa448a81b485d7 0x215427181190242 0xd4600784dd1036) (w 0x6144eb86cf0645 0x139c58285710312 0x250473084eb18b2 0x19ec33984a3094a)) (q (w 0x182c30681cf06a2 0x163c60d8bf51c62 0x21941cd83ad10c2 0x206c4ea886b10ae) (w 0x61626e800710c6 0x73e0038e2710c5 0x18340fd8bb71299 0xac01885a3043e))))) (q (q (q (q (w 0x215c43289410f8e 0x128c33b867b001e 0x73c00388631836 0x13744ea886b0ce6) (w 0x14dc4b88570839f 0x13744ea886b039e 0x15c421586d0839f 0x17cc12143238a6e)) (q (w 0x1fa40c98199122a 0x1fa2121cbc10ae6 0x13643ad80e11dba 0x126c0e788610d4a) (w 0x14ac0c284dd1036 0x138a0e7c00f0486 0x90c0e7866115b2 0x13744ea886b030a))) (q (q (w 0x117c1754185801e 0x73e0cb890f0242 0x73c3f4819f01c9 0x12d412185370a5e) (w 0x21940c2883b176a 0x21ac42a800710c6 0xd0a072c4dd13aa 0x3220c2c4950126)) (q (w 0xfac42d853510ca 0x39653780e510ba 0x8a20b9c6fd02e5 0x23451242298e06) (w 0x120c2f188608487 0x217c0038a3a85d7 0x2154175885501ca 0x2d22175c0e510be)))) (q (q (q (w 0xbac4348855001a 0x1e072885f000e 0x31a072c5d904ed 0x9de32b865b04ce) (w 0x1a8c5a78a8917e5 0x2232175c2cb069a 0x11d438a43439292 0x18445e387ab1336)) (q (w 0x1a1a8c58f17da 0x10b45074385867a 0xefe00788a8876f 0x242447743d58186) (w 0x132420143db8696 0x5960b2854287c7 0x33da1f5caa514e9 0x21f4585440985ba))) (q (q (w 0x120e1a580068857 0x128e460800f1165 0xbae1a682eb070d 0x2f6a26bc075179d) (w 0x3fc2a144d9876e 0x44448544eb8222 0x17ce19a8a928bdb 0x30c30dc00f1161)) (q (w 0x36045ce88b08c83 0x2ee2330c0e101da 0x186c45f46b78666 0x183e217860e8eb7) (w 0x14ac3678f0509a5 0x309452185428ec7 0xf341fe476598de 0x1d9628387648f1b)))))) (q (q (q (q (q (w 0x4d42a18a3d15e1 0xb745e88119026e 0x22c23c8c0dd065a 0x22fc3ccc00f1826) (w 0x1e463ff87910f57 0x1d6e0d986c30eb5 0x1a244848169065d 0x26544d9836f09fa)) (q (w 0xb743ad8355046e 0x23a20b4c0dd0696 0x23bc1af873111e6 0x3c45f86b1026a) (w 0x23c42a186c31162 0x5a61a58169040e 0x1d6c11383b505f5 0x23c400342278032))) (q (q (w 0xb7440387aa865f 0x80c1174689800e 0x784197833d06ea 0x1a2406e83550a86) (w 0xd2c113432f800e 0x5a60038169065e 0x28cc03880731b21 0x3c0908c1909c6)) (q (w 0x1e440b488510132 0x2274003819f0ffe 0x23720b4c1931196 0x16bc4f088d513ce) (w 0x3b445f8bdb1162 0x48408d811f01c2 0x282473781f10232 0x64c47481a30fbe)))) (q (q (q (w 0x9cc3ef41f190a2 0x198442881930346 0x5a40f88641117e 0x150a0f8c8cb0ffe) (w 0x20c404d822785ca 0x4cc25489e107b2 0x67c0f842738a0e 0x31741ee804483e3)) (q (w 0x1a1c0b6817702f2 0x17b466681110d02 0x3741aa8543075e 0x270c0b18a1a808b) (w 0x11407f87b71502 0x37427f84a90136 0xb3437c40458d62 0xd7c4cd85730a66))) (q (q (w 0x29e418888dd04c2 0x4c172813512fe 0x58e358889d01ba 0x1ac18680af09f5) (w 0x150c593820707a2 0x1e22035c6b101ba 0x147c2c7853318b2 0x266c0a288d50ae6)) (q (w 0x14c41588dd0bce 0x3741af86b906de 0x940c9889d11c2 0x3164506840e80a7) (w 0x47c2c7839d0e36 0x51446a8bf50236 0x20ac14185e70bfe 0x97c46e80a303ba))))) (q (q (q (q (w 0xc341718209127a 0x1ac01280530622 0x238406e8b09067e 0xd5407686b1113a) (w 0x14e0d1819302c6 0x64c02981190d29 0x67c3ff80451162 0x116465816903e2)) (q (w 0x112c02781cf1a95 0x139c22f85771b3e 0x14e65c8149004e 0x22fc320812111d2) (w 0x64c0cf87ff008a 0x8a2022c8cb11c2 0x292a035c04501ba 0x6ec54988d50b1e))) (q (q (w 0x360c4968bb70a5e 0x237467f85731b3e 0x1ac44f084ff0952 0x227408c8121117e) (w 0x10a2051c8e9032e 0x24b45e08a27089a 0x1c4387871b0f26 0x5140a4802701c6)) (q (w 0x95c45880a307de 0x2274470806b10a2 0x9e46588e9032e 0x19d43398b251cc5) (w 0x9bc5dd8789094e 0x51408f8a0d1b3e 0x2a4c5d9406b832e 0x237426682610582)))) (q (q (q (w 0x1ac4288b090a22 0x2edc6cf8a0d0232 0x238406e8353028a 0x19843588197113a) (w 0x150a051c641117e 0x33042b4859501aa 0x2f7467f81bb173a 0x15cc08c852b13c2)) (q (w 0x12a4350809b028a 0x198405188b109fe 0x9c32088bf0d62 0x9e02288cb032e) (w 0xb9426584b11061 0x290c06d8abf0a86 0x24da051c1330a0e 0x6d4083852b1562))) (q (q (w 0x30ac45885730a1a 0x1c0c15e87df0332 0x190447488cb01ba 0x9c3ff80a3117e) (w 0x125c30d4027808a 0x19043818b01067a 0xb7406e8765117e 0x1cc449e8bbe815f)) (q (w 0x2f44428890506ca 0x37445f80990d62 0x2e545df40d59196 0xcf417e8b411c3e) (w 0x1c0c4588b010d52 0x1e4406a8641001e 0x37405787ff032e 0x23c2057c8cb05ba)))))))) (q (q (q (q (q (q (q (w 0x4d44288543120a 0x22fc04c86b1026e 0x1e4460988b1001e 0x35606e87ff032e) (w 0x150c637850d0c35 0x1d94097812b117e 0x9c00380af01aa 0x552013c8cb008a)) (q (w 0x1162868d59187a 0x2be00782a11161 0x1c4206ac2d9165d 0x235409189e7073e) (w 0x1e1c31f874d1526 0x70c24d88670dca 0x117c27184e7064e 0x4847508d45176e))) (q (q (w 0x227447080070aaa 0x3c458800d11d2 0x1a402f83fe81b7 0x36e3cc80da80d3) (w 0x6ec6b1828111a9 0x2374479855106be 0x24ac40183bb1436 0x37417281351502)) (q (w 0x12a4358850311d2 0x48e2818a1c8237 0x12a404d811b0a86 0x17ca08dc503001a) (w 0x24b44e483770e3e 0x22742ac80a50bfe 0x2960038487084a 0x3447488dd142e)))) (q (q (q (w 0x176461d41639162 0x140c2438163079e 0x5240ca87de82c7 0xffc08c806d010e) (w 0x30cc50d847d09f2 0x5a61d8850301ba 0x1f7c249809d0161 0x36f41f7819300da)) (q (w 0x285c0038e33028a 0x5a420d88030232 0x1ac4281813b02c6 0x101a0b1c0111162) (w 0x6bc04380b1007a 0x4641f787df0926 0x37422280110a06 0x7e44dd80a4807b))) (q (q (w 0xeac1fe83bb160a 0xf44018c33090e 0x37446e85eb088a 0x140c10a800d11d2) (w 0x58c46a88b10d62 0x38cc0a5403d8236 0xd7c0ca806d11de 0x310447983ff0fbe)) (q (w 0x13e461984870756 0x23a435885030276 0x126c6f340a5801a 0x30cc1cd83410f8a) (w 0x6bc0438c4107fe 0x4641f787df0926 0xf469d83cf014a 0x46c45886b10a06))))) (q (q (q (q (w 0x4dc09a8542807b 0x1b9472584be814b 0x17246d586790cee 0x7e40038e33125a) (w 0xd841b18d6311de 0xeec46e88f306be 0xb942588a811256 0x34474889d11c2)) (q (w 0x28aa0b1c6b10a06 0x358c47780691c66 0x126c35a86f706be 0x58c2a1809b0d36) (w 0x13e44018c33090e 0x46c458803d014a 0x36c45f85030d62 0xf609d800d11d2))) (q (q (w 0x26a41e8822d0a85 0x23a428186b1014a 0x2ae447440db801a 0x12b407f80de8237) (w 0x37c0698d1481bf 0xb9425683110cfe 0x142418682070a86 0x22fc08d800f1162)) (q (w 0x228a069c00d01b6 0x6044d0833f0406 0x34406c81a70aaa 0x3c458850901ba) (w 0x3406d88bf0236 0x398206fc85101a6 0x117c273860b03a6 0x23745fa8e311d42)))) (q (q (q (w 0x134446a882d0736 0x304c2aa80070f0e 0x22c428488e911c2 0x228c0698119001e) (w 0x22fc08d82071dea 0x37c2a1800d01b6 0x2bc45f40d390a2 0x10c51188b0815f)) (q (w 0x1c49e822f038a 0xc3c16a82dd05c6 0xf2458281f91276 0x140c04680dd0776) (w 0x38cc26040438d62 0x10462e88b1137a 0x11ac2a3849b0736 0x159c1a083ff0d1e))) (q (q (w 0x29f42fa8c3308fa 0x140c046813b01ba 0x179c49940db8d62 0x237402180da81bb) (w 0x3428180dd11aa 0x36e2f0879e8087 0x23406d8043015d 0xf601e885101a6)) (q (w 0x296c021c12b0a85 0x22fc00788b1008a 0x1160d680f10146 0x9c022803d0ffd) (w 0xf64cb837a804f 0x30ea022c4410c51 0x187a051c5dd079e 0x5455040af858e)))))) (q (q (q (q (q (w 0x210c1f787d081a7 0x200206dc00f0242 0x14742c540dd93ea 0x3b450140df8b12) (w 0x34e06980268237 0x2a820b1c39b1a79 0x5a60138be512ce 0x5e638086491ba9)) (q (w 0x4d42f2839507f9 0xe4c1fe41f1826e 0x200c50d801d0042 0x1ac4281844503e2) (w 0x108c32380968453 0x6c2818a7d080a 0x108c2b2857e845b 0x8a4554822d0792))) (q (q (w 0x1ac4248870102f2 0x191c06f842282f3 0x200c211422d835e 0x29dc1f783c90232) (w 0x1f0411680970046 0x7c00d8aa9100a 0x8b61dc85030d62 0xf9c2958dbd0191)) (q (w 0x13dc03680970232 0x1f041ca839714ee 0xa0628187a90f6a 0x4d454088031435) (w 0x72166c6b10a06 0x140c09b824f09f2 0xcc424c424f8d62 0x2b9c2958383000e)))) (q (q (q (w 0x6bc1678b3906be 0x29dc140809711e6 0x1ed43d383950f4a 0x17a42f185dd06da) (w 0x3411482cd0726 0x1ac428184910e02 0x332a0d7c24f0ee2 0xd0421186310aca)) (q (w 0x177411642298952 0x8a40bc85e30bd2 0x1c040b486b1035e 0x34e06980270922) (w 0x1c0428181a71559 0x17744e941698922 0x6be2f4864882f3 0x8a645c800f1155))) (q (q (w 0x1f4a116c1a71921 0x36e06d884507de 0x1044380856b0459 0x9c0698169082a) (w 0x5a619889ca81a7 0xc8c4ac81870b4d 0x1ad4479802d0ae6 0x8b629a89f504da)) (q (w 0x1a140cc13000d 0xd341a1432f929e 0xbd214bc6fd052e 0xd0e19a89c904d6) (w 0xd363538a3d12e9 0x14e090819700a5 0x14a1aac3631299 0x4d46d6436f915a))))) (q (q (q (q (w 0x210c47888070f52 0x1ac41a582dd0132 0x2f421bdcc13114a 0xdec196834d0232) (w 0x20640cb836f114a 0x2f0429a8c130696 0x304c251434d800e 0x32dc5f18bd086df)) (q (w 0xdee41c82dd065a 0x3f426681db1799 0x317447887b517c6 0xdec04c8853100e) (w 0xdbc26e86b10696 0x1c16e834d1072 0x4260848800869b 0x1fc429a87fb0191))) (q (q (w 0x84a1bdc0071826 0x79c4c843838996 0xe7e55c83da83cf 0xeae4798b5f120d) (w 0x1c1bd8105073d 0xdf40a78b22873f 0x8e4183833d03c2 0x107477780950406)) (q (w 0x19aa0a7c2cb0bd2 0x1dc406443078492 0x53c102877b0a56 0xd34084837b073e) (w 0xd3600382dd004e 0x36da1bdcc830545 0xe0c1b6439f8bd2 0x11fc1dc80688707)))) (q (q (q (w 0xf446228523183e 0x79c24b839f0706 0xa74266832d067a 0x24743588bd11376) (w 0x208416e837b116a 0x114579830680d3 0xde41ba833d0956 0x322418e8c6f1b12)) (q (w 0x246c3548497106a 0x1f3c6ce800f114e 0x4bc095814f116a 0x208416e80690266) (w 0x1a635482a2808b 0x53e03482dd1989 0x53c3e780d11791 0x208427e806500d2))) (q (q (w 0xb3c44c414f85ba 0x1fd442383ef0faa 0xb2c2f48c5e83cf 0x1f3c1a58ad303ce) (w 0x1940a788b5026a 0x208416e86b909fa 0x1a417f414f8232 0xb7409a80d1116a)) (q (w 0x1f3c032891e80d3 0x17fc4fa406585ba 0x1a418a806481a3 0x229a032c14f0692) (w 0x1ac445a800f1826 0x196003806500d3 0x11403280691b59 0x34c013834d119a))))))) (q (q (q (q (q (q (w 0x5d414b4045800e 0x2bf437e898505d6 0x1160138007008a 0x13ea032cbc10fe5) (w 0x18ac37a40699436 0xa0c0fa82490cd6 0x1acc35f8bf902ee 0xd9c613835f0dce)) (q (w 0x1874375836517e6 0x280a0a7c6fd0d72 0x20c20bac2e91c5e 0x7340ba8507048e) (w 0x211c46188a7116a 0x2f042904175936a 0x79e5e087f082ef 0x664226895d17a9))) (q (q (w 0x266c2b985710df2 0x31440f38bc10fee 0x34c0ba8ae90ee2 0x2fcc1b38c2706be) (w 0x114295802706ca 0x53c34286870d42 0x1874375804505d2 0x53e01386fd0d72)) (q (w 0x8241f48d9312c9 0x17a43228d330f3e 0x1ae45f9861d029e 0xd9c1b280270dfa) (w 0x13145fe8b24829f 0x266c4cf8bc11b3e 0x163c0cb8abb0cce 0x5e455487bf0fca)))) (q (q (q (w 0x20944a181cd103a 0x1ec41081af100a 0x5400d8813105e 0x5d61af86c7003e) (w 0xd9c0ba8b13029d 0x53e02280d3004e 0x7442168a930df1 0x266c6678bed17ea)) (q (w 0x38d403587f682eb 0x5d444788490e5a 0x14ac37585ff05d2 0x1f9c76f87f682eb) (w 0x210c28f871283cf 0x74401881cd0e9a 0x163c5f68bf508ea 0x38d40354031999e))) (q (q (w 0xc444788490e5a 0x97c18c817503ce 0x1a0435085ff0c3a 0xba429587cb0dd6) (w 0xf2018c0270dfa 0x1bf40a784550d62 0x367c5cc403d804e 0x5dc061806480d7)) (q (w 0xc64d887710062 0xc4032c9b51169 0x115402280d3007a 0x9c3dc86fd029e) (w 0x1732018c0271962 0xf3c3758eb90cbe 0x36451b813902da 0x2fcc40882e307ba))))) (q (q (q (q (w 0x1bf45fc837f058e 0xf665886af0bba 0x372206cc92f097d 0x14ac0c9866f17ce) (w 0x2fcc0b9861d015e 0x1afc47587cb19a6 0xf434086910d82 0x34c01885dd0d5e)) (q (w 0xc601386fd029e 0x2e7201ec1e70ff1 0xafc1bf40af81c2 0x53c01386fd0062) (w 0x4e61ea88b68063 0x1eba0b6c3530061 0x279c5e0814501c6 0x1f9408c81971576))) (q (q (w 0x5e45548d631052 0x20944a181cd103a 0x1ec41081af100a 0x70400a801b037e) (w 0x9c0a7816d003e 0x144a0a7c04501a6 0x5b65f68e31085e 0xb3c24a81a31759)) (q (w 0x5d63ec87bf02e7 0x2fb4718842f17b5 0x5cc3eb4177839a 0x1c40ba81770f4e) (w 0x33320bac0e31412 0x210c5e084ff0a56 0x52434a81750f4a 0x1f520bac197028a)))) (q (q (q (w 0x211c3e783ef02e6 0x8b43cd417382ea 0x1d344f387730746 0x1834479836306c2) (w 0xf435a80250c16 0x1fd43f387f90f82 0x5cc00488010fee 0x1dc408c8137026a)) (q (w 0x8b401780f282e7 0xbcc4f380cb0e52 0xd8433e874d1666 0x163c30688f306c6) (w 0x1fe401e86b5039a 0x20043fb87f50fce 0x2aec0bb40f38012 0x1d8a0bac0e3039a))) (q (q (w 0x5d44558bc109fe 0x5de5998b2501c2 0x13fc2f6809b0f4d 0x2c920bbc1771152) (w 0x5dc46f88d702ea 0xbc411688d682eb 0x5d407681b9164a 0x2edc5258a9282eb)) (q (w 0x14dc297892d02ef 0x212c4248bc10b1e 0x5d60ba8853107e 0x288c25780cb09b1) (w 0x163c33e8abb164a 0x230c46286b5039a 0x3cc0ba88cd108e 0xb54343869b05ca)))))) (q (q (q (q (q (w 0x290426b40cb8ee2 0x29cc4f7821f0eea 0x230c46286b5039a 0x38b20bac8cd108e) (w 0x6be3ba87230d6a 0x10c45db84c506a1 0x2f040cb8a7317da 0x33843b881af11be)) (q (w 0x73410f807513de 0x1d40e3821e835f 0x24b45db8bd51526 0x289c71385370a5e) (w 0x235c46786b51782 0x1dc40ba81af111e 0x14dc2978176835f 0x21245e0858f15ee))) (q (q (w 0x6bc429883f1096 0xf120bac77102ea 0x87c582877f009e 0x8cc1b186370e9a) (w 0x183433d82d711e6 0xf407986b5039a 0x20043fb87e70ff2 0x32c18b81f902ea)) (q (w 0x53c069802702e6 0x13743b886b1008a 0x32e29b8e16807b 0x2a0c42080e10ec5) (w 0x268406040f3839a 0x123c2c54173999a 0x5de0e68a6682eb 0x5de0bb852b0931)))) (q (q (q (w 0x21fa0d7c3671591 0x2940b241e7804e 0x7d634b853c82cb 0x59406082111339) (w 0xa5e72780068467 0x2a0a04cc099000d 0x30215fc1cd0ec6 0x56c645812b010a)) (q (w 0x152400b408582aa 0x396c2c542c78ab2 0x114431f42eb81be 0xc1e0878b6885ff) (w 0x195218ec1f11255 0x4c42a1433d94c2 0x4b4623434d988e 0x12ac47d434d869a))) (q (q (w 0xdd656d8afa86a3 0xe52082c105000d 0x30ea163c2c71afe 0x11f45c643799d5e) (w 0x30b45b6437b890e 0x32ca1c1c48708fa 0x744a9439f802e 0x6940ba43d58042)) (q (w 0x2abc24283d482eb 0x121446981a502ea 0xf6629786d482eb 0x9721cfc01d073d) (w 0x158c1ea43db8c66 0x15741ea43dd8a9e 0x121c1ea43e78a96 0x1056213865c87d3))))) (q (q (q (q (w 0x1b4a20ec2c91861 0x2432214c33515da 0xebc70344319c96 0x121c2b28e1c8883) (w 0x136c281858b0b0a 0x7a41a482fc8897 0x157c27f893e88a3 0x1434083808488ab)) (q (w 0x1f240d180530fce 0xfd2042c84d198e 0x37840838b451656 0x1a1fac7e7033e) (w 0x1934069446b9682 0x12160a7885288eb 0x8b448344879856 0x20fc242822d8a6a))) (q (q (w 0x123e23a88470c9a 0x129e32688f30909 0xfd6421852b07e9 0x1f24083809102b5) (w 0xfd42b981930332 0x211c421850d0276 0x123e24784c588ea 0x21142de88170079)) (q (w 0x14c297892d1232 0x129c429835f06c6 0x367c243814f1086 0x123c3f381971782) (w 0x1934426883f0892 0xc72243c475108e 0x11b401e85dd0146 0x129c09d8a2706be)))) (q (q (q (w 0x211c326880507ea 0x6ec27f84a908ea 0x1e9201ec8430a56 0xfd64f084cb0262) (w 0x2cac4f6830912b5 0xfd42ca86b10136 0x13fc25487e71bc2 0x211c5e088430376)) (q (w 0x2f62184c03d08ea 0xc245e087e71aca 0x121c25484ff007a 0xf64218475108e) (w 0x282c02984c50fcd 0x211c426803d108a 0x169c4a6403d88ea 0x9b41b1818713ba))) (q (q (w 0x1b542b985710646 0x14d435a89f511e6 0xf42428309976e 0x211c326884d107e) (w 0x9cc422403d88ea 0x21601e8851010a 0xf3c26481970155 0x2ae35884a9100a)) (q (w 0x21440558a751095 0x14c42240ab807a 0x1ad442680ab04e7 0x9ca055c0850fce) (w 0x2143f380ab09fe 0x1e1c4244085909a 0x27d41db852b16ae 0x97429d849b0cee))))))))) (q (q (q (q (q (q (q (q (w 0x18d43198bb709c6 0x20fc6a281211d42 0x12d401e8851109a 0x2ae04288470d6a) (w 0x3c452d8a971c79 0x9ce28487e7035a 0x1e941fac4550599 0x2114254809b143a)) (q (w 0x142440282730156 0x2112042c085108e 0x12d40428a0b054e 0x1a8401e885102e6) (w 0x282c42284ff10a6 0x214c2b084b5010a 0x12c43d24085810a 0x1a640280a500d2))) (q (q (w 0x21440438d0b0f91 0x2f0c19d40ab807a 0x130450f82690ce6 0x1d9c00380ed18ee) (w 0x25ac4298761130a 0xec419c88490e3a 0x2ac200839b0082 0x211c61d85070fce)) (q (w 0x18ac233845d00d2 0x104420d8449088a 0x20fc44285cd047a 0x2144218805109a) (w 0xf3c358803d10a2 0x12ec39e81d48083 0x28340a2869516ca 0x940cb8bc1144e)))) (q (q (q (w 0x140c08c80a5108e 0x213441f84f109f6 0x210c358803d10a2 0x2f240034069810a) (w 0x21442180e101da 0x11bc37140ab8fce 0x289c299852d028a 0x213441f8bc1032e)) (q (w 0x214421803d10a2 0x1f9c34180ab03ab 0x34ec1bc4269804a 0x9a4423850304e7) (w 0x10434b8247079e 0x7540cb866684d3 0x13dc28188470b1a 0xf41e786b1014a))) (q (q (w 0x91c3f385931092 0xd2c4a841d58d2e 0x1e9405581d5000e 0x1a5c123868304d2) (w 0x83c4c040ab8082 0x1a4055821113c6 0x164c12388490fce 0x10434c86970b1a)) (q (w 0x288a020c3cf007a 0x3b433c86770b3a 0x181469785a280d3 0x75604288428157) (w 0x329c5cc420f8972 0x9a6426883f0ae2 0x193c13484b70ae1 0xbc410785a10c06))))) (q (q (q (q (w 0x345fb8847000e 0x2e3c18f88530cfa 0x18cc35e802d0dee 0xb416b82ef038a) (w 0x193c2b8852d1c36 0x20fc37986350c66 0x1aec378830a841f 0xbbc2cf84170d7a)) (q (w 0x19d4301884d107e 0x64c429820f06a6 0x2d0c32d42698aee 0x21341348a7b0c6a) (w 0x9a610786bd0c0a 0x11bc3278bff1c35 0x83c35d86bd04d2 0x348c423420f907e))) (q (q (w 0x7542ff8853041e 0x11dc03c41d58c02 0x44c003407996ca 0x83e33d84288227) (w 0x196a134c68115dd 0x85a153c6351482 0x9ac551430b86be 0x76e0ed800684d7)) (q (w 0x1a17ec2fd000d 0xc5400343018602 0xc7e4778006862b 0x1a1a4c349000d) (w 0xc0c003410d821a 0xbee17d80068607 0x1a1a5c8ff000d 0x3f4003410f821e)))) (q (q (q (w 0x3e607c800681fb 0x1a080c101000d 0x1a8c0034115822a 0x105e17486aa8823) (w 0x1a22ac6a9000d 0x78400344778d4e 0xb7616e800683c3 0x1a16fc2df000d)) (q (w 0x78c0034345868a 0x7a60f4800683c7 0x7ba0f6c1ed000d 0xba40fb41ef85d2) (w 0xd76174835c83ef 0x1a1abc357000d 0x284400344859372 0x123e4f98006890f))) (q (q (w 0x1a253cad3000d 0xda400344b79442 0x12e65e8800686d3 0x1a262c985000d) (w 0x20dc00344cd97ee 0x13665a3800689af 0x1a288cd1f000d 0x32dc003451d982e)) (q (w 0x153e40580068a97 0x1a2a8c2e919c5 0x31bc003455d9aaa 0xa7614e80068ac7) (w 0x1a2bfcd9d000d 0x17dc00345858e7e 0x81610280068b13 0x1a2cece5d000d)))))) (q (q (q (q (q (w 0x242400345a79c8e 0x17ce4f480068b9b 0x1a2fbce81000d 0x245c003435986b2) (w 0x186e17488fc8c07 0x1a24bc497000d 0xba473c424d849a 0x15162a280068c3b)) (q (w 0x1a30fc6c3000d 0xcb4003425b84b6 0x2fe05f8006865b 0x1a1dac3b5000d) (w 0x35c003446188c2 0x18a64dd800681af 0x1d72072c2e901c9 0x102400342e985d2))) (q (q (w 0x18c63b280068813 0x1a084c109000d 0xdbc00343f787ee 0xc1e183800686df) (w 0x1a320cba1000d 0x269455b400788a2 0x19ec51143a18742 0xac01484518982)) (q (w 0x56404083f68057 0x38143de43f782aa 0x6b455880f107f6 0x191e2c989868c8b) (w 0x23e410b884f1a21 0x18d431986f70ce2 0x178405f46498df2 0x163c3168ae0817f)))) (q (q (q (w 0x1c7c673833c8cab 0xcf635a86011946 0x207c19e8aa1117d 0x2294443881d1176) (w 0xcf232fc00d0946 0x390c17a4661903e 0xd8c3a8466781de 0x312335c8bb0636)) (q (w 0x1ad4333866b0666 0x4a45508719117e 0x34251881d1176 0x645280010006) (w 0x2924001c18911e5 0x3bc00684a30056 0x111a000c001114a 0x14fa050c0a10752))) (q (q (w 0x127c40a40c58a3e 0x3144fa84c3097e 0xc1425140c581da 0x312094c0d3001a) (w 0x128c45288871176 0x4a40698001001a 0x1b46de87f28003 0x179c121823707f6)) (q (w 0x80c32f8119116e 0x31645282b91612 0x36f2094c91d0c89 0x3340e380710002) (w 0x3b444382f105ea 0x1b3c5e940cd914a 0xeda0c4c5310a72 0x130c2508ac30ce6))))) (q (q (q (q (w 0x39cc3884305897e 0xc140c4818b0436 0x36f44d7807100ea 0x33419983350002) (w 0x221c45d856d0af6 0x2294076800d0946 0x33663488b88003 0x31432f88b7150e)) (q (w 0x128c3268001108a 0x4a43f94001801a 0xfda000c56d0002 0x31648e856307f6) (w 0x2d62064c8bb0191 0xc3417e88450552 0xcb423b85a706fa 0x13620c4c2dd103a))) (q (q (w 0x22e42ce8aeb076a 0x328c29f877f0caa 0x3242958189116e 0x193444388bb0906) (w 0x128c35a81a705ba 0x3264528001001a 0xd6451b89a709b1 0x174031418985ba)) (q (w 0x36c1da8493058a 0x1ae405f811909b2 0x1dfc32a88b90312 0x2434651852b0a7e) (w 0x221c40e88bb0d6a 0x128c24185970c9a 0x3143f980c9001a 0x22942b681a70002)))) (q (q (q (w 0x22dc06b80cc80c7 0x34251800100c6 0x3a4758400181a6 0x2fe09488b480c7) (w 0x32a2062c47d07d1 0x32626c82fb0a56 0x284a066c5031841 0x18742dc40db8a16)) (q (w 0x134426986970216 0x34c50e80c08253 0x62628184a90136 0x62410dc01f07e9) (w 0x2a641b687c08313 0x26c09187ac858b 0x86c0c485030952 0x13e4572801c8247))) (q (q (w 0x38e20c4c3d10a06 0x5a10dc7010596 0xdc6f78e491006 0xbf6281889b0762) (w 0xcd410e82671391 0x367c3c44267838e 0xc16074813d0e22 0x31042fa8b1716e9)) (q (w 0x13dc5408211072e 0x20343588803171a 0xd6627c81f9107a 0xed6382876d0f89) (w 0x176443886950131 0x289c2368c3b1992 0x1fac0cb8a090f9a 0x46426e8133014a))))))) (q (q (q (q (q (q (w 0x5d41da80b087a3 0x1f340d2809d010e 0x21d469d837b07de 0x1fac41e811907a2) (w 0x4dc09a87ad0266 0x124451388748163 0x1eb405880a308da 0x4cc09b81350fd6)) (q (w 0x5d614f89008163 0x1b34540808313e1 0x1784281837b12ee 0x15945c6880d079e) (w 0x7d43d641a58ace 0x140c0518a81063a 0x123440683cf0bba 0x28e2b38565171a))) (q (q (w 0xd6434d869708b5 0xf3c28180b11256 0x159c0d280a30d5a 0x2c410a89268147) (w 0x140c27884f30d2e 0x1ab42de84dd079e 0x185c1f840b18146 0x4c40a941a58752)) (q (w 0x1eca0fac0810a0e 0xd66308833b0ed6 0x88a1bdcab107f5 0x445a43b580e2) (w 0x101a1e8c4b50a6a 0x8121f4c5e30492 0xfd643983f185ba 0x21ca1fbc1070cc5)))) (q (q (q (w 0xffc1dd849b09c2 0x12a410684bd075a 0x16a467583290a1a 0x12f428683ff079a) (w 0x116e1d6820d0652 0x12ac22d855f073d 0x116e1d68b45041a 0x1f52249c459002d)) (q (w 0x211c46288cb017a 0x120422c80e50ae2 0x14ac21b839f08fe 0xca422d838308da) (w 0xeb45a2820d0956 0x10e422c839e817b 0x1a942f389230806 0x12ac34b850d075a))) (q (q (w 0x116c1068329097a 0x1544374849281cb 0x9fa249c6970806 0xe7c1f384390252) (w 0x9fe25586930d4a 0x158435281290dd9 0xacc32e41298d26 0x30c42288bf0fa6)) (q (w 0x9fc24081290bfe 0xeb405e84930bc6 0x11b425e84a90a1a 0x834255832908b6) (w 0x2c5c4d540bd81ca 0x15c442388c51196 0x1764295846d040a 0x11fc24084590806))))) (q (q (q (q (w 0x2f42888437073e 0x12f422d838301ca 0xeb4194869b0956 0x251a05ec50d041a) (w 0x2041ca40e58902 0xfda040c40707fa 0xba467a40bd817a 0x4a61d6808d006a)) (q (w 0x6940418d0f0039 0x1a5c2558551072e 0xca42688a511342 0x8362f183ad0d4a) (w 0x15441cb847f0455 0xeb419484ad073e 0x11fc3c6422b8bc6 0x66c4e3427f803a))) (q (q (w 0x1f3c1fe84950046 0x38407f83950f82 0x2f4194822b19ea 0x153413f85550a56) (w 0xeb42f1820d0abe 0xacc09483e88567 0x178c1d6820d0a9a 0x9fc2fb84188253)) (q (w 0x33d41a88697073e 0x1a9419481131386 0xeb409485450bc6 0x9fc24488d08253) (w 0x9fe0cc87c2841b 0x15dc24a80bd032e 0x12ac1cf42b388da 0x81c3e74351895a)))) (q (q (q (w 0x21d416589bf0486 0x38451642438bc6 0xacc1fc82428707 0x52a1cfc1290a12) (w 0x211c03a8383032a 0x1f546e480bd0fea 0x11fc1a882b3092a 0xf9e09485090912)) (q (w 0xfa62a680ff16c5 0xacc6e483e7073e 0x1424244847f06a2 0x20c12142b38252) (w 0xfa45b181110f9e 0x90e09485090a9a 0x10621cfc0831d49 0xe7c194811101fe))) (q (q (w 0xf9e1d685e30566 0xf9c100c20116c5 0x37bc2da8dc90bfe 0x19446685e3075a) (w 0x4a4284824309fe 0x17fc39a866887cf 0x3fc5b1852b13ea 0x233445a88750596)) (q (w 0x14243fa84ff00ca 0xe7c20c80bd0252 0xca41d685e30566 0x36fa1cfc3e703ca) (w 0x1a6443a82cb18ba 0x69414c86170d16 0x1a94121839f1b92 0x4a428482b30bc6)))))) (q (q (q (q (q (w 0x28fc11581e28487 0x1a5c25589cf034a 0x90e2f186a50486 0x126c17489690801) (w 0x22d415985e3075a 0x4a4284824309fe 0x7bc01f82008533 0xa6412185ff0c32)) (q (w 0x142427f8065119a 0x37ac2e442018252 0xdc35c84010776 0x1a64345832903d6) (w 0x178c1d685b10b1a 0x1cd46e141eb8d4a 0x2ebc46281eb03de 0x178c1d686a50402))) (q (q (w 0x1fd412188750566 0x142427f88b5017a 0x19ec6c542018252 0x2f43fa88b505e6) (w 0x142414c838309fe 0x383c2e342e98252 0xddc06a89d70e22 0xba40e381cb0d6a)) (q (w 0x231c44583830bf6 0x17fc4e7858d0532 0x22d42f183ad0b6a 0x211c1008bb1118a) (w 0x233405e87f50486 0x4a428484ff00ca 0x17c02e83168487 0x1f3c1e6805d8802)))) (q (q (q (w 0x2d8c35c811101fe 0xca44fa852b10ea 0x1a6472482990566 0x16d430c85ff139e) (w 0x19446685e3075a 0x14241218dc909fe 0x8061008def0252 0x16d2033c0670c49)) (q (w 0x21d20f4c61903d2 0x1424100864d008a 0x12ac11542018252 0x15cc0c983aa8457) (w 0x30c40087eb0596 0x4a427f80bd0fe6 0x802121c52b0402 0x90e121852b1782))) (q (q (w 0x16d42ff8ee501b9 0x8042f183ad0bf2 0x7aa06ec0bd0a56 0x10041e587f901a2) (w 0x1cac6e181ef006e 0x1fac2af854d1af6 0xacc2f183ad1002 0x37405e82430a56)) (q (w 0x3462b082011dca 0x27d42ff872b0cc9 0xf7c38388810a56 0x13fc32684b5008a) (w 0x34409482b30a12 0x19c02e40d18bc6 0x1f045b3802280bb 0x37677e82f280cf))))) (q (q (q (q (w 0x10040c2806d00cd 0x2f419480ff072a 0x7bc10080e10566 0x1a941d685b10c32) (w 0x19e2f189cf007e 0xeec06e89bf10e5 0x19c10380830802 0x71401f861903de)) (q (w 0xeb435289cf0b62 0x13fc07082b30bc6 0x2ae402e40678252 0x178c46080ff0f7a) (w 0xfc34c868b0566 0x71409484ff1746 0x19c2d580d1075a 0xd7c08c8eb4807f))) (q (q (w 0x19d401f86f7064e 0x71403380e105e6 0xe641af805c807f 0x1a6434580ff0dee) (w 0x19c15985e30d6a 0xeb401f85f91002 0x362a06ec111017a 0xe6402e835f11f2)) (q (w 0x1a6434588c101fe 0x17407f8398830b 0x37408881851572 0x1a2c34c803f0bf2) (w 0x13fc2f183ad00ce 0x1d4a01fc2b30252 0xcd420780cb16f6 0x27d44e4852f0a6e)))) (q (q (q (w 0x230445c884506ee 0xeec52284e11176 0x112466980370802 0x8ac0f285ff0c2a) (w 0x694346849b06a2 0x366c5b189cf0b62 0x178c1d686a5007e 0x804159812909fe)) (q (w 0x6c40bf403f81a2 0xf34200807d014e 0x17dc2568351072e 0x366c5b1825b034a) (w 0x142405e86a50652 0x178c0f480d10566 0xfc3268045075a 0xfe01f81130252))) (q (q (w 0x12e202ec07d01c9 0x3a840e74067814a 0x86470582f281a3 0x396248858281bb) (w 0x31e2088c51f0291 0x21441e4129833e 0x11cc52c83c4810b 0x61631686570fba)) (q (w 0x211c0c285ff1839 0xfac3598059001a 0x20fc42687fd14ea 0x69602c8dc6830b) (w 0x214c34f81851079 0x31a40428843001e 0xcc437786dc830b 0x6c637989350cea)))))))) (q (q (q (q (q (q (w 0x21440e7c03d1079 0x60a0c2c18503d3 0x164204ec09d021e 0x7ae04285d90082) (w 0xff43d283a90599 0x11c062837906ea 0x164c4028d3b0a06 0x8061e786ad0bb2)) (q (w 0x61442581eb1079 0x3b44b1811a830b 0xe6c0e2845083d7 0x86607685b10b66) (w 0x18b41538cab04b1 0x290414382588457 0x12c409a84fa8487 0x3b940c242598d62))) (q (q (w 0xa1e3398a7484b7 0xa1c25f80e10251 0xf442881850a56 0x141c41e80851086) (w 0x1062ec80408253 0x20f402081291095 0x3c422825b0fce 0x210a020c0851086)) (q (w 0x3872094c085001e 0x211c0c285590a92 0xb343d2425b8082 0x20142ac854b049e) (w 0x21140208847030a 0x362127c2dd0252 0x14ac01e88510c5a 0x93c07682011096)))) (q (q (q (w 0x6143f380851086 0x4a44228041108e 0xec4696403d907a 0x11f427c812d0f4a) (w 0x15642a4825b1436 0x2114281803d104e 0x61402088470252 0x4cc27c403d900a)) (q (w 0x1062ac85491c3a 0x21241dd8ba503d1 0x132c540884b007a 0x141c0998abf0f4a) (w 0x1bfc41e41298342 0x73c428833d10a6 0x7d40c48105084a 0x10422581290262))) (q (q (w 0x210c41f884d0342 0x10601e8849010a 0x307c29184811891 0x1b7c313834d0262) (w 0x20f43e483530122 0x1ab42838805198e 0xf442884cb079e 0x4a60428041108e)) (q (w 0x21240948b0710a5 0x104423803d10a2 0x4a60e780851086 0x1f7441e81d50c61) (w 0x18b45d2896b167a 0x20fc42681cf10a2 0x212c424858f09ba 0x104423803d0252))))) (q (q (q (q (w 0x6160cf883c8253 0x2440db41298252 0x331c2b887c908da 0x243442983dd0792) (w 0x141c01e884910a2 0x4a42958041108e 0xc0a020c1cf030a 0x1e42bb412981c2)) (q (w 0x15cc0258add0a5a 0x137a03cc1450296 0x1af41aa41858c5a 0x15dc37986f908de) (w 0x2e44506883f109a 0x210c01e88490156 0x2ae0e78851010a 0x193c2d084bb00f1))) (q (q (w 0x213405585730aee 0x214401e8849107e 0x1f9c0428843039e 0x27403340798082) (w 0x1f24295835f0346 0x120c4fe85730dee 0x20f403c867100d2 0x73c42880410fce)) (q (w 0x214421803d1092 0x10602087e7032e 0x14ac2ad890d10a5 0x32203cc03d1092) (w 0x23cc1af8067021e 0x207c5c7833d0662 0x112c37f88530c02 0x20fc42681a700f2)))) (q (q (q (w 0xf442480851086 0x10442381cf10a2 0x3bc1d0403d907a 0x1e613684e88083) (w 0x214421803d0aad 0x2160f082fa807b 0x114a055c71b16e5 0x1fc2064c9dd0c6e)) (q (w 0xdcc0c04189801e 0x15847478bab02ce 0x1a7c1b38b1306ca 0x6de3f286b90c46) (w 0x286c2d983f309ed 0x60413c843f18c6 0x1a44349811d0306 0x3a3c37586ed06e6))) (q (q (w 0x84a08ec6230d3e 0xa0c34e81df0b26 0x6417284b10366 0x5c6358816702e2) (w 0x5f404f8c850f85 0x1b6c1b8837302e2 0x1a7c747800d0fea 0x1ac408e852b0c46)) (q (w 0x1ae41b38b130a42 0x1b9a04fc7e506ca 0xd7c04f811d93d6 0x188c34f83671626) (w 0x2d8a04fc7e50d72 0x27c0db84ad0ac2 0x30c0dd87f2813f 0x71450141718ac2)))))) (q (q (q (q (w 0x1bb4295817b0506 0xdc40b887f113d6 0xcb41b38b1306be 0x1f9435c86230d3e) (w 0xd7c08e809f01c2 0x188c34f83671626 0x29b204fc7e50d72 0x7e45cd4035806a)) (q (w 0xe4c26481b30ff2 0x13fc04d84d11982 0x1fcc2b084a90fca 0x133208ec6a10186) (w 0x266c10b8649038a 0x1fec00487ff176e 0x193401841718fee 0xc63f887e502e2))) (q (q (w 0xc43fb811d029d 0xd9c1af8b13013e 0x2ae440040318fca 0x31a43ff40318062) (w 0x4760048308813f 0x19820b8c7f10ff6 0x1faa0bdc7fb0012 0x169c01e41b78062)) (q (w 0x73e192835c8377 0x1ffc3e18b0d1941 0x1f4400787d283ab 0x4ec004822c83d3) (w 0x80612483fe83eb 0x19a109c2390079 0x78c01e4239865a 0x92621a882883c7)))) (q (w 0x93e082848305f5 0xe1c1c082df12f1 0x93e0cf824f040a 0x29a12dc1330539) (w 0xec58e8443083a 0x1474128854f02fa 0x67c17d824f066e 0x29e26287030077))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1013427578131193942),(1,8388878359),(2,15089819494550180372486),(3,9003042538399747907636),(4,548888),(6,16980385985),(7,712789),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,16107708528),(21,3136185197056112009221),(22,499771),(24,106115691118616),(26,73752444958323253210849413),(29,9445602263831734812724),(30,1376296),(31,16175112405),(32,55531041890309),(33,1080948033342980228),(34,12952928308),(35,1085494519159070935),(41,563008234047856665),(42,56631425687559),(46,972891332120027271),(49,238718270792998917),(50,139103255052384),(51,1080982120820670516),(52,454917993894682649),(53,2515281263461018258610356423770144),(59,885524789128048197636),(60,55529901105197),(61,16980418723),(64,574469467897403966789476565124),(66,846769648611401780),(76,8412152194057900466201),(77,118761685926023),(78,8117414157132810461236),(79,1080947481842081816),(80,8707894648065815584913),(81,1040455223947747520),(82,131955824976004),(83,72543814187520864805879860),(85,25390246427791075900964868),(86,1648384541343924302),(87,1139531666433941525),(88,127008694264000),(94,15369674905),(95,963876433397809238),(96,80273342496881),(97,16980287575),(98,131956496613585),(99,32038674262801896899411984),(100,563006584109260870),(101,309518561313305554164122075180),(102,8560329705424642769032),(104,3911173667720197144601),(105,15101075568),(106,549493036447866899),(107,15504023604),(108,60479314239508),(109,9003024534995280797844),(110,17614360195763416514307347751828004868),(111,9445746396066469249184),(114,1085491220154327200),(120,123705796796551),(121,534854476883351220476549963817),(122,76473634987712128990503090),(124,84122639949876),(126,10000425012),(128,117107988783156),(130,10268876852),(132,138546787024920),(134,117108257234996),(135,10000310324),(136,14647012049694654267396),(137,14295408692),(138,117107988668468),(139,11141300349),(141,414377898519330841),(142,563008234047840280),(145,15101255893),(148,9002857882567747993621),(156,139103523487844),(160,1040455223410811033),(167,16980123760),(168,8301755493232384573575),(177,1062977070776754213),(178,72544072545535535401287812),(180,15906349181),(181,9445872500154771898583),(182,11953954086056383250441),(184,954846692275658776),(185,9003002018649833783409),(186,1080990919531618510),(187,65289853135170858488602665),(188,132506654629974),(189,45943793340336624961495064),(191,8117549265121833009292),(194,2292174759634423112335914890182688),(196,116558433804312),(197,14610330271413866733609),(210,32039153918680209994088487),(215,127006546477231),(216,76473561164703731282518041),(217,14429765779),(218,972894630453649558),(219,12819038232),(220,5704802357),(221,125906698272808),(225,1024047),(228,7969714099905612619909),(231,9298023809294114586677),(234,72541157635654984176836632),(235,10773348923201055662084),(236,127005539745855),(237,95119098552372),(240,92919806599220),(241,125905154768936),(243,1966192),(244,117661972430864),(245,4612176957519572533273),(246,125905155432500),(247,774711505958502453),(248,70125667499476614626074756),(249,1026915284316102788),(250,84121028927573),(251,1026915284114505781),(255,1324083581899038726),(256,72845824385083929458180229),(258,1031430429486555188),(262,8892375598502818381959),(263,563017029201076269),(265,1044931881580167208),(267,508962287659761700),(268,604186074354943536038498705433),(269,1085497267669442729),(274,8301994206003068993669),(275,131953408917636),(276,126458200227942),(277,62129319837743),(278,68725986992194),(281,594281042293027073022000922737),(284,72543998754043543086465076),(286,1044962122311327879),(287,123709353918617),(289,60480052142127),(291,127008023134361),(292,15436374040),(293,5132043909859618844586986777550996),(294,8117526774614708133940),(297,722987208043732520057752944644),(299,68725986992153),(300,122060220711059),(301,1108003717578432564),(302,309519165997544756919495245870),(303,102266259734690),(305,62129320009773),(307,562979093499682854),(308,1130533264211607716),(309,508963385963290661),(311,46731391868947),(313,70126220946839223789994117),(314,8560226107788530851973),(315,279807698249605407915045617680),(319,684626314707345432),(320,14295769140),(322,105561438191640),(330,972895727750684807),(331,1139494277601460248),(333,131957436039345),(335,1080995317578129614),(336,15101239429),(337,123159530176599),(338,563012082606710829),(341,17614360175953655691944139750933315588),(350,1153027618351874193),(351,4381527881580363881773709344022569),(354,65289927223913072338960408),(355,8302030241950000758918),(361,8855301951524280041616),(365,67077793103919),(366,1466420),(368,463926292661289037),(371,7748474768760792842387),(373,633893310161398325464884510744),(379,127006345052247),(380,1139529467276443669),(381,103365100077108),(382,596757225082713154879969476741),(383,33854018585800178959499308),(384,1098976176620339252),(385,9002857882567748780084),(386,144295842289536803537440140805643572494342),(387,954845043612090420),(388,563008234047840322),(389,860249658013270052),(390,12752044182),(394,11610923060),(398,574474001664461021613124763780),(399,135252682129460),(401,68727664812109),(403,5838888982),(404,15369674915),(406,1031430430359044148),(407,633901773896662832674883518516),(412,53332421550148),(415,106115557081250),(416,1108009217821393103),(417,68723033874452),(418,139100906020916),(419,8214613602077204696530230297436181),(420,106115557072948),(421,1103494072113332276),(423,8188207151),(427,139100905906228),(428,37480832969660160274808876),(429,6644490265),(436,9076897068137361604660),(437,139103590605013),(438,65289927088808932613865604),(439,1135024766794563636),(442,74357498236005668710121607),(444,8560302679978654875781),(445,972865490711142486),(450,869298643609600052),(452,80273342496835),(456,972894630654484501),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459212463857246212),(466,1459221259950268420),(473,60480052248614),(474,216195324518277127),(475,68727664648261),(476,1026937276964839556),(479,125358553464919),(481,1468229559387799623),(482,1468220762757849094),(483,1468229558850871302),(488,7896075727001489162325),(490,131956026753228),(491,8302007728900203028615),(492,563017030140911676),(493,309519166071417308204323258414),(495,139102583783508),(497,574474001664461023261721116808),(501,7584145478),(503,22541666271249),(504,125907034644532),(506,1031441972680376372),(509,84122774044758),(516,117108995465268),(519,15053020595190753755202),(520,16980549684),(521,923326993851793540),(522,508966136688713776),(523,1135041811574325301),(524,932334193106534532),(527,986377388634980484),(528,14647097636781151133702),(529,119860593524899),(532,563017027187785773),(533,37782843032117433988694092),(536,20771479608898339994623588610886451244),(541,121501739540500),(544,574473699433001616000639090821),(546,1044958823038181538),(551,53331615809551),(554,16443416628),(555,9335137996365679403184),(559,5838675987),(560,1031441424602669108),(562,7969925792727800356997),(564,262473817100029646079260827668),(565,1098981675117879348),(570,16175079617),(571,16443547700),(573,74357793388417197140197542),(577,12953559092),(578,972883632652877876),(579,134153036398644),(583,16979632180),(587,959370086669557812),(588,4612140932571314167849),(593,138552828133500),(595,103363288014900),(599,69521647351997886754103337),(601,127008022872199),(603,1098976177224319028),(610,16979755060),(611,8275532637455768428794750962253856),(612,1040449725718372514),(613,127008022667411),(614,139101174267956),(617,990910679573102740),(618,123708816695429),(619,959364588843057204),(620,68916889132195394821980212),(621,1153045214095073440),(626,391858250309730311),(629,131955690741894),(630,549499634591744047),(631,954847243776589908),(636,123709488226454),(638,9076667376861260857506),(640,309518863655463439163103617068),(649,1459212463857246217),(651,32040297616812779986280454),(655,1787965337627713540),(656,117661972496408),(657,74357203020540446961614998),(660,1567320846489067604),(669,170159960956082823346942273597896275738670),(670,127558852821127),(671,119688268305299409180672066),(673,131951194325124),(675,1103503968993730758),(677,125906027847732),(681,1130522268155822230),(686,125905088446516),(695,121510330744965),(698,53332488618001),(701,4612194980714175078420),(703,125904350126132),(706,9335182999372375965748),(707,1153045214430683343),(708,1108019658819272756),(714,15436906723),(716,9445746393866840514580),(717,7181475876),(726,1044962122512515238),(727,125908511531156),(733,1071984270166614182),(735,7583948862),(742,135802303709236),(745,1071984270166909094),(746,105015374389413),(754,968382232652865668),(758,1098997070630109317),(759,563000535184474158),(761,16979746868),(762,8302007723402040770693),(765,391835709247488007),(766,846764701010518156),(769,4361203381411245748106015319760948),(772,2150175604047250129907966034575385),(775,4132561619850535206916),(777,13429788191944442740780),(781,1139537709519003701),(783,117110606028852),(788,118208641286196),(791,1024107),(798,8892375597402568556680),(799,33854018585804027250196524),(800,9003002018649834405940),(801,414377898989232148),(803,1099005318040682629),(805,8892375605099149762725),(810,12027786099448148049998),(816,37783101304554911611502645),(819,46733271146501),(842,382835107532316694),(859,68725651234869),(860,106115691282594),(866,138555311210682),(868,3910984495093021786156),(869,14647097636780345860113),(875,65289927255447067098792081),(876,563000534513369133),(878,16980090932),(879,990895282383364229),(881,262470492037476332790977060868),(882,562979093835259945),(900,130857387728967),(901,1751936540138848260),(902,14942245541958624911366),(903,1769950938648330244),(904,1787965337157812228),(906,1751958533056086060),(907,1823994134176776196),(909,1842008532686258180),(911,68726725238869),(912,563017030409093165),(913,68726255132717),(914,1010196854899879905402200621122),(915,2150175606465360032561454028734468),(921,3318043),(924,3252517),(929,3252519),(931,3350823),(932,1769972931565568044),(933,37480832969660160073408558),(934,1783483730447679532),(935,441403896880578610),(936,1819512527466643500),(937,1842030525603495980),(940,454889953395154949),(943,14499618272979467206722),(950,139103053545568),(952,107),(953,3252549),(954,68723436593188),(955,3318085),(959,3252551),(960,3318087),(962,14942340130748496445506),(964,14610298737421724516418),(965,68726725288027),(967,125909182669013),(970,3800484196624749502471),(976,80273342496875),(979,1026900988382969956),(980,954843394345042004),(982,105562915258500),(984,1643868844672458756),(986,1134987379439861884),(987,118207835963539),(990,963850593599782998),(991,1035908187637710950),(992,684627416702812184),(995,262470492258846274375257702404),(999,1008886589873487968),(1005,1139516821348810801),(1009,9445872508951535780027),(1014,1085493419378417797),(1022,7584145446),(1025,9076811514592278274198),(1031,508967788103868508),(1039,68726255427661),(1041,972895730300928153),(1049,307042076661112988414421516332),(1056,486444288650321940),(1068,105563385159812),(1075,8389255239),(1079,8892375584755768672420),(1086,68725315878991),(1092,454900949786730537),(1096,2150098844208105591415719610859524),(1098,2150098844208105591415721020260358),(1099,1157557060663517373),(1100,869299194305052817),(1103,887298197302730884),(1105,16443228326),(1111,37480722248663321169739820),(1118,1567320846489067599),(1124,247613700556247612757293187076),(1129,123709890871488),(1133,319778115947659271),(1137,869299194305052825),(1142,954843394345042007),(1145,1024062),(1146,5839167510),(1147,563009333223923780),(1152,130857387729111),(1153,29139474259987),(1158,68727060865116),(1159,5839044633),(1161,307041169708493863709477290050),(1164,2271904730338006202848682145497134),(1165,119307280056404),(1168,119309897769044),(1170,8338612924540942352408),(1171,1017919075747807272),(1172,127008962699430),(1174,1024110),(1176,968383332164452484),(1180,14363033792),(1186,636377653753832155586510954692),(1188,9445872508951536042172),(1189,8560320688878397751429),(1190,262470492037476332793191841836),(1194,135251876823103),(1195,626470506219336878835851903152),(1199,15504023715),(1200,1824030971037630470),(1205,508967237811183693),(1207,7584145470),(1209,1139529467276443796),(1213,1153060609002676412),(1214,508963389318750249),(1216,1071984270166769830),(1220,954842293423841364),(1221,9297843613625530097688),(1223,954851641957023828),(1225,10805780576),(1228,9076770979995400183955),(1229,745534),(1230,14161330326),(1231,507955),(1238,131407076188334),(1240,139103657705574),(1242,139103254085719),(1243,5838979094),(1248,139103657795686),(1249,118761551667348),(1250,7932820611758193541265),(1252,8389492796),(1254,972865490711019653),(1256,127558852329559),(1259,2150190453584585897409895756611588),(1261,29140346839060),(1262,8389271631),(1263,32040223973969267557703684),(1264,127008023158934),(1265,968378385436033159),(1266,1438954134037080383492),(1267,463926291520200745),(1271,454892702644117542),(1274,8389492828),(1275,11695713173775615361090),(1276,486444289657053225),(1277,123314344747336099095494722),(1279,67626139820052),(1280,123709890871459),(1282,633901773564567414845756317716),(1283,633901471333153050184327233708),(1284,436871705521209361),(1286,53332421550112),(1290,56629546967087),(1292,108312969494662),(1293,981902929958592674),(1295,382843355278901268),(1297,382835108740366361),(1299,6510215193),(1300,76170296349821543686226044),(1301,108307600261140),(1304,2150185501824502583400235148558340),(1306,972894628239057032),(1308,238713322789208069),(1312,8187682863),(1314,1777731),(1316,238708374114467845),(1317,68726255534125),(1318,6107619350),(1319,20771479621279251839931340023090495532),(1322,127006479278120),(1323,74357719596936202289545257),(1324,98833855195094783976112194),(1326,139104395993241),(1327,122060220833945),(1328,563017031214342189),(1329,69823325080296518278488088),(1330,67625669918740),(1332,68010194893611054185111712),(1333,8560262142083107954821),(1334,9002984003701568995476),(1336,1080947480365555736),(1338,8188207207),(1340,1107991623152009366),(1341,4575269945379467411500),(1344,118761685827731),(1349,9076694398458353827972),(1353,33551491928950896100589612),(1356,1573027),(1358,7584145475),(1360,132506252222626),(1363,9445872500154570481824),(1364,14429741209),(1365,77380144799408473029337248),(1367,9445746396066469306528),(1368,118757994471557),(1370,8265100695865148883040),(1371,454892702778163205),(1372,1564797),(1373,463893304023654407),(1374,811070),(1375,972865490711134341),(1380,127006345150639),(1387,1080990368634101844),(1393,75566940623003356736667826),(1397,127005539614855),(1402,141304224686176),(1407,50583239294995),(1409,8117414159882596286597),(1410,56631627399206),(1415,7584145495),(1416,50583239565331),(1418,1842040421409570860),(1420,55531578957860),(1422,125355601207437),(1425,70125667260755597067354244),(1426,454892702778335252),(1432,508929300297359377),(1433,454896551270432809),(1434,9445602263832338890897),(1437,761196308224704647),(1439,4612194980714644938793),(1442,120960574849177),(1445,508960090381459488),(1447,9335137994714264248482),(1449,88859811093664354722414601),(1451,563012082607079492),(1453,901171),(1454,869296994543485073),(1456,62129319895065),(1458,123314603042287727034376258),(1461,901211),(1463,138553766846531),(1467,563003285440167968),(1468,1035951067785732192),(1471,50583642480660),(1472,81915763957768),(1473,1010193228270035548700827729965),(1475,7584145499),(1479,68727060865084),(1480,508960089911697440),(1485,62129320009766),(1487,12684599388),(1490,62129320009798),(1491,1324083581899038729),(1496,127008962683044),(1499,59),(1501,14647097636780345917465),(1504,6510313497),(1511,33853833920188962826453008),(1514,277330608654923736974124138512),(1515,127008492937429),(1517,3099395315889445421062),(1519,83015275585544),(1520,7382483003),(1521,1135025313731870844),(1522,132506252386497),(1526,59380540940324),(1530,59380540940356),(1532,1139543209829220512),(1535,901167),(1537,56631627014151),(1538,8892375587506359509128),(1539,124801818337316),(1542,1044953874094424145),(1543,30528476340580330452099078),(1546,1958010),(1549,463926292795170823),(1553,8892371093803612373128),(1556,563009883315085344),(1557,68725986992160),(1562,1153060605781328048),(1565,1044953874766020741),(1579,56631426162767),(1580,463924644199129120),(1588,8389533799),(1589,563012083211083824),(1594,15089733919008555704326),(1595,382843355748802585),(1596,972895727750684820),(1599,544758907138869153593524551812),(1600,127004734316631),(1602,6510313489),(1605,972865490711117959),(1612,9076870068535266099366),(1613,9003096605238333579428),(1615,9076770979996407218326),(1617,8188207183),(1626,42540184500304883287636205883685912752),(1628,68725987041312),(1629,8389509182),(1631,7583981647),(1632,9003002018649834406021),(1633,972895727280791687),(1635,7584096273),(1636,7969952820925654245509),(1638,120960776315013),(1639,7248584771),(1641,1108018014988288207),(1642,712771),(1648,55529833930793),(1650,238713322386694149),(1651,67077793480751),(1653,972883632652976264),(1661,9335151498367663227013),(1663,9076770979996205965462),(1668,139102651064525),(1669,62128916733969),(1673,14026547292),(1675,7583809583),(1678,1031448024491663508),(1691,2292162378722577750530310229311524),(1692,9335151498367663227076),(1693,127008694296791),(1696,8228220748206714683528),(1698,7382687769),(1699,141303419248764),(1700,9335178535360133562461),(1701,3763487110841554223108),(1703,1107983376009314367),(1705,8892375602351109079176),(1708,118757994471559),(1709,925743),(1710,62129655119919),(1714,123160269398222),(1715,84122639843412),(1716,127006345150630),(1720,10847149439983603220486),(1724,563003285440069692),(1726,8388993063),(1730,563017029805056045),(1733,5839142937),(1734,720660063086346385),(1739,382838957635182617),(1740,139102651064468),(1743,6510190624),(1758,382835107062530056),(1763,32038674249289998237229062),(1764,1008926177124515936),(1767,122060287959187),(1769,77379554481079565961142425),(1773,105563384938548),(1774,262472305979671137239970709570),(1776,120960574496901),(1781,135252682358823),(1783,132506520756388),(1787,55531914371117),(1792,1108003717779865753),(1796,972865490711109768),(1797,2150190453584401461496005454520324),(1802,1328598175166021636),(1805,279807395833728110513388732462),(1809,7231862348606625349765),(1811,8188125263),(1812,97926090784100854744162325),(1813,563017030879060045),(1821,563012082606833700),(1824,144128933447737351),(1829,2535563671855448907461402672087084),(1830,508960090381033489),(1834,4575269945379467411493),(1840,262474421489161483201370275844),(1842,4575269946479180365861),(1847,436871705521192977),(1851,132506654990502),(1853,1040437628338716822),(1866,184665178586136583),(1867,30830043577577798159613956),(1870,139103590523025),(1872,6107619353),(1878,508967235126427693),(1893,1139531116745236676),(1894,139102718173331),(1902,53332152623124),(1904,53332153065504),(1905,32989308690452),(1906,14831853593),(1907,127004733792278),(1909,1108012513066934295),(1915,73752444949306707704856724),(1919,33853833920188962692194320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690538 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7459d804314f1 0xbec2e681db010a 0x1362021c0a7035a 0xec0d6857d07e2) (w 0x17f41028b1c8077 0x55401b854305ba 0x10c01d84851916 0xee05381ad05f6)) (q (w 0x120c01d864d0089 0x1fc01e403b820a 0x15642468dd28087 0x21608380da80ff) (w 0xf2053caa906d9 0xc6c5f040db846a 0xbcc33c8df6820b 0x88a0bece5514f6))) (q (q (w 0x8fc277420596a6 0x8d61fd800f113e 0x93e30583b717e9 0x108a128c2690dd9) (w 0xe4a134c5650ace 0x86c4064283901a 0x150c09183b9087a 0x279c022421b8726)) (q (w 0x30410d803d0506 0x150c0bc87bf0736 0x86e3d3839309ba 0x16cc33289ad0a8d) (w 0x160429589f50bfe 0xa0c380880c8507 0xea42f187b504d2 0x140c248821b00f6)))) (q (q (q (w 0x28641cc854302f2 0x86e26e839304aa 0x203412acbe50a85 0x86c3de88ed0726) (w 0x9a64f380988437 0xf40df886f1019 0x1efc134803d0bd2 0xe6c2a181790492)) (q (w 0x1f3c3d383931432 0x9a647681798436 0x17a40df8a1910dd 0x1402141c3930a86) (w 0x182c33b842b10fa 0x22244fc85a504da 0xc0a143c1cd13ce 0xa1c1a581130906))) (q (q (w 0x1e8406080c30f6a 0xe4c0e08a190736 0x9a41d381790f4e 0xf20bcc393101a) (w 0xe4c40681790506 0x130c198812882f3 0x922094c5351af2 0x130c2ff80ed1936)) (q (w 0x70429a88f70252 0x5e403d88388253 0x257c124407b8726 0x4a423b84c301da) (w 0x150c3d4807b0a6a 0x86c3e78a190736 0x353a03dc39302f2 0xca403d41298d62))))) (q (q (q (q (w 0x1eb203dc1790726 0x5e63da80c1029e 0x3120e0c5e90079 0x44c18340c58922) (w 0x9a601d8dda8437 0x19020e4c19d0391 0x2804163428388aa 0x1e23b8006850f)) (q (w 0x13f20d1c1a30579 0x48c4ab429985ba 0xa9e03d8602853b 0x1f1a159c5f11231) (w 0x141c36b42bd8716 0x90e1458242858f 0xf6a145c5e305f9 0x9b41ac42cd8c6a))) (q (q (w 0x8ce052823285bf 0xaa064c3bd0191 0x163c3ca402b81d6 0xba6206850081d7) (w 0xf2079c0f302ed 0xb0c01e42c18582 0x7760ee803c8587 0xf20edc1db0079)) (q (w 0xb2401e42b98572 0xb2e165803c8593 0xf217ec5db0079 0x177c01e43078bce) (w 0xc962f0803c8637 0xf215dc2bb0079 0x24c01e408f811e 0x25604a803c8127)))) (q (q (q (w 0xf2044c0890079 0x78401e40838106 0x80e101803c83c3 0xf2105c20b0079) (w 0x77c01e42098412 0x7960f2803c83bf 0xf2046c08d0079 0x8c401e4207840e)) (q (w 0x8be117803c8463 0x7ca01ec2370079 0x8540f741f3842a 0x8de10a82d083df) (w 0x25a168c2150bd5 0xcb418f4097842a 0x140c06283fc842b 0x16c413d81ee8653))) (q (q (w 0x8242e8427b8b6e 0xcf6165803c866f 0xd2e28380950805 0x13da1a6cb8114d9) (w 0x1ea41a6867f17be 0xe5c1ca807b16ee 0x30ac3d4434d82f2 0x15e423683fd09fe)) (q (w 0x107c1948dc902f2 0x150c0e084130832 0x30121a8c07b072a 0xd321aac1c10126) (w 0x100c1fe806d08da 0xd4429a87a909fe 0x1f041aa80230336 0x7041948dc90696)))))) (q (q (q (q (q (w 0xe540bc854300f6 0x8e20c841f0826 0x13b2194c07b047d 0x2f4438434b8c72) (w 0x704201434d90ee 0xc6c1184351812a 0x4ec0de81bf0492 0xd6603d8b448493)) (q (w 0xdf415485130445 0x1d444cd877706be 0x7344f3834b129a 0x1e841c4858f049e) (w 0xd2e0bc86b51c4e 0x67c1a5803f0f4d 0x361419883330f5a 0x150c1ac852b0daa))) (q (q (w 0xd2e0bc86b5096a 0x92654c82cb0491 0x9241ca850d06a1 0x9261a5807b0a86) (w 0xd2e0df8e770845 0x17741a58d130101 0x2d144e1852b0a9a 0x41c03d85430a1a)) (q (w 0xca43e782490f7e 0x92616e84968103 0x9342958b9f0102 0xec54c839702f2) (w 0x29a03dc07b0102 0x1ec47687bd0a0e 0x206357833680f7 0x30412b80d30f9d)))) (q (q (q (w 0x1ec3e087ad02f2 0x7340f58840849b 0x5dc61480f284af 0x150c01f84ff0f4e) (w 0xca60bc824d0f52 0x7040de81bf0461 0x150c19482cb0046 0x6fe36785a2837b)) (q (w 0x88c10f87231dfd 0xcde101833e8653 0x1f043d681970379 0x48c3e741bd80f6) (w 0x6f612687a9037a 0x139212ac2550f59 0xbbe1778c0f0cf6 0x1f3c0bc87a100a5))) (q (q (w 0x1ef403d87c104aa 0x9343d441bd837a 0x34c3d641bd837a 0x2f043e042558182) (w 0x9543e782a700f6 0x1eb20bcc179037a 0x3060de80c1008a 0x3a40a3802905e5)) (q (w 0x5e60d981788053 0x2240bc4037806e 0x95633d88c882f3 0x1304153c42d0749) (w 0xd4604a80da8697 0x36c6b481dd0d71 0x300c0268dbc83bb 0xd763588e0086b3))))) (q (q (q (q (w 0x239468b802d14f5 0x23a435c826106be 0x65c41c88cd1542 0x64c19882c906fa) (w 0x6543f043659102 0x1154181436586ca 0x1c3457f871686db 0x13ec1f084f486e3)) (q (w 0xb0c15d825e86e7 0xdde10388228587 0x46008850d0881 0x5521c0c1c51661) (w 0x224112438381f6 0x56409780c0844b 0x4ac1c1412f9c12 0x56c01c82348707))) (q (q (w 0x6b411f8107036a 0x30c3f8415b8a16 0x3bac77341b59002 0x30211ac6af0412) (w 0x3021c3c12f0086 0x2afc14a838981ee 0xa56099819f18f2 0xc321c5c60101e5)) (q (w 0xe221c9c207026e 0x4cc0ac81551986 0x12a43508cfa8713 0xe5e4f08b78872b) (w 0x11741ba8c3b0181 0x24042ec8593053e 0x29214fc3cf0d5a 0x2c9433a8397072a)))) (q (q (q (w 0xe2c4668d9901c2 0x19445ad43759196 0xd3c3a88717076a 0x19d416c82d71bee) (w 0x1a4020884105ea 0x231c44580ed1446 0xdd2034c8cb039a 0x1a603488a709fe)) (q (w 0x339c58c83470ea1 0x24345c783330af6 0x233435a8601054a 0x222c03488b500ca) (w 0x1a646581cd118e 0x51a055c7590155 0x1eda02bc04f00ae 0x1494293869d099e))) (q (q (w 0x327c2ca82e51436 0x179426483730f9e 0x1ac441083af074e 0x3332152c4a90136) (w 0x264c0c043478ade 0x58417343738662 0xf4c105898082c3 0xc941e783e28417)) (q (w 0x11432680a485cf 0x7be32581ee86eb 0x7dc12f82e303b9 0xf406d82c10572) (w 0x55a0eec3250412 0xcf45918207156a 0x4646581c10022 0x4cc12382091339))))))) (q (q (q (q (q (q (w 0xf417182c283ef 0x178c31e425f86ba 0xe401a435d8752 0xe61048178806b) (w 0xf20bcc4550b11 0xe5618683130baa 0x246c04a8c690021 0x3c45385bd1042)) (q (w 0x21d426e8065119a 0x35641c180c08023 0x1dd4155819f004a 0x306c0e68a4b01aa) (w 0x246c05e88c30b1e 0x229c35a813b118e 0x137403288cd001e 0x4643a803b0022))) (q (q (w 0x231206ac1e30ab9 0x23320f1c011046a 0x45e26e8065022e 0x33aa155c03b10e9) (w 0x87c55a806d1236 0xaac0e681f90422 0x78c43a800f114e 0x45a0f1c011118a)) (q (w 0x23140f181179902 0x45c46241e38022 0x23d405e88a6822f 0x1d444b087ce8557) (w 0x39ec188826105ca 0xaac08c8127024a 0x21d41af81170422 0x222c47981c3176e)))) (q (q (q (w 0x231435788c71042 0x137403288cd0022 0x27ba008c1e31186 0x45e1568c6b051e) (w 0x16b2092c3331dc5 0x36a093c20905fa 0x2a4c49640db872a 0x18340e885a283c7)) (q (w 0xe141018298851f 0x81c19e42ab8692 0x21c21a4c0830382 0xe6c63b4385801a) (w 0x3b44a48a050662 0x8400e81bc872b 0x5c0604397802e 0xe1a00bc021003a))) (q (q (w 0x142c0d68383044a 0x2abc03f8016803b 0x6f2010c1ad1556 0xb94021c0430112) (w 0x6f60ed848680ff 0x3e609580f906d1 0x81e10381370c51 0x6f620883570379)) (q (w 0x1d3a1abc0111169 0x270446f43878a2a 0xe7e2ac80168733 0x20021d0c21b05f5) (w 0x67c4e643a7801a 0xee623785768757 0x4ba1dec02b0a3d 0x143c0d080951562))))) (q (q (q (q (w 0xf2e1d88e22825f 0x163c07583c51ae1 0xf4e0cb8800879b 0x1a541dc8a0d0dc5) (w 0xb2444c43db832e 0xf7419b803c87bb 0x34219bc2c90126 0xe406d40d19b3e)) (q (w 0x164c11e82090266 0x58c261403985fa 0xfb46e7416385e6 0x21c03e824d04b2) (w 0x1c4435b874c80fb 0xce2126c1b91622 0x9b441986130f62 0xce632d865908de))) (q (q (w 0x65c5c883b90c11 0x43c581830287c3 0x7b404383ca87c7 0x1c6c2638788810f) (w 0x51403880e30e22 0x32e41dc8ce50292 0xf9e29b8b4a8797 0xee465c86e30795)) (q (w 0xf2e0cb83e719ca 0x19cc25283231cc1 0x293427184e7004a 0xfa6456811909de) (w 0x1fda1f6c133063d 0x113c0c843f18076 0xfc61f888768323 0x302177c1cd05dd)))) (q (q (q (w 0x5600f80150036 0x23418381e50425 0x377436c894c8037 0x796036822e803f) (w 0xc1203dc10b00f5 0x52c0a480e3023e 0x6cc021410b832e 0x97e18d820904be)) (q (w 0x1fac01883dd04fd 0xc160168d9684ff 0x29ea0efc1df0425 0x4a44cf4105820a) (w 0x71c111412985aa 0x2a4c5ff894c87e7 0xbc473282f287ef 0x97e00a825e87f3))) (q (q (w 0x164c2eb86150431 0x100e0ce89c48803 0x21c443a85351101 0x10364c587f0880f) (w 0x293a0aec15d031d 0x1ab401c44138c6a 0x141438080208073 0x157c2a680168043)) (q (w 0xccc19a874c8833 0x106c1e48200883b 0x8061a3808d075e 0x1b4433d80630c1d) (w 0x27fc07684bf0986 0x200c00b43c981da 0xcfa20dc50309f2 0x5459a433f802a)))))) (q (q (q (q (q (w 0x108e00a8b5c883f 0x135a197c015065d 0x5450d4425802a 0x10de00a8584886b) (w 0x2fe221cc0150d71 0x5473d443d802a 0x110600a8c7e887f 0x68a221c0150889)) (q (w 0x5419641a3802a 0x111600a8b4e865b 0x2a2a224c0150991 0x5414c444b802a) (w 0xb1e00a82c68533 0xc720f8c01503e1 0x54042431d802a 0x113e00a8930810b))) (q (q (w 0x8e210ac0150429 0x540ad4239802a 0xcde00a833682b7 0x772173c01505cd) (w 0x5416141dd802a 0x8e00a80228587 0xa7200ac0150555 0x1bec0b58457086a)) (q (w 0xf3c139429d8a06 0xf3c104898084e7 0x77e18381de8557 0xb5616a8955133d) (w 0xd746f7808b03dd 0x1a5c66941ef8bc6 0x141c09982470a46 0x10a123c3cf0d5a)))) (q (q (q (w 0x5660ac815501ee 0x10f21ebc50507ad 0x90c110443d833e 0x13ac2d7422183f6) (w 0x114e16384f688a3 0xae4564801b044d 0x164c29e847b06ce 0x6e3578209064a)) (q (w 0x89e1e3807111b5 0x164c10482fd0b9d 0xd9e0cd8e408573 0x1c821e3c2cf06f9) (w 0x24b45db8a93066a 0x185c05044578d6a 0x18d405a80c68143 0x7442cf86570cba))) (q (q (w 0xc4c03f80da816b 0x1fe357831b0412 0x10a03dc0fb00f5 0x23c51a40c78256) (w 0x17400b408f8356 0x120400b40fb9d96 0x6ae03585728257 0x20e04680830181)) (q (w 0x1fda046ce0b1665 0x328c3c24313807e 0x24343a885370a5e 0x3ab222cc6b50666) (w 0x1abc15c426584ca 0x7140f2814a8573 0x26c446f41e585e6 0x4941c886b688b7))))) (q (q (q (q (w 0x11ee05888788723 0x220a23ec00d10e5 0x28e428f447f8372 0x120608f874d0a2e) (w 0x9ae4ed826b05e9 0x171a1c2c3851165 0xb5c0d2c5c5034a 0x121608282f10cf2)) (q (w 0x9aa23ec47d1181 0x41444a426584ca 0x996316826484d7 0xe0a58003028d) (w 0x18cc2098b7f1299 0x6d2209c125125a 0x1a642594489801e 0xcf41188037047a))) (q (q (w 0xde104831b0596 0x1002118cecd0181 0x8244e844018d3e 0xe661cc88c4891b) (w 0x14bc4ee82930565 0x289c191892d11e6 0x2722249c6b51782 0x231224bc3350c1a)) (q (w 0x32ea250c8d900a6 0x2332255c63906c6 0x276c53d44ad936a 0xbc433c80548967) (w 0x8f40604055912a 0x4d41728a78847b 0x163c14744b98d62 0x1ad410784e0851f)))) (q (q (q (w 0x29046be89ee841f 0x24043eb44bd8d6a 0x68a263c7d30fb2 0xd7c2b683dd112e) (w 0x2d94315899b098e 0x342c15a865d0cb2 0x1d5c3a9864d115e 0x11cc51344c78e92)) (q (w 0x4f402d44c7898e 0x2edc263405b8286 0x230c00688d6827b 0x2dc5248110898f) (w 0x195c32c82b50172 0x1d243ab874d115e 0x131c00d8398816f 0x2f8205cc13d0c9a))) (q (q (w 0x356c05c411186c2 0x386c5b2865c8173 0x132608f8144827b 0xbd40e98891032e) (w 0x2e45db84cf94f6 0x10cc02880ba89a3 0x66c726806f06ce 0x25345b2813d056a)) (q (w 0x1463a487570ea6 0x52428c8049031d 0x1440cb8bc1023e 0x2edc028c7510e2e) (w 0x18cc26880e901c6 0xb5c26740bb8172 0x444028411f85e2 0x41408f80e301d2)))))))) (q (q (q (q (q (q (q (w 0x342c190827680a3 0x14423785bf1946 0xbd2028c0b90176 0x2adc0e982d714f6) (w 0x29ec4cf82f08177 0x10fc16081e48223 0x4f60a281190412 0x3445a83250ba5)) (q (w 0xbc409e820906ca 0x446315811105ae 0x253470d84150b41 0x14a405a84c0827b) (w 0x4f4205851b08f2 0x51c0c38195056a 0x1d5c28f82f50992 0x29ec38887970f46))) (q (q (w 0xb643a987490e9a 0xfe433c867b05ae 0x18cc05d81110de2 0x6340248148816b) (w 0x2af409e40498a3e 0x57c0248195056a 0x1d4438b87330e9a 0x1d243ab80e301d2)) (q (w 0xc942dd40499336 0xd7c10486af061e 0xe6405a862b0092 0x12602880b90c66) (w 0x12205ac47d1169 0x2d6c1784049976e 0xe1445340b9820a 0x13fc4b988cc8177)))) (q (q (q (w 0x3b405d81230952 0x2d402480b901c2 0xcec178404980a2 0x266c3c286750ed2) (w 0x14612285bf05b6 0x1aec1788b1516c9 0xa2432d86f30cea 0x18d44b5824500a2)) (q (w 0xf0c02d81aa8173 0x103c3c48c750efe 0x196c2378b6b01da 0x345c14682910512) (w 0x16e31a896b0172 0x249a024cd5b0091 0x44643c80b98b26 0x47c4c0862b0209))) (q (q (w 0xc94088887714aa 0x4464398879079e 0x3840768d9910e1 0x44644088730222) (w 0x13c420284b10105 0x140c69d80c50146 0x28e1e783250d5a 0x44402d80b910ed)) (q (w 0x21e443980a310ea 0x53c43c40498092 0x53c439405b91be 0x51429580ae8173) (w 0x278408c81971782 0x2be024805b0172 0x2bc452803710e1 0x2be024805b03ce))))) (q (q (q (q (w 0x2bc46080371101 0x2be024805b03ce 0x5140a583bd0e99 0x4460768197176e) (w 0x132431d802b0e4d 0x2f041378bff0296 0x2bc0768111032e 0x44601b8874815f)) (q (w 0x11c1658d471969 0x140c09184910146 0x16c18d83cf0222 0x1240f380af016a) (w 0xb9c44140478ee2 0xf3c54081b90106 0x1264498a45110e 0x2be0ee81b30105))) (q (q (w 0x22a2088c14f10e1 0x2a0414f411f824e 0x11e0248046827b 0x61e26e823508b5) (w 0x3b946604047808e 0x63625484ff0d42 0x22ac0cb8b9107b5 0x12e40118025031a)) (q (w 0x3421c88c50726 0x237c024887900b6 0x63e120826109ba 0x13fc0a3806d05cd) (w 0x13fc17c89e10232 0x10e4187419b8952 0x18ac1fc86f883a7 0x46410489810252)))) (q (q (q (w 0x90411d8197028a 0x7960c783cf064a 0x1a640e980a310e9 0x9840f282090102) (w 0x63c1e783250d5a 0x744603808083cb 0x3b4088811f0c0a 0x63c1e7832503ca)) (q (w 0x66e023818f0336 0x20434c81d31101 0x66c19283cf0412 0x11c130818f0d5a) (w 0xb9404181dc8103 0x2e40e9864d0036 0x984357820910e6 0x20422d80470c36))) (q (q (w 0x11c0c388c0808f 0x26c11840478102 0x20625484ff031a 0x231404083e11155) (w 0x11c43c805b001a 0x1d3202dc8930ee2 0x6ac28f86bb069e 0x2edc1dc8ce5028a)) (q (w 0x112469c4081832e 0x61e25484ff0d42 0x1d32095c48b0255 0x6365ea844d17fe) (w 0x27da0c7c47f0101 0x66e296833b1946 0x63e23f83e1031d 0x1d3438b851f1d29)))))) (q (q (q (q (q (w 0x244c35d834f0ea2 0x2edc5e08a270772 0x38e07480e3032e 0x11fc0a7818f01da) (w 0x2eec6cf818c831f 0x2edc5138a0d07c2 0x21c40768e6f032e 0x63623f8771031e)) (q (w 0x3041d882750c8d 0x14f422e846704b2 0x1a7c48085d902ea 0x193403488c30b26) (w 0x63e1e7800d029e 0x6340c780b110e9 0x2c6023805b030e 0x8141da80731c29))) (q (q (w 0x71c11d82b10446 0x63e0a78876831b 0x100417a826d1082 0x6340f3811101da) (w 0x71c481818708fe 0x16e058804700b6 0x240c03980711d2d 0x8ec1588223043a)) (q (w 0x11b466440b1838e 0x23345048a270fc2 0x48c27f811917c6 0x6420c3c3cf13c2) (w 0x1d343c4815f06c6 0x2edc5068d9f0e5e 0x22841e9826f1776 0x57e0c388b311ca)))) (q (q (q (w 0xd3c0368481028d 0xe6c33a82d707fe 0x235c0e68a1f164a 0x2a04062864d053e) (w 0x23342818d3b01a6 0xf3c47288a102be 0x237c0c388b301da 0x57e02d8881008e)) (q (w 0x210446b8c151201 0xbcc17a867504da 0x22cc076815f038e 0x16c02388df030e) (w 0x22ec443808080b7 0x2c405a88bb01c6 0x116c30d88870172 0x66a040c04700b6))) (q (q (w 0xbd433a82d7085a 0x3b4179811b143e 0x2e41f080808163 0x22ec4438047016a) (w 0x20602d845b0c36 0x1aa071cedd1181 0xf4c2b98ea10772 0x230400788e51142)) (q (w 0x367c3d1854080d7 0x50c63a8a4d0ae6 0x73410f8071027e 0xfc4e888d703f2) (w 0x38c03588e90bba 0x128c450845b008e 0x20402d88c1001e 0x18cc0318d4a80d7))))) (q (q (q (q (w 0x3514487845f064e 0x11c06985fb0242 0x16c460806b095a 0x34da071c0811102) (w 0x26dc14986330cee 0x35146c58bb7039a 0x347446b8ea10242 0x34c07180e10aaa)) (q (w 0x11c440806b095a 0x20446084a31142 0x26c0b9404780b6 0x1a8427f84a90ac2) (w 0x113c6068a2680b7 0x70476682010106 0x16e27f805b03ce 0x1ae31682650909))) (q (q (w 0x296450a80570789 0x8ac239846f00a2 0x1463b8826500d6 0x289c1dc8b871225) (w 0x3b4040c1971782 0x1dc4023847f00a2 0x58c1988d4881c7 0x86434880ed05e2)) (q (w 0xcc4333413f8d3e 0x14ac29689df0dda 0x389c26084bf085a 0x1a4409f86750cf6) (w 0x63c34f86150432 0xf320a1c0ed03ce 0x27ec3af87470efa 0x283462c84690a66)))) (q (q (q (w 0x50c0afc58f0ee2 0x7040cb80ed0ee2 0x11fc07181e70222 0x2e202dc04700b6) (w 0x12d445d88870102 0x2e2071c05b008e 0x38c45280ed00a2 0x16e023805b110e)) (q (w 0x3c0618b0f0221 0x20202dc04700b6 0x11c3b88a9d096a 0x90c16b8bce81c7) (w 0x2ac6fb8e6f164a 0x2fb42178c0f17b6 0x279c2c78abb1206 0xfc0c78ce1039a))) (q (q (w 0x1dc425a80e303ce 0x202071c04700b6 0x11c071847f0ee2 0x8ac23983388103) (w 0x58e3168105055a 0x58c178867514e9 0x99405881cd0396 0x1dc423f808101da)) (q (w 0x206023805b01c6 0x79c0a185e3031d 0xe7416b82de8163 0x279c592884105ea) (w 0x44407680b1039a 0x16c07187710102 0x3b34011405b808e 0x12a427f85ed0136))))))) (q (q (q (q (q (q (w 0x94c51140238d42 0x9da040c0ed04aa 0x18b413280b7084e 0x109c41940b181da) (w 0x357433886bb18ae 0x2c4121834f0456 0xd2a058c0ed04ca 0x1c2c3bb8371019e)) (q (w 0x3b404087370e76 0x2a4c5ff8e548103 0x19f40e883870d7a 0x240c58882f105c2) (w 0x163c07682d9019e 0x18dc45e80d8816f 0x1d143ce877d079a 0x2dc38b87110e1e))) (q (q (w 0x52c264802b0102 0x4fa05bc0ed028a 0x70430a83950876 0x3b40f3818f15ea) (w 0xd3c0588a64819f 0x3b4067806b048a 0x15c1ac8b048163 0x12543ea40cf81da)) (q (w 0xc64161829d0cda 0x37dc082817d0c56 0x79c57a81c11462 0x2ffa06cc58f00d6) (w 0x10406780d90c72 0x137405b81950162 0x1dc401180bb01da 0x3c06183848163)))) (q (q (q (w 0x2ea032c065016a 0x19401180b10372 0x1a41b588c28163 0x48c43a814f0c9a) (w 0x88c16b84b2816f 0x72c03186670442 0xa9a031c0ed00e6 0x1d443218c770eee)) (q (w 0x288a06cc0ed14f6 0x38e0768abb04aa 0x18e40fd83630765 0x178c30a813e8223) (w 0x1bd431681e7031e 0x36416b86bd06c2 0x18c08880e3038e 0x19405b80bb0ee2))) (q (q (w 0xb5c0be413f8162 0x4fc0e68b2505ea 0x2dc05d80ed0ee2 0x2c6058811100ca) (w 0x6946b886370789 0x1d243a087510f02 0x51c0268b04816f 0x12c040404d80ae)) (q (w 0x3b40a2814b0056 0x11c02d80b08097 0x79c070805080af 0x1374450803f0b5e) (w 0x33345f182d480a3 0x2f040d5852b070e 0x163c35883d318b2 0x2394450805111ae))))) (q (q (q (q (w 0x15c45984ff008e 0x26c01f845080a3 0x195202dc4ff0952 0xb5c713874b14b2) (w 0x2f6c1218b250cea 0x240c5f6842f0156 0x235c0e689e71576 0x228426e805100b6)) (q (w 0x15c459804711ca 0x23941e980d080a3 0x11c02b80511182 0xf4c0af804a80a3) (w 0x144023800f01da 0x362040c0571142 0x28c2055c0e3038e 0x44405580cf02fa))) (q (q (w 0x22844728063060a 0x11c028808101da 0x2d840f3405180ae 0x48c460888117ca) (w 0x9941354063919a 0x18c45940818c5a 0x18e02b8051008e 0x34c3168bff00d5)) (q (w 0x233407688e51102 0x1c402a814680d7 0x18b41328081020a 0x2394076888101a6) (w 0x18c03581111142 0x15c0238051119a 0xf9c65c894c808f 0xee41a7877114c2)))) (q (q (q (w 0x1242498197176e 0x14a028c0470d6a 0x14602380510c5e 0x2f541a1806f18e9) (w 0x31a41fb810b081e 0x289c5db8cb90a6e 0x2c1202ac1971782 0xe34005888f1b8e)) (q (w 0xb2c334400b87ee 0x125c4e488770bfe 0x70401f800b066a 0x24b423681e70c56) (w 0x2edc65c853718d2 0x65c5e084ab144e 0x14435a8e270ee2 0x11fc02a400b808e))) (q (q (w 0x1dc435a8e270016 0x1c92005c04700a2 0xc9c01440518a6e 0x22d406988728053) (w 0x15e00d88b680ab 0x2ba031c0d310e1 0xc941e782090b5a 0x1ae4628875116a)) (q (w 0x47a02bc0571171 0x1be09188ab079e 0x1be037805710e5 0x1abc2e7868302e5) (w 0x22e4192820b0412 0xaaa055c5090246 0x2ac45588a5064a 0x24b44fa862b0a56)))))) (q (q (q (q (q (w 0x1be326806f0c02 0x24c19b81df0871 0x233c3ec83070592 0xde454082328127) (w 0x24c1928d3b079e 0x15e32680570a06 0x65402b847b10e5 0x1ac03786610096)) (q (w 0x126024800b008e 0x34c43c80a310e5 0x2c024804b80d6 0xd542a684348093) (w 0x3843ea89c309a6 0x300c075804d032a 0xe442c7828f016e 0xfc27f82a51186))) (q (q (w 0x13625588b5114e 0x287c5f685390749 0x84c0e281eb0236 0xc076806d0056) (w 0xd0c09287530ef2 0x704165804d01da 0x31a40f388750956 0x15e0918870809b)) (q (w 0x75a035c0d310e6 0xe6c1dd8a1f160a 0xac5d38d53080a 0x3b424881c100da) (w 0x1d3439c87430006 0x1542558503024a 0x13403580ed0686 0x11c0248c6903ce)))) (q (q (q (w 0x24a005c7710016 0xae443b402b846a 0x2d5c0ca802b10f2 0x13c1db80ad0292) (w 0x1eec38b894d0782 0x10a43a9875110ce 0x1dc448780290c56 0x19dc252836106c6)) (q (w 0x23cc6a2867b071e 0x3a8409086b51b16 0x9ea005c0470016 0xeb435285930bb2) (w 0xe2c63488b71172 0x21cc5f282a103ce 0x2c02381230a12 0x1261e7813c8057))) (q (q (w 0x2102000c00110e5 0x1dbc71d8b191c52 0x1c540e68601121a 0x29845db834f1152) (w 0x193463488ab0092 0x428186b500d6 0x18dc2e5404d915a 0x3741268e4b10ce)) (q (w 0x1c461188790956 0x140c001806d00e6 0x3b409283430372 0x37c1cf404f8922) (w 0x1c042cc81a70b16 0x140c0f38491009e 0x14e41b8404f81da 0x1d44209807300e2))))) (q (q (q (q (w 0x1dc4027834f0006 0x3b40dc8343024a 0x1ad40058001009a 0x1162015c02b008e) (w 0x1ad45308b3f022e 0x19e428985a4809b 0xe0e68b250006 0x1a0c20c8cd3095d)) (q (w 0x3a453684d30746 0x182c3b9800301c2 0x12f40bb80f3083a 0x12d401f88c3054a) (w 0x2312001c6b109fe 0x1a463488c30092 0x22d427f800303ce 0x279c24940038ee2))) (q (q (w 0x1d4085404f99c2 0x13c447806b97aa 0x14bc15e81e7007e 0x2f0429b819719ca) (w 0x13e51389dd096a 0x2914443804916dd 0x193463483cb1126 0x1b1c3b88003009e)) (q (w 0x13e07682568007 0x18ac54989011189 0x1b62988539125a 0x72c24f8cbf13bd) (w 0x12fc26183c90c0e 0x230c03689f50236 0x3b40278343024a 0x1dc423f88b5114e)))) (q (q (q (w 0x2774035404f8006 0x289c1e585370a5e 0x1dc4027806b9782 0xac005800308fe) (w 0x29ac13d4003808e 0xae5d885930bb2 0x22740628a9d1126 0xfc1d6878f0d4a)) (q (w 0x13e2848ce1111e 0xb3411382ed1391 0x1eec1e085fb015a 0x1d4c43387810e2e) (w 0x1dc448786e50ea2 0xc9c252836106c6 0x23cc7508d450052 0x1ad402781211b16))) (q (q (w 0x18e0078062809f 0x17ea036ccbf10f9 0x1c4411389c905da 0x1294487825d0f06) (w 0x2edc3a9874d0052 0xd3c0908d8b1d42 0x18c530806d18d2 0x1ad4027847f115a)) (q (w 0xc0058047001e 0xedc4f388c28053 0x219c00f803f0c7e 0xd841b188a70dca) (w 0x79c19384e7093a 0x23cc0358ea11a8a 0x18bc35a81211b16 0x128438488c2803f))))))))) (q (q (q (q (q (q (q (q (w 0x31a403484e70c56 0x193409083cb1a8a 0xa466a862f003e 0xe00580470006) (w 0x2e372867514c1 0x73424c8b1905dd 0x69c26d82ea803f 0x124428187eb0e02)) (q (w 0x78a014c0030ffe 0x23cc305836107b2 0xdc3fc828f1392 0xc4c3fa86b50012) (w 0x1fac01487ff0006 0xc243f840478006 0x1fec0048047009f 0x11e00180290fea))) (q (q (w 0x2a407f815d0f6d 0x2dc06087c31806 0xd7c1b18349066e 0x1fe42c788f304fe) (w 0x1fac0e087fb006e 0x1fd427f82010626 0xcd419880030fe6 0x1fd4023804f0666)) (q (w 0x1fcc3fd80090052 0x1faa014c0030ffe 0xa401bc801029e 0x2a0404140298006) (w 0x34ec1e780c5019a 0xc3f98503064a 0x18e1d387ea808f 0x11c034c7f918d2)))) (q (q (q (w 0x1be2023c0030052 0x1a644c0862b03b2 0xc942de89250412 0x1ae00187f3079e) (w 0x9fc3f885c10309 0x1ff41a9802307d6 0x1fe463488010fd6 0x2402387f500d6)) (q (w 0xc01487f30ff6 0xa606987ea8047 0x11e001864d0fea 0x1ae01181c10919) (w 0x115a037c0030051 0xcdc3e181991972 0x1ad40db83230fd6 0x2425a8313036a))) (q (q (w 0xc03587f90382 0x3c3f880470046 0x3262035c0230006 0x6d40db892d0c56) (w 0xc1928023001e 0x1fe2038c2090d5e 0xc035807114e2 0x31a43fc40238046)) (q (w 0x1c6001817a80d7 0x1c43fb804900d5 0x1bc03180030c9a 0x1fd409187f10a06) (w 0xeb401540638006 0x1fdc3c780c50d4a 0x142402387ff0716 0x14843f984890046))))) (q (q (q (q (w 0xae00187f500c6 0x1fcc2448047013d 0xc01587f900c6 0x27742ba82b68057) (w 0x1c543aa863f040a 0x125c25e87490e82 0xc3fd81cd0eea 0x11e011802b125a)) (q (w 0x2c940fc81350251 0x94017821f0182 0x11c4f383a30a26 0x3cc04d860b0d9e) (w 0x12d427f84a902ee 0x1fec25e87530ef2 0x1fdc24b81cd0eea 0x2402780030046))) (q (q (w 0x1fcc001802b0ff6 0xc01b40258006 0xfc0b84025804a 0xc01587ff004a) (w 0x6fa012c003006e 0xba421580470cee 0x1fec00f8335039a 0xac0118323001e)) (q (w 0xc01284890d6a 0x32c6428328805f 0x10743b9802f02da 0x1fec00481c3125a) (w 0x7c19a81cd0eea 0x1224011802b001e 0x622017c003004a 0x1ffc012802f0626)))) (q (q (q (w 0x252c06040258006 0x1fc40ea825900fa 0x18ac22e821108ce 0x2404494817509fe) (w 0xac1e785d90092 0x8c01280030c9a 0x1343fb806b005f 0x8c01287fb0012)) (q (w 0x350201bc0030056 0x5947658569006a 0x1a842248bd71502 0xd61e784ff0952) (w 0x12ec379880f0b45 0x2ccc17a86750cf2 0x940e6802b1112 0x279411140478046))) (q (q (w 0x5f415880e713de 0x331c1b1804714f6 0x1fc40208bb7042e 0x15b43fd8009006a) (w 0x2004012864d0056 0x8c0e68003006e 0x3b2c09583fc806b 0x414046404789fe)) (q (w 0x75402387f10082 0x25f42e3839b0776 0x98c4f38ba50c5a 0xd43fc82d10b1e) (w 0xac3fd80090fee 0x200401180250c9a 0x30201ac003006e 0x10d44cc812b1992)))))) (q (q (q (q (q (w 0x16bc1d68ecb01f6 0xfca020c4ff1a12 0x108403b89d70316 0x7f404080e701de) (w 0x1fc45db8bff0ffa 0x18b40ea80b30082 0x1ac401a802f0ff2 0x193401587fb0012)) (q (w 0xdc4008023004a 0x15c2017c0030fe6 0x18ac0288a570ca6 0x70c49687f70ea6) (w 0x1fec004804d00da 0x298c3ba800b0056 0x8c012800f0fe2 0x1abc001802f0912))) (q (q (w 0xbc012848900d6 0xa6c01e40038006 0x49c231800b812a 0x8e00182090572) (w 0x4c402183ab0181 0x2012c159025a 0xc1ab8873003a 0xbe12f80028057)) (q (w 0x200c0b284d5002d 0x824099899d0366 0x1ab400185050282 0xbe015802f006b) (w 0xbc46e802110f1 0xd5a010c02b0006 0xbe001802b825e 0xd6025864d006a)))) (q (q (q (w 0x4b409882250181 0x18d4218815915ae 0x24b46518333066a 0x193409d80091392) (w 0x1ad40d688d90a0a 0xc00688df0c02 0x12c01a88cf10f2 0x7dc0014037805e)) (q (w 0xbe01b88c5005e 0x193445c82fd0045 0xa010c02f0042 0x21e40d68023804a) (w 0xc0108505006a 0xd5c01c88c48043 0x86001802f0042 0x216404489931469))) (q (q (w 0x44285807f003a 0x7443f40258006 0x960018011004a 0x82403f80c70679) (w 0x9445889390636 0x84001800f09ba 0xebc4518ef6804b 0x9c442c814d05a6)) (q (w 0xd4451a80db007a 0x1abc104801d011e 0x4419280950a16 0x94010864d0006) (w 0xc04a81dc804b 0x8426e80251272 0x1fc3f684ee805f 0xae4231800b0006))))) (q (q (q (q (w 0x165c001811f0412 0x3c017802505fa 0x2e01080030022 0x2c114801d10f1) (w 0xc01084dd0022 0x460cf80228017 0x6a00ec23510e5 0x25410481dd067a)) (q (w 0x47200dc3250006 0x72010c0030276 0x6e00181f70036 0x14ac0838de10881) (w 0x143451a81930ae6 0xac00180950006 0x80c19f401d8006 0x22aa011c8e3061a))) (q (q (w 0x7449c40218042 0x2364010800a804b 0x8a005c01d0036 0x74479835f07d2) (w 0xc58780270596 0x8600780250016 0x2c0128b0f01a5 0x2e001802106ae)) (q (w 0x128c22d8b0f029d 0x6c00e80250016 0xc0fa83568017 0x7445280010043) (w 0x1d1c5b240238016 0x9dc35d805903fe 0x29d41f587fd17fe 0x2edc05c862d198e)))) (q (q (q (w 0x22ec001813b0012 0x2d4251801b1172 0x2e011801d0016 0x4600580110005) (w 0x40c162844f06ed 0x2540ab813b01ee 0x2c00181330a0e 0x105c34e40118022)) (q (w 0x141c008401b8b2a 0x113a005c00b0006 0x35942938de10f6e 0x26c03d8a5f0ad2) (w 0x4cc2548cff193e 0xbca008c6b10006 0x7e40fe8129000a 0xfdc15781c7043a))) (q (q (w 0x11c44fd824710f2 0x15dc2b98d9f10fe 0x240cc8cc7141a 0x1dc400181330276) (w 0x17200ec00b176e 0x148c24d80a71456 0x114c0e480e101ee 0x743e68403058e)) (q (w 0x21c400181330d62 0xa008c8750022 0x6a008c0110a0e 0xc38286c503de) (w 0xcac18b401b8016 0x13dc0c0869b02ce 0xf5c030805f11a6 0x54c35888030032))))))) (q (q (q (q (q (q (w 0x4cc282856d1326 0xa1c00d858a803b 0x13e420d80c50996 0x2a0417284b102c2) (w 0x141435888030182 0xa00dc0030266 0xcc400e801b0116 0x4cc091850502a6)) (q (w 0x44001856d1326 0x1a6c0e789e28047 0x740bf84f704fa 0x200c00c806100be) (w 0x4cc28281530d62 0xc008856d1326 0x1ad401186d50a56 0xcc0bf40199102))) (q (q (w 0x6400d80138026 0x1ad401186d50a56 0x14140a988031102 0x264c35881330246) (w 0x6600880030ada 0xeec43f83eb10f1 0x3045408a5d0996 0x642ad8013003a)) (q (w 0x4cc358880302a6 0x442b689930a0a 0x4cc0a8401b8006 0xc008856d1326) (w 0xf943708446803b 0x5bc1cb80c5154e 0x30454087b714d2 0x156c009801b003a)))) (q (q (q (w 0x1ac440181530032 0x14142b689930266 0xe22009c0030022 0x44282856d1326) (w 0x4600180130206 0x39c0028b8313ad 0x4ec004808101de 0x2ffc0058c690006)) (q (w 0x1ff41f580590c5a 0xa52002ca750d76 0x4600180110a0e 0x2304001843d10e5) (w 0x4445f80138022 0x6e05e80028033 0x21cc0cf83530495 0xc08385610036))) (q (q (w 0x6432680111182 0x11f200cc011114a 0x331c1ab401b8022 0xc00988bf003b) (w 0x3dc6c640238022 0x4400183fb0f7a 0xec44a286de804b 0x176429e8025004f)) (q (w 0x962c9869f0006 0x116c002cbb70009 0x8c0f481a3004a 0x4c45f83571176) (w 0x24e41a98003033e 0x444608019096a 0xc008801c8047 0x27bc1718dea803b))))) (q (q (q (q (w 0x1abc1be82a90846 0x1410b89b106be 0x4449c813b0012 0x2c0e68003096a) (w 0x8c09c801d03d2 0x22fc49c819f06a6 0x12d446088bb0026 0xc00883570032)) (q (w 0x11941a340058036 0xdec0aa4013875e 0x21cc083819f0a1a 0x229200cc0110006) (w 0x4400280190042 0x15b405f8872800b 0x160088003000a 0xacc10785c304cd))) (q (q (w 0x2edc65c8ee1129a 0xc09d80090332 0x2c191892d0386 0x28a200cc0050d6a) (w 0x67c28681550706 0xafa00dc1071102 0x248400f81991852 0x3c001834d0f9a)) (q (w 0x302010c0050016 0x14341c18c8b1562 0x84011c19f020e 0x14061801b020e) (w 0x4c42c401b8006 0x41c490809102a6 0x3c0118013833a 0xd5c00d8003000a)))) (q (q (q (w 0x15aa00dc0030022 0x3943578cd30a4e 0xdcc0f388790b1a 0x5dc1c589e70b4a) (w 0x3c008834d039a 0x684285856d0016 0x8fc1cd8555020e 0x6c001815b1102)) (q (w 0x22c200dc0050186 0x22cc0018939087a 0x14007801b0022 0x363401384ee8043) (w 0x164c29e869f1ace 0x17641a981a9083e 0x22cc0108b0f1362 0x24e40018005001e))) (q (q (w 0x331c0f480110036 0x1400780bb0042 0x27ba011c0110036 0x26c417b81f90fb6) (w 0x7a40d4800b161e 0x8401188a9003a 0x1400788b3070a 0x4400d89390006)) (q (w 0x8c45481cd0616 0xc09d80090042 0x6c002800f0016 0xdf40b48668803b) (w 0x6c49c82cf092a 0x1f42010c01d0022 0x18ac0cf80210032 0xd5c479892d06be)))))) (q (q (q (q (q (w 0x24e445680d30bc6 0x22c400e80030022 0x86002800f0036 0xcc40cf83c70fa1) (w 0x23cc00f835f0032 0x34c01083571152 0x3c456800b1162 0x4400d8939000a)) (q (w 0x2622005c01d0006 0x3c2b687030346 0x4400d8939000a 0x2c326801d0d8e) (w 0x359c27781548017 0xd5c48d80f11562 0x6c005898f0022 0xe002800f0006))) (q (q (w 0x2f8a002c13302f1 0x1ac416e821508c2 0x2e00188811182 0x2c44084dd06dd) (w 0x111461a400b8006 0xa02008c0310dfa 0xa041ef40198006 0xc005805b096a)) (q (w 0x13340f682388017 0xd143f1401b8006 0xfd43f9401d8006 0x434002401f8006) (w 0x79a002c0030d62 0xa0443c803f18d2 0x2e001800b01ae 0x8600185550505)))) (q (q (q (w 0xc3f9803b10e5 0xc24183a08047 0x9e0018086804b 0xc02015c0030905) (w 0xc18a402f8006 0xd600183028067 0x44a01bc00305f5 0xc08040398006)) (q (w 0xfe0018114807b 0x1152020c0030821 0xc23b40438006 0x12600182dc808f) (w 0x1b72025c00303d9 0xc247404d8006 0x14600184a6809f 0xc7a02cc003096d))) (q (q (w 0xc262405b8006 0x17e00184cc80bb 0xcba030c003090d 0xc04c40638006) (w 0x1b6001842480d7 0x152a037c00308d5 0xc2bf40718006 0x1d6001843680e7)) (q (w 0x9a203bc0030509 0xc364407b8006 0x1fe00185f280fb 0x187a040c003052d) (w 0xc19640838006 0x2260018368810f 0xa62045c00301ad 0xc314408d8006))))) (q (q (q (q (w 0x24600185ee811f 0x422049c0030811 0xc1b740958006 0x11600180448133) (w 0x3f204dc0030435 0xc003409f8006 0x28e001810c800f 0x272053c003021d)) (q (w 0xc033409d8006 0xee001803a80cf 0x76a054c00303c1 0xc12d40ab8006) (w 0x2be00181ba815b 0x8e2058c00301a9 0xc12440b38006 0x2de00180f8816b))) (q (q (w 0xdd205cc0030379 0xc1b640bb8006 0x2fe0018206817b 0xfc200ac0030029) (w 0xc1f140c78006 0xe00183ec8197 0x1d42066c0a70181 0x302067c2b1055a)) (q (w 0x2c40248071013e 0xac49c40b1817e 0x2be05880af0016 0x2b4225855300c5) (w 0x1cc1fd80b70a0a 0x1ac426e8049008e 0xa00ec6fb003a 0xd2031c6b11572)))) (q (q (q (w 0x124023804b014e 0x12e03880c0806b 0x21c4039c03b0fe1 0x1ea058c00b015b) (w 0x2401d8875045a 0x8b404a407b8162 0x1ffc3fa8011016f 0x2c4004807b0fd6)) (q (w 0x7403188808023 0x44014803b10fe 0x1fd400d80b68023 0x2c4004807b0fd6) (w 0x25ba00dc0110c9a 0xc43c801d86be 0x1a4358808b0076 0x22c00f80110036))) (q (q (w 0xc00780b08007 0x16c09b804a8007 0x21c00384b90d62 0x1240058871114a) (w 0x1e2431b81b0800f 0x18546cf852b1776 0x22045e08197141a 0x11c436887510fe)) (q (w 0x1140458879015e 0xc2443a40118ee2 0x1dc4008804510da 0x221c1f088b48023) (w 0x21b41f088748037 0x1c4059401f815e 0x193400d801f0053 0x1dc405780490022)))))))) (q (q (q (q (q (q (w 0x25a003c0070006 0xea41ae80a1041a 0x124420d88030ab2 0x1ac405785e30a06) (w 0x462f184430516 0xfbc05380270f99 0x4ec008811903e2 0x124428185e3015e)) (q (w 0x942008c04510fe 0x3a741d487cd0702 0x2bc023841b0c42 0xd4052855b0d62) (w 0x44440864d009a 0x4432680490052 0x22c63488788037 0x44326801b0052))) (q (q (w 0x1c024800b0002 0x2c3c02240038006 0x22c00588ab10e2 0xba001c003001e) (w 0x1e021803f0152 0x30401e81350111 0x10c02480bf000e 0x1ac3f540078d62)) (q (w 0x21d44398005000e 0x302002c00310e2 0x1da003c07f009e 0x2f02005c86d045a) (w 0x21d425a8007080e 0x21d4005806b017e 0x164398003000a 0x1e16080ab045d)))) (q (q (q (w 0xd4c16586fd06fd 0x4605480368017 0x4200dc0190fe1 0x302008c0c1007e) (w 0x2fc05580a90972 0x1405f8025003f 0x460418010804b 0x1401d806b0035)) (q (w 0x229a00dc003004a 0x6e002801b0032 0x7c01b809f0199 0x1401580bf003f) (w 0x4dc0408094804b 0x1ac40188311045a 0xec03580090092 0x64c20f40098006))) (q (q (w 0x2eec36587d50662 0x2e3c3818ca30a7e 0x1ad4022864d121a 0x1fd4463888b119a) (w 0x9e00188c30076 0x11405d830b00b5 0xd4c02f806f038a 0x12435880270082)) (q (w 0x9400488c31116 0x2600180050036 0x229425183d11781 0x1445a80230032) (w 0x331c3e9401b8012 0x2c45f835307ba 0x1ac00d80b90872 0x140048023116a))))) (q (q (q (q (w 0x30c44040058006 0x1400788710013 0x16415d8a068017 0x704315803900da) (w 0x10c02486c7125a 0x137443f89390006 0x2c3638707000a 0x1646f081f28037)) (q (w 0x24429580490126 0x28c479892d0526 0x10c005801b0fd6 0x21ec029401b8006) (w 0x24e400580050036 0x6e022800509ba 0x331c3f580130f99 0x21da009c01b096a))) (q (q (w 0xd6c52540238006 0x1e2c0168323129a 0x24b414985f1171e 0x1b1c5b78ca311e6) (w 0x9600186010d6a 0x6c00280130046 0xc1df400b8016 0x137400589388027)) (q (w 0x8e00c800b800a 0x1241088c8115d5 0x17458789b10136 0x1400784dd0946) (w 0x2432013c0230036 0x1b1c01d80c7081a 0x9400940298006 0x2c01180270052)))) (q (q (q (w 0x21d4005c0050036 0x2c00282a30032 0x235423a8876800b 0x21da005c003000a) (w 0x4e00788a90032 0x6cc03a820915c5 0x1bc06084b1026a 0x12435880bf0172)) (q (w 0x8f200dc0030082 0xf3c18e8a810d2e 0x124428185dd04e6 0x11d402b80048047) (w 0x13400d4025800a 0x161c00b401b9102 0x15b4026876d12f6 0x2204002850302d6))) (q (q (w 0x1423a80051a8e 0x14c45db81e2802f 0x9e2c78a4b103e 0x12ac013809111e5) (w 0x14011887910da 0x5e012800b002e 0x136c2c58aaf073d 0x1c042488503034e)) (q (w 0x15b402a8017000a 0x38aa00bc1e7000a 0x26400440238c16 0x13742b6838500ca) (w 0x2edc1fb4009801e 0x362a012c0171d42 0x17c46a24027871e 0x32452580248053)))))) (q (q (q (q (q (w 0x9c35a858f049e 0x9600b800b0052 0x243c5db81c305fd 0x292a013c0171a8a) (w 0x946c580270cee 0x12005c00b002e 0x9600b80098012 0x10c23a80850fd5)) (q (w 0x1cc49c4027800a 0x5c00784dd004e 0x2f413c81f2802f 0xe402181830196) (w 0x2c00b40278006 0x21da005c1e7004a 0x5e001856d098e 0x540468051000d))) (q (q (w 0x193404780a50036 0x2a003c6b10016 0x3446f40159736 0x7e4104801508f6) (w 0x1423e8017000e 0x29400e8316800f 0x1428180c51876 0x1ac4024800b0c9a)) (q (w 0x124440804101ea 0xb442ca847d0d62 0xeec005864d0b7a 0x1400b801503f2) (w 0xcc052401b8006 0x7e400d808f011a 0x18b42c785c5002a 0x1c23e86b10c9a)))) (q (q (q (w 0x1e00280170016 0x1a142fa834107a9 0x2a04119806f00a2 0x142818d3b079e) (w 0x1ac4024800b0c9a 0x5e0d7833f002b 0x1c23d800d11be 0x1e002847d0092)) (q (w 0x21dc6348017119d 0xc00380490016 0x5e23d8004801b 0x272419880bf003e) (w 0xdf200dc00b0c02 0x6bc04e8033046e 0xc43fc8067034e 0x124005864d000a))) (q (q (w 0x54455401d8076 0x24b431680050246 0x3430089c90662 0x33a00ac0070016) (w 0x1b2c23c865d176e 0x1e4c00580050ada 0x1c7c29f87850ebe 0x5c00e80150046)) (q (w 0xcc4319862d0036 0x333c4e4892d0a56 0x1ad4006860113ea 0x363b8800b000e) (w 0x4600883250415 0x9c34d85090041 0x18b445c81a70022 0x24b429583310c56))))) (q (w 0x1400089f51392 0x3445b860110e6 0x600180070016 0xedc03c40078012) (w 0x3c2b6853b00fa 0x1ad46738ca3000a 0x2c00080070c02 0xb))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,86),(1,229),(2,3911164656671242297402),(3,124),(5,112),(7,712789),(9,15301640279),(12,1745089),(33,2007253),(48,16376103076),(86,14227767320),(90,14295728281),(717,7181475876),(1463,138553766846531),(1479,68727060865084),(1499,59),(1872,6107619353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2690538 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x2600180130001 0x2b405a80190fd5 0x3a845db8004801b 0xcc43638b6f001a) (w 0x1c0058009171e 0xe0018001001e 0x22b40e2804300c1 0x2e3c19880030b36)) (w 0x4007800b0012 0xe 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h32 h44 h47 h52 h58 h59 h60 h63 h64 h78 h91 h92 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z962 u27 27),(R u100 Z1867 100),Z2764⟩,⟨⟨(R u100 Z176 100),(R Z4077 u32 32),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1112 85),(R u100 Z2044 100),(R u121 Z2931 121)⟩,⟨Z495,(R Z1338 u92 92),Z2253,Z3310⟩,⟨(R u78 Z720 78),(R Z1655 u92 92),Z2482,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1901 101),Z2796⟩,⟨⟨(R u78 Z288 78),Z4099,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u121 Z2978 121)⟩,⟨(R u15 Z519 15),(R u21 Z1462 21),(R u101 Z2310 101),Z3359⟩,⟨(R u78 Z816 78),Z1732,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1048 21),(R u101 Z1939 101),Z2839⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1219,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z570,Z1530,(R Z2354 u14 14),Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,Z2610,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1995 101),Z2896⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,(R u121 Z1271 121),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3199⟩,⟨(R u78 Z650 78),(R u63 (R u15 Z1569 15) 63),(R u78 Z2374 78),Z3560⟩,⟨Z923,(R u100 Z1846 100),(R u100 Z2683 100),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3984,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z971 91),(R u37 Z1873 37),Z2768⟩,⟨⟨Z181,Z4084,Z181,Z181⟩,(R u21 Z1131 21),(R u100 Z2049 100),(R u121 Z2935 121)⟩,⟨Z499,(R u91 Z1386 91),(R u100 Z2260 100),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u15 Z730 15),Z1659,Z2486,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,(R u37 Z1907 37),Z2804⟩,⟨⟨(R u15 Z305 15),Z4116,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1182,(R u121 Z2093 121),(R u121 Z2982 121)⟩,⟨(R Z536 u27 27),(R u85 Z1482 85),Z2325,Z3415⟩,⟨Z820,(R u100 Z1750 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4026,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1057 21),Z1958,(R Z2856 u127 127)⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z2159,Z3166⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1537,(R u78 Z2359 78),Z3517⟩,⟨Z896,(R u100 Z1796 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u101 Z1999 101),Z2908⟩,⟨⟨Z473,Z4163,Z473,Z473⟩,Z1288,Z2200,Z3207⟩,⟨(R u78 Z698 78),(R (R Z1603 u79 79) u127 127),(R (R Z2432 u79 79) u127 127),Z3603⟩,⟨Z927,(R u100 Z1851 100),(R u100 Z2692 100),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z982 91),(R u101 Z1889 101),Z2777⟩,⟨⟨(R u100 Z185 100),Z4088,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1143 21),(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨(R u78 Z503 78),(R (R u91 Z1390 91) u92 92),(R Z2272 u124 124),Z3321⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u37 (R u1 Z1678 1) 37),Z2511,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u37 Z1913 37),Z2813⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4120,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1195,(R u121 Z2106 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z547,Z1500,Z2335,Z3446⟩,⟨(R Z828 u79 79),(R u100 Z1754 100),Z2588,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z2863⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,Z2164,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z612 u92 92),Z1541,Z2366,Z3524⟩,⟨Z901,(R u100 Z1800 100),Z2644,Z3907⟩⟩,⟨⟨⟨Z149,(R Z4068 u32 32),Z149,Z149⟩,(R u85 Z1103 85),Z2020,(R u57 Z2923 57)⟩,⟨(R Z480 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,(R u63 Z3226 63)⟩,⟨(R u78 Z706 78),Z1641,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3633⟩,⟨Z931,(R u100 Z1857 100),(R u37 (R u21 Z2716 21) 37),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R u101 Z1894 101),Z2792⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4093,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u85 Z1158 85),Z2061,(R u121 Z2943 121)⟩,⟨Z512,Z1447,(R u37 Z2285 37),Z3326⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1704 65) 101),Z2547,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u92 92),(R u101 Z1934 101),(R u63 Z2824 63)⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,Z1213,Z2126,(R u57 Z3112 57)⟩,⟨(R Z560 u79 79),(R (R Z1523 u14 14) u32 32),Z2346,Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,Z2592,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2168,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z616 u92 92),(R u78 Z1545 78),(R u78 Z2370 78),Z3548⟩,⟨Z908,Z1810,(R u100 Z2676 100),Z3911⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4072 u32 32),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1108 85),(R Z2033 u36 36),(R u57 Z2927 57)⟩,⟨Z488,Z1334,Z2221,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z713 78),Z1648,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨Z936,(R u100 Z1862 100),(R u101 (R u85 Z2742 85) 101),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z967 91),(R u100 Z1868 100),Z2765⟩,⟨⟨(R u100 Z177 100),Z4081,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1128,Z2045,(R u121 Z2932 121)⟩,⟨(R u78 Z496 78),Z1339,(R u100 Z2254 100),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u78 Z723 78),Z1656,Z2483,Z3651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨(R u78 Z290 78),Z4100,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u121 Z2979 121)⟩,⟨Z521,(R Z1470 u157 157),(R u101 Z2313 101),Z3376⟩,⟨(R u78 Z817 78),(R Z1734 u36 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1049 21),(R u101 Z1940 101),Z2842⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,Z1221,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z576,(R u78 Z1532 78),(R Z2355 u14 14),Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1786 u36 36),Z2613,Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z2903⟩,⟨⟨Z462,Z4155,Z462,Z462⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3204⟩,⟨(R u78 Z651 78),(R u63 (R u15 Z1573 15) 63),(R u78 Z2375 78),Z3598⟩,⟨Z924,(R u100 Z1847 100),(R u100 Z2685 100),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3987 u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u37 Z1875 37),Z2770⟩,⟨⟨(R u100 Z182 100),Z4085,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨Z500,(R u91 Z1387 91),Z2262,Z3317⟩,⟨(R u15 Z736 15),(R u37 (R u1 Z1666 1) 37),Z2487,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4005,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1027,(R u37 Z1908 37),Z2806⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,Z1188,(R u121 Z2096 121),(R Z2998 u124 124)⟩,⟨(R u91 Z541 91),(R u85 Z1487 85),Z2329,Z3417⟩,⟨Z821,(R u100 Z1751 100),Z2574,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z415 1),Z4137,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1226,Z2161,Z3167⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1538 78),Z2361,Z3519⟩,⟨Z897,(R u100 Z1797 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2909⟩,⟨Z474,Z1294,Z2201,Z3208⟩,⟨(R u78 Z700 78),Z1634,(R (R Z2434 u79 79) u127 127),Z3604⟩,⟨Z928,(R u100 Z1852 100),(R Z2695 u124 124),(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R u101 Z1890 101),Z2778⟩,⟨⟨(R u100 Z186 100),Z4089,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1144 21),(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨(R u78 Z504 78),(R (R u91 Z1391 91) u92 92),Z2276,Z3322⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4009,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u37 Z1914 37),(R u63 Z2814 63)⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1201,(R u121 Z2109 121),Z3105⟩,⟨(R u91 Z548 91),Z1507,Z2340,Z3447⟩,⟨Z830,Z1755,Z2589,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1064 85),(R u37 Z1971 37),Z2869⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1232,Z2165,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z613,(R u78 Z1542 78),Z2367,Z3525⟩,⟨Z903,(R u100 Z1801 100),Z2645,Z3908⟩⟩,⟨⟨⟨Z155,(R Z4069 u32 32),Z155,Z155⟩,(R u85 Z1104 85),Z2025,(R u57 Z2924 57)⟩,⟨(R Z481 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z708 78),Z1642,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3635⟩,⟨Z932,(R u100 Z1858 100),(R u37 (R u21 Z2719 21) 37),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u101 Z1895 101),Z2793⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4094,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1159 85),Z2064,(R u121 Z2944 121)⟩,⟨(R u15 Z513 15),(R u21 Z1449 21),(R (R Z2299 u47 47) u173 173),Z3327⟩,⟨Z795,Z1712,Z2548,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u63 Z2826 63)⟩,⟨⟨(R Z375 u136 136),Z4127,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1215,Z2135,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z565,(R (R Z1524 u14 14) u32 32),(R Z2351 u14 14),Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2593,Z3825⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4039,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1256 u27 27),Z2169,Z3187⟩,⟨(R Z617 u92 92),(R u78 Z1546 78),(R u78 Z2371 78),Z3555⟩,⟨Z920,Z1811,Z2677,Z3912⟩⟩,⟨⟨⟨Z172,(R Z4073 u32 32),Z172,Z172⟩,(R u85 Z1109 85),(R Z2034 u36 36),(R u57 Z2928 57)⟩,⟨Z489,(R Z1335 u92 92),Z2222,Z3304⟩,⟨(R u78 Z715 78),Z1652,Z2463,Z3642⟩,⟨Z943,(R u100 Z1864 100),(R u101 (R u85 Z2745 85) 101),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3982,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u100 Z1869 100),Z2766⟩,⟨⟨Z178,Z4082,Z178,Z178⟩,Z1129,Z2046,(R u121 Z2933 121)⟩,⟨(R u78 Z497 78),(R Z1340 u92 92),Z2256,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u15 Z725 15),(R Z1657 u92 92),Z2484,Z3661⟩⟩,⟨⟨⟨Z35,Z4002,Z35,Z35⟩,Z1016,Z1905,Z2802⟩,⟨⟨(R u78 Z291 78),Z4114,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z2980 121)⟩,⟨(R u15 Z525 15),(R u85 Z1475 85),(R u101 Z2316 101),Z3380⟩,⟨(R u78 Z818 78),(R Z1735 u36 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R u21 Z1050 21),(R u101 Z1941 101),Z2851⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1222,Z2155,(R Z3155 u127 127)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1533,Z2356,Z3505⟩,⟨Z883,(R Z1787 u36 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z2906⟩,⟨⟨Z463,Z4158,Z463,Z463⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3205⟩,⟨(R u78 Z654 78),(R u91 Z1580 91),Z2409,Z3601⟩,⟨Z925,(R u100 Z1848 100),Z2686,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3988 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z979 91),(R u37 Z1879 37),Z2771⟩,⟨⟨(R u100 Z183 100),Z4086,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1140 21),Z2051,(R u121 Z2937 121)⟩,⟨Z501,(R (R u91 Z1388 91) u92 92),(R u100 Z2264 100),Z3318⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 (R u1 Z1672 1) 37),Z2488,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,(R u37 Z1910 37),(R u63 Z2811 63)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4118,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1189,(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z542,(R u85 Z1488 85),Z2330,Z3428⟩,⟨Z822,(R u100 Z1752 100),Z2583,Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z2859⟩,⟨⟨(R u1 Z420 1),Z4139,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,Z2162,Z3168⟩,⟨Z592,Z1539,(R u78 Z2362 78),Z3521⟩,⟨Z898,(R u100 Z1798 100),Z2641,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4065 u32 32),Z141,Z141⟩,(R u21 Z1085 21),Z2011,Z2910⟩,⟨Z475,Z1305,Z2203,Z3209⟩,⟨(R u78 Z701 78),Z1635,Z2435,Z3613⟩,⟨Z929,(R u100 Z1853 100),Z2700,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u101 Z1891 101),Z2790⟩,⟨⟨(R u100 Z187 100),Z4090,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1156 85),(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨Z505,(R (R u91 Z1392 91) u92 92),(R u37 Z2281 37),Z3323⟩,⟨(R u15 Z782 15),(R u101 (R u65 Z1698 65) 101),Z2537,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),(R u101 Z1932 101),(R u63 Z2815 63)⟩,⟨⟨Z370,Z4124,Z370,Z370⟩,(R Z1203 u32 32),Z2117,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u91 Z554 91),Z1518,Z2341,Z3449⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2590,Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4035 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),(R u37 Z1974 37),Z2875⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2166,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z614 u92 92),(R u78 Z1543 78),(R u78 Z2368 78),Z3545⟩,⟨Z904,Z1808,Z2646,Z3909⟩⟩,⟨⟨⟨Z158,(R Z4070 u32 32),Z158,Z158⟩,(R u85 Z1106 85),Z2026,(R u57 Z2925 57)⟩,⟨(R Z484 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z710 78),Z1646,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3637⟩,⟨Z933,(R u100 Z1859 100),(R u37 (R u21 Z2720 21) 37),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2794⟩,⟨⟨(R u78 Z284 78),Z4095,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨Z516,(R u21 Z1456 21),(R u101 Z2304 101),Z3328⟩,⟨(R u78 Z814 78),Z1729,Z2551,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4019 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u101 Z1937 101),Z2829⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,Z1216,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z566,Z1527,(R Z2352 u14 14),Z3496⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2594,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2170,Z3193⟩,⟨Z618,Z1548,Z2372,Z3557⟩,⟨Z921,Z1817,(R u100 Z2679 100),Z3913⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4074 u32 32),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1110 85),(R u100 Z2042 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z491 78),(R Z1336 u92 92),Z2250,Z3305⟩,⟨(R u78 Z718 78),(R Z1653 u92 92),Z2473,Z3644⟩,⟨Z946,(R u100 Z1865 100),(R u101 (R u85 Z2746 85) 101),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z970 91),(R u100 Z1870 100),Z2767⟩,⟨⟨(R u100 Z180 100),Z4083,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1130 21),(R u100 Z2048 100),(R u121 Z2934 121)⟩,⟨(R u78 Z498 78),(R u91 Z1384 91),(R u100 Z2258 100),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u15 Z727 15),(R Z1658 u92 92),Z2485,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u37 Z1906 37),Z2803⟩,⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z2086,(R u121 Z2981 121)⟩,⟨(R u15 Z530 15),(R u85 Z1481 85),(R u101 Z2317 101),Z3412⟩,⟨(R u78 Z819 78),(R u100 Z1749 100),(R (R Z2566 u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u21 Z1053 21),Z1957,(R Z2853 u127 127)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2156,Z3158⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1536 78),Z2358,Z3506⟩,⟨Z894,(R Z1788 u36 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2907⟩,⟨⟨Z469,Z4159,Z469,Z469⟩,(R u121 Z1280 121),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3206⟩,⟨(R (R Z670 u69 69) u79 79),(R u91 Z1584 91),Z2413,Z3602⟩,⟨Z926,(R u100 Z1850 100),(R u100 Z2689 100),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z980 91),(R u37 (R Z1888 u5 5) 37),Z2776⟩,⟨⟨Z184,Z4087,Z184,Z184⟩,(R u21 Z1142 21),Z2052,(R u121 Z2938 121)⟩,⟨(R u78 Z502 78),(R (R u91 Z1389 91) u92 92),(R u100 Z2267 100),Z3319⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),(R u37 Z1911 37),Z2812⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4119,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1194,(R u121 Z2102 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u91 Z546 91),Z1496,Z2332,Z3445⟩,⟨Z823,(R u100 Z1753 100),Z2586,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u37 Z1962 37),Z2862⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,Z2163,Z3178⟩,⟨Z598,(R u78 Z1540 78),(R u78 Z2365 78),Z3522⟩,⟨Z899,(R u100 Z1799 100),Z2642,Z3905⟩⟩,⟨⟨⟨Z146,(R Z4066 u32 32),Z146,Z146⟩,(R Z1102 u150 150),Z2019,Z2911⟩,⟨Z479,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2211,Z3210⟩,⟨(R u78 Z705 78),Z1640,Z2450,Z3632⟩,⟨Z930,(R u100 Z1855 100),(R u37 (R u21 Z2710 21) 37),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R u101 Z1892 101),Z2791⟩,⟨⟨Z188,Z4092,Z188,Z188⟩,(R u85 Z1157 85),Z2057,(R u121 Z2942 121)⟩,⟨Z509,(R u91 Z1393 91),(R u37 Z2284 37),Z3325⟩,⟨(R u15 Z784 15),(R u101 (R u65 Z1703 65) 101),Z2541,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),(R u101 Z1933 101),(R u63 Z2823 63)⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,(R Z1206 u32 32),Z2124,(R u57 Z3111 57)⟩,⟨(R u91 Z558 91),(R (R Z1521 u14 14) u32 32),Z2343,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2591,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R (R Z1983 u47 47) u167 167),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2167,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z615 u92 92),Z1544,Z2369,Z3546⟩,⟨Z906,Z1809,Z2674,Z3910⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4071 u32 32),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1107 85),Z2031,(R u57 Z2926 57)⟩,⟨(R u78 Z486 78),Z1331,Z2220,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z712 78),Z1647,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3639⟩,⟨Z934,(R u100 Z1861 100),(R u101 (R u85 Z2736 85) 101),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1898 101),Z2795⟩,⟨⟨(R u78 Z287 78),Z4096,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u121 Z2977 121)⟩,⟨(R u15 Z517 15),(R u21 Z1458 21),(R u101 Z2307 101),Z3351⟩,⟨(R u78 Z815 78),Z1731,Z2560,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u101 Z1938 101),Z2838⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1217,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z567,(R u78 Z1529 78),(R Z2353 u14 14),Z3498⟩,⟨(R u85 (R u65 Z868 65) 85),Z1783,Z2606,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z2889⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u121 Z1268 121),Z2185,Z3198⟩,⟨(R (R Z643 u5 5) u14 14),Z1553,(R u78 Z2373 78),Z3559⟩,⟨Z922,(R u100 Z1845 100),Z2680,Z3914⟩⟩,⟨⟨⟨Z175,(R Z4075 u32 32),Z175,Z175⟩,(R u85 Z1111 85),(R u100 Z2043 100),(R u121 Z2930 121)⟩,⟨(R u78 Z492 78),(R Z1337 u92 92),(R u100 Z2251 100),Z3306⟩,⟨(R u78 Z719 78),(R Z1654 u92 92),Z2480,Z3645⟩,⟨(R Z957 u27 27),(R u100 Z1866 100),Z2753,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
