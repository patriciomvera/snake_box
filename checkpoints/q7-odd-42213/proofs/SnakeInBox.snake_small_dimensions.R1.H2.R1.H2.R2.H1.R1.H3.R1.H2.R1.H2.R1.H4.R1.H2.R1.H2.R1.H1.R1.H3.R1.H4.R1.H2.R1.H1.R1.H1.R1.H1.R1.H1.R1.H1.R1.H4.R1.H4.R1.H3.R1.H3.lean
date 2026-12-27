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
private def s2687931 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030849705) (lf 14832853205) (lf 12080930868)) (node (lf 1187857) (lf 16845889723) (lf 2056427) (lf 1835203)) (node (lf 119859250946194) (lf 15369609413) (lf 2056403) (lf 119859250946194)) (node (lf 15503515783) (lf 16040714439) (lf 3195179) (lf 15503515783))) (node (node (lf 4630585349) (lf 12148170899) (lf 1153045214430625952) (lf 1925155)) (node (lf 1220629) (lf 12953559221) (lf 139104396091565) (lf 14227955796)) (node (lf 12953329817) (lf 15503777927) (lf 2056315) (lf 12953329817)) (node (lf 8560118009301034107016) (lf 132506252353681) (lf 3342663) (lf 8560118009301034107016))) (node (node (lf 4764917767) (lf 9002857885867424759956) (lf 8707908163813707907236) (lf 11275165736)) (node (lf 14295441557) (lf 106115691421873) (lf 1080995317913796814) (lf 16913268860)) (node (lf 1351717) (lf 15638143113) (lf 141304224653501) (lf 1351717)) (node (lf 7315267629) (lf 9003002018649834406084) (lf 3187075) (lf 7315267629))) (node (node (lf 11342520455) (lf 12416622761) (lf 128108608659625) (lf 1572931)) (node (lf 14429659287) (lf 9445602263833815416992) (lf 1007699) (lf 14429659287)) (node (lf 125906229436549) (lf 1925339) (lf 3187075) (lf 125906229436549)) (node (lf 7449468967) (lf 14564384921) (lf 98966247473176) (lf 7449468967)))) (node (node (node (lf 9518817198302440767492) (lf 132503030833321) (lf 15101305045) (lf 1335363)) (node (lf 6493974569610265067656) (lf 1548349) (lf 62129722662957) (lf 15436636262)) (node (lf 14832378005) (lf 15369543813) (lf 1728691) (lf 14832378005)) (node (lf 26940786647049) (lf 15101206735) (lf 3178801) (lf 26940786647049))) (node (node (lf 11074084997) (lf 1482805) (lf 6913040483) (lf 16107462768)) (node (lf 29138736029701) (lf 16980123837) (lf 9298240007368016167116) (lf 1835222)) (node (lf 15101075617) (lf 8486466157489704943750) (lf 16980599003) (lf 15101075617)) (node (lf 1433773) (lf 14698586323) (lf 3293515) (lf 1433773))) (node (node (lf 13355786375) (lf 12819308711) (lf 1892455) (lf 12886376500)) (node (lf 12147925125) (lf 106115691323553) (lf 62129856946225) (lf 138553766936676)) (node (lf 55528088969221) (lf 1044953874094915720) (lf 9445872513899808129212) (lf 55528088969221)) (node (lf 11879686309) (lf 9003002017000365523092) (lf 98965710602256) (lf 11879686309))) (node (node (lf 11342520453) (lf 12416524441) (lf 16175145189) (lf 1835200)) (node (lf 1253401) (lf 680003) (lf 679987) (lf 1253401)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 3293443) (lf 8412526040113556504708)) (node (lf 12819226791) (lf 15101272217) (lf 116558433779736) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 132504104607913) (lf 139103053717709) (lf 1753123)) (node (lf 7674638256168252833928) (lf 1423205656064114732) (lf 68726792429613) (lf 16107044931)) (node (lf 990895282853200020) (lf 8412670172895966150788) (lf 16980549813) (lf 990895282853200020)) (node (lf 26391030824968) (lf 15101206733) (lf 3178821) (lf 26391030824968))) (node (node (lf 11074183301) (lf 29140413874196) (lf 59930162274341) (lf 12886278184)) (node (lf 10268876947) (lf 16980091053) (lf 1957999) (lf 1925334)) (node (lf 303139) (lf 13356277897) (lf 2072701) (lf 303139)) (node (lf 1532079) (lf 14698569875) (lf 3178845) (lf 1532079))) (node (node (lf 13355901063) (lf 12819161239) (lf 495452590436827174) (lf 14362771508)) (node (lf 1237015) (lf 106115288670369) (lf 62129655382064) (lf 138553901154406)) (node (lf 99517413531813) (lf 1695949) (lf 8188182590) (lf 99517413531813)) (node (lf 12684992653) (lf 1108004270019068054) (lf 15033565200) (lf 12684992653))) (node (node (lf 6198790635083801870468) (lf 1531963) (lf 1925227) (lf 1925312)) (node (lf 17593863929864) (lf 1728707) (lf 2007267) (lf 17593863929864)) (node (lf 10846892702916925472774) (lf 15906513101) (lf 3293463) (lf 10846892702916925472774)) (node (lf 16040452239) (lf 1810525) (lf 126454038577176) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 141302345474265) (lf 15301640227)) (node (lf 10403111059) (lf 12685107381) (lf 139104396091621) (lf 14363033684)) (node (lf 516119) (lf 15503843527) (lf 1135041811574325428) (lf 516119)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 3162439) (lf 6789194545579406164104))) (node (node (lf 1543577607) (lf 103915996881045) (lf 486444291670442020) (lf 14362673192)) (node (lf 14295408787) (lf 516143) (lf 132507192058063) (lf 15436873830)) (node (lf 1351843) (lf 15638143175) (lf 68727664902204) (lf 1351843)) (node (lf 1053944579064430754) (lf 50583239802948) (lf 3309933) (lf 1053944579064430754))) (node (node (lf 22541666164741) (lf 1107986675349635222) (lf 9076870068535266164902) (lf 12080472116)) (node (lf 10268893331) (lf 9445602264933595545776) (lf 9445818464107209818288) (lf 138554572243056)) (node (lf 125906229469349) (lf 1695939) (lf 141303419248833) (lf 125906229469349)) (node (lf 3288719399) (lf 123709622509781) (lf 138548129792016) (lf 3288719399))) (node (node (lf 13758472325) (lf 12819341499) (lf 1007723) (lf 14228676692)) (node (lf 7969822186296669536392) (lf 55531042021381) (lf 2023651) (lf 7969822186296669536392)) (node (lf 15503532199) (lf 15906480269) (lf 3211559) (lf 15503532199)) (node (lf 62125695672361) (lf 123709890978005) (lf 138548666662936) (lf 62125695672361))))) (node (node (node (node (lf 155653) (lf 106114751783057) (lf 16980353243) (lf 1572899)) (node (lf 26940249612297) (lf 12550824091) (lf 1941613) (lf 15301640259)) (node (lf 10805797013) (lf 13758931077) (lf 2056371) (lf 10805797013)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 3244331) (lf 8486285992611741450374))) (node (node (lf 4630814725) (lf 1532083) (lf 1153045214162190496) (lf 1335403)) (node (lf 29138736029715) (lf 139101174472885) (lf 132507057627309) (lf 15772319828)) (node (lf 15100813465) (lf 127008023109831) (lf 1024123) (lf 15100813465)) (node (lf 385069) (lf 1728595) (lf 3162443) (lf 385069))) (node (node (lf 4765048839) (lf 9002839869819446395028) (lf 9003056068993060733092) (lf 15771959336)) (node (lf 99516071190661) (lf 106115691421857) (lf 1080995317913600174) (lf 126459138850916)) (node (lf 29140078370853) (lf 1044953874766020804) (lf 9445872513900345131228) (lf 29140078370853)) (node (lf 4094009381) (lf 8117540287063797563540) (lf 3219847) (lf 4094009381))) (node (node (lf 9731907717) (lf 12416622745) (lf 16175145191) (lf 1597632)) (node (lf 14429642899) (lf 1597507) (lf 1007667) (lf 14429642899)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 3195139) (lf 6641602578041397330052)) (node (lf 11879702695) (lf 15101272277) (lf 12886147096) (lf 11879702695)))) (node (node (node (lf 1106053) (lf 106114751766673) (lf 139103322218701) (lf 1597603)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 68727060930637) (lf 1925187)) (node (lf 14832377997) (lf 117111747289221) (lf 9224480056518695862450) (lf 14832377997)) (node (lf 26391030841380) (lf 16174948559) (lf 3211569) (lf 26391030841380))) (node (node (lf 13221568645) (lf 33538661834789) (lf 15504023779) (lf 16912449571)) (node (lf 46730922074117) (lf 12685058221) (lf 8855504637150434525356) (lf 15302574180)) (node (lf 123708011454617) (lf 14027382981) (lf 16980598971) (lf 123708011454617)) (node (lf 1532077) (lf 14295916691) (lf 3342667) (lf 1532077))) (node (node (lf 10134610055) (lf 12819308695) (lf 60480052543558) (lf 12080144436)) (node (lf 14295408773) (lf 141300197744817) (lf 62129789829200) (lf 15435915366)) (node (lf 55528894341157) (lf 1044953874766020744) (lf 9335178535360133824700) (lf 55528894341157)) (node (lf 15906250925) (lf 9003002018649834291348) (lf 12886081552) (lf 15906250925))) (node (node (lf 10268844169) (lf 106115288703145) (lf 15638241449) (lf 15302393956)) (node (lf 17593863946260) (lf 811075) (lf 67076786634802) (lf 17593863946260)) (node (lf 1368103) (lf 7315497029) (lf 3318163) (lf 1368103)) (node (lf 11745419407) (lf 16846135515) (lf 14362542104) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 14832804045) (lf 1753251)) (node (lf 5570224147) (lf 106115557187765) (lf 110016382146554406048989228) (lf 16107724912)) (node (lf 990895282853150860) (lf 1630279) (lf 16443547861) (lf 990895282853150860)) (node (lf 128104984289447) (lf 16174948557) (lf 3227973) (lf 128104984289447))) (node (node (lf 13221666949) (lf 32988905898004) (lf 59380406698052) (lf 11274838056)) (node (lf 99516071190675) (lf 9298023808194401697964) (lf 7584211047) (lf 16107880560)) (node (lf 319523) (lf 14564335815) (lf 68727731888189) (lf 319523)) (node (lf 1925295) (lf 8043744303020015894674) (lf 3277149) (lf 1925295))) (node (node (lf 13356032135) (lf 855785096216887446) (lf 9076870068535266394310) (lf 15033860148)) (node (lf 1677910035) (lf 141300197695665) (lf 9445818464107210014928) (lf 16108052592)) (node (lf 95119098552453) (lf 1679555) (lf 141304224686305) (lf 95119098552453)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 126453501706256) (lf 15906349229))) (node (node (lf 9731940485) (lf 4228358203) (lf 893035) (lf 16107700336)) (node (lf 6789122479188201341064) (lf 1859779) (lf 2007251) (lf 6789122479188201341064)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 3178789) (lf 10847144907794593103878)) (node (lf 8781505959783715618958) (lf 68725718556749) (lf 10201423896) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 1153045214430691536) (lf 15302156388)) (node (lf 14161207443) (lf 139100906021045) (lf 132507057823949) (lf 15034122324)) (node (lf 1318945) (lf 13893165191) (lf 16577781975) (lf 1318945)) (node (lf 8560118009301034123428) (lf 16175079633) (lf 3211591) (lf 8560118009301034123428))) (node (node (lf 2617319431) (lf 134702322458773) (lf 59380406452260) (lf 15033761832)) (node (lf 117110136283283) (lf 12953575611) (lf 132507192058031) (lf 1835115)) (node (lf 1368227) (lf 14564253833) (lf 68727664771132) (lf 1368227)) (node (lf 1417261) (lf 50583239802900) (lf 3342701) (lf 1417261))) (node (node (lf 22541666230281) (lf 1107989974287171734) (lf 9076870067985174806694) (lf 15772057652)) (node (lf 118207768879251) (lf 9445602264933595545760) (lf 9445818464106941382832) (lf 118207768879251)) (node (lf 125905424130181) (lf 1794255) (lf 141304157569248) (lf 125905424130181)) (node (lf 4228259887) (lf 14564384981) (lf 10200834072) (lf 4228259887))) (node (node (lf 918828891648401540) (lf 12685107355) (lf 1941739) (lf 1753155)) (node (lf 7969822190145161576584) (lf 11953868503918561476612) (lf 2023635) (lf 7969822190145161576584)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 3227943) (lf 127004935774343)) (node (lf 62125695639569) (lf 139103322218715) (lf 11274616867) (lf 62125695639569))))) (node (node (node (node (lf 286725) (lf 132504104607919) (lf 123709890928845) (lf 1573027)) (node (lf 44533509398537) (lf 16845856923) (lf 68727060930661) (lf 15302418532)) (node (lf 12684894363) (lf 15369674949) (lf 1859795) (lf 12684894363)) (node (lf 1384489) (lf 1712209) (lf 3309867) (lf 1384489))) (node (node (lf 9463472261) (lf 1466515) (lf 9445746396616225063072) (lf 1925283)) (node (lf 46730922074131) (lf 12953559213) (lf 139104127590605) (lf 131955623329876)) (node (lf 12953329809) (lf 118211393151111) (lf 8389615675) (lf 12953329809)) (node (lf 483375) (lf 5704933395) (lf 3244363) (lf 483375))) (node (node (lf 10134560903) (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 131952670539816)) (node (lf 117108257235077) (lf 141300197744829) (lf 1076488969238724782) (lf 15772450916)) (node (lf 29139809902597) (lf 972891882010476680) (lf 9445872513900345131196) (lf 29139809902597)) (node (lf 7315234853) (lf 9003002018649834406036) (lf 9663963152) (lf 7315234853))) (node (node (lf 92919001325701) (lf 12953526441) (lf 132506789404841) (lf 14228652116)) (node (lf 14429642887) (lf 565315) (lf 811091) (lf 14429642887)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 3227907) (lf 8412490009117514285188)) (node (lf 12819243183) (lf 123709622493337) (lf 10201096216) (lf 12819243183)))) (node (node (node (lf 1204357) (lf 132504104607917) (lf 15101305037) (lf 14227767331)) (node (lf 7674638256168252850316) (lf 68723570810925) (lf 68727060930605) (lf 1597547)) (node (lf 846764701211852940) (lf 125907840311429) (lf 16980549861) (lf 846764701211852940)) (node (lf 22542538801160) (lf 132506252353743) (lf 3178813) (lf 22542538801160))) (node (node (lf 11074117765) (lf 32988906012708) (lf 8634112179769926238370) (lf 16912769148)) (node (lf 46732801155093) (lf 139100905971885) (lf 9298240007368015970476) (lf 15436791910)) (node (lf 123708011454609) (lf 14564253893) (lf 16846119099) (lf 123708011454609)) (node (lf 1925293) (lf 14698602707) (lf 3178833) (lf 1925293))) (node (node (lf 11208351879) (lf 16577454265) (lf 60480052543526) (lf 13087703092)) (node (lf 14295670933) (lf 106115557171377) (lf 62129789829168) (lf 15772467302)) (node (lf 55528894275589) (lf 1044953874766004360) (lf 9445872510601273245884) (lf 55528894275589)) (node (lf 11611185293) (lf 1108004270019068102) (lf 13087408144) (lf 11611185293))) (node (node (lf 11342585993) (lf 106115288703129) (lf 16175145129) (lf 15436611686)) (node (lf 13745371906056) (lf 1614019) (lf 2023669) (lf 13745371906056)) (node (lf 56628003282983) (lf 7315628109) (lf 3326211) (lf 56628003282983)) (node (lf 16040452263) (lf 14698569883) (lf 15033630744) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 8855234388183685070992) (lf 16980353237) (lf 1835043)) (node (lf 10134659219) (lf 12953559227) (lf 110016824881924623630434348) (lf 16912449603)) (node (lf 270359) (lf 179225160597510) (lf 16443547829) (lf 270359)) (node (lf 128104984289445) (lf 14027432081) (lf 3293509) (lf 128104984289445))) (node (node (lf 13221798021) (lf 103916265447589) (lf 59380406698020) (lf 13087604776)) (node (lf 117108257235091) (lf 1564735) (lf 7584210991) (lf 16913186940)) (node (lf 417827) (lf 15638077639) (lf 68726792364093) (lf 417827)) (node (lf 1532067) (lf 1744981) (lf 3318163) (lf 1532067))) (node (node (lf 1122313) (lf 1107989974287270054) (lf 9076870068535266394278) (lf 125356405981236)) (node (lf 1677910023) (lf 141300197630113) (lf 9445818464107210014896) (lf 16912449643)) (node (lf 125905692598437) (lf 1794253) (lf 141304224686273) (lf 125905692598437)) (node (lf 15906218125) (lf 1108004270018969750) (lf 15771762704) (lf 15906218125))) (node (node (lf 11611021453) (lf 4094124083) (lf 909419) (lf 16913006716)) (node (lf 7969714099905612644488) (lf 1613893) (lf 2007219) (lf 7969714099905612644488)) (node (lf 11745435815) (lf 13758931085) (lf 3227941) (lf 11745435815)) (node (lf 1450033) (lf 191321265045580) (lf 15771828248) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1482931) (lf 1013430876934635680) (lf 15435874339)) (node (lf 14161240211) (lf 16980091067) (lf 132507057823917) (lf 125358553464916)) (node (lf 2214797329) (lf 15503909063) (lf 2023655) (lf 2214797329)) (node (lf 8560118005452542083208) (lf 15101206673) (lf 3227975) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 6936804533563976614036) (lf 9003074085041039229124) (lf 125355600674856)) (node (lf 10268876933) (lf 12953575599) (lf 132507191861423) (lf 1925344)) (node (lf 1466531) (lf 15638143173) (lf 563017030879117372) (lf 1466531)) (node (lf 3288703013) (lf 46734747664404) (lf 3285391) (lf 3288703013))) (node (node (lf 92919001325703) (lf 1107989973884518550) (lf 132506789404901) (lf 131953475846196)) (node (lf 10268893319) (lf 9445602264933595480224) (lf 9445818463007429755056) (lf 10268893319)) (node (lf 99517413499013) (lf 1925327) (lf 141304157569216) (lf 99517413499013)) (node (lf 7449485359) (lf 15101272279) (lf 10939990040) (lf 7449485359))) (node (node (lf 113259362508934) (lf 16845873339) (lf 1958123) (lf 1753283)) (node (lf 7969822190145161560200) (lf 11953940561512599404548) (lf 2023603) (lf 7969822190145161560200)) (node (lf 11745419399) (lf 14027448519) (lf 3309863) (lf 11745419399)) (node (lf 11215841098488869093392) (lf 15101305051) (lf 11275624488) (lf 11215841098488869093392))))) (node (node (node (node (lf 286727) (lf 106114751766697) (lf 139103322218709) (lf 1597475)) (node (lf 44533509529617) (lf 9224227824150620029082) (lf 62129722662989) (lf 15435874371)) (node (lf 12684845197) (lf 14295801989) (lf 1859763) (lf 12684845197)) (node (lf 26940786663461) (lf 184723389906960) (lf 3326251) (lf 26940786663461))) (node (node (lf 10000343173) (lf 12550824083) (lf 1859683) (lf 16107044899)) (node (lf 46732801122323) (lf 139101174472877) (lf 139104127590573) (lf 138552693194836)) (node (lf 15100813457) (lf 127008023044231) (lf 1007675) (lf 15100813457)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 3260747) (lf 10994736881380318609442))) (node (node (lf 11208302727) (lf 9002857885867424645268) (lf 9003074085041038983332) (lf 138549740404776)) (node (lf 117110136316053) (lf 106115691389105) (lf 1974385) (lf 131956697071716)) (node (lf 55528894308389) (lf 1044949476048404616) (lf 9445872513900345000124) (lf 55528894308389)) (node (lf 7315365933) (lf 9002984002601856041108) (lf 10939924496) (lf 7315365933))) (node (node (lf 10268778629) (lf 12953526425) (lf 15638257833) (lf 1753280)) (node (lf 963853893275631750) (lf 581699) (lf 811059) (lf 963853893275631750)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 3252619) (lf 8412526037914533249156)) (node (lf 11879702671) (lf 14564368537) (lf 13087473688) (lf 11879702671)))) (node (node (node (lf 1335429) (lf 106114751733905) (lf 16980386013) (lf 14228414548)) (node (lf 7674638256168252850312) (lf 1423171021246464044) (lf 68726792429645) (lf 1925315)) (node (lf 990879889287708812) (lf 125908377182341) (lf 16980549845) (lf 990879889287708812)) (node (lf 26391030841352) (lf 123709085573265) (lf 3309885) (lf 26391030841352))) (node (node (lf 13221601413) (lf 32988906012692) (lf 1876069) (lf 98967321215016)) (node (lf 46732801122309) (lf 16980091061) (lf 9298226494919463764140) (lf 1753195)) (node (lf 1335331) (lf 15637995717) (lf 1135045110511911098) (lf 1335331)) (node (lf 1433763) (lf 14430134419) (lf 3244369) (lf 1433763))) (node (node (lf 11208417415) (lf 12416508055) (lf 56631426072614) (lf 116560312827956)) (node (lf 117110136283269) (lf 141300197728433) (lf 62129789599792) (lf 131956831289446)) (node (lf 88255274378863047984037892) (lf 181426532745282) (lf 909375) (lf 88255274378863047984037892)) (node (lf 15906218149) (lf 972895731106496662) (lf 14362476560) (lf 15906218149))) (node (node (lf 11342651529) (lf 106115288604825) (lf 1080992019110461608) (lf 1572971)) (node (lf 17593863946248) (lf 1630403) (lf 2056437) (lf 17593863946248)) (node (lf 56627600613383) (lf 14027432133) (lf 3350935) (lf 56627600613383)) (node (lf 16040583343) (lf 1126020867820241050) (lf 125354526933016) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 1466419) (lf 16980353229) (lf 1835171)) (node (lf 14161191059) (lf 139101174472891) (lf 110016824868412175078228012) (lf 16913031292)) (node (lf 516129) (lf 14430101703) (lf 16443416757) (lf 516129)) (node (lf 101716168319113) (lf 132506252353741) (lf 3342661) (lf 101716168319113))) (node (node (lf 7231862348606289805445) (lf 101716973625493) (lf 55531914428452) (lf 116559507521576)) (node (lf 12147925139) (lf 516155) (lf 7449927727) (lf 15302656100)) (node (lf 811043) (lf 14027382921) (lf 68727664902236) (lf 811043)) (node (lf 1925307) (lf 51132995510293) (lf 3178861) (lf 1925307))) (node (node (lf 22541666164743) (lf 1107989974287270038) (lf 9076843046387410583718) (lf 126455917625396)) (node (lf 1252013892092182534) (lf 7121298999747529801888) (lf 8892402629997261095088) (lf 16913358972)) (node (lf 99517145063557) (lf 1925325) (lf 141304224555201) (lf 99517145063557)) (node (lf 8707709976289488437388) (lf 1108003719927611542) (lf 131951059927056) (lf 8707709976289488437388))) (node (node (lf 13758505101) (lf 8254890043) (lf 876643) (lf 14227767363)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 2056439) (lf 7969822190145161576596)) (node (lf 11342766215) (lf 14832738445) (lf 3309861) (lf 11342766215)) (node (lf 62125695688745) (lf 191323345494092) (lf 131951596797976) (lf 62125695688745)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 1153045214430691488) (lf 15436374118)) (node (lf 7748434236364146507923) (lf 106115557138605) (lf 139104396091597) (lf 126458065109076)) (node (lf 10805780625) (lf 14430036103) (lf 2023639) (lf 10805780625)) (node (lf 8560118009301034123400) (lf 16174948497) (lf 3293511) (lf 8560118009301034123400))) (node (node (lf 2617434119) (lf 9002857885867424759972) (lf 9003074085041039229092) (lf 126455112319016)) (node (lf 12147957909) (lf 105565935583406) (lf 131407143362735) (lf 16107962480)) (node (lf 1859747) (lf 14564237449) (lf 68726725247036) (lf 1859747)) (node (lf 4094042157) (lf 50583239688212) (lf 3252619) (lf 4094042157))) (node (node (lf 10268778631) (lf 12953526453) (lf 15638257893) (lf 138550545711156)) (node (lf 118207768879239) (lf 9445602264933327044768) (lf 1007715) (lf 118207768879239)) (node (lf 125906229502117) (lf 1794243) (lf 3162371) (lf 125906229502117)) (node (lf 4228243495) (lf 123709622509721) (lf 92369177608216) (lf 4228243495))) (node (node (lf 113261375774854) (lf 12819325083) (lf 1925347) (lf 1835075)) (node (lf 12550627475) (lf 14295867589) (lf 2056419) (lf 12550627475)) (node (lf 15503581351) (lf 16040730831) (lf 3162411) (lf 15503581351)) (node (lf 106114751783081) (lf 139103053766869) (lf 12080021539) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x94e12984fd04b5 0x8f611e84f5048d 0x96e064815d0556 0x8f236dc21d04ad) (w 0x1ea36ec0c902ae 0x13bc2a4437586ea 0x9b412045498a9a 0x13c4223454d8542)) (q (w 0x9ec08044418882 0xf0a13dc10f0226 0x14ea1e1c3cb09e6 0x13ec1ea43cb8a46) (w 0xf5618b83cf879e 0x1aa2223c307078d 0x18c236fc3e907c2 0x115a370c26704d2))) (q (q (w 0x19b418e851b02f2 0x19b2371c6670c62 0x1b8e31886e308ce 0xf02372c31d07a5) (w 0xc7c1e746e785fe 0x1bae27e82408dd3 0xf0a376c2070371 0x12642a442ff85fe)) (q (w 0x15ae2b585708ddf 0xd3c2c285b50b51 0x5dc12c4571834e 0x2ec11082408de3) (w 0x1bd610882d88de7 0x151a37bc31f0039 0x161a37cc5110546 0xf122c3c1a70ade)))) (q (q (q (w 0x139c21b46fb874e 0x1bfe29581b88dfb 0x1054380c50f0789 0x1c160e481b88e07) (w 0x1c1e20b849f0a91 0x5e4384c51d08b1 0x1c3615782408e17 0x1922387c17504a5)) (q (w 0x1bda388c6530256 0x48433446f785de 0x4ec0ce47138246 0x120c2a447158272) (w 0x1c6609180f48e2f 0x13ee27d850904b1 0xef238dc52907dd 0x16140d3471d89d2))) (q (q (w 0x1c7e20784248b0b 0x682390c3810989 0x3f2391c20702a2 0x962392c121017e) (w 0x4ec09e87278a3e 0x874288870c8e53 0x11b4108819e8e1b 0x1cb615482e08e57)) (q (w 0x104c17f472f8242 0x1cce29185388e63 0x110a39ac0bd01f9 0x14b42854737860a) (w 0x1cee274822e8e73 0x160c39ec5bf0ac9 0x73c256473f8012 0x6823a0c43d0886))))) (q (q (q (q (w 0x1d0e25681cb039e 0xd3c004873d0b49 0x1d162df85a48e7b 0x6e23a3c4a50879) (w 0x1fa14ec29d0562 0x51c21b41eb83d6 0x15b62b7856c8e93 0x10ca2b7c221013d)) (q (w 0x142a3a5c3b909ca 0x51c0c5474d8446 0x1d4611181b88e9f 0xef23a9c5230a6d) (w 0x14a4285475589ca 0x1d660a3843a8eaf 0xeea3adc2bb05b5 0x1594004475d89c2))) (q (q (w 0x78c16c45658ace 0x13a41dd456783d2 0xb723b0c2310ebf 0x12ba3b1c1e903c6) (w 0x1d9626a84db06e2 0x14da39cc3ad0e71 0x1d4412b476786d6 0x8fa3a8c13b02fe)) (q (w 0x87432d4769843a 0x1cfe39f81a68ed7 0x69a3b6c15f0ed1 0x138429b45838b06) (w 0x16941a7476f8776 0xa4e14981b88b4b 0x1dc615582990371 0x8c23b9c71d0461)))) (q (q (q (w 0x1cc0894775815a 0x15842af80088eef 0x4c409a87748abf 0x1de60a2818c8ac3) (w 0x2843bdc2a10481 0x1dfe24285368efb 0x2323c0c0a901e1 0x138c29d408d80ea)) (q (w 0x1e1618783c28f07 0xf4229ec5230a79 0xa0c2854787874e 0xa3429c4283850a) (w 0x1bc07e4285891a 0xa4e14f82928f13 0xa5614a82a50371 0xf0a3c5c4e10779))) (q (q (w 0xdf420e478d85ea 0x1e3e1d383c686fb 0x1e4611884e70869 0x151428181c9047d) (w 0xe6c23747938396 0x1e561ee83450692 0xf4a3cbc3ad0799 0x1e6628f80e3075e)) (q (w 0x10cc3cdc4df0a6d 0x87c0b2823e8f3b 0x14c12c479f8356 0xe04261405380a2) (w 0x1e8e25b85708f43 0x60a3d2c42b08a9 0x96412b805303d2 0x112a3d3c0e107a6)))))) (q (q (q (q (q (w 0xaf414a47a98966 0x1d6a3d5c2df05c2 0x83410281b9052a 0x12cc26647ad8f56) (w 0x102c1c884248f5f 0x1ece07087288f63 0xe3421147a78f4e 0x1ede1fe841e8f6b)) (q (w 0x14e23dcc0670e69 0x9c07b47bb890a 0xfc41e147bd81f6 0xaf410681b88f7f) (w 0x1f0616d82e10576 0x113a3e1c17f04a9 0x103c2a347c58626 0xaec0dc47c78aae))) (q (q (w 0x1f2e1ec87868f93 0x1f3601380290479 0x11323e7c4990a89 0x79438247d18966) (w 0x1f4e02484568e0b 0x904123821f0e09 0x141c11f424785c2 0x116a3eac43f09e2)) (q (w 0xdc421247d78a36 0x11a41cd84da86e3 0x15b62b680088fb3 0x9623edc2050525) (w 0xaf414947dd8302 0xafa3efc2e105be 0x58412147e184f2 0x7b412a47e38a2a)))) (q (q (q (w 0x1b6c0f482588fcb 0x14ac0dc81e9843a 0x10a422647e789ee 0x1f0e28e87c28fd3) (w 0x1f823f5c51d0db5 0xd2a3f0c6db03d2 0x78c12947ed8642 0x1fc601681128fdf)) (q (w 0x9023f9c429089d 0x2223f0c21d0fc2 0xf12044c047009a 0xc0421e47f5880e) (w 0xa5c0dc47f78936 0x10ac22947f9854e 0xaf43f782de8ff7 0xd3c3a285928fdf))) (q (q (w 0x1214245874585fa 0x1f7c3ed87c08ffb 0x1f7e27f84448fb7 0x11ec2a247ff8a86) (w 0xb6c12082470a06 0x7340b242478546 0xbc1ba4801805a 0x7ae02681ea86eb)) (q (w 0x14ba400c1391001 0x11f4262452f8902 0x130623e84c0898b 0x10b2194c2ef0651) (w 0xbc41d9442d85e6 0xc4617683108767 0x60a1eac3dd07a9 0x11f426141838276))))) (q (q (q (q (w 0x12a623d84a88987 0x12b2255c47b0955 0x11ec25744ad88f6 0x59609c8164895f) (w 0x59a0b1c13902c5 0x4e40b441678272 0x1c8623e872082d3 0x1e82382c1390e09)) (q (w 0x2fc2a647a188fa 0x125e23984968a9b 0x124a24ac4730929 0x4cc0b8449388e6) (w 0x5ce099817282e3 0xc5217ec2e505f9 0xb9417d431585ce 0x53e098814e85f7))) (q (q (w 0x1c8a392c26d0e49 0x144c39b472384d6 0x1ffe28687fe8e6f 0x1d423c9c2ad0f25) (w 0x11ec3a147518a3a 0x1e7e0da879e8e87 0x1e8a3fec4730ff9 0x15a400447a388ea)) (q (w 0x262b180088ad3 0x69a2b1c57f034d 0x168c1a741a78b02 0x16062d3834e8aff) (w 0xd3a2d1c5a9069d 0x17042cc434f8b56 0x158e2e085628b33 0x222bfc5c10afd)))) (q (q (q (w 0x170c0d340098b86 0x15d62df8574834f 0x164a2bdc5bf0af5 0x16fc2ce45938b7e) (w 0x16062de85808b3b 0x167a2cac5b50b29 0x16d42b4459f8b6a 0x168e2da85a28ad3)) (q (w 0x722d3c68f0039 0xbc400e435986b2 0xbb6176801c85e3 0x722d4c6070039) (w 0xb8c00e45ab8d1a 0xbbe177801c85c7 0x72179c2f30039 0xd7c00e435386a6))) (q (q (w 0x16d631a801c86bf 0x722dec6850039 0x198c00e45bf8cf2 0x170e34b801c8b83) (w 0x72303c6930039 0x1a2400e46358cfa 0x179e2f3801c8cc7 0x7233cc6810039)) (q (w 0x173400e464d8c9a 0x6e00d8362803b 0xd8a2e6c60b06c5 0x5c1b140118022) (w 0xd8e31285cc802f 0x10b22d3c6250b4d 0x4bc2d4442d827e 0x16ae31185aa8b53))))))) (q (q (q (q (q (q (w 0xbca171c60905c5 0x17f42da42f3827e 0x16f630d85bc8b6b 0x17022dfc60f0b7d) (w 0x18b42e145c18c0a 0x173631486068b87 0x198a303c6130c69 0x17742f3460b8c3e)) (q (w 0x186e30b86788bcf 0x72312c6010c99 0x14443c9401d8b8e 0x18d63a882528b8f) (w 0x1e9a326c2e50ff9 0x51c3c846638a3e 0x51c37e822c8cf3 0x86c10c873e8cfb))) (q (q (w 0x8cc11781450d03 0xe6c184834c8d0b 0x364176468988d2 0x147422b468d81ba) (w 0x195a349c1790d1f 0xbc234bc65d0966 0x115237ec4fb02ee 0x16c0c8473f82f2)) (q (w 0x51c116475183f6 0x80c10587c88f23 0xb7a3c9c2e105b6 0x1fe410182df857a) (w 0x138c3c847a78f26 0x22412c47fd8f76 0x8fa044c51f01ca 0x1e7c10f88038062)))) (q (q (q (w 0x171c0f281b90f3f 0x91e12382e105b6 0x171e11e88010225 0x1cf23cdc79b0869) (w 0x50421b473d874a 0x201e38e822e900b 0x15242a381cb0dfd 0xa8c28882468dff)) (q (w 0xc40e78164848f 0x151c281823f0482 0x5ac0c548098a92 0x1e7c120480b8282) (w 0x80c0dc479f843e 0x11d4266480d8416 0x4c40c5480f88e6 0x16e424b48118266))) (q (q (w 0x34c07548138b46 0x97c3b44815814a 0x206625987e8902f 0xf1240dc3db0789) (w 0x1044373481d819a 0x207e21487a88dcf 0x4400b801b0b81 0x1cc03180909043)) (q (w 0x209612f82569047 0x209e02b80d501dd 0x4c409b84350c31 0x20ae24284329053) (w 0xb9417586830d2a 0x20be29187ba905b 0x158c147c58d051d 0x14fc29b847904ee))))) (q (q (q (q (w 0x14fe292853a84ef 0x1542418c4850ea5 0xee20edc1db03ba 0x1c32419c2e905ca) (w 0x15fc2d6470d84be 0x146c18e83cc906b 0x12560e08494906f 0x20e610e825f0481)) (q (w 0x20ee1d383db07a1 0x20f609981310319 0x1d2e24782f70e95 0x1e7624783650f39) (w 0x3c241fc041089d 0x10d2420c0590156 0xbdc39e48438852 0xbde41983bb077e))) (q (q (w 0xbea01fc03f107d 0xa8c3b4483386ca 0x10ea41fc25f0a22 0x151a422c36906da) (w 0x145c35345038a06 0x212618e8452908f 0xd1a425c429007d 0x6fc29c484d873e)) (q (w 0x209610e8824909f 0x16f2428c03505d9 0x214e008801b002e 0x21561d383db0dc9) (w 0x2092423c511108d 0x4e442848578a3e 0x46608c80ea90a3 0xf2a410c6711041)))) (q (q (q (w 0x149c2a848598512 0x217600d82ee90b7 0x217e25d817f08a9 0x6c00880170c0d) (w 0x33441c48618d62 0xb6241cc5170542 0xf4a431c25f057a 0x147c432c31f01ca)) (q (w 0xf6c1d3883690cf 0x16862d08314906f 0x21a6231831d0695 0xf5a435c52b0a89) (w 0x21042b2486d875e 0x214240ac827102a 0x8140dc4827802e 0x4e411f4841841a))) (q (q (w 0x494170486f827a 0xc5c18f885c90e3 0x6c00b85cc90bb 0xd9421948738da6) (w 0x10b623f842c90eb 0xae1a5802b0685 0xf1a43bc3110685 0x200c12040bb8176)) (q (w 0xc0c1ca83449007 0xfac297487980c6 0x1fa40c384cc87d7 0x3941e74187886a) (w 0xebc178487b863e 0x10a4259818690fb 0x21fe0218314830f 0x124c17e85950b71)))))) (q (q (q (q (q (w 0x16e60ba82548927 0xbba440c1570341 0x10141fc80950022 0x220e02883c1078e) (w 0x108a442c0990201 0x30c07e48878712 0x12642a1488980ce 0x1fe442082de9117)) (q (w 0x1f723e0c7c1052e 0x38407b47dd8a3a 0x1f4e02387d2911b 0xf4a447c5550f81) (w 0x3f2448c0e109f6 0xbf2449c0f7008a 0x1f9244ac55f0b22 0xe9c1e947e583de))) (q (q (w 0x22661d383c0912f 0x226e1f183050781 0x1c1237dc3d90df5 0x152244ec7690576) (w 0xe6c26e489f880e 0x1e9e09687a69143 0x1f8a3b6c2ab0ed9 0x39444b48a38192)) (q (w 0x22962918550912f 0x229e1ee839b0845 0x19fc2ac81290fb5 0x22a612f868b0c12) (w 0xb9417480ad0779 0x22ac454864a9157 0xb6443187c89153 0xb6c13f87048f93)))) (q (q (q (w 0x22a4348486385c2 0xf0401983c49153 0x9041108850915b 0x33415083c9047a) (w 0x22be1de86768443 0x22c617282e90779 0x22ce1cd83dd0835 0x32c45ac3070785)) (q (w 0xbac1728432916f 0xc6618c84529173 0x212245dc3890839 0x146c1e948bd8a36) (w 0xbac1728748917f 0x230e0e781629183 0x1b92462c2a90a91 0x218c11e46e58a36))) (q (q (w 0xf1e18283c690c7 0xf7424f802b10ed 0x22b243bc8a10736 0xe3c21148c7882a) (w 0x23264608632871f 0xf3a465c1290841 0xb9c3d44325864a 0xc1421e42e785d6)) (q (w 0xf1e28983c68f53 0xe9c1ed850f0dcd 0x23361c5834c8dcf 0x1522445c50d1115) (w 0xe4420e437186e2 0x234625988a4919f 0x21aa469c3ab0789 0x37c192486b8932))))) (q (q (q (q (w 0x1ba606f86e8864b 0xbba3e7c50d0f9d 0xc7422c48d590ca 0x2d417144598a36) (w 0x235e1d786e4816b 0x110205ac0c50169 0x17c07a40c58282 0x48405f811091b3)) (q (w 0x2266182889891b7 0xf4246ec3ad07a1 0xb8c1d780e10a3e 0x198246fc349063e) (w 0x1b9433188e184ce 0x17c1718225075e 0xb8e07088df00de 0x19c47080bd01f1))) (q (q (w 0x22ba171c0e105c6 0x230c21e40c7818e 0x22be27985050886 0x19ea461c39b0699) (w 0x28406342e385c6 0x3ea063c2e505d2 0x238e06e88df80be 0x1a1a472c12301ed)) (q (w 0x117c234869105ce 0x38433d42e385c6 0x48e091867e91cf 0x19ea474c3850841) (w 0xb8e171867f07be 0x2322475c51f04b9 0x2326171868300de 0x3ea476c50904ad)))) (q (q (q (w 0x18cc13481231192 0x38417186831182 0x101c28783c09183 0xfa4460867a9193) (w 0x5e412c48c18cfe 0x1dc447381e891df 0x50411e824309da 0x1a2c30480c7086e)) (q (w 0xb8c34182eb05ca 0x23043258263043a 0x11c0248890818f 0x147c3c342e38a3e) (w 0x3ec02f80b48ee3 0x2d6470812301ee 0x2d605a83e50cfd 0x182405a83070d19))) (q (q (w 0xfc42a540b5818e 0x87428a824287cb 0x3dc19f80f28487 0xef40508123018e) (w 0x19dc17282e911ce 0x1bc07d40b5816a 0x48e2bd8172818f 0x2d219fc1cd02c5)) (q (w 0xf6c33d40b591c2 0xb9e17386908c13 0x22c412f821d0ef9 0x19dc455864b0a2a) (w 0x198405a85e50c12 0x20b4402883e8d1b 0xb9445588a90c96 0x1a0c05a85e505d6)))))))) (q (q (q (q (q (q (q (w 0xbac304867685d7 0x16fa175c68d0cc2 0x1a8c00b80110036 0xf44193887c8b7f) (w 0x1bb2304c51b079e 0x147412a468d83fe 0xd3e1b6834e8d23 0x1d32376c51b10a9)) (q (w 0xd40b1474d8a3a 0x113c0f081708efb 0x10ac34947878896 0x5c00d85e6900b) (w 0x1c6a416c5f50022 0x21ca38dc3fb075a 0x66242ac6d30022 0x662439c02d004a))) (q (q (w 0x8ba43ec031004e 0x144c44c46818d02 0x3841ef83ce9133 0x201623088049153) (w 0x13fc458c2a90a89 0x2c42d448c189e2 0x1842470c0f70f7a 0x2542d448e781c2)) (q (w 0x3242d448f18482 0x16e615e85b891e7 0x23d630c84851051 0x187247bc0e107a5) (w 0x117c31388f98fa2 0x23ee09b813308d2 0x184247ec3f10795 0xbd43ca48ff87c2)))) (q (q (q (w 0x634189861500aa 0x118c2fd861d089e 0x10dc242862708da 0x184447d86191052) (w 0x23ee09b81310266 0x16a2378c0e50de1 0x200c478490182ee 0x4cc23388f891e3)) (q (w 0x15543e448f9826e 0x5440ca88f90c4e 0x188409782a3107e 0x65613088fb0c56) (w 0x176a3e4c1fb1021 0x189c02d888f0256 0x4c409987c9031a 0x4bc2ab87a70b8a))) (q (q (w 0x97c0ca85fb0c42 0x180c30a88fb0c56 0x1f2628f8610832b 0x9640bb80b711e5) (w 0x672408c261043a 0x180a47cc157004e 0x67c11d8239113a 0x23e42d48045033a)) (q (w 0x9840ca862104a2 0x13c4794239812a 0x204404a823904aa 0x8e63e48261043a) (w 0x7942d481570335 0x5d40f4825501c6 0x147c13086f1032a 0x26448041e5843a))))) (q (q (q (q (w 0xaec14386db04aa 0x13bc0ab81510372 0xa4c120823d09da 0x98410e8621025e) (w 0x184211cc6030472 0x1dea0f2c23903ca 0x8e6301821d09da 0x1214313839b09ad)) (q (w 0x78c30e88430906 0xaf4315825502fe 0x65409886030e1a 0x1f8c30a86190fca) (w 0x184407280e30b52 0x78e10e823903d2 0x180a11cc17f0f49 0x5f4479423b857a))) (q (q (w 0x25410e823b04aa 0x5f63e481e303d2 0x5f60be825f0c05 0x15405f88ff01f1) (w 0x17ec0988133031a 0x78e473826303ca 0x23c2092c12505ad 0x6e415d882501ca)) (q (w 0x97c149881702be 0x188409785150c06 0x5f628f817d043a 0xbd41ce83dd0699) (w 0x5f430c84370c2a 0x176c02d85c50c22 0x4cc0c6805503c6 0x17ec0ca81370262)))) (q (q (q (w 0x16c078417d83ca 0x78e17180fa832b 0x4400b801b0b51 0xe9c1ed83c683cb) (w 0x56423587d48477 0x1dee21588488db7 0x1f423d2c1510335 0xbea3e4c1370266)) (q (w 0x1421b8435091e 0x3ca002c1370262 0x6823e8c0dd00ba 0x15842ff47d582a6) (w 0x1d6c346481182fa 0x1c5e14487168eb7 0x21261bc81d50955 0x180a3c4c3e90f11))) (q (q (w 0x4d4118489d84ce 0x23c60be85ff0262 0xf22479c4150a8d 0x2843c648f98a02) (w 0x23ee144822c8f1b 0x23fe1cd83e30849 0x134211cc51d0471 0x792480c36d06ce)) (q (w 0x36c46b41e58c42 0xc7447383ce91af 0x189c3e4861d0c22 0x13741bf84c49207) (w 0x4843e0490589aa 0x240c310812f04ce 0x1f0630883e10c06 0x1054481c5610c19)))))) (q (q (q (q (q (w 0x792483c17d0bfe 0x135426e84bd06de 0x10f401a81630402 0x14a4158829d087e) (w 0x126444586ef09fe 0x14340be8621025e 0x4c409a88fa8563 0x114a1b7c17d0bfe)) (q (w 0x6e40f28323097e 0xdbc2a484a7094a 0x14ac29487c90c3a 0x188409784f709fe) (w 0x241c15886270c22 0x151a0f2c7c10bb6 0x241c28681e506de 0x10e20f2c7c10bb6))) (q (q (w 0xe9c28783c905ea 0x23c405080ad0c1a 0x17fc30881370262 0xdbc2a4848302fa) (w 0x176c48381e50c32 0xe5c26e41e58f82 0x119c0f242b1893e 0x180c0fa872e86df)) (q (w 0xf2609881330316 0x17ea21cc3e10dc9 0xdbe44e836f0792 0x10541d3850f1035) (w 0xdbc2ed80ad0c1a 0x17fc30888f10142 0x1f24313436f82fa 0xdc21b7c36f0c3a)))) (q (q (q (w 0xf643fa43718816 0xc521e4c3a70a1e 0x125422785b70b32 0x18740c5843706d6) (w 0x118c2fd86191052 0x1c099846d08d2 0x131c0f281370262 0x1c1a0f2c62b06de)) (q (w 0x99c07b436f8552 0x184447383df0817 0x102447f44958252 0x12542ed85610c1a) (w 0x5f42ff86030252 0x125647880a10c2a 0x1fbc3d582950eb5 0xb82097c621025e))) (q (q (w 0x62c11681f50512 0x17fc09881350266 0x4bc2fd422d82fa 0x99c4738121045a) (w 0x15842ed412f8c06 0x4be0be85ff025e 0x189c1ed83c711e9 0x18341d381e5092a)) (q (w 0x2012097c611025e 0x28409741e5863a 0x240c2ed412f91e2 0x17fc30883e107b6) (w 0xb8c470422d82fa 0x384116812101f6 0x164224ac2650c22 0x1fcc00283150b32))))) (q (q (q (q (w 0x16a2002c0070266 0x5e4071872b00d2 0x1864002861d0dda 0x99411683c710ce) (w 0x2b4308860d074e 0x12542ed88f10142 0xf12002c17d0bfe 0x156c47a84090a26)) (q (w 0x8b431580050c4e 0x1844408860d074e 0x176c09788f10142 0x241c3804005892a) (w 0xe9c47880a1000a 0x12542ed88110c1a 0x16301822d0c22 0x16a4093839d1045))) (q (q (w 0x16c07280e30b8a 0x20f430888e70bb6 0x17ec099818b03ea 0x1872003c131000a) (w 0xf4c189844f063a 0x8b430881370266 0x4be308851f000e 0x8c402a80a10e31)) (q (w 0x20442ed8007107a 0x4d409783a70c1a 0x17ec11686110262 0x18540be85ff000a) (w 0x1e05a85e4800b 0xf6c44c40b59156 0x4c61f088d6825f 0x1db2099c55506dd)))) (q (q (q (w 0x144c44d41358a2a 0x5f61ee88ba826f 0x225a116c50d10d5 0x147c378436f8a3e) (w 0x127e15088da892b 0x1f421a7c473069d 0xfcc3a5426984d2 0x158628f8890897f)) (q (w 0x1b6a2ccc3e10dd1 0x97c3ed45a98a2a 0x171623988128b6f 0x1e9a2edc5111011) (w 0x145c11045e58aae 0x17ee2a988768443 0x1bf22ffc3670f39 0x1e6428f83d30e52))) (q (q (w 0x18360a8883e8c07 0x209a308c4290e91 0x212408946158036 0x18760a682308c33) (w 0x18860b780570319 0x142a313c0051129 0xe74212462b885a 0x1ba636288528db7)) (q (w 0x1092378c03b02e1 0xe6c1f184090252 0x6c00e46fd8ab2 0x1c062ea80170022) (w 0x108238cc40f0a95 0x133a1cbc397081a 0x2322395c1d903c2 0xc743cb474987b2))))))) (q (q (q (q (q (q (w 0x143d1474b8a36 0x1a1600286848eb7 0x222afc0050abd 0x1439e4009800a) (w 0x15b6002856c8e7b 0x15a22b2c0050ac9 0x142c24569800a 0x161e00285868b0b)) (q (w 0x158a2c1c0050b05 0x140d34563800a 0xbde00282f6834f 0x15c213bc00504ed) (w 0x1440a4571800a 0x1600286808edb 0x1152340c45f0ef5 0x1dee215817908c2))) (q (q (w 0x1e7635581470c71 0x7260e781c909ad 0x5c62c1857b02e1 0x6c00880170c35) (w 0x38c1e844d78d7a 0x8c23d1c3af0a3e 0xa40cd47a7828e 0x74c08947c1833e)) (q (w 0x98c0f447c983aa 0x15fc2d883f48fa3 0x16c6136888887eb 0x1f8a3edc2610ed1) (w 0x23ba3f1c0c304c6 0x22f435847ef8a3a 0x11f4404c4670feb 0x51c3b0481188fe)))) (q (q (q (w 0x204640886431027 0x1ac04c807b0219 0x224c07e80f70b4e 0x28405685f50f72) (w 0x107a035c357035a 0x1ac165881107e2 0x205616382c90582 0x11ec23e839b09a5)) (q (w 0x11f422f87f49037 0x2054362882388fe 0x12042868544902b 0x205426b482788f6) (w 0x20561b0835d06ae 0x11ec289845f0f51 0xd7426b47a988fe 0x107a414c36106ae))) (q (q (w 0xb24414883d8812 0x205616588150d46 0x5040a384410d89 0x114c0b5832d0316) (w 0x11fc23d847d08aa 0x158c2c848298a3a 0x841db883303c2 0x19e421d84d1099a)) (q (w 0xa2c3cd874f0322 0x51c24287fd051a 0x28407985f4876f 0x116c40880ad04a2) (w 0x143c1f884ed0d46 0xedc36b85490a8a 0xce41a086e90da6 0x190c414845f08c6))))) (q (q (q (q (w 0xd741ab847d0902 0x11fc23d847106c2 0x11fc23e81f51012 0x205416082c9058e) (w 0x147439f40f38596 0x116a19cc47f08fa 0x11fc23e818100a6 0x142c04b85a68683)) (q (w 0x11fc24088030482 0x1ff61ee8860876f 0xd841ae83570d7a 0xd5c1e888609013) (w 0x1152408c36106ba 0x94421183cd066a 0x202440886bd10c2 0x11f41a083b709e6))) (q (q (w 0x11fc1b0835d06ae 0xb0416582c9058e 0x94628e80f30cb6 0x3ce12880f30ed5) (w 0x94627684fd1005 0x11ec24085110a89 0xd061f086b0866b 0x37407d82e30d61)) (q (w 0x3da1dbc2c9058e 0x3f23b5c0d90162 0x169a408c0fb012a 0xb2416383b70ed6) (w 0x1dae07086b0876f 0xb1c16483b70f7a 0x229c36942c78682 0x229425988610d7a)))) (q (q (q (w 0xd8416582c9056a 0x3cc366835706ba 0xfc440986e88593 0xd741ab8549104e) (w 0x1b5a1a0c47b06c2 0x10c43d742c98592 0x190c10883bf0da6 0x196c05683410ec2)) (q (w 0xcd41f886a30dd2 0x15242a2850f104e 0xb2c23d848103ea 0xd84163882d0582) (w 0x3cc366835706ba 0x144c21e40f38592 0xb0623f847b060a 0xd841ae881b09ad))) (q (q (w 0x47407742c786ae 0xb1e23482c68593 0xd74163855909ad 0x10f2163c35706c2) (w 0x1e642d343b788d2 0x206e05680ec902b 0xe1a413c16b04a9 0x133c2458829906a)) (q (w 0x1a2c23884b30f5e 0x7d428686d70da6 0x1b1416382150102 0x169a040c1b3035a) (w 0x20ce40880fb01be 0xe94227856d0b41 0x20b402b83bd09ca 0xd741ab88611066)))))) (q (q (q (q (q (w 0x15b602a868b06c2 0x284035823d0cb5 0xcf418486a30ada 0x111417a8643060a) (w 0x63c0a0801f087e 0x190c23f847b0316 0x2184072881480d7 0xd5c197833d0612)) (q (w 0x1ac2197c36106ba 0xcf610e88270a3e 0x6b4197843f0efa 0x5ac129847f08f6) (w 0x6b419e8162865f 0xb4442810c867b 0xd840db833d0062 0xcbc222816b04a6))) (q (q (w 0x204035847f08f6 0xb3c36280f303ea 0x23f2035c2d505a6 0x20636b82db0512) (w 0x20425988e9099d 0x1af409682db0552 0xe143fe84228103 0xd741ab84b3099e)) (q (w 0xb4426b86d306c2 0xd741ab81f50102 0x6b410a80f306c2 0x1b1416386d30366) (w 0xc14222406b80d6 0x206289847f08f6 0x207a0d6c48d0ae1 0x1b4c237834b0626)))) (q (q (q (w 0x16c2ea8213073a 0x10bc321844900aa 0x87441341b380d6 0x63c0a3865b0a3e) (w 0xf740d942c78322 0x4ac07080fa8367 0x1540d985f507be 0x3cc0fa86bd058e)) (q (w 0xd741b088610c86 0xd02163c06b06ae 0xcd4351865b015a 0x196a168c47b113e) (w 0x6cc0c8814704be 0x135c035864303ea 0xd5c1ae836110c2 0x99c2fa406b858e))) (q (q (w 0x994035c2c700d6 0x11ec24088b08367 0x155c26b42c78dae 0xcbe1ab836106ba) (w 0x143437488270fd1 0xcbc16384ed09ea 0xd5c1b0835d01e6 0x1b4c36b84b30366)) (q (w 0x108a163c06b0422 0xe1435e832f8252 0x1b4c40484b3099e 0xcd60fa806b0422) (w 0xd3402880330b4d 0xfa41a5881101f6 0x1b14235806f0f12 0x1ebc2678485070a))))) (q (q (q (q (w 0x1b4c29884b30ab6 0x6cc035821103ea 0x14619a82d5058e 0x196c056811d0231) (w 0x11ac16085a90d46 0x15443d784850d8a 0x1b4c29184b308f6 0xcd41678051105a)) (q (w 0x84438081b3058e 0xd5c0fa806b041e 0x1fd2028c36106ba 0x1b34035c47d08fe) (w 0x1d4c36b41b380a2 0x20ba160c3f1080e 0x1da4163c6d70512 0x50432d883f04be))) (q (q (w 0xb6a16ac18b0e9e 0x196c12f8511058e 0x1b4c374874f05aa 0x1754231845f025a) (w 0x64c321818f00b6 0xd741ab81f502d6 0x3cc02886cd06c2 0xc7435842c78d7a)) (q (w 0x11fc16382d588b6 0x11f402886cd0a3a 0xd5c1ae8361105a 0x11f416a41b38366) (w 0x144366851d08fe 0x25406485a6858f 0x1d3c32d823d104a 0x62c0a0845f0dd2)))) (q (q (q (w 0x5ac0c981810c86 0xb3c0fa851d058e 0x3cc02886cd05a6 0xd5c1ae83610366) (w 0x1a2c23888288327 0xb3e28e84548367 0x144366819300d5 0x11f423f873e80d7)) (q (w 0x14419c86cc8327 0x99c3b5825685a7 0x1b1421f84ed09ea 0x5ac0c5874f0282) (w 0xb3c23f864308f6 0x11fc23e81f505a6 0x1ac02886cd01e6 0x14422f86cc859f))) (q (q (w 0x62c0a386c5059e 0xb1c0fa816b0c86 0x14436682cf08ce 0x14743b58824858f) (w 0x1ac02886cd01e6 0x2232028c2c70cb6 0x144338406b84ce 0x3ce1d3874880a3)) (q (w 0x101c28783a71159 0xb3e1f883b8858f 0x10d2169c21d04a9 0x95216ac1c3038e) (w 0x15a42be433589ea 0xcf60a082328673 0xd0624484870ae1 0x11f426c839b0d79))))))))) (q (q (q (q (q (q (q (q (w 0xd5e369805108f6 0x1af21aec0a905f5 0x1b4c33883570ab2 0x52417c843686af) (w 0xee605688068293 0x120428882af0e31 0x146c340444588f6 0x155c15482d088b7)) (q (w 0x17fc08e81b285a3 0xb4436b848509a2 0x190c1ab86bd0ce2 0xf7420e41b38bea) (w 0x46c35e839d0d62 0x14dc0fd85d507e2 0xb4436b8523090a 0x17d41ab86bd0ce2))) (q (q (w 0x15c20d9c6430366 0x11fe3458471056e 0x15b634584710ae1 0x6cc36288230d99) (w 0x168608b88d08367 0x19c416886d70366 0x17d432183570d7a 0x122c1f985368367)) (q (w 0x17fe3b685a48b53 0x16a42fa868b08e2 0x19c416886d70a46 0x16a62fa83570d7a) (w 0xd5c24287a90d89 0x1a061ab84b30d9a 0x1b4e345847107e9 0x77c0c581410101)))) (q (q (q (w 0x1b4c1e582730ada 0x122c3628681114a 0xb4436b8485091a 0x6cc2d486a30ce2) (w 0xd5c32185f50d7a 0x13441b383f48103 0x11c42d480810a6e 0xb4436b85230d16)) (q (w 0x190c1ab86bd0ce2 0x2292040c1b30bea 0x7dc264848b08fe 0xb4436b83cb83f2) (w 0x11fe1ab85f50ce2 0x14dc264c3f30bfd 0x148c345847108fe 0x19c42fa82d10dae))) (q (q (w 0xf2c040447f8d7a 0x1af433882d10dae 0xb461ab86430bea 0xf8c1e5c39d0839) (w 0x11fc35182d10582 0x2040fd85d5025a 0xd5c32186710366 0x111432d40818d7a)) (q (w 0xb0605688128367 0x14e2097c415025d 0x15c4168c5250516 0x99415482d8888b) (w 0x15c223fc08100a2 0x119c0c945a9837e 0x6ce05681b28327 0xfde2c085b307ed))))) (q (q (q (q (w 0x994396458186d2 0x14408d86710aae 0x16ce35e86d70102 0x108420f833307ad) (w 0x15242a182c309e6 0x155c28f847b0902 0x19c42ab847f081e 0x6cc2d980eb01a2)) (q (w 0x17d435e86d70d62 0x1e8c43285a68367 0xe9c16382c38a3e 0x1ac40d986a307b2) (w 0x132a0d9c6bd0dae 0xcce245853706ce 0x38c46887ef0d99 0x1b7416b85a7056a))) (q (q (w 0x87424a82a10252 0x9ac0d9835700a2 0x1ac435e86710102 0xa34145856c86cf) (w 0x1dec36284bf0f76 0x154446884b50d9a 0x196c040847d022e 0xd5c0d9852306ce)) (q (w 0x43a23dc6b10a3e 0x175420480730196 0x1f2c1618885023a 0x11ec35183d9074e) (w 0x17d41b081b70a3e 0x43e08d86b10d7a 0x95c1448217045d 0x204132805105ae)))) (q (q (q (w 0x23440c986cc80a3 0x20428f8051056a 0x2b407580d10d62 0xd5c3388129021e) (w 0x6cc1b3865b0bea 0xccc2b840518d7a 0x11c42a782b9056e 0x6cc29183570d16)) (q (w 0x234441b86cc8103 0x1a8c0d983570102 0x6cc2918051050a 0xd9c32d86b106ae) (w 0x2062d380b100a3 0x43e2ab840f1189 0x2020c9c0cb0f09 0x3ec3de80f705c6))) (q (q (w 0x99c35883df01c2 0x1af433880510256 0x206017811280a3 0x11320d9c3a109b1) (w 0x163414841b789be 0xf8406342c38ac6 0xb8e286843e818f 0xd5e06480b70b79)) (q (w 0xd861fe840d1041 0x9721b3c5350465 0xb7427b86ff0ec6 0x14428685570a8e) (w 0x118c1cd83428743 0xaae15585c688e3 0x11ee24c846909b9 0x1f9a091c1230b05)))))) (q (q (q (q (q (w 0x60422b447d80a2 0xaf409d81b888ff 0x14412b82590576 0x11cc3a986d48903) (w 0xe8428685028a87 0x7e40fb85828743 0x153e1f985a48a07 0x189a2b6c40f0cd1)) (q (w 0x16361dd83bd06d2 0x1ffa2d3c26d0479 0x12643778289067a 0x154c2aa8668867b) (w 0x175648083f68b67 0x6e219fc02d067d 0x14431a41b980a2 0x18d602887648beb))) (q (q (w 0x1d0214ec0510539 0x144149464380a2 0xa5602882948527 0x16da32dc0510f55) (w 0x14438245b780a2 0x1a0602887f88ce3 0x91a008c0510021 0x1443c9424780a2)) (q (w 0x1a8e02886fe8d17 0x5a358c0511019 0x14400d401780a2 0x1af602888408037) (w 0x223a362c0511105 0x1443d646cd80a2 0x1b5e028885c8da7 0x1792374c05110c5)))) (q (q (q (w 0x14434645e580a2 0x14602886148d1b 0x1856149825f0479 0x18922a6c5150a99) (w 0x77c45246ff8022 0x158c14741df83c2 0x1444437824683c3 0x5c30542478546)) (q (w 0x782147c0110036 0x5c37f45258a4a 0x16d2380c01b0dff 0x1a32382c0110036) (w 0x1c6617082db0576 0xa5c340868d05bd 0x13b437542978e32 0x1bae039803685bf))) (q (q (w 0x1cb62f680ad0ca5 0x1cfe2fb80ad0cb9 0x10ea3a0c46d1141 0x4d4155443b890a) (w 0x14540ac87da826b 0x99409482968557 0x2dc06485e68e93 0x1d96011858c8ec7)) (q (w 0x6e2382c0170e09 0x8743f7476b8576 0x1fbc28386928efb 0x4e441f862c8d27) (w 0x1d262ab87488f0b 0x1daa3c4c5dd0bf2 0xfa4471476b857a 0x1ea61f488d88f27))))) (q (q (q (q (w 0x15423d5c2e50b01 0x1e843bd47ad896a 0x10823bdc51d100a 0x1b4a1c6c553071a) (w 0x154c33a46d38ab2 0x12d426647bb8ab2 0x1a4e23286928fb7 0x1f9e11781c3029d)) (q (w 0x1c6432d81ff0529 0x1c663d084548cb7 0x1fbe1c883030689 0x11523fac1c703c1) (w 0x129c0dc47f98976 0x2016025808e8ffb 0x6e2404c1db0fb5 0x90411e821f02a2))) (q (q (w 0x6b624581ac901b 0x20461fe840d0035 0x1342409c2a90c91 0x4a432d48159052) (w 0x208e3c286048cb7 0x209e24d83010881 0x1bfe1fe88110dfd 0x11ac0ad83090881)) (q (w 0x20a615a85508883 0x110a011c023100d 0xbba27cc4ed09f2 0xfcc2b8405380a6) (w 0x20d61c984dc9067 0x66a32dc2650cb5 0xeea420c1390276 0x8ca2c0c3bd0b02)))) (q (q (q (w 0xb0a3b2c8070eca 0x1dac16c41c38386 0x201e13282110942 0x1c5e11987170cf1) (w 0x136a424c21b0ee9 0x1bc39148538972 0xc240b0844290bb 0x1441c584dc90c7)) (q (w 0x10f429486bd0602 0x88c3484051887e 0x1c54346819e90d7 0x8b427f80508e2b) (w 0x14624c850d0f9e 0x14238cc71908ad 0x18343b5405188d2 0x1f3e1cd847a8c1b))) (q (q (w 0x163605a821b0b19 0x1d1a116c22d0d79 0xe2c42947478602 0x21de25081b890a7) (w 0x1ff218cc4b90631 0xce40b947fd8a56 0x151c3fe854882e7 0xdea14ec40f053a)) (q (w 0xc0420b839500ee 0x2f43bb4339894a 0x2741f683b2872b 0x276111874d050e) (w 0x1f8a143c3dd0e95 0xf6416343b3843a 0xfb6130877c858f 0xac220bc469104d))))))) (q (q (q (q (q (q (w 0x145443142b18aa6 0x1d362a987ce8e97 0xc623bbc51d10bd 0xba439e431988c6) (w 0x189e172862685d3 0xa5a369c1290da5 0x21bc406429784ca 0xa76286829c8e7b)) (q (w 0x6b2172c2e50e89 0x11cc1a041ad88e6 0x1d162aa88068683 0x17522fdc74d0bf5) (w 0x103c2ed45d5901e 0x14ac43b474d855e 0x13323bec5470a92 0xe2400847cf838e))) (q (q (w 0x51411847e38722 0x201e13386cc8ffb 0x1c5a406c0ad0cb1 0x86c1184717828e) (w 0x2e41d58702901f 0xc601883c2904f 0x80e16e82030d45 0xf8c36d46a3857a)) (q (w 0x8443a284dc8db7 0x8cc0a5800489bb 0x1d1610c822e800b 0x80a42fc0b90c49) (w 0x44c3e483750ed6 0x43c2a388f90552 0x105415485570252 0x1e3411943758142)))) (q (q (q (w 0x1dac2fa467d8cfa 0x1e3609088068beb 0xb623e4c1471085 0x8fa403c21104d6) (w 0x23ca431c26b02a2 0x1ae243bc50f0552 0xbd43ac48838f92 0x1df6340877c8eb3)) (q (w 0xffe1ff841109ad 0x4f4151826b047d 0xe2420d44118272 0xf8c1c8841a910b) (w 0x222e26284d89113 0x214a446c36305e1 0xabc409485388c6 0x223e0c086909027))) (q (q (w 0xd1a437c86f0c01 0x201a448c46b060a 0x1836151860d0aaa 0x1c5638a82bb10d5) (w 0x1b6a403c02d02c5 0x1241a146db825a 0xe4c008486b869a 0x49c1e548958716)) (q (w 0x225e08d841c8797 0x5e4130851d05a5 0x16262b1858885a7 0x115a21cc0e10871) (w 0xf3244cc31d08ce 0xf4244dc3a707b2 0xf7c35d489d91da 0x147c12b850907a2))))) (q (q (q (q (w 0x11d423c882901c2 0x20a4133866e9053 0x2b41e486a09053 0x12e43fd43c98142) (w 0x227e2ac88ca8ff7 0x1b2a453c4f30799 0x9740b58451063a 0xf3c1e883130a12)) (q (w 0x3ac12f880c88a3 0x114406881170cde 0x11dc23a88a5056a 0x22d2228c6d50a3e) (w 0x45c07580a10812 0x11dc23a88a488ef 0x1f2c43280d10b56 0x147c22886a1074e))) (q (q (w 0xf0a228c7a30daa 0xa2406581290102 0x1b7445185c68103 0x2b40948659043a) (w 0x20435080eb0142 0x3942d581170cde 0x22741f8828901a2 0x14e42a18551056a)) (q (w 0x147c23a847908e6 0x20622887a30daa 0x20208cc1170231 0x1abc41485f307ba) (w 0xad4412866e8103 0x147c23a84790aa2 0x200c12f866e88a3 0x144410e80e30b56)))) (q (q (q (w 0xabe22880e5055e 0xf24228c1190aa1 0x11d423c82af0cb2 0x20435788290be6) (w 0x1cec1dd40818d76 0xe4c26281c8855f 0xda0d4c1a906a2 0xbbc0ea81cf0206)) (q (w 0x2194255832b066e 0x1524276850d079a 0xde04c81050a8e 0xfec20f81290ccd) (w 0xdc27683d08207 0x4a408286050a8e 0xd5408183ad0e36 0x106c1cd841f0a52))) (q (q (w 0xf7434c403787f6 0x21dc3334103806e 0xdc294810307b2 0x416132870e8207) (w 0x726274821b0ec9 0x4f609e813f0a15 0x86e2ab83dd006d 0x1daa19ac4ed0669)) (q (w 0x1cbc16d81cb0c26 0x18e20e5c2a904ce 0x17ac14b80ad0cf2 0x194424186130d56) (w 0x151c28681cb0df2 0x4a429483fb0552 0x40c2ab821b021e 0x13dc3e341038aae)))))) (q (q (q (q (q (w 0x8b410a856704aa 0x155c0af876b05b2 0x179441f821d0546 0x72e298878504be) (w 0x14c4423825f0e9a 0xc5c1e6421b8aae 0x101c094841e852f 0x155c309860f07b2)) (q (w 0x1b5c3cc82ec8793 0x3cc16386e710ce 0x3ce08183a707b2 0x1c5c1bac50f06e9) (w 0x3cc32886390d56 0x16fa079c557080e 0x44c30c8379071a 0x284154810f0252))) (q (q (w 0x103c34e85570e2e 0xf2407986370c9e 0x201a079c1030436 0xdec2a487ff054e) (w 0x155c1c88301094a 0xa9c44285be854f 0x40c20783dd0aae 0x86e079821b0d32)) (q (w 0xb1c44d87a311a9 0xa9e28f83a707b2 0x173c15486a30539 0x14342ab80f1023a) (w 0xa7408d80f0853b 0xa9c2f58375080e 0x16c36d85ce853b 0xa9c2f58639053a)))) (q (q (q (w 0x3cc10d8557080e 0xf243a440f38792 0x15407640f381e6 0x86e09d81390332) (w 0x83c00e811d01d5 0x1ca405680d10436 0x3c00a88230c02 0x3cc29887490032)) (q (w 0x6dc2a8421b84ca 0x14c410d8788853b 0x86c309865a8437 0x1c34328421b8aae) (w 0x652153c0a1015a 0x179412385cf0236 0x155c288825f0396 0xa9c10d86390c26))) (q (q (w 0x11ea0cac0f30bd6 0xd941c341cb8426 0x7d41f884d1077e 0x16bc15482dd0406) (w 0x120c253876b0eda 0x14340e586b3021e 0xe74309812d0cf6 0xa9c078805b0b9e)) (q (w 0x3cc10d86390bd6 0xfc43b041cb8aae 0x72c3ce85eb054e 0x3cc0ca86510436) (w 0x155c0e586ab0e2e 0x17ac153821b0c72 0x72e07981950ca2 0x173c068805b01d9))))) (q (q (q (q (w 0x103c15482030742 0x1aac28684a70ed6 0x194431c86130cf2 0x43c24181cb0236) (w 0x86c2f582a7032a 0xa5a079c55701e6 0xfc43af410f87ba 0x1e8c01582f0832b)) (q (w 0xe2418b810f10f6 0x1eb20e5c51f07ba 0xf7444342038572 0xa9e02d82c8848f) (w 0xa9c00e839d0e3d 0x1b5c17883d301a2 0xd8c00b801b0022 0x4a43d882470e0a))) (q (q (w 0x147c10d81030aae 0x11c210dc0f307ba 0x215414782ed0dae 0xf7400b801b0022) (w 0x155c09487b0858f 0x2212164c0f307ba 0x86c164882d081e 0x40c2ab80f307ba)) (q (w 0x40e28f88f681e7 0x155c1f4840f083d 0xf3210dc0f30256 0x13b445342c98a0a) (w 0x39407182ec85bb 0xe3613386d286eb 0x3bc01d803d089d 0x33437d43a19096)))) (q (q (q (w 0x38c04f43c98a2e 0xf321fdc3af044a 0xf32227c4fd0a12 0x14da23ac2ef05e2) (w 0x125a23bc53d0a4a 0x66223cc5870b76 0x254073447b82a6 0x9ac149873c81cf)) (q (w 0x4ec09f8456892f 0x184c28d831d094f 0x13161fe83628957 0x160a27ec2111081) (w 0x1ebc0de83150b3a 0x4ec3eb45259086 0x10342624539827e 0x14f625888a4898b))) (q (q (w 0x5400780190b81 0xdb61b683f48a87 0x233a1fac31d0a71 0xe941dd4539881a) (w 0x1cda053c0a70a8f 0x159e09f813908d2 0x1804151851110dd 0x16be13387b28b57)) (q (w 0x16240fe45bb8bba 0x113443f844a8b13 0x179622f84aa8b7f 0x43c0d784c307e9) (w 0x16f230cc4f309da 0x205a337c515105e 0x3c33786a38272 0x181415080150032)))))))) (q (q (q (q (q (q (q (w 0xa2428a86a28cdf 0x6400785c10cde 0x186430f46a3802a 0xcd415a85510966) (w 0x14cc30b813b098e 0x21bc11e80a10ede 0x121414482290272 0x5400c800f0b7a)) (q (w 0x19bc351854304be 0x4e441f413b8c1e 0x3c09d862d0b82 0x226209dc0150032) (w 0x10241e443358a36 0x4ee30986170276 0xf2620283f906c5 0x6400785bb0c0d))) (q (q (w 0xfe409b4533802a 0xe9c289813d0a5e 0x4644684137836a 0x183c05685e50c16) (w 0x147c09d8625026e 0x3a430b80f30c5a 0x6400a86070a66 0x10c2924119801e)) (q (w 0x234440f87e90572 0x130c1fa860b0966 0xb4431181af02fa 0x4a43bf83f1090a) (w 0x148c30381190b7a 0x18b409d8625098e 0x6400a800f01e6 0x150c30b853301d2)))) (q (q (q (w 0x294055856881e7 0xbbc1ee83cc814b 0x135c28f80f305e2 0x3cc1af835306b2) (w 0xb6c33882e08233 0x4ee05087be826f 0x218209ec4850cf1 0xd7c1a983590232)) (q (w 0xa41a341b581e6 0x2cc0618606868f 0x36406e860687eb 0x14ce3c187908a4b) (w 0xc22ddc3230ff5 0x88c0dc4031806a 0xc8c1e640358902 0xfe400843238a36))) (q (q (w 0x2ea018c031080a 0x10ac34740bb8a2e 0x25404c810c87f3 0x2ee1d580ba8bcb) (w 0x11c20f1c26703c5 0x10041e24471863a 0xd341c887428c1f 0x8ca220c3090882)) (q (w 0x20d230cc1bf037a 0xc5c008461f8946 0x7c403f46238dae 0x37c06d862483e3) (w 0xe5c37f841e8cdf 0x1892351c1290f6a 0x12140c346cb8056 0x15c442787ae8daf))))) (q (q (q (q (w 0xccc15c82b7035a 0x192c0d6c523114a 0x197434b86570cb2 0x1a5c10d865e8d2f) (w 0x19441ee86a28d2f 0x20ca34bc6970ab2 0x6f442146a3856e 0xdba0dec4890f5e)) (q (w 0x12ec31a436f864e 0x8b2152c295054a 0x27a116c2050d02 0x146c2dd409f844e) (w 0x7c61c181f0844f 0x1c021c1c3df0ca1 0x142244c389050e 0x8b22ddc5550d02))) (q (q (w 0x86c324422d8aaa 0xc4c22546358ca6 0x13961d184e5079a 0x10ac22f81ed08ad) (w 0x1304261851b063a 0xc0c03c837a83db 0x89e22e82268983 0x96236dc327117d)) (q (w 0x1b7628f822501c6 0x1b9e030831b1121 0x6ce10985590365 0x1be61ed83a710cd) (w 0x1be637c80cb10bd 0x13b41e8830706e9 0xe9c30083c50786 0x1bfe20486528df7)))) (q (q (q (w 0xc1c1f7809906bd 0xf4443283a70c46 0xf0c27684ef05ba 0xe9c30086ff078a) (w 0x26420986fa8133 0x130a04cc3db0df2 0xdd437643c583de 0x8417d43ef860e)) (q (w 0x34c06a85648987 0x1474190847e81a7 0x9241e2845489db 0x87428e809d0482) (w 0x904127856e8ddb 0x7bc12e424f843a 0x7be28e817f0472 0x9e400d87f70dd9))) (q (q (w 0x1474347825d0702 0x140428a821d0856 0x26c04b83af0756 0x92412042398762) (w 0x6a120c21d04f2 0x10fc1b984ad0632 0xa6c11a82498886 0x10ac28e809d0fd6)) (q (w 0xeac28081ab0a2a 0x2761d8809b075e 0x274120823908a9 0x1454215851d012e) (w 0x1e843fb801a812f 0x14b434784550702 0x10ac10e80970a16 0x2760d885150a3a)))))) (q (q (q (q (q (w 0x2543f582370491 0x14b4140809d049e 0x142c141852b04fa 0x10ac28e81ab012e) (w 0x91204bc515043a 0x57c21f81d3016e 0x874215817f0372 0x27604b80190a2a)) (q (w 0x8dc21f849d0789 0x7bc12e82590372 0x6428a821d012a 0x11543478381012e) (w 0x25628e842b013a 0x57c21f81d30489 0x14a400d41b18a2a 0x106c33441d38e8e))) (q (q (w 0xd54321832b065a 0x74c2ae852f07d6 0x7bc12f809b0a16 0x6c40dc87f90fca) (w 0x1a3c22a8381012a 0x147400c8097013a 0x25628a821d0856 0xbb204bc42b09d9)) (q (w 0x6c4221803309da 0x145410e842b02be 0x25c303409b812a 0x25e215874b012a) (w 0x27607985670c51 0x11fa0d8c1b50b99 0x12b20e9c51d064e 0x10fc008829b0972)))) (q (q (q (w 0xcc428830d048a 0x7be28a842b05da 0xd4c1ac82c70c35 0x7bc22181610232) (w 0x5fc04d81b90e72 0x112422b8453094e 0x25428a821d0a3a 0xc74215809703a6)) (q (w 0x3cc3144095812e 0x26e1d68756812f 0x205a04ac45f0129 0x14543b5829302be) (w 0x7be06481b08233 0x7ba11ac0e50fb9 0xcfc1bd41ef816e 0x8e61c9834c846f))) (q (q (w 0x197a120c2730fe9 0x92632a865d1056 0xb8a127c12d071d 0x4fc09c849908d2) (w 0x16e2079c0f30c52 0x1444208413984ca 0x9f620383fe827f 0x1492140c4fd012d)) (q (w 0x145c379428381c2 0x41615e81048537 0x218a08fc11f0729 0x101444442e3853e) (w 0x4fe09f860c861b 0x2192195c3dd1109 0xf74238433f875a 0x46615e811886ab))))) (q (q (q (q (w 0x1df2028c55500a1 0x11cc23c43818aaa 0x37606e81e2872b 0x9020f1c3910911) (w 0xd8c163424188e6 0x28e051880e858f 0x11021d6c55509b9 0x2e417f43b180d2)) (q (w 0x22c0f3807e85ff 0x1a343d2407f8122 0x5e416982bb0ed6 0x1eb42c2408b8502) (w 0x126c11b841683cf 0xf161fe889e846f 0xb1a1f5c0110361 0xd5411382870602))) (q (q (w 0x40a113c4c70892 0x1ae2081c2ef05e2 0x952163c6b70c22 0x110a1aac25f0ed6) (w 0x169a1ffc45f0612 0x2e446940c38186 0x16405580ec880f 0x11062ab866c8823)) (q (w 0x19b2147c32b051d 0x19b21b8c3710252 0xdc14783710552 0xf7422086ad081e) (w 0x394475428f8d5a 0x110610e88a286e3 0x1f52229c409116d 0x56c0d0447180d2)))) (q (q (q (w 0xca6231832888e7 0x11e606f83e111bd 0x1c5223fc21d0e4d 0x1a3423d448982f2) (w 0x3f223dc2bb0ed6 0xde425740c18182 0xb5439940fd83aa 0x18d432f41d58922)) (q (w 0x16b408e838686f3 0x192c32c84d10afe 0xe1e1bc8485097e 0x194c1ee81e30839) (w 0x7dc0fc847707e2 0x195c2428659070e 0xe1e08d83790ca2 0xe1c32586590bfd))) (q (q (w 0x19421c3c379097e 0x17841c3864f0132 0x10741f88830870f 0xe1432987110706) (w 0xe1c1bc848509a2 0x47c3378608870b 0x9dc41783f10512 0x195c24286010706)) (q (w 0x17240fc81f706f2 0x19441c3838503f6 0x1b5c1bc411f8ca6 0xd942b8411f823e) (w 0x7ee08e876c83ef 0x1cda13bc30b0785 0xc2e28288af0052 0x148c3a982410a75))))))) (q (q (q (q (q (q (w 0xae415b81f68483 0x9240ea85510996 0x109c29184b1090a 0xcd432f870b0caa) (w 0x18d418e81e508ce 0x5e4328864b0cb2 0xc9c34941e58cba 0x1b743e0862501ca)) (q (w 0x11940bc82650422 0x79632881e50c92 0xae43b6854f0481 0x193c3258659022e) (w 0x197c452862f0132 0x79432884b10c6a 0x266328865508b6 0x78c3cc887b0d95))) (q (q (w 0x1974231865307ba 0x264328831d023e 0x182204cc1e50c5e 0x192438882670f7a) (w 0x17841ef80e10c02 0x26632886530132 0x11ca08fc3e308a5 0x26434b41e380d2)) (q (w 0x17fa04cc6490ca6 0xb2445e4117822e 0x133c0e0858883cb 0x1e7c35e41c18996) (w 0x8441518511045a 0x8b637785da83ef 0x1d9a120c2930131 0xf740f2424986d2)))) (q (q (q (w 0xd220f2c51b063a 0x1b6c0d842c987de 0x9de2028276864f 0xb8219ac2a10131) (w 0x6c20fbc2a303ee 0x111a1a4c0cb0172 0xb3415240cb8196 0xb36145853e854b)) (q (w 0x124a1bcc1291079 0x1d641e1436b86d6 0xd0a1c1c3f10a6a 0x8940d8431b8636) (w 0x4c41d78662870b 0x31c3de81b1044a 0x31e07083e108f2 0x1e8a1c3c25f0131))) (q (q (w 0xf7422943ef87ba 0x219c1f781b1080b 0x14e2213c3dd074e 0x97c22044478252) (w 0x111e1ee84468883 0x18c077811d0bad 0xf541a280d100aa 0x25c42a86230712)) (q (w 0x1fa239c30907ba 0x1542eb839d00e6 0x3ac40d82a70236 0x34422080990e7e) (w 0x111c239835b11ba 0x1a9428f83dd01d2 0xbc1a6435b8016 0xe74096806300fe))))) (q (q (q (q (w 0xf7406882a70bae 0xbe04b81cb0016 0x2152220c25f08fd 0x72c01788dd088e) (w 0xf740c2809708de 0xbe213835b0a3e 0xb3a1adc3dd079d 0xbd4087817d0746)) (q (w 0x18c43c834510aa 0xa9c2eb839d025a 0xa1c18e835b01a2 0x1a9428f83dd005e) (w 0x38c0d8402f884e 0x21ec0d842cf81ca 0x1acc1ee802f07de 0xc7c3d181b0805f))) (q (q (w 0x9941ee82cf0c06 0x1a9218fc6450d66 0x6640a080310eea 0x87411180990d1a) (w 0x5ac23d8255042e 0x25c18983170fe6 0x147c1ee806904ca 0x125c39f83bc8063)) (q (w 0xbd401981390d4a 0x113c44d82dd0746 0x21541c4810f068a 0x3a404b87970fde) (w 0xce28f83dd00d2 0xca04bc46b0761 0x25c36386cf0062 0xc610d826507ba)))) (q (q (q (w 0xce13284670911 0x1a401980310d65 0xbe0178645063e 0x1aca018c0d90361) (w 0xce0958267018e 0x1afc019802f0bed 0x118c18e802a805f 0x109420680108067)) (q (w 0x156409487b70f6a 0xa9204bc39b07ba 0x28434f811308c6 0x1a740a386791086) (w 0x19e435540c78c6e 0x156406380ad0c72 0x130411b84830252 0xe6c132840d00f2))) (q (q (w 0x86c04b8303001e 0x1e600786d30452 0x19c46183290fdd 0xc0c1a8800b07d2) (w 0x26412f86d2818f 0x31c00785eb00f2 0x1e62ac830d012e 0xe6c063c559065d)) (q (w 0x85e05687608273 0x3f211bc6990f3a 0x23c0f881b30fb2 0x4b410980630122) (w 0x23e005839b0ab2 0x16c04c80ad01e1 0x156409486390b6e 0x12ba048c11d0d32)))))) (q (q (q (q (q (w 0x11b43a0847103c6 0x156410d82650422 0x23c04885ce81fb 0x17ac07e821b001e) (w 0x1e408f813907d2 0x31203cc02f012e 0x11a4450408f85ea 0x25e3a982370906)) (q (w 0x84c04b83f10841 0x1ad41cd80910b9e 0x16dc04c865b0436 0x15641c685eb0252) (w 0x24601786fd0c26 0x156413282810cb5 0xdd41778342812f 0xd0a062c0e501c6))) (q (q (w 0x188c00b801b05da 0xf740e580c511ba 0x93c03840fd8a3e 0xf743cb834b06c6) (w 0xf141b14139802a 0x3f42d78139062e 0x147c1cd8559012e 0x3f60968422812f)) (q (w 0xc5c06888dd06c5 0x1c400e8795054e 0x16bc2fe85e701fa 0xf7428f8019002a) (w 0x2374311401d8622 0x147c1ee80e30f32 0xcfc1ea801681fb 0x4b628f83dd01ca)))) (q (q (q (w 0x147c1ee80fd08e9 0xf24459412d825a 0x7209cc3a7021e 0x25c234846d08c6) (w 0x24428f812d0272 0x1e4017839b0ab2 0x1e623184aa803b 0xaf435e84a31115)) (q (w 0x2461a882bb0ed6 0x173a04bc129072d 0x25a096c639054e 0x76017801d0ab2) (w 0x8b204bc8390131 0x155412f813f0546 0x4fe13286f48273 0xa3439981c50465))) (q (q (w 0x7c619d83d68367 0xadc116c2b90ae1 0x93e0988182846f 0x2172061c15d0185) (w 0x93c081415d88da 0xa4c061815d10f6 0x147c22087d1006a 0x185c12f86a90dbe)) (q (w 0xd407086a8806b 0x17441098124806b 0x30e2f6863b054e 0x30c108846d1101) (w 0x38c30d82a10f9a 0x1dac1aa804f0d52 0x34430b821d04be 0x30e07186a8809f))))) (q (q (q (q (w 0x96c30d80e50d51 0x13e12f804f0186 0x13c061c51f0d51 0x30c240404f8132) (w 0x57610e825f053e 0x13cc35481f107a1 0x120423682e30e46 0x21b20f8c21d04be)) (q (w 0x1340f5861b062e 0x46c2e8839f011a 0x12fc2d2876d03f6 0x18ec354883b0d36) (w 0x46410686b703e2 0x30c41282590902 0x185c33f821d04be 0x14f445e404d8d76))) (q (q (w 0x1aa415a818308c6 0x209412c81e903e2 0x2c401825109e2 0x17b4027815d009a) (w 0x7401786c1006a 0x2e04c821d04be 0xe4c30f84630121 0x7dc0848138806b)) (q (w 0x2c2d585550e1a 0x2e017809904be 0x92c354862307ad 0x13642588550809b) (w 0x42c0eb8167112a 0x1484294804d0d9a 0xad42a284f70a02 0x1af401a82bd0b76)))) (q (q (q (w 0x1dac25085490576 0x1cb43b040358aaa 0x10e4331404d8452 0x51c026826707c2) (w 0x18ec35b869b0d52 0xbc15e85bb003a 0x13d4287800b07e2 0x8a400e803509e6)) (q (w 0x1dac25085490016 0x1a3a01ac02f0aaa 0x12240bc83371182 0x99423683ad120a) (w 0x1dac35e84a1006a 0xaf415d802f0aaa 0x7415e86170d02 0x177c3e485ee806b))) (q (q (w 0xe0414b827c809f 0x147c28783a707b6 0x1341f88716811b 0x51c046869b0e5a) (w 0x1554114863b0d6e 0x155401a813f00a2 0x1aa4017801d0016 0x136017878d003a)) (q (w 0x974025839f00f9 0x214c28381f309b6 0x14743bb84bb02fe 0x100c26b404b88c6) (w 0x13e02785f080fb 0x18ec35b82c10d35 0x12f426c8483009e 0x4cc20a807d0716)))))))))) (q (w 0xfc401782050aaa 0xb64133800b003a 0x4fc02682050096 0xbc0288555006a) (w 0x9f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150185501824502583400235148558340),(3,548888),(4,1769950938648330244),(5,12952928308),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,15101075568),(17,3136216737647807332357),(21,1044953874766020741),(23,16107708528),(24,1080948033342980228),(25,8892371093803612373125),(26,139101174489200),(27,1153060607929049304),(31,56631425687559),(37,9445818460255831851183),(38,9334921799390886903920),(39,9335047902930171871344),(40,9335137994714264338594),(41,74356280539201229489848452),(53,7969961819876021706900),(60,16175128739),(63,62871743399174749788635270),(64,107),(68,532369834048249402894339637383),(69,8560329687830376128681),(71,1062977070776754213),(74,15504023733),(75,14295769140),(76,1474612),(77,76473634987712128990503090),(78,15369674915),(79,7748474768760792842387),(81,29139474259987),(82,14942245541958624911366),(83,50583239565331),(90,5704802357),(93,972894630655205523),(96,7969952807728964640904),(98,70125667499476614626074756),(99,1085491219751633089),(101,1098997070630109317),(105,1787965337627713540),(110,7969961819876021706887),(115,963853893275656326),(121,16980418723),(126,1013428127349883027),(129,65289927088808932613865604),(130,106114617516182),(135,1108009217821393103),(139,32039670508590063545557017),(140,1031430430359199906),(143,15101239429),(145,32040297616812779986280454),(146,7121298999747529801873),(150,963862688897900566),(151,139103590605013),(152,127008022667411),(154,66497709295870381309296788),(155,77378373745327715944538272),(157,972894630654484501),(158,4612194980714175078420),(159,9445818439365111021737),(164,454917444138770437),(167,10773348923201055662084),(177,810742502202318980),(178,1026915284316102788),(180,1026919682631049348),(184,32038674249289998237229062),(185,30830043577577798159613956),(190,1013430876867518624),(195,508966138433806377),(201,1031445275444158597),(202,121501739540500),(211,1769972931565568044),(212,8892375605099149762725),(214,4612194985665534681154),(216,131951194325124),(217,68723033874452),(218,80273342496881),(219,67627347927078),(220,102266259734690),(222,62129320009773),(224,279807698249605407915045617680),(225,4575269945379467411493),(228,247613699965983328697571246086),(229,1044958823038181538),(233,1044962122311327879),(234,68726255534125),(237,8187682863),(239,8388993063),(240,3910984495093021786156),(241,8560320675682782093445),(242,1071984270166991063),(243,122106009295596567946281004),(246,1080995317578129614),(247,131953543258246),(253,14647097636780345860113),(257,8188207151),(267,414377898519330841),(269,16980385985),(272,66498779337642041847226502),(275,1085494519159070935),(278,3911052053486217150508),(282,1040449723772059783),(283,477423346372829228),(284,8892375597402568556680),(285,125908511531156),(286,846777897163456660),(288,869298643609600052),(289,1031425481885646996),(291,1153045214095073440),(292,68727664648261),(297,104465954029718),(301,101167217877125),(308,761196308224704647),(315,8302007727800557142149),(317,8117549265121833009292),(321,10268893316),(322,563017031214342189),(323,127008694296791),(327,139103657795686),(330,106115557081250),(333,959370087072440467),(334,60480052248614),(339,22541666271249),(341,125906699329705),(343,414377898989232148),(344,9335137996365679403184),(353,4575269945379467411500),(355,8486529217771300364329),(356,574474001664461023261721116808),(358,68725651234869),(359,131955824976004),(360,68726724976693),(361,127006345175209),(362,55531914371117),(366,134704671678662),(367,1112492474403037332),(370,477436541183500292),(371,16106971203),(372,3911092595229584310276),(373,1777731),(374,887298196832829572),(375,896305396087570564),(376,950348591616016516),(377,124804368744580),(379,32040260876468458763632644),(381,1459212463857246212),(382,1459221259950268420),(383,990910679573176467),(389,574473397090852727759310225545),(392,1026937276964839556),(394,21878071302),(396,1108018014988288207),(397,8560262142083846406279),(401,1040450275608510671),(402,972895730904801415),(403,594281042293027106007618306180),(405,1153045214430683343),(409,563017031214809165),(410,12953559092),(412,139103590523025),(414,633901773564567414845756317716),(416,4169455108547508912174),(419,8560226107788530851973),(420,131955690741894),(423,224307687694402),(425,923326993851793540),(426,74356059164761546764370082),(427,1026920230843105380),(428,932334193106534532),(430,97926090784100854744162325),(431,986377388634980484),(432,123709890871488),(435,4612176961917619044372),(437,4132561619850535206916),(438,490950639741468738),(439,1040450275608535175),(440,968378385436033159),(442,968382232652865668),(444,1153045214162231489),(446,8302025743848468701344),(449,4381527881580363850244113905917993),(450,131953408917636),(451,12953526324),(454,1085491218207752345),(455,9445746394416597434513),(458,37480722248663321169739820),(464,3800484196624749502471),(473,125906229338245),(475,9003096605238199337156),(476,382843355748802585),(481,990910679573102740),(483,1031443076219551892),(485,123709823844497),(487,118761685827734),(490,123709488226454),(498,9335178535360133562461),(501,8855419053362740609158),(502,127005741097110),(506,963869836328476806),(507,558504634151960642),(508,1044962122512515238),(509,118207835963539),(511,9003051565393433100421),(514,123709488275589),(515,1098999269854716051),(517,7969862722541807911060),(520,382828509992763397),(523,132506520756388),(534,15436906723),(541,563012082606833700),(544,968380034904801430),(546,309517654729526717198044086316),(552,67077591474196),(553,123709555384453),(556,1071984270166909094),(557,130857387729111),(574,76473819184912146277613718),(575,968375087102476438),(576,9076667380160198443158),(586,968375086901174407),(591,990898033041555609),(596,1135039063399366860),(607,68726255427661),(609,1459212463857246217),(610,123709890871459),(612,309517049787042096362849304601),(619,123159933731020),(626,9076770979989494227027),(630,127558852821127),(636,1112516666678870180),(637,116010826121366),(641,14610330271413866733609),(663,138555311210682),(665,4612140932571314167849),(670,16040042558),(673,1573027),(675,50583239294995),(676,1153060608667254972),(678,1031430429688086681),(679,14610384314611744284738),(687,1751936540138848260),(688,7969961822626411495577),(689,1751958533056086060),(690,1787965337157812228),(692,1823994134176776196),(693,3318039),(694,16980353216),(696,3911052053485881507884),(698,3252517),(701,3252519),(704,4575269958575217721364),(705,1783483730447679532),(706,1819512527466643500),(707,1842030525603495980),(708,32038674262801896899411984),(710,247613700556247612757293187076),(713,3252549),(714,3318085),(716,14429659271),(718,3252551),(719,3318087),(720,68727060881441),(721,222658218786882),(723,7121289988698641997972),(724,32039338422157991385374766),(728,7969862734087149789317),(729,17249050865),(730,756685010740740136),(734,1026900988382969956),(735,179227778146402),(736,105562915258500),(737,1134987379439861884),(738,4575283477620034388012),(739,564567155771016743521914978452),(746,558508482442575920),(754,846764701010518156),(755,684627416702812184),(762,8523265057948509159574),(765,626470506219336878835851903152),(771,117657543164036),(773,1035908187637710950),(775,9002997515050207035540),(776,463926291520200745),(778,7121258459652959781012),(780,29140346839060),(781,123155101302916),(782,454892702778163205),(784,463893304023654407),(785,981902929958592674),(787,3689691126247949647876),(789,75566940623003356736667826),(806,563012083143712772),(824,105015844151461),(828,486444288650321940),(830,544758907138594382882588139556),(834,2150098844208105591415721020260358),(836,8892362091552226476165),(837,77378373745326614956474513),(840,1040435979876712614),(849,309517049787042096364325814316),(856,869296994543485073),(862,1085473625552068770),(866,40546017948455235769150623125876261015),(873,1085491218207932578),(878,118209849376915),(879,1777817),(880,12416393256),(881,124257699676200),(882,1040450275608510614),(883,8449568166842706763911),(884,633883637721715640168799756436),(885,7231862348606625349765),(887,9445872508951536042172),(888,1324083581899038729),(891,968383332164452484),(894,132506252386497),(897,1139529467276443796),(899,1153060609002676412),(900,1071984270166769830),(902,139101174407316),(905,1319065),(908,74357793388417197140197542),(910,46733808001044),(912,131407076188334),(914,972883634532065416),(917,62127776063527),(920,118761551667348),(921,8389492796),(922,7969822190145161461893),(928,9445818463006959730857),(930,32989308690452),(933,1044961022799421573),(935,454892702644117542),(936,508929300297359377),(937,8389492828),(938,54431530385428),(941,4095641096911011135532),(942,67626139820052),(945,815235105438089240),(948,1098981675520925860),(949,106115691282594),(950,14647097636780345917465),(952,118761685950614),(953,382843355278901268),(954,382835108740366361),(956,238713322789208069),(957,1080990919531282601),(960,238708374114467845),(963,10847149439983603220486),(965,67625669918740),(967,9002984003701568995476),(969,1013411081966788743),(972,118761685827731),(973,563009333827960868),(977,14497276051),(979,454892702778335252),(980,8301755493232384573575),(981,68176835223621),(983,62129655570480),(984,9445872500154570481824),(987,1153045214363582624),(988,972878685320454277),(989,141303419248764),(990,7969822190145161576581),(993,1040435979876712623),(994,109408319979558),(997,1108009217821417622),(998,846777897163235461),(999,508967235126427693),(1001,9076843046387410083975),(1005,62129655119919),(1006,1040432680938946695),(1007,9261364533069014925476),(1008,74357940782199960178442388),(1009,123709689569413),(1011,722987208043732520057752944644),(1014,8560329700476370092167),(1015,8302007723402040770693),(1016,8117414159882596286597),(1017,56631627399206),(1022,238718270792957957),(1024,125355601207437),(1025,9002857885867424759941),(1026,62870636594533626085965959),(1028,67077793480751),(1029,91820294275113),(1032,123709890871443),(1033,16980090932),(1034,34156139378256541821304848),(1036,62129320009766),(1037,382835107062530056),(1038,9003002018649834406069),(1040,119860593524928),(1042,1107991623957389462),(1043,139102718173331),(1047,68727060865084),(1048,68727060865116),(1049,309517049787042096363990269996),(1051,15503909077),(1055,139101174407332),(1057,59380540940324),(1058,55531578957860),(1060,382835107800752147),(1061,56631627014151),(1062,8892375587506359509128),(1064,108312969494662),(1067,968380035508904086),(1068,12684599388),(1069,7382483003),(1075,118761685926023),(1076,8892371093803612373128),(1077,1044953874766004359),(1080,9445602263833815416977),(1081,6789194545579405975685),(1082,486444291670548557),(1086,6789194545579406041221),(1089,8486511139603331063849),(1094,65894242622850078675615876),(1095,1040435979876712583),(1097,7969822190145161560199),(1098,132505782591621),(1099,1013430876934635553),(1101,1108009217821417670),(1105,1031425481885761669),(1106,8389509182),(1108,123709488152729),(1111,70126147096801536703266948),(1115,120960776315013),(1116,7248584771),(1121,8892375602351109079176),(1123,9335151498367663227013),(1126,8892375597402702774408),(1128,68727060881470),(1134,1108005919353659542),(1138,8302007711854148894868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687931,get4 s2687931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c35b88830c75 0x814025804f0a92 0x7409f8051009a 0xd401785550016) (w 0xd600e86170552 0x1e6c33c80a10705 0x101c0da404b828e 0xe64212404d916e)) (q (w 0x1460a3867c809f 0x14602883f10a65 0x19ca03ec2bd0f85 0xb3c193402f805e) (w 0x6d40c084fa811b 0xff40084091811a 0x31437240c3881a 0x42e14284448213))) (q (q (w 0x1fb2099c3a90c1d 0x2fc04c41398fa6 0x30c40882ee817f 0x4fe3f1802a8187) (w 0x5761c883891041 0xfaa0b3c0111119 0x13a0bfc01b002e 0xe3c0bf404f824e)) (q (w 0xd84093804f0f6e 0x5c0b3404f871e 0x6061c8817e82cf 0x107a0c1c20f10e1) (w 0x163c14841e987ba 0x57c14f823e83d7 0x104c1ed82fe82bf 0x7ce401809883e3)))) (q (q (q (w 0x18ec0fbc4c70039 0x7c60f880fc840b 0xe9c43384530b6a 0x18ec1f185fd0c72) (w 0x84e143813e841b 0x1f7a066c0cd0131 0x76c267424f89de 0x9b404c4251896a)) (q (w 0x7160e287ae84b3 0x2620a8c1510131 0x96c04c423f847e 0x97e14f809884b7) (w 0x262122c2450131 0x32404c423d847a 0x2de05b80988193 0x262059c0b30131))) (q (q (w 0x144404c40cf819e 0x9f6114851884db 0x262140c5170131 0x9ac04c42918a2a) (w 0x55e0ab809884d7 0x262130c2610131 0x87404c426384c6 0x87e10f8098843b)) (q (w 0x262149c2990131 0x58404c415982b2 0x58e114816282c3 0xaca0b4c22902d1) (w 0xab404c42978452 0xa7e39280988533 0x262150c7690131 0x1f8404c42a38f9a))))) (q (q (q (q (w 0xab64128098854b 0x262159c8570131 0x20fc04c42c18e1a 0xb8e2e3809885b3) (w 0x26217fc6e90131 0x88404c43039146 0xc3624f80988443 0x26218bc229115d)) (q (w 0x16c404c42438486 0xc9e1d98098863f 0x262194c47d0131 0x153404c432f86ae) (w 0xcee3b18098866f 0x26219fc3ed0131 0xaac04c43518c2a 0x4d609a80988557))) (q (q (w 0x26216fc2df0131 0xb4c04c43578e96 0xd6e2d3809885a7 0x26205dc0bb0131) (w 0x46404c429b8536 0x22e04580988233 0x2620f7c1ef0131 0xd5404c4095812a)) (q (w 0xd8e23f809886ab 0x262114c2290615 0x110404c430b87ea 0xe0e40e80988703) (w 0x187204cc15f0131 0x1dd20afc2f90e3a 0x7c1c7c3bd09d2 0x17c185401f8042)))) (q (q (q (w 0x102a010c0f701f6 0x1e4c14186070162 0xffa02fc12b0f72 0x2164155430b8856) (w 0x22e233808a8723 0x1acc1c888310d55 0x10a425985be8723 0x1214404810a872f)) (q (w 0x1b4c359410b8a46 0x184c35784bf0216 0x86c35a86990cf6 0xeb625f810a8733) (w 0x8e05780230465 0x1abc13982b90b09 0xec414581e68763 0x15ac35985230046))) (q (q (w 0x1abc2f580d7071a 0xc10d86b50c26 0x1e02000c6990002 0x1a64057801f022a) (w 0xc041bd40018002 0x34c2a7400380ee 0x1d4c32683be80ef 0x19ec35780ad00ee)) (q (w 0x410d86b50d32 0x206c2f54001803a 0x78c0cf828300aa 0xe6406886ab08d6) (w 0x1a640ff810502ea 0x17e36f805e80ef 0x50c02b80011035 0x19ec11782330392)))))) (q (q (q (q (q (w 0x205206bc699015a 0x922082c3f30a6a 0xefc1d2862709c2 0x21242b241c98776) (w 0x72408285030312 0x206c208805700b6 0x35c145828d0002 0x1ad433d86af027a)) (q (w 0x16e34c80ad0436 0x1dec07585a10d59 0xe640d986ab0002 0x16c31c826500ee) (w 0x1ad434c84c7015a 0x99c02f40018436 0x600085eb00b7 0x1b7c18f82830041))) (q (q (w 0x45c4684021870e 0x1aac24580950d5a 0xe4441887530c72 0x17e263867b0d5e) (w 0x8fc31c81f51015 0xa4415582d704a6 0xe1c10e86130232 0x1f740f782e280ef)) (q (w 0x16741cb86ad067e 0xfc403b86ab0a9e 0x19ec357833500be 0x17ac1c3821d098e) (w 0x86c35a81290042 0xb8a03bc6990002 0x874169888f01ce 0x82c022880481af)))) (q (q (q (w 0xb8c09681ef073a 0x35c3b5808b01a2 0x153c2ce83970d5a 0x184c357883107e2) (w 0x10bc1c384c70cf6 0x1dc10d86b5066a 0x4a400080210bd6 0x12342c340458d32)) (q (w 0x17c3d7834f02da 0x504358818b04e2 0x8fc31c812d03ea 0x1ab419a82ab05ae) (w 0x1aac08c80950522 0x17ac03b80d1008a 0x410e83870042 0x1a6433d86130d5e))) (q (q (w 0x74094821b0d6a 0x8605487fc8003 0x133413981db0b51 0x148c19988a50e66) (w 0x16e02d86a8808b 0x11202fc3890301 0x6d203bc4b3090a 0xe9c433801d08a6)) (q (w 0x640f8408b87ba 0x179a045c08b01af 0x1702073c5430206 0xf741d38867080a) (w 0x1d02045c0d70116 0x4206bc5590422 0xa420b84f911ba 0x40e1ee86890612))))) (q (q (q (q (w 0x1fc2ae856d02f9 0x49c0398063009e 0xa1c0ae82a70b96 0x178c31880d10cd2) (w 0x39407185c101c2 0xcc1cd8668809f 0x39407185c1009e 0x13e0f6845a8067)) (q (w 0x141401981850dc5 0xc741ee83cd079e 0xeda019c51b0892 0xd3203fc3010936) (w 0xcda082c469112a 0x4b63338127843a 0x1a40138229078d 0x233400b4027860a))) (q (q (w 0xc5c178807f00c2 0x64c20385050752 0xc14289809d0782 0xe2c373407f88d2) (w 0xeac0b3831705e2 0x4f62348305013a 0x57600b838b0635 0x4f41e380b90c35)) (q (w 0x104c200815d0812 0x2e6182846900fe 0x100405c80270209 0x9e234830500fe) (w 0x59c0ae835706b1 0x1cc41e381330a0a 0x11a4289809d019a 0x9e18280270176)))) (q (q (q (w 0x1fe0ae839310d5 0x9c1f183db0d51 0x27616782b2804f 0x3ba05cc3e30795) (w 0x10c0b840bb81a6 0x3be10286308087 0x32408941058c8a 0xc0407e407380e6)) (q (w 0x4fc09c83430b6a 0xa1c1ee822700be 0x146c22f842b0bfa 0x85a07ec63b063a) (w 0xe3a099c0ad06ce 0x10f421f82f50282 0x1cac0db413d815a 0x1a8a0aec4b304a2))) (q (q (w 0x114468848d0406 0x190407786450966 0x18fc10686370c66 0x8b20b3c52301fa) (w 0x12cc19988d104e6 0x14ec0e386330c82 0x59c08287530a46 0x16fa07ec0fd0c7e)) (q (w 0x15440d384df0b36 0x7640db410590b6 0x86c318416783b6 0x18e407e86470c76) (w 0xebc07183d681fb 0x12cc27241718a3e 0x103c418864682fb 0x60607e863d07e2))))))) (q (q (q (q (q (q (w 0x18fc143805f0839 0x191c24280450966 0x4a40c081e90aae 0x3f431e86330c82) (w 0x18ec1ee80ef0c8a 0x2bc0af40ef8c62 0x3be0778638815f 0x55c11e40fd84de)) (q (w 0x86c2f6415f84d6 0x17ac3e585ec8303 0xde20c4c24b049a 0x64e2f685eb07b2) (w 0x17b42ac80770bed 0x64c2f980070be2 0x1de0c085f90bde 0x21cc13b84a903ad))) (q (q (w 0x1b74046815310fa 0x2361ec83a702f2 0x1ccc1f8804b0441 0x121404680ef0ea6) (w 0x15641ec85f706de 0xe9c2fc85ef0bda 0xb1416585eb00ee 0x17743b581890326)) (q (w 0xc3c16740778302 0xc8c3e5889b0d8a 0x17742f583a707b2 0x1352046c51d0a26) (w 0x1af424e845d0a7a 0x17742f6808d0ab2 0x9c46885f6811b 0x17e403b808d0be2)))) (q (q (q (w 0xaec2ee876b0302 0x116c2f84077856a 0x17dc2a884b10966 0x17ac0fb85f90a46) (w 0x2360c082b50bda 0xe1c3a983f30215 0xeb2085c485000e 0xd420c4c5f3000e)) (q (w 0x17740a884950676 0x8d40f74193843a 0xfc42f88129026a 0x64c0778753030e) (w 0x12140858189043a 0x17cc2f581f70bee 0x2342f685ef0bd2 0x1dac0c085f900ee))) (q (q (w 0xf2a03bc5dd057a 0xaac077408d87ba 0x4d613c82968217 0x2720c0c1a101dd) (w 0x56407741878232 0x2fc19a835a82b3 0xb6c10f86708327 0x4840c9833705c2)) (q (w 0x60c03d419384b2 0x434016880106ee 0x4dc17f81ab061a 0x4841ad82590326) (w 0x1ee160855b005b 0x87413480310901 0xd6c16f815102be 0xc603d812b04b2))))) (q (q (q (q (w 0x96420c812705c5 0x2002016c02d0256 0x6c410e85e5066e 0xa7c44980f70052) (w 0xd6c12c8031005a 0x2a016c07b0256 0x2fc19a802d098e 0xc602e80ee805b)) (q (w 0x216a02ec19d01dd 0x139c16a407b84e6 0x4360e182c30462 0x139c11583410869) (w 0x4ae127854a824f 0x181209bc60505d9 0x22c188837301ae 0x2a06bc2ed0362))) (q (q (w 0x35c07781370c22 0x1e430582f5036a 0x35e2de82ed0362 0x10fc269872105b9) (w 0x106c1f887530906 0x4dc2ac8604826f 0x35c07984690b86 0x6c403c83dd0736)) (q (w 0xbb40d7885105e6 0x3ba03cc61b0c0e 0xe6c02f40d788da 0x3ce140838280bf) (w 0x262061c4c50185 0x102405c40998522 0x4de10e83548173 0x59a0afc08b0bf5)))) (q (q (q (w 0x11a4081416783ba 0x24616780908207 0xe8200fc0ab003d 0x12c02840ab8852) (w 0x60e10380ee8097 0x3ba0c9c20901dd 0x544077415382a6 0x6760ff80ee82a3)) (q (w 0x3ba0d0c20f01dd 0x118407741ab8422 0x6de23580ee835f 0x3ba0e1c46501dd) (w 0x99407741c788ce 0x75e10080ee8393 0x3ba036c06d01dd 0x194077406f80de))) (q (q (w 0x18603080ee80cb 0x3ba0abc15701dd 0x5d407741d984c2 0x5ee0bd80ee82eb) (w 0x3ba0bcc17901dd 0x56c077415582aa 0x1a603480ee82b7 0x3ba0cbc19701dd)) (q (w 0x66c077417782ee 0x6660cc80ee8337 0x592077c19f01dd 0x6140b14165830a) (w 0x67e0c2821482c7 0x1c20eec18508dd 0x17c1a14071830a 0x73c0b1418587ba)))))) (q (q (q (q (q (w 0x115a0e7c443087a 0x6ac07741e382f2 0x35c036884c83cf 0x35c0c284d683d3) (w 0xd4c17781b100f2 0x78a03cc35906be 0x7430d41858a3a 0x19e20d8c5c1036a)) (q (w 0xa520dac1470266 0x1b740d841e382ea 0x79a014c029032e 0x13a42c641978392) (w 0x7c61b482fc83cf 0x54c3b541f5877a 0x54e0e4805d0d22 0x7fe425803b1035))) (q (q (w 0x80c100c4e10b01 0x1540bc8198840b 0x12cc0a0881b0da2 0x86403d8775022a) (w 0x1b5405682050586 0x1b643b581bb0d2a 0xb5c31686c10da6 0x72408d82890342)) (q (w 0x2e435342058cea 0x8f205cc6c1040a 0x8740a8808903de 0x1b0436980b90d6a) (w 0x68416b876b00ea 0x72408d82890c5a 0x4742ec40758cea 0xa04122407580ea)))) (q (q (q (w 0x2942a385688113 0xf5c19683d0814b 0x64c0eb81b88173 0x75e0bb85608327) (w 0x1d420f7c1c904a9 0x2c40d842058282 0x48403587bd01ba 0x12a035c0e104ce)) (q (w 0x143c46340dd890a 0xac0d84207874e 0x10ac0f6837f0272 0xc7428d845b08be) (w 0x1dc410382ce8273 0x7b635f80dd0d82 0x138c10c8203024d 0x19fc05687750466))) (q (q (w 0x7b2093c6bf028e 0x1aa4093869b07b6 0xf402080ec824f 0xc1c1ba80b8807b) (w 0x1061d3851f0c2e 0x1c2204fc0ff013d 0xb2205cc32102f6 0xb3a07fc1c7063a)) (q (w 0x58a0bdc00b098e 0x88c0a941638352 0x60c0ce81690372 0x71c0bc80ef00ba) (w 0xc04234823880bb 0x5660ac824282a7 0xfe20b4c28b0e89 0x10d20d4c179035e))))) (q (q (q (q (w 0x4da0d7c4910296 0x6e612f824102ea 0xee20f6c21b0cc9 0x1bbc19e828905ea) (w 0x5c0d84207815a 0x6c2008c0110036 0xa8200bc03100ca 0x2cc152401b82a2)) (q (w 0x3941b1403181b2 0x6a032c1d902ee 0x6e13681d90532 0x42059c28f0da1) (w 0x86c2fc40d9881a 0x826090873482ef 0x1e1a105c3090dd5 0x10a4055820d862a))) (q (q (w 0x4960d08124841f 0x1b409281e301dd 0xefa077c1c90342 0x160a047c231011e) (w 0x2d40538565059a 0x3243f88244824b 0x584031820a83c7 0x19ac01685ee80c7)) (q (w 0x3c00a81b08417 0x56c0c0400f8032 0x66200ac069036e 0x5540c0401980aa) (w 0x1ee03d82c282ab 0x420adc08b0d39 0x160a108c4130802 0xdaa10ac28b051a)))) (q (q (q (w 0xefc29b84e90042 0x2b43ae80ad0776 0xf5446e8010843f 0x3c14a422187ba) (w 0x89e007868a8447 0xca2114c00f0c45 0x3c3b5422b801e 0x8e600785f4845b)) (q (w 0x4620e5c00f0395 0x3c0294119801e 0x4de007813680a7 0x422062c00f0189) (w 0x3c37b4109801e 0x61e0078186847f 0x3fa077c00f01dd 0x3c02e40ff801e))) (q (q (w 0x64e007819280bb 0x6e203cc00f00f1 0x2144461400f801e 0x35c0d880690302) (w 0xac4114815e8373 0x57e1ee8553006e 0x1c22109c31d0425 0x552120c31d02f2)) (q (w 0x19c0b14155836e 0x58e2348153082e 0x3ec07b80b1002d 0x3ee1ef832481ef) (w 0x63e0b68167031d 0xe1211dc3490475 0xaf40ce87c3002a 0x71c21584ed0e32)))))))) (q (q (q (q (q (q (q (w 0xa00ac51d02f2 0x20c2c440038936 0x10c426584d1096a 0x48406040838296) (w 0x1840d840c187ce 0x6fc3e7406180d2 0x50400c80f080d3 0x4ec16640198462)) (q (w 0xcc336413b82d2 0x67610d86668297 0x34a0dfc0b50ced 0x3542c181230ef2) (w 0x18640e282328247 0x7b60f686a6838b 0x86422580430899 0x10e03d822f09ce))) (q (q (w 0x1ad20f5c5a303d5 0x1a40e2419d833a 0x71603d868480d3 0x3b2034c4b300d1) (w 0x154208ac0f1022a 0x5a42b842018402 0x74c28382348463 0x7240cb819b0052)) (q (w 0xa60bc81c30356 0xb32059c0b30d71 0x22920cbc2d106da 0xb0a0cdc4b70572) (w 0x139c01f41c38c32 0x6c201fc685045e 0x89424041d383a6 0x6ba11ac51f01c6)))) (q (q (q (w 0x77c3a741af8852 0x1b220edc52303b6 0x2ea0efc6b70436 0x7f404380850f02) (w 0x160c1ca84cb099a 0x2ca042c1a70b16 0x131c0e481df002a 0x2ee06a80ea810f)) (q (w 0x53410c82c30465 0x20c07640d58c3a 0x10cc069836501d6 0x139c2c185710682) (w 0x354161822f0466 0x8e40c180188107 0x3ac06881c902f2 0x1aa40e384588033))) (q (q (w 0x640bc80750436 0x12c40418219045e 0x1d60ce86a88033 0x71c41b81e50d35) (w 0x12c40598019015a 0x114200cc075010e 0x20e03d822f09c6 0x1b02069c1ed0d35)) (q (w 0x22c1d383db0e06 0x20c05080ad01a6 0x132a00cc0750032 0x8ba041c48710ea) (w 0x20dc05940d583d6 0x20c06a80ad01a6 0x80c03a84e309be 0x21c00c81a5096a))))) (q (q (q (q (w 0xd2c1d780608033 0xf74143805f079a 0x20e18e81c70a36 0x19b433380878cd2) (w 0xd433640198032 0xd433340d58da2 0x20c0148668829b 0x64017807501aa)) (q (w 0x3fc33b40198102 0xc743cc80b500c2 0xa634382eb0cf6 0x35602e86dd00c1) (w 0x4e207fc1a90d39 0xa400c41a98f32 0x19b410d86b88033 0x7ae11681ee83cb))) (q (q (w 0x5e40c28507010e 0xc740e3851b0376 0x172043c0190166 0x131c00a822500c2) (w 0x199c0a681c903d6 0x640dd851d02f2 0x21c35a80870d5a 0xc241a3830a8033)) (q (w 0x13b41bf81710362 0x143422d845f009e 0x131c09386b70856 0x13e18e821b006a) (w 0x79402780330cd1 0xd433540338032 0x16402b8172809f 0x7e40c8818b0146)))) (q (q (q (w 0x1b0202ec1430346 0x48c07640618116 0x8641a2820300aa 0x1dcc3d382f509c6) (w 0x131c09c86c9028e 0xa1c00e879900be 0x1b5434a86c107ba 0x18435380ad063a)) (q (w 0xcc33a80190da2 0x17400e86c080c3 0x6434a867500c2 0x10a00cc0750066) (w 0xf92019c4b300d2 0x2b4117808f0512 0x10e286813d09fe 0x32c433882700f1))) (q (q (w 0x17628783a707b6 0x2b40f387e70ee9 0x2141b281c080c3 0x1e605684b300d2) (w 0x5743ed83650b89 0x2b4034807902ce 0x29404981f480f3 0x15cc2bb855f0b2a)) (q (w 0xef2030c0ad00c2 0x2b404980a70f56 0x15f42cd820e810b 0x18404285690012) (w 0x3ac07880bb003e 0x6540214009815a 0x16cc06b8499040e 0x216056802f009e)))))) (q (q (q (q (q (w 0x69410180790f15 0x1e605680850066 0x2b401e81ff0fe5 0x136c1cf85d0810b) (w 0x12c4138819302be 0x1416a807b021a 0xcc01785b301ae 0xae410040058852)) (q (w 0x2bc0428005096e 0x2b4004811d00f2 0x16040805d01a6 0x17400280b501a5) (w 0x4bc35b400580ea 0x19a401a84c7024e 0x8640e140098116 0x84011818f0322))) (q (q (w 0x860568059028a 0xabc1dc859503e1 0x8e05682c30b0a 0x2b431081e70ee9) (w 0x5b415c829c806b 0x1264021405d896e 0x12cc017804f08d2 0x86429382b70aa2)) (q (w 0x17401a81430046 0x2406980810042 0x432010c00500ea 0x51c3d382330432) (w 0x34c05680810042 0x1402e80750012 0x262598104800b 0x15e42c2859f0419)))) (q (q (q (w 0xec3f94021834e 0x182011c03d01da 0x3ac078801f0072 0x22c33b4035815a) (w 0x1400c40398cf6 0x219c013823a800b 0x1ad201dc3db074e 0x71201ec6c10116)) (q (w 0x1a9a021c4b300d2 0x175201ec005007a 0x5f401983bb02ce 0x1a5433a851f003a) (w 0x1ad41ee80ad0daa 0xfc07640338d82 0x1a4021807b00ae 0x2b433a801d0966))) (q (q (w 0xcc02e86950daa 0x1400c86c1007a 0x1aa400e8666800b 0x1aac0e480148033) (w 0x7241fc80d4802b 0x1aa40e3831d02f2 0x1ab2019c6b90cd2 0xc7407f4015802a)) (q (w 0x199a01ec08b0d3e 0x13201ec03d002a 0x5e428e845509e2 0x22c35681c70172) (w 0x71c120403f87c6 0xfc401f869f0d32 0x121402287530962 0x8b201ec4c7007a))))) (q (q (q (q (w 0x68403680ef02aa 0x72436185d3036e 0x4fc3cc8090807f 0xfc0e38287063a) (w 0x131c00a83dd0392 0x540a58666802b 0xf41d68035023a 0x5601480050066)) (q (w 0x7433680830ccd 0x8da00ac0150066 0x2344199828505ce 0xa629184c70966) (w 0xf0c0f484010451 0x47405085d10e62 0x8442580ab0046 0x1adc09d8429035e))) (q (q (w 0x1a6c01383db0082 0xbf2010c19b0d52 0x85c3b9884307e6 0x7c0c081410266) (w 0x165c08a80ad00aa 0x2b40d981690b0e 0x35c0d581c90042 0xa401786690336)) (q (w 0x8e04586648043 0x53a019c01d0cce 0xbd418987730fe6 0x7c37888c30696) (w 0x2b41cd80d700aa 0x160c2ba857b022a 0x640cd83dd02d2 0x8401980ad0366)))) (q (q (q (w 0x1400a8029005e 0x117c0e740158102 0x1ab418285130856 0xbc06e80290d56) (w 0x1abc33386fd023e 0x54002808b07c6 0x8618e81a8803f 0x19e2000c0010ccd)) (q (w 0x164421d884506ba 0x158c0a384851062 0xa140cb82030d3a 0x131c014869f0042) (w 0x41ee85230066 0x492019c6a10072 0x21a4336819b1066 0x45402a805900ae))) (q (q (w 0x5a40d980b507ba 0xe6c063839b015a 0x29201ac3dd005e 0x8c402c805707e6) (w 0xd410181150b0a 0x2d40d981690102 0x540008033015a 0x7e00f80050a46)) (q (w 0x45427384c3086d 0xb1a019c1470f4e 0xbec27882110632 0x284054878f0786) (w 0x85424785930066 0x1040ed80510096 0xf6c1da80270d6e 0x8435c40278a3e))))))) (q (q (q (q (q (q (w 0xbc09380290d6e 0x20435483db004e 0xce05681b4804f 0x12c43ad845b0d71) (w 0xd408b88a4806b 0x514172403587e6 0x85c1df821f0916 0x5a435b80350ea6)) (q (w 0x1a6c05680330366 0x9c04081bf0d52 0x16002801f002a 0x178a00ac1770bc5) (w 0x7e002801d803a 0x17c2013c0050311 0x9c2f780210052 0x5400284c70be6))) (q (q (w 0x22c2f483dd003e 0x142f580050bda 0x5c10481b0800b 0x5607b80db01be) (w 0x5200bc84507ed 0x30200ac00501fa 0x48400a401f80de 0x199c07e801e802b)) (q (w 0x4354401f800a 0x54002401f803e 0x8fc0eb4015803e 0x3a405880bd01ce) (w 0x1b841f0806f01f2 0x8600f800501c2 0x27c12b8175057d 0x147c11283af0dba)))) (q (q (q (w 0x5600a8020804f 0x86216827d0a15 0x7c00283e10029 0x14bc0b18020802b) (w 0x5600a80050aba 0x1424080827f04b9 0x11c1b083d30222 0x237400980fb0092)) (q (w 0xf7c38980f50a3e 0x54212401f81c2 0x88402f81310186 0x8941d7809f07aa) (w 0x147c46e81b10f32 0x5600280e107be 0x7c00a80670009 0x22c1ef80f50512))) (q (q (w 0x19a4002871301c2 0x142409a83708043 0x7c13d83d303a2 0x23740098049008e) (w 0x3841ef80f50a3e 0xfc400286690e26 0x19d429180210a76 0x34012827a8027)) (q (w 0xfc40098015001b 0x19d429180210a76 0x22c1ef80f511ba 0x14389851f01c2) (w 0x1e8c0d840138cd2 0x4c207800d003e 0x38428f88dd01ea 0x14334871307be))))) (q (q (q (q (w 0x1c4c07087a8802b 0xdea00fc0050cd2 0x17c3d883310a82 0xfec1be81070022) (w 0x5400f81b10f32 0x3d4009840f001a 0x1c4c070851f11ba 0x36002866907be)) (q (w 0x2c40d885990009 0x36002800d017a 0x1400683e100d5 0x1402d8666801b) (w 0x3604b8005801a 0x1401d80970ccd 0x1409685ea8027 0x1420480f2802b))) (q (q (w 0x17ac0168666803f 0x140314021800a 0xa60028334804b 0xe1a019c00504b5) (w 0x141224035800a 0xee002823c8073 0x33a01ec0050199 0x14136403f800a)) (q (w 0x10e00282808083 0x872023c0050521 0x141494049800a 0x13600281608097) (w 0xa8a027c0051025 0x141564051800a 0x16600282c080ab 0x7ca02dc00505b1)))) (q (q (q (w 0x141814061800a 0x19e002832680c7 0xcba034c0050455 0x140f0406b800a) (w 0x1be002829a80db 0x25203ac0050231 0x1409b4079800a 0x20e002836280f7)) (q (w 0xe02005c0050015 0x1405b4085800a 0x23e0028098810f 0x2fa049c00504c5) (w 0x140644095800a 0x1ce0028072812f 0xb204cc0050139 0x140ab402d800a))) (q (q (w 0x27e00281d8813b 0x42a051c00502a1 0x140ac40a5800a 0x2a60028186814f) (w 0x6a018c0050061 0x140bd401b800a 0x22600280888157 0x3a032c00500c9)) (q (w 0x14105400f800a 0x1600281e2815b 0x45a057c0970361 0x12cc29188d10666) (w 0x18c04381b08163 0x19404f80a70092 0x2940148666814f 0x14c45440a5814e)))))) (q (q (q (q (q (w 0x147c02480670126 0x147c02380930062 0x13404b80388063 0x6c201cc049008e) (w 0xb4334404d80c6 0xb401840538bda 0x19e029801d0063 0x17c40bb84b30359)) (q (w 0x19c02980310bc6 0x1c03c80150102 0x154072804c800f 0xd404782350a3e) (w 0x4c332869900ea 0x2c33440158092 0xd403180a88063 0x131c3548669009b))) (q (q (w 0x1c2018c0490062 0xc040a9800300fe 0xe6c11088dd081a 0x147c052846907ba) (w 0xe23481cb0206 0xa9c04b80250b95 0x3a400180d1018a 0xe6c1ee8469014a)) (q (w 0x4aa001c00b0ce6 0xce418085cb040a 0x2940238221094a 0xe4167840f0a3e) (w 0xc33a84c7009e 0xc2638049009a 0x1984058866c804b 0x9402680a500f2)))) (q (q (q (w 0x4c0008003098e 0x5401880810092 0x28c0cc4003800e 0xea003c1c90306) (w 0x4e0d8803f013a 0x28c04e82350361 0x4a00ac0650392 0x3434d401380de)) (q (w 0x21c057400d8cd2 0xc600a803b004b 0x19a40e4802900ca 0xbe43aa81488053) (w 0xa2408d82268073 0x153c3b681fb0ba2 0x131c418882f0ab6 0x1aec33f86c10016))) (q (q (w 0xd435b802d0bda 0x5c17b400b8006 0x2140b5818d00ae 0x50405080390156) (w 0xaa402d805900c2 0xd400585310082 0x19fc35d85ed0092 0xb400680290d6e)) (q (w 0x2e35480030cd2 0x2c36381f70cd5 0x254472400d8006 0x2c1ef80e10126) (w 0x5e005801d0042 0x1b7403481790c55 0x1840d883af01c6 0x147c04f80650036))))) (q (q (q (q (w 0x6e00180410092 0x64c04e804b0075 0x7601281b90362 0x9400e80e3004d) (w 0x19404f800b07ba 0x1e6428281d2803b 0x118c109831d0212 0x2a010c39b07ba)) (q (w 0x8e00581f70046 0x6e33a804f0035 0x15b4383832b0021 0x2c1ee8037009e) (w 0x7dc00587bb0cea 0x225c26440118016 0x1f12012c00b07e2 0xe8c17483cd02de))) (q (q (w 0x14ec036827509d6 0x12fc291819b004a 0x204214814903aa 0x2c1ee851f0cc2) (w 0x2c1cd80210cda 0x3400b8011003a 0x1edc06c400d8046 0xf740948247084a)) (q (w 0x3400585590736 0x592006c02f0032 0x44c0028089039a 0x16001803d0086) (w 0x4600181df0cd5 0x3c03d8051000d 0x131c04182cf0036 0x1e04f851f001a)))) (q (q (q (w 0x1b4200bc8190019 0x5e400b814b0436 0x674008800702d6 0xad400440078016) (w 0x17c01582cf04ba 0x34263800b07ba 0x26c040851f0092 0x147c02486750082)) (q (w 0x10b40de805d033a 0x34263844903ba 0x4400b816b0626 0xb3a004c0030016) (w 0x21401a807b0066 0x112c00b816b0012 0x147c26384b30852 0x440068007033a))) (q (q (w 0x43c0bf40078016 0x18402884f30fde 0xa1c18e87990122 0x34263800b07ba) (w 0x88c004c51f0092 0xd4368801180fa 0x124003814b0436 0xea003c00b033a)) (q (w 0x194007801500d6 0x3e00180350a3e 0x56001815b0015 0x5405880110d85) (w 0x19ac0568035001e 0x204024800d0d06 0x2a007c003000e 0x27c01880118296))))))))) (q (q (q (w 0x1214399828900ca 0x67c16b4015801a 0x4a403e80730066 0x2c03b85f10132) (w 0xb4024800d098e 0x2434f4017806a 0x4401a800b0116 0x20445c80450966)) (q (w 0x3c24287330512 0x174a00cc007001a 0x2c00481fb011a 0xd400b80190a9e) (w 0xa2425980150022 0x22e4399804507e2 0x1c00784850ea6 0x2e2004c081001a))) (q (w 0x3e0e48013038e 0x1428483e3003d 0x12cc3568129001e 0x1141f882890962) (w 0x2c00087530e66 0x121433386af0cf6 0x1c00680090d56 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h32 h44 h47 h52 h58 h59 h60 h63 h64 h78 h91 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2687931 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1215,(R u78 Z2362 78),Z3984⟩,⟨Z353,(R u85 Z1488 85),(R u101 (R u85 Z2746 85) 101),(R Z4086 u48 48)⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1750 100),(R u121 Z2940 121),(R (R Z670 u69 69) u79 79)⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),Z3519,(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R Z2485 u111 111),Z4006⟩,⟨Z459,(R u78 Z1538 78),Z2794,Z4118⟩,⟨(R u78 Z815 78),(R u100 Z1801 100),Z3105,(R u78 Z815 78)⟩,⟨Z1041,Z2057,Z3651,Z1041⟩⟩,⟨⟨(R u1 Z103 1),Z1337,Z2590,Z4028⟩,⟨(R u78 Z498 78),Z1634,(R Z2853 u127 127),(R Z4139 u48 48)⟩,⟨Z883,(R u100 Z1864 100),Z3199,Z883⟩,⟨(R u21 Z1080 21),Z2164,Z3866,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u91 Z1422 91),Z2677,(R Z4065 u32 32)⟩,⟨(R u91 Z548 91),Z1658,(R u57 Z2924 57),(R u91 Z548 91)⟩,⟨Z929,(R u101 Z1901 101),Z3318,Z929⟩,⟨(R u21 Z1142 21),(R u100 Z2258 100),Z3923,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1221,(R u78 Z2368 78),Z3991⟩,⟨Z400,Z1500,Z2766,Z4090⟩,⟨(R u78 Z710 78),(R u100 Z1754 100),(R u121 Z2944 121),(R u78 Z710 78)⟩,⟨Z1001,(R u100 Z2042 100),Z3545,Z1001⟩⟩,⟨⟨(R u65 Z64 65),Z1288,(R u57 Z2490 57),Z4010⟩,⟨Z473,(R u78 Z1542 78),Z2800,(R (R Z4124 u43 43) u48 48)⟩,⟨(R u78 Z819 78),Z1817,(R u121 Z3137 121),(R u78 Z819 78)⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3668,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1372 91),Z2594,(R Z4035 u32 32)⟩,⟨(R u78 Z502 78),Z1640,Z2863,Z4146⟩,⟨Z899,(R u100 Z1868 100),Z3208,Z899⟩,⟨(R u85 Z1103 85),Z2168,Z3901,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1428 91),(R u100 Z2685 100),(R (R Z4070 u32 32) u48 48)⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z565⟩,⟨Z934,(R u37 Z1910 37),Z3325,Z934⟩,⟨(R u85 Z1166 85),(R u100 Z2267 100),Z3929,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1226,Z2372,(R Z3997 u43 43)⟩,⟨Z405,(R (R Z1524 u14 14) u32 32),Z2771,Z4095⟩,⟨(R u78 Z720 78),Z1763,(R u121 Z2979 121),(R u78 Z720 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z2048 100),Z3632,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2560,(R Z4019 u32 32)⟩,⟨(R u78 Z486 78),(R u78 Z1546 78),Z2806,(R Z4128 u43 43)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1848 100),Z3158,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),Z3742,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1384 91),(R (R Z2620 u59 59) u179 179),(R Z4040 u43 43)⟩,⟨Z512,Z1649,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4152⟩,⟨Z920,(R u101 Z1889 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z920⟩,⟨(R u85 Z1110 85),(R Z2219 u111 111),(R Z3909 u48 48),(R u85 Z1110 85)⟩⟩,⟨⟨Z188,Z1447,Z2700,(R Z4074 u32 32)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u121 Z2932 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R u101 Z1934 101),Z3428,(R Z957 u27 27)⟩,⟨(R u85 Z1171 85),Z2329,Z3933,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),Z2473,Z4001⟩,⟨(R u65 Z443 65),(R u78 Z1532 78),Z2790,(R Z4114 u43 43)⟩,⟨(R u47 (R u15 Z743 15) 47),(R u100 Z1797 100),(R Z2998 u124 124),(R u47 (R u15 Z743 15) 47)⟩,⟨Z1036,Z2052,Z3642,Z1036⟩⟩,⟨⟨(R u1 Z90 1),Z1331,(R (R Z2566 u58 58) u178 178),(R Z4024 u43 43)⟩,⟨(R u78 Z492 78),(R u63 (R u15 Z1573 15) 63),Z2838,(R Z4134 u48 48)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1852 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3816,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z155,(R u91 Z1391 91),Z2645,Z4044⟩,⟨(R u91 Z541 91),Z1654,Z2909,Z4163⟩,⟨Z924,(R u101 Z1894 101),Z3310,Z924⟩,⟨(R u21 Z1130 21),Z2250,Z3916,(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z291 78),(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z4082⟩,⟨Z615,Z1732,(R u121 Z2936 121),Z615⟩,⟨(R u91 Z971 91),(R u101 Z1941 101),Z3500,(R u91 Z971 91)⟩,⟨Z1195,Z2356,Z3938,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1216,(R u78 Z2365 78),(R Z3987 u32 32)⟩,⟨Z370,(R u85 Z1490 85),Z2753,Z4087⟩,⟨(R u78 Z698 78),(R u100 Z1751 100),(R u121 Z2941 121),(R u78 Z698 78)⟩,⟨Z985,(R u101 Z2000 101),Z3521,Z985⟩⟩,⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1274 91) 121),(R Z2486 u111 111),Z4007⟩,⟨Z462,Z1539,Z2795,Z4119⟩,⟨(R u78 Z816 78),Z1808,(R u63 (R u57 Z3106 57) 63),(R u78 Z816 78)⟩,⟨(R u21 Z1044 21),Z2064,Z3661,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1338,Z2591,Z4029⟩,⟨Z499,Z1635,(R Z2856 u127 127),Z4141⟩,⟨Z894,(R u100 Z1865 100),Z3205,Z894⟩,⟨(R u21 Z1081 21),Z2165,Z3868,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u91 Z1423 91),(R u100 Z2679 100),(R Z4066 u32 32)⟩,⟨(R u91 Z554 91),Z1659,(R u57 Z2925 57),(R u91 Z554 91)⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),Z3319,Z930⟩,⟨(R u85 Z1156 85),(R u100 Z2260 100),(R Z3925 u32 32),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1222,Z2369,Z3992⟩,⟨Z401,Z1507,Z2767,Z4092⟩,⟨(R u78 Z712 78),Z1756,(R u121 Z2945 121),(R u78 Z712 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z2043 100),Z3546,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),Z1293,(R u121 Z2516 121),Z4013⟩,⟨Z474,(R u78 Z1543 78),Z2802,(R Z4125 u43 43)⟩,⟨Z822,(R u100 Z1845 100),(R u121 Z3138 121),Z822⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),Z3670,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1373 91),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4036⟩,⟨(R u78 Z503 78),Z1641,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4148⟩,⟨Z901,(R u100 Z1869 100),Z3209,Z901⟩,⟨(R u85 Z1106 85),Z2169,(R Z3903 u32 32),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1431,(R u100 Z2689 100),(R Z4071 u32 32)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z936,(R u37 Z1911 37),Z3326,Z936⟩,⟨(R u85 Z1167 85),(R u101 Z2310 101),(R Z3930 u43 43),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,(R u78 Z2373 78),(R Z3998 u43 43)⟩,⟨(R u1 Z421 1),Z1527,Z2776,Z4096⟩,⟨(R u78 Z723 78),Z1765,(R u121 Z2980 121),(R u78 Z723 78)⟩,⟨Z1022,(R u100 Z2049 100),Z3635,Z1022⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4020⟩,⟨Z488,Z1548,(R u63 Z2811 63),(R Z4129 u43 43)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1849 100),Z3168,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),Z2112,Z3746,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1388 91),Z2641,(R Z4041 u48 48)⟩,⟨(R u15 Z513 15),Z1650,Z2906,Z4155⟩,⟨Z921,(R u101 Z1890 101),Z3304,Z921⟩,⟨(R u85 Z1111 85),Z2220,Z3911,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),(R Z4075 u32 32)⟩,⟨Z612,(R u101 (R u65 Z1704 65) 101),(R u121 Z2933 121),Z612⟩,⟨(R Z962 u27 27),(R u101 Z1937 101),Z3488,(R Z962 u27 27)⟩,⟨Z1180,Z2346,Z3934,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),(R Z2482 u111 111),Z4002⟩,⟨(R u65 Z447 65),Z1533,Z2791,(R Z4115 u48 48)⟩,⟨Z777,(R u100 Z1798 100),(R u121 Z3039 121),Z777⟩,⟨Z1037,(R u100 Z2054 100),Z3644,Z1037⟩⟩,⟨⟨(R u1 Z91 1),Z1334,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4025 u48 48)⟩,⟨Z495,(R u91 Z1580 91),Z2839,(R Z4135 u48 48)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1853 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1076,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3817,Z1076⟩⟩,⟨⟨Z158,(R u91 Z1392 91),Z2646,Z4045⟩,⟨Z542,Z1655,Z2910,Z542⟩,⟨Z925,(R u101 Z1895 101),(R (R Z3311 u124 124) u127 127),Z925⟩,⟨(R u21 Z1131 21),(R u100 Z2251 100),Z3920,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),(R Z4083 u43 43)⟩,⟨Z616,(R Z1734 u36 36),(R u121 Z2937 121),Z616⟩,⟨Z972,Z1957,Z3501,Z972⟩,⟨Z1201,Z2358,Z3981,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1217,Z2366,(R Z3988 u32 32)⟩,⟨Z372,(R u85 Z1493 85),Z2764,Z4088⟩,⟨(R u78 Z700 78),(R u100 Z1752 100),(R u121 Z2942 121),(R u78 Z700 78)⟩,⟨Z989,Z2011,Z3524,Z989⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1277 91) 121),Z2487,Z4008⟩,⟨Z463,(R u78 Z1540 78),Z2796,Z4120⟩,⟨(R u78 Z817 78),Z1809,(R u57 Z3112 57),(R u78 Z817 78)⟩,⟨(R u21 Z1050 21),(R u57 Z2074 57),Z3665,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1339,Z2592,Z4030⟩,⟨Z500,Z1636,(R Z2858 u127 127),Z4143⟩,⟨Z897,(R u100 Z1866 100),Z3206,Z897⟩,⟨(R u21 Z1083 21),Z2166,Z3898,(R u21 Z1083 21)⟩⟩,⟨⟨Z181,(R u91 Z1425 91),Z2680,(R Z4068 u32 32)⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),(R u91 Z558 91)⟩,⟨Z932,(R u37 Z1906 37),Z3321,Z932⟩,⟨(R u85 Z1157 85),Z2262,Z3926,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1223,(R u78 Z2370 78),Z3995⟩,⟨Z403,Z1518,Z2768,Z4093⟩,⟨(R u78 Z718 78),Z1757,(R u121 Z2977 121),(R u78 Z718 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2045,Z3598,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2537,Z4014⟩,⟨Z475,Z1544,Z2803,(R Z4126 u43 43)⟩,⟨Z823,(R u100 Z1846 100),(R u121 Z3150 121),Z823⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3689,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1374 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4037⟩,⟨(R u78 Z504 78),Z1643,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4149⟩,⟨Z903,(R u100 Z1870 100),Z3210,Z903⟩,⟨(R u85 Z1108 85),(R Z2217 u111 111),Z3905,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1432,(R u100 Z2692 100),(R Z4072 u32 32)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u121 Z2930 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z943,(R u37 Z1913 37),Z3327,Z943⟩,⟨(R u85 Z1168 85),(R u101 Z2320 101),(R Z3931 u48 48),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1231,(R u78 Z2374 78),(R Z3999 u48 48)⟩,⟨(R u65 Z434 65),(R u78 Z1529 78),Z2777,Z4099⟩,⟨(R u47 (R u15 Z731 15) 47),(R (R (R Z1787 u36 36) u39 39) u43 43),(R u121 Z2981 121),(R u47 (R u15 Z731 15) 47)⟩,⟨Z1028,(R u100 Z2050 100),Z3639,Z1028⟩⟩,⟨⟨(R u65 Z71 65),Z1325,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4021⟩,⟨Z489,Z1553,(R u63 Z2815 63),(R Z4131 u43 43)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1850 100),Z3178,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1069 85),Z2117,Z3756,(R u85 Z1069 85)⟩⟩,⟨⟨Z141,(R u91 Z1389 91),Z2642,Z4042⟩,⟨(R u15 Z517 15),Z1652,Z2907,Z4158⟩,⟨Z922,(R u101 Z1891 101),Z3305,Z922⟩,⟨(R u85 Z1112 85),(R Z2221 u111 111),Z3913,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1452 21),(R u37 (R u21 Z2716 21) 37),(R Z4077 u32 32)⟩,⟨Z613,Z1712,(R u121 Z2934 121),Z613⟩,⟨(R u91 Z967 91),(R u101 Z1938 101),Z3491,(R u91 Z967 91)⟩,⟨Z1182,(R (R (R Z2351 u14 14) u45 45) u48 48),Z3935,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u91 Z1265 91) 121),(R Z2483 u111 111),Z4003⟩,⟨(R u65 Z450 65),(R u78 Z1536 78),Z2792,Z4116⟩,⟨(R u15 Z782 15),(R u100 Z1799 100),(R u121 (R u91 Z3040 91) 121),(R u15 Z782 15)⟩,⟨Z1039,(R u100 Z2055 100),Z3645,Z1039⟩⟩,⟨⟨(R u1 Z92 1),Z1335,Z2588,Z4026⟩,⟨(R u78 Z496 78),(R u91 Z1584 91),Z2842,(R Z4136 u48 48)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1858 100),(R (R Z3182 u64 64) u190 190),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1077 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3823,(R u21 Z1077 21)⟩⟩,⟨⟨Z175,(R u91 Z1393 91),Z2674,Z4046⟩,⟨(R u91 Z546 91),Z1656,Z2911,(R u91 Z546 91)⟩,⟨Z926,(R u101 Z1896 101),(R (R Z3312 u124 124) u127 127),Z926⟩,⟨(R u21 Z1133 21),(R u100 Z2254 100),Z3921,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u85 Z1482 85),(R u101 (R u85 Z2742 85) 101),(R Z4084 u43 43)⟩,⟨Z617,(R Z1735 u36 36),(R u121 Z2938 121),Z617⟩,⟨(R u91 Z979 91),(R u101 Z1985 101),Z3505,(R u91 Z979 91)⟩,⟨(R Z1203 u32 32),(R u78 Z2359 78),Z3982,(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1219,Z2367,Z3990⟩,⟨Z373,Z1496,Z2765,Z4089⟩,⟨(R u78 Z705 78),(R u100 Z1753 100),(R u121 Z2943 121),(R u78 Z705 78)⟩,⟨Z990,(R (R (R Z2033 u36 36) u39 39) u48 48),Z3525,Z990⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1280 121),Z2488,Z4009⟩,⟨Z469,Z1541,Z2797,Z4122⟩,⟨(R u78 Z818 78),Z1811,(R u63 (R u57 Z3118 57) 63),(R u78 Z818 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z3666,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1340,Z2593,Z4032⟩,⟨Z501,Z1637,Z2859,Z4144⟩,⟨Z898,(R u100 Z1867 100),Z3207,Z898⟩,⟨(R u21 Z1085 21),Z2167,Z3899,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z182 100),(R u91 Z1426 91),(R u100 Z2683 100),(R (R Z4069 u32 32) u43 43)⟩,⟨(R Z560 u79 79),(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),(R Z560 u79 79)⟩,⟨Z933,(R u37 Z1907 37),Z3322,Z933⟩,⟨(R u85 Z1158 85),(R u100 Z2264 100),Z3927,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1225,(R u78 Z2371 78),Z3996⟩,⟨Z404,(R (R Z1521 u14 14) u32 32),Z2770,Z4094⟩,⟨(R u78 Z719 78),Z1758,(R u121 Z2978 121),(R u78 Z719 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2046,Z3603,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2541,Z4017⟩,⟨Z479,(R u78 Z1545 78),Z2804,(R Z4127 u43 43)⟩,⟨Z830,(R u100 Z1847 100),(R Z3155 u127 127),Z830⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),Z3691,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1375 91),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4039⟩,⟨Z505,Z1647,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4150⟩,⟨Z906,(R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45),(R u63 (R u47 Z3231 47) 63),Z906⟩,⟨(R u85 Z1109 85),(R Z2218 u111 111),(R Z3908 u43 43),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1437,(R Z2695 u124 124),(R Z4073 u32 32)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u121 Z2931 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z946,(R u101 Z1932 101),Z3328,Z946⟩,⟨(R u85 Z1170 85),(R Z2325 u111 111),Z3932,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R u78 Z2375 78),(R Z4000 u48 48)⟩,⟨(R u65 Z441 65),Z1530,Z2778,Z4100⟩,⟨(R u47 (R u15 Z734 15) 47),(R u100 Z1796 100),(R u121 Z2982 121),(R u47 (R u15 Z734 15) 47)⟩,⟨Z1029,Z2051,Z3641,Z1029⟩⟩,⟨⟨Z87,Z1328,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4023⟩,⟨(R u78 Z491 78),(R u63 (R u15 Z1569 15) 63),(R u63 Z2824 63),(R Z4133 u48 48)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1851 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1073 85),Z2135,Z3810,(R u85 Z1073 85)⟩⟩,⟨⟨Z149,(R u91 Z1390 91),Z2644,Z4043⟩,⟨(R (R Z536 u27 27) u43 43),Z1653,Z2908,Z4159⟩,⟨Z923,(R u101 Z1892 101),Z3306,Z923⟩,⟨Z1128,(R Z2222 u111 111),Z3914,Z1128⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1456 21),(R u37 (R u21 Z2719 21) 37),Z4081⟩,⟨Z614,Z1729,(R u121 Z2935 121),Z614⟩,⟨(R u91 Z970 91),(R u101 Z1940 101),Z3495,(R u91 Z970 91)⟩,⟨Z1189,(R (R (R Z2353 u14 14) u45 45) u48 48),Z3936,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R Z2484 u111 111),Z4004⟩,⟨Z455,Z1537,Z2793,Z4117⟩,⟨(R u78 Z814 78),(R u100 Z1800 100),(R u121 (R u91 Z3041 91) 121),(R u78 Z814 78)⟩,⟨Z1040,(R u100 Z2056 100),Z3649,Z1040⟩⟩,⟨⟨(R u1 Z102 1),Z1336,Z2589,Z4027⟩,⟨(R u78 Z497 78),(R (R Z1603 u79 79) u127 127),Z2851,(R Z4137 u48 48)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1859 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1078 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3854,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z176 100),(R u91 Z1421 91),(R u100 Z2676 100),Z4048⟩,⟨Z547,Z1657,(R u57 Z2923 57),Z547⟩,⟨Z927,(R u101 Z1898 101),Z3317,Z927⟩,⟨(R u21 Z1140 21),Z2256,Z3922,(R u21 Z1140 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u85 Z1487 85),(R u101 (R u85 Z2745 85) 101),(R Z4085 u48 48)⟩,⟨(R u78 Z650 78),(R u100 Z1749 100),(R u121 Z2939 121),(R u78 Z650 78)⟩,⟨(R u91 Z980 91),(R u101 Z1987 101),Z3517,(R u91 Z980 91)⟩,⟨Z1213,Z2361,Z3983,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
