import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s2673120 : Store4 := (node (node (node (node (node (lf 155655) (lf 16040452263) (lf 6376087639) (lf 155655)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 7449927727) (lf 7674638256168252833928)) (node (lf 1270046982634954770) (lf 106115557105825) (lf 9445872510601273245884) (lf 1270046982634954770)) (node (lf 125906229436549) (lf 1513254010252525584) (lf 3178861) (lf 125906229436549))) (node (node (lf 13221798021) (lf 106114751766697) (lf 123710025212065) (lf 13221798021)) (node (lf 10182728842672787832836) (lf 68723839311901) (lf 140753327751344) (lf 10182728842672787832836)) (node (lf 10805764239) (lf 14430101703) (lf 3293443) (lf 10805764239)) (node (lf 127005875298439) (lf 5839151123) (lf 92369177608216) (lf 127005875298439))) (node (node (lf 22541666164741) (lf 12148170899) (lf 9003074083391570215076) (lf 22541666164741)) (node (lf 47832446984211) (lf 106115557073053) (lf 2056371) (lf 47832446984211)) (node (lf 53330676293657) (lf 181425459019852) (lf 3195179) (lf 53330676293657)) (node (lf 483373) (lf 9076798001593970114710) (lf 1376296) (lf 483373))) (node (node (lf 86321394720901) (lf 1499191) (lf 827433) (lf 86321394720901)) (node (lf 14429642887) (lf 11732417495893935570990) (lf 16980599003) (lf 14429642887)) (node (lf 123708011454617) (lf 6376005711) (lf 3260747) (lf 123708011454617)) (node (lf 12684992677) (lf 139103322218715) (lf 123158187999296) (lf 12684992677)))) (node (node (node (lf 9798992004) (lf 8781505959783715618958) (lf 123710025162959) (lf 9798992004)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 16040714415) (lf 12013707411)) (node (lf 14698127515) (lf 1153027620231151776) (lf 8188182590) (lf 14698127515)) (node (lf 30239724216359) (lf 123709085573265) (lf 3285391) (lf 30239724216359))) (node (node (lf 2617434119) (lf 11879686289) (lf 9445746397716005126304) (lf 2617434119)) (node (lf 86321931657349) (lf 68723570745373) (lf 679987) (lf 86321931657349)) (node (lf 999887088542466190) (lf 15503777927) (lf 3178773) (lf 999887088542466190)) (node (lf 1384489) (lf 14698569875) (lf 126454038577176) (lf 1384489))) (node (node (lf 92919001325703) (lf 33538661720085) (lf 7449927719) (lf 92919001325703)) (node (lf 100615582834835) (lf 139100905971885) (lf 16980549861) (lf 100615582834835)) (node (lf 12953329821) (lf 14631420108) (lf 3326251) (lf 12953329821)) (node (lf 1532079) (lf 4501428942933745877018) (lf 100067638165556) (lf 1532079))) (node (node (lf 112711552966797) (lf 34088551759894) (lf 1639370194458083372) (lf 112711552966797)) (node (lf 18143619768341) (lf 12953575607) (lf 68727664902236) (lf 18143619768341)) (node (lf 55528894308389) (lf 5302181903) (lf 3293521) (lf 55528894308389)) (node (lf 1433647) (lf 123709890863261) (lf 1835104) (lf 1433647)))) (node (node (node (lf 1409392645) (lf 35737416605737) (lf 14967038159) (lf 1409392645)) (node (lf 1220629) (lf 68723839311931) (lf 16040730801) (lf 1220629)) (node (lf 14698373275) (lf 15369609413) (lf 17249050817) (lf 14698373275)) (node (lf 10847144907794660253702) (lf 15101206733) (lf 3219847) (lf 10847144907794660253702))) (node (node (lf 11208351879) (lf 1466419) (lf 6913040483) (lf 11208351879)) (node (lf 702645114753925252) (lf 106115557187741) (lf 2007267) (lf 702645114753925252)) (node (lf 18143888220177) (lf 13356277897) (lf 3293467) (lf 18143888220177)) (node (lf 2751766537) (lf 47834259308566) (lf 1277980) (lf 2751766537))) (node (node (lf 9731907717) (lf 32988905898004) (lf 1108016365720846534) (lf 9731907717)) (node (lf 14429659287) (lf 1564735) (lf 16577781943) (lf 14429659287)) (node (lf 15100813465) (lf 14027432133) (lf 3309887) (lf 15100813465)) (node (lf 4094042157) (lf 9224371956933029675162) (lf 105565330604086) (lf 4094042157))) (node (node (lf 9731956871) (lf 1107989974220161174) (lf 16980484301) (lf 9731956871)) (node (lf 17593863946248) (lf 1581121) (lf 68726725247036) (lf 17593863946248)) (node (lf 99517413531813) (lf 16040730831) (lf 3342675) (lf 99517413531813)) (node (lf 4228243495) (lf 1135028616763637916) (lf 123159664394326) (lf 4228243495)))) (node (node (node (lf 13221568645) (lf 106114751783081) (lf 53332622934048) (lf 13221568645)) (node (lf 15944596496389) (lf 35738221977629) (lf 140753462198448) (lf 15944596496389)) (node (lf 6936696433977169445004) (lf 1630279) (lf 3187075) (lf 6936696433977169445004)) (node (lf 100616656707719) (lf 15101206673) (lf 100065222246416) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 1099008066820260036) (lf 7305658333200028598407)) (node (lf 47830433718291) (lf 139100906021021) (lf 2023651) (lf 47830433718291)) (node (lf 53328528777233) (lf 13289160840) (lf 3211559) (lf 53328528777233)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 126454307012636) (lf 792726454291169416))) (node (node (lf 92919001391241) (lf 1098981675319574676) (lf 1108016365720617126) (lf 92919001391241)) (node (lf 12282159251) (lf 4362592311) (lf 8389615707) (lf 12282159251)) (node (lf 106113677893785) (lf 15906480269) (lf 3342663) (lf 106113677893785)) (node (lf 7315365933) (lf 68725987057741) (lf 125356540198966) (lf 7315365933))) (node (node (lf 2951623176328392572936) (lf 4228358203) (lf 139104127590573) (lf 2951623176328392572936)) (node (lf 87971199107220) (lf 35738154827808) (lf 9445872513900345131196) (lf 87971199107220)) (node (lf 125906229469349) (lf 16040714383) (lf 3342685) (lf 125906229469349)) (node (lf 12819243183) (lf 6510338139) (lf 126458870415456) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 12819226767) (lf 6376054863) (lf 141838207991812)) (node (lf 1543675923) (lf 12685107379) (lf 1648378493358686254) (lf 1543675923)) (node (lf 1270064574820999186) (lf 141300197728433) (lf 8255168575) (lf 1270064574820999186)) (node (lf 810742502202318980) (lf 15101206735) (lf 3309933) (lf 810742502202318980))) (node (node (lf 1543577607) (lf 11879686313) (lf 1153045214564942032) (lf 1543577607)) (node (lf 86321931657363) (lf 33538661785629) (lf 1007699) (lf 86321931657363)) (node (lf 10403111055) (lf 15503843527) (lf 3326211) (lf 10403111055)) (node (lf 819750800968704134) (lf 1522266157846519826) (lf 100065759117336) (lf 819750800968704134))) (node (node (lf 22541666230281) (lf 12550856883) (lf 1099008066820014244) (lf 22541666230281)) (node (lf 47832446984199) (lf 139101174472877) (lf 1859795) (lf 47832446984199)) (node (lf 53330676293649) (lf 1695949) (lf 3244331) (lf 53330676293649)) (node (lf 163831125229612) (lf 1794139) (lf 117659019165736) (lf 163831125229612))) (node (node (lf 95118293082253) (lf 34088551858214) (lf 197918938923048) (lf 95118293082253)) (node (lf 14429905047) (lf 106115691405495) (lf 16980598971) (lf 14429905047)) (node (lf 1351717) (lf 7449747535) (lf 3293515) (lf 1351717)) (node (lf 11611185293) (lf 123709890977949) (lf 125357211287616) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 1450033) (lf 15101321431) (lf 1089541)) (node (lf 14161191059) (lf 1548349) (lf 131407076245678) (lf 14161191059)) (node (lf 120407060603027) (lf 9445602264933595480224) (lf 8188051518) (lf 120407060603027)) (node (lf 30239321546759) (lf 14027448465) (lf 3342703) (lf 30239321546759))) (node (node (lf 4765048839) (lf 12953460905) (lf 1153045214564843680) (lf 4765048839)) (node (lf 99516339658901) (lf 95509714830349899919622172) (lf 67076786634802) (lf 99516339658901)) (node (lf 999903581619568790) (lf 127008023109831) (lf 3293461) (lf 999903581619568790)) (node (lf 26940786663461) (lf 1761367) (lf 92369446043676) (lf 26940786663461))) (node (node (lf 10268778631) (lf 32988906012708) (lf 6912794663) (lf 10268778631)) (node (lf 118207768879251) (lf 139100905971869) (lf 16980549813) (lf 118207768879251)) (node (lf 15100813469) (lf 6241787981) (lf 3178801) (lf 15100813469)) (node (lf 12483674284) (lf 14967087323) (lf 105565196386356) (lf 12483674284))) (node (node (lf 918828891648401540) (lf 135802505322663) (lf 16980484325) (lf 918828891648401540)) (node (lf 13745439023113) (lf 12953575599) (lf 68727664902204) (lf 13745439023113)) (node (lf 55528894341157) (lf 7449862223) (lf 3162451) (lf 55528894341157)) (node (lf 3288719399) (lf 139103322218653) (lf 1867876) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 35737416605713) (lf 1843297) (lf 2483200005)) (node (lf 15944596496403) (lf 33539064504349) (lf 17248919729) (lf 15944596496403)) (node (lf 1286173) (lf 13758931077) (lf 141304224555201) (lf 1286173)) (node (lf 100617059377319) (lf 123709085556881) (lf 85771570872336) (lf 100617059377319))) (node (node (lf 11208417415) (lf 3691421747) (lf 194620404039779) (lf 11208417415)) (node (lf 810733704834072708) (lf 139101174472891) (lf 2007251) (lf 810733704834072708)) (node (lf 35736342732825) (lf 13960265924) (lf 3178789) (lf 35736342732825)) (node (lf 216195324652584968) (lf 51682885550102) (lf 117658213859356) (lf 216195324652584968))) (node (node (lf 92919001325701) (lf 103915996881045) (lf 1108016365720846502) (lf 92919001325701)) (node (lf 100615582834823) (lf 35738356244535) (lf 16577650871) (lf 100615582834823)) (node (lf 12953329809) (lf 14832738501) (lf 3326271) (lf 12953329809)) (node (lf 7315267629) (lf 1810525) (lf 1490998) (lf 7315267629))) (node (node (lf 11745239183) (lf 1107986125593821334) (lf 16980484269) (lf 11745239183)) (node (lf 17593863929864) (lf 35738289143856) (lf 141304224522429) (lf 17593863929864)) (node (lf 95119098552453) (lf 14966972615) (lf 3178845) (lf 95119098552453)) (node (lf 7449468967) (lf 1135030266232406172) (lf 125358687682646) (lf 7449468967)))) (node (node (node (lf 11074117765) (lf 11879702697) (lf 53332622835744) (lf 11074117765)) (node (lf 29139004497941) (lf 68723839311925) (lf 130857723101360) (lf 29139004497941)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 3195139) (lf 8117414157133615939732)) (node (lf 127005875314855) (lf 1712273) (lf 1179664) (lf 127005875314855))) (node (node (lf 1122313) (lf 3691405331) (lf 1099008066820260004) (lf 1122313)) (node (lf 30238247673863) (lf 106115557138605) (lf 2023635) (lf 30238247673863)) (node (lf 53330676293661) (lf 13960265864) (lf 3227943) (lf 53330676293661)) (node (lf 92919873962120) (lf 1108007568553951382) (lf 138548935098396) (lf 92919873962120))) (node (node (lf 10268844169) (lf 1098977826827436180) (lf 9076870067985174806694) (lf 10268844169)) (node (lf 14429642899) (lf 4362592303) (lf 8389615675) (lf 14429642899)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 3162443) (lf 123705863938201)) (node (lf 11879686309) (lf 68725987057693) (lf 126456051843126) (lf 11879686309))) (node (node (lf 7674566190327676371080) (lf 4094124083) (lf 1135037413527748780) (lf 7674566190327676371080)) (node (lf 84122707067016) (lf 106115691421873) (lf 9445872513900345000124) (lf 84122707067016)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 3318163) (lf 125905424130181)) (node (lf 16040468655) (lf 53332690001999) (lf 126459138850916) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 123710025195735) (lf 1106053)) (node (lf 5570224147) (lf 16845873339) (lf 16040911055) (lf 5570224147)) (node (lf 10537361555) (lf 869299194305052832) (lf 7449862207) (lf 10537361555)) (node (lf 1026915284316102788) (lf 1712335) (lf 3211631) (lf 1026915284316102788))) (node (node (lf 2617319431) (lf 106114751766673) (lf 1013431976714698912) (lf 2617319431)) (node (lf 99516071190675) (lf 68723570810925) (lf 1007667) (lf 99516071190675)) (node (lf 14966513807) (lf 15503909063) (lf 3350935) (lf 14966513807)) (node (lf 1035923583082487942) (lf 14698602707) (lf 1245208) (lf 1035923583082487942))) (node (node (lf 84122371432583) (lf 12282388627) (lf 1892455) (lf 84122371432583)) (node (lf 10256632912558071889926) (lf 139101174472861) (lf 1859763) (lf 10256632912558071889926)) (node (lf 10805813401) (lf 1794253) (lf 3260715) (lf 10805813401)) (node (lf 1433773) (lf 6376104027) (lf 125355600674856) (lf 1433773))) (node (node (lf 112710479126669) (lf 34088551858198) (lf 1941613) (lf 112710479126669)) (node (lf 118209782145159) (lf 12953575611) (lf 16846119099) (lf 118209782145159)) (node (lf 29140078370853) (lf 6375989319) (lf 3342667) (lf 29140078370853)) (node (lf 15906218149) (lf 139103053766813) (lf 126456722931776) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 35737416622121) (lf 15101321423) (lf 1409359877)) (node (lf 14161207443) (lf 35738222026805) (lf 17248936173) (lf 14161207443)) (node (lf 12550627475) (lf 1153027620231053472) (lf 7382745150) (lf 12550627475)) (node (lf 56628540203047) (lf 15101206733) (lf 3252619) (lf 56628540203047))) (node (node (lf 10134560903) (lf 11879653521) (lf 1153045214430625952) (lf 10134560903)) (node (lf 99516071190661) (lf 95509714816837451367415836) (lf 2023669) (lf 99516071190661)) (node (lf 999903581619536014) (lf 127008023044231) (lf 3211543) (lf 999903581619536014)) (node (lf 22542605918217) (lf 51682885648454) (lf 100066027552796) (lf 22542605918217))) (node (node (lf 11342520455) (lf 32988906012692) (lf 56631493189671) (lf 11342520455)) (node (lf 10268893319) (lf 139100905906333) (lf 16443547829) (lf 10268893319)) (node (lf 10805780625) (lf 7315529805) (lf 3277117) (lf 10805780625)) (node (lf 1417261) (lf 16846135515) (lf 1474612) (lf 1417261))) (node (node (lf 918828892453707908) (lf 855784546461073558) (lf 15906676941) (lf 918828892453707908)) (node (lf 17593863946260) (lf 12819325111) (lf 68727664771132) (lf 17593863946260)) (node (lf 55528894275589) (lf 7449731087) (lf 3227987) (lf 55528894275589)) (node (lf 4228259887) (lf 139103053652125) (lf 1884262) (lf 4228259887)))) (node (node (node (lf 10000343173) (lf 35737416572945) (lf 53332690051105) (lf 10000343173)) (node (lf 29138736029715) (lf 68723570860085) (lf 17248690353) (lf 29138736029715)) (node (lf 33537319477269) (lf 15369543813) (lf 17248821441) (lf 33537319477269)) (node (lf 96218610196615) (lf 14027432081) (lf 92368640737296) (lf 96218610196615))) (node (node (lf 13355901063) (lf 3959857203) (lf 15504023779) (lf 13355901063)) (node (lf 1237015) (lf 103916399665309) (lf 2007219) (lf 1237015)) (node (lf 53328528777241) (lf 114362498449544) (lf 3227941) (lf 53328528777241)) (node (lf 792726454291169416) (lf 122609976533143) (lf 123155772080156) (lf 792726454291169416))) (node (node (lf 10268778629) (lf 846776247694688404) (lf 1071983720075411622) (lf 10268778629)) (node (lf 118207768879239) (lf 4362592315) (lf 2056315) (lf 118207768879239)) (node (lf 15100813457) (lf 15906480325) (lf 3350935) (lf 15100813457)) (node (lf 4094009381) (lf 68725987057755) (lf 117659958689846) (lf 4094009381))) (node (node (lf 13892722831) (lf 1107989974220062870) (lf 15906480301) (lf 13892722831)) (node (lf 720660063086346376) (lf 35738289143840) (lf 139104127525053) (lf 720660063086346376)) (node (lf 125905692598437) (lf 16040714439) (lf 3277149) (lf 125905692598437)) (node (lf 7449600047) (lf 1826911) (lf 126458199326806) (lf 7449600047)))) (node (node (node (lf 11074183301) (lf 12953460911) (lf 53332488618016) (lf 11074183301)) (node (lf 29138736029701) (lf 35738221912093) (lf 1153052362329948336) (lf 29138736029701)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 3227907) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 15101206673) (lf 123154966773776) (lf 127004935774343))) (node (node (lf 22541666164743) (lf 12282405043) (lf 1062975421309026468) (lf 22541666164743)) (node (lf 47830433718279) (lf 106115557138589) (lf 2023603) (lf 47830433718279)) (node (lf 35736342700049) (lf 13960249480) (lf 3309863) (lf 35736342700049)) (node (lf 96768366002312) (lf 1108003719927611542) (lf 98967321215016) (lf 96768366002312))) (node (node (lf 11342585993) (lf 9002857884217955877012) (lf 843877) (lf 11342585993)) (node (lf 118209782145171) (lf 4228341815) (lf 1007707) (lf 118209782145171)) (node (lf 123705863938193) (lf 1695823) (lf 3195211) (lf 123705863938193)) (node (lf 12685025453) (lf 12839366271999406604316) (lf 1572928) (lf 12685025453))) (node (node (lf 7674638256168252850316) (lf 8254890043) (lf 1957999) (lf 7674638256168252850316)) (node (lf 87971199107208) (lf 106115691421857) (lf 9445872513899808129212) (lf 87971199107208)) (node (lf 99517413499013) (lf 1712209) (lf 3342691) (lf 99517413499013)) (node (lf 12819226791) (lf 6510338135) (lf 138553901154406) (lf 12819226791))))) (node (node (node (node (lf 1204359) (lf 16040452239) (lf 15101321435) (lf 1204359)) (node (lf 10134659219) (lf 16845889723) (lf 16040911023) (lf 10134659219)) (node (lf 12550643867) (lf 1153027620231151792) (lf 8188182622) (lf 12550643867)) (node (lf 1368103) (lf 15101206735) (lf 3244399) (lf 1368103))) (node (node (lf 4764803079) (lf 12953460909) (lf 1153045214564941984) (lf 4764803079)) (node (lf 99516339626131) (lf 68723570810909) (lf 811091) (lf 99516339626131)) (node (lf 855771900466610318) (lf 14430036103) (lf 3244303) (lf 855771900466610318)) (node (lf 1035927981531652230) (lf 14430134419) (lf 125354526933016) (lf 1035927981531652230))) (node (node (lf 9731907719) (lf 1482805) (lf 7449927751) (lf 9731907719)) (node (lf 10268893331) (lf 103915996946589) (lf 9224480056518695862450) (lf 10268893331)) (node (lf 10805813393) (lf 1794255) (lf 3309867) (lf 10805813393)) (node (lf 1532077) (lf 6376087635) (lf 126455112319016) (lf 1532077))) (node (node (lf 112710479093893) (lf 30239925518358) (lf 68726792429645) (lf 112710479093893)) (node (lf 1253401) (lf 106115691372719) (lf 2072701) (lf 1253401)) (node (lf 29139809902597) (lf 7449731143) (lf 3178833) (lf 29139809902597)) (node (lf 15906349229) (lf 139103322218701) (lf 1753174) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 35737416622097) (lf 14967070935) (lf 2483101701)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 17248936113) (lf 7748434236364146507923)) (node (lf 14698111123) (lf 1153027620096835744) (lf 17249050849) (lf 14698111123)) (node (lf 56628540137479) (lf 1712333) (lf 3187075) (lf 56628540137479))) (node (node (lf 11208302727) (lf 12953460881) (lf 1859683) (lf 11208302727)) (node (lf 99516339626117) (lf 106115557187765) (lf 2056437) (lf 99516339626117)) (node (lf 1318945) (lf 1035945575865442438) (lf 3244315) (lf 1318945)) (node (lf 26940786647049) (lf 51682885648406) (lf 105563585773596) (lf 26940786647049))) (node (node (lf 84122371432581) (lf 29140413874196) (lf 61029808136231) (lf 84122371432581)) (node (lf 12282175639) (lf 9298010295745849426076) (lf 16577781975) (lf 12282175639)) (node (lf 12953329817) (lf 7315628109) (lf 3211583) (lf 12953329817)) (node (lf 3288703013) (lf 14967070875) (lf 123157382692916) (lf 3288703013))) (node (node (lf 1216014783430647814) (lf 1107989974220161190) (lf 15906676909) (lf 1216014783430647814)) (node (lf 13745371906056) (lf 12819292335) (lf 563017030879117372) (lf 13745371906056)) (node (lf 10773348923201055662084) (lf 4058707078566841466894) (lf 3277139) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 1135030266232520860) (lf 2064508) (lf 7449485359)))) (node (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 53332622934096) (lf 11074084997)) (node (lf 29139004465171) (lf 35738221977645) (lf 140753462198480) (lf 29139004465171)) (node (lf 86322065875085) (lf 125358017388676) (lf 3162371) (lf 86322065875085)) (node (lf 127005338443943) (lf 1843409) (lf 98965710602256) (lf 127005338443943))) (node (node (lf 13356032135) (lf 3557187603) (lf 1876069) (lf 13356032135)) (node (lf 30238247673875) (lf 139100906021045) (lf 2056439) (lf 30238247673875)) (node (lf 35736342732817) (lf 114362498449544) (lf 3309861) (lf 35736342732817)) (node (lf 96768366002340) (lf 1108007568553951430) (lf 125354795368476) (lf 96768366002340))) (node (node (lf 11342520453) (lf 1098981675319574692) (lf 1108012517094375590) (lf 11342520453)) (node (lf 118209782161559) (lf 35738356211759) (lf 1024123) (lf 118209782161559)) (node (lf 15101075617) (lf 15906611405) (lf 3227975) (lf 15101075617)) (node (lf 7315234853) (lf 53332555816989) (lf 123157516910646) (lf 7315234853))) (node (node (lf 927837190414786694) (lf 9076653868811560468630) (lf 139104127590605) (lf 927837190414786694)) (node (lf 720660063086346376) (lf 35738289045536) (lf 9445872513900345131228) (lf 720660063086346376)) (node (lf 99517145063557) (lf 16040845519) (lf 3293533) (lf 99517145063557)) (node (lf 11879702695) (lf 53332690034775) (lf 138552827412566) (lf 11879702695)))) (node (node (node (lf 13221666949) (lf 11879702673) (lf 141302345490653) (lf 13221666949)) (node (lf 29139004465157) (lf 68723839311917) (lf 140753461969072) (lf 29139004465157)) (node (lf 10805797015) (lf 1468229558850871302) (lf 3252619) (lf 10805797015)) (node (lf 127005875364007) (lf 6107619411) (lf 126453501706256) (lf 127005875364007))) (node (node (lf 13745036271621) (lf 12550840499) (lf 1099004218327990436) (lf 13745036271621)) (node (lf 47832447000599) (lf 139101174472885) (lf 2056419) (lf 47832447000599)) (node (lf 53328528744465) (lf 745551) (lf 3162411) (lf 53328528744465)) (node (lf 96768365985928) (lf 1108007568553853078) (lf 100066832859176) (lf 96768365985928))) (node (node (lf 11342651529) (lf 1098981675319459988) (lf 843817) (lf 11342651529)) (node (lf 12282159239) (lf 4228309039) (lf 1007675) (lf 12282159239)) (node (lf 123708011454621) (lf 5436465223) (lf 3244363) (lf 123708011454621)) (node (lf 15906250925) (lf 12839492372788972978204) (lf 117660629778496) (lf 15906250925))) (node (node (lf 7674638256168252850312) (lf 4501284810151336230938) (lf 7449927759) (lf 7674638256168252850312)) (node (lf 87971199090824) (lf 106115691323553) (lf 9335178535360133824700) (lf 87971199090824)) (node (lf 125906229502117) (lf 53331750395921) (lf 3228009) (lf 125906229502117)) (node (lf 11745419407) (lf 6510338127) (lf 11745419407) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9b613684bd04e9 0x95612a84b504bd 0x9d6057817d058e 0x142a2ffc23d04e1) (w 0x128c285460189ae 0x140425784fc8c07 0x140615e825889fb 0x10f621e84b10885)) (q (w 0x70c16f818904c5 0x147c299854302de 0xc28b851d0a32 0x81e10380768887) (w 0x14ce25e84c508a5 0xeba302c4a504c9 0x8cc13246078952 0x41405381188c13))) (q (q (w 0x31c06680088c17 0xee425d83be8c1b 0xefe20483210773 0x17aa307c09b0499) (w 0x3f2308c5ef08d6 0xbac0e5461382a2 0x53c07e42e585ca 0x15762c8855c8c2b)) (q (w 0x10e230bc3970845 0xc941de461988d6 0x186e26b8506877b 0xeb430ec4a30a0d) (w 0x188626b85088c3f 0x142a311c3270771 0x189e26b862585b2 0x312314c3970675)))) (q (q (q (w 0x12f412c40c58a5a 0x18ae11081ca8a5b 0xbda316c233049d 0xe5c216462f85b2) (w 0x18ce23584fc8c63 0x158a31ac4cb0b99 0x70c1a085470af6 0xda41b6861e8c6f)) (q (w 0xdb6115830686d3 0x152230fc3270011 0x17322a4c1c30a4a 0x18ee2d886398156) (w 0xd4619c83510675 0x13f231ec1db0395 0x19061f6863f88e2 0x9b2321c2450011))) (q (q (w 0x5c40df46458326 0x8ac0df46478442 0x192e20583b88c93 0x125a326c4dd0a15) (w 0x193e287839708d6 0x70a328c4a50a15 0x190c13945478a8e 0x190e0cd84d10652)) (q (w 0xdcc1e583530691 0x13da216c42b085a 0x11f42864653896a 0x195e30183ae8cab) (w 0x6f232cc4d304e5 0xb6417a465b8456 0x197e119824c8cbb 0x131a330c3db09d9))))) (q (q (q (q (w 0x16c07b43cd879a 0x199626b84ec8cc7 0x131a333c4d709d5 0xff41d6466989ca) (w 0xd042ae85848cd7 0x19b616d855d8906 0xc2a1858d0a39 0xadc16481ca8cdf)) (q (w 0x19ce119824a8ce3 0x19d608483e507a1 0x98a33bc4770871 0xb340e546798466) (w 0x149429142b98572 0xbb40f081ca8a47 0x8f42ff825b04b2 0x19ee12181ca8a4b))) (q (q (w 0x19e233ec4d709d1 0xb8c184467f85b2 0xc3416082e48d03 0xa341c149061e) (w 0xc1a28ec51f0a3a 0x4aa28fc1fd03ee 0x10c0784685820e 0x19a61d286688d0f)) (q (w 0x67c344c67b04e1 0x1a3611e82568d17 0x70a0cbc1970395 0x150c0e1466f8cde) (w 0x157e2af83408a87 0x72a347c2af0395 0x962348c2c7056a 0x1294312469383c2)))) (q (q (q (w 0x146428b80028c4b 0x146617483048a2f 0xeca34ac1350831 0x90c1444697816a) (w 0x1a6e11982668d33 0x3ca34ec3fd0831 0x1294276469f813a 0x170e1fe85c28d43)) (q (w 0x13ba351c105011d 0x7fc03b44ef89ae 0x1a9e10a82f88d4b 0x1a3a354c4a30759) (w 0x102c212468f8576 0x13040ed82568d57 0x1fa0efc1df09f2 0x10141db46ad80e6))) (q (q (w 0xb040e546af874a 0x61412b42b18562 0x9ca160c1c7047e 0x18da01ac035006e) (w 0xac2358c47f0902 0x1ace186830f05ce 0x8740e582b10d01 0xb92340c6b3044e)) (q (w 0x1ace184830f044e 0x116a35ac40b0855 0x5407c46b78632 0x89417246b981fa) (w 0x72a112c309061e 0xc3c17182e7044e 0x67c13746bb8612 0x41e08382888d7b)))))) (q (q (q (q (q (w 0xa2600a801704a9 0x18f235fc46b09f1 0x97c11f863d83f2 0x1ab212fc30f04b2) (w 0x131412b43038606 0x1b0e21d86c18962 0x1b1625884c504b5 0xa363c397093d)) (q (w 0x133c22b45238a46 0x87434746c9886a 0x1b3601782728d97 0x1a3a367c1a104e5) (w 0x1b46187830d05ce 0x9ba369c07100fd 0x7f413942018402 0x72c0fec23d0bfe))) (q (q (w 0x17fa36ac4b709c6 0x1a4c12d46d789a2 0x1b661ce80808d27 0xc32292c1fd0a49) (w 0x10e236dc15705ca 0x72a36ec46d0622 0xb3a36fc2c30566 0x1142370c1c50392)) (q (w 0xca431446e3886a 0x1b4436586ba8dcb 0xaec113830e8da3 0x13dc25f84408dcf) (w 0xafc12f83088883 0x6c0f1818484bf 0x81e1bc820683c7 0x14021bcc0310d49)))) (q (q (q (w 0x132422045018156 0x77e16481de8883 0x892345c4d10d15 0x100c1b4422582a6) (w 0x1486290800286d3 0x70a001c51b0005 0x15040e1451b8a7e 0x70e2a281c28a7f)) (q (w 0xd022a0c55b0681 0x158c1a045458ac2 0xd062b283408ab7 0xe8a2b0c56d0745) (w 0x15c41d145638ade 0xe8e2b583a28acb 0x146a219c57d0865 0x163c2a0451b8b1e))) (q (q (w 0xe8e2c783a28a83 0x14fa001c5910005 0x163429a453f8b22 0x14ee2c6853a8a6b) (w 0x15fa2abc58d0aad 0x16342b0456b8b1a 0x70e2c481c28ac3 0x14aa2a2c5890a89)) (q (w 0x15ec298452b8af6 0x15a62bd85688a63 0x14822b6c57b0aed 0x15ec2ad45218af6) (w 0x154e2aa85528ab7 0x9b20efc4cb03bd 0x32400445558d16 0x12c37240c981a6))))) (q (q (q (q (w 0x8dc11a866e8adf 0x94412681670ae3 0xe5c18a833c8aef 0x15f626884568af7) (w 0xe4424b457f8336 0xe1c211458988da 0x1636173830c8847 0x14222c7c4b509f5)) (q (w 0x7412b459188fa 0xb06160823f0d17 0xc240ef81f90396 0x47212fc25f061e) (w 0x97a0f1c25503c6 0x61212fc2bf0996 0x95c12c801d03ca 0x1a9627e84fb0982))) (q (q (w 0xb0611f82c104b1 0x1932372c0b70a39 0x29c004464d87f2 0x103c1d286748dd3) (w 0x36c047467589c2 0x29c0828241074e 0x41611d8264814f 0xba4138423b816e)) (q (w 0x1bae269823d01c6 0x992376c3f90831 0x138c27d46ef8952 0x15360e1854c8de3) (w 0xf5c37642ad855a 0x24e049852087af 0x99a376c4a504c5 0x14404046f38316)))) (q (q (q (w 0x11c369405180c2 0x1b9605d86e48da7 0x12aa311c0e10c45 0x10441dc46f58472) (w 0x1be626d84ec8def 0x1bee0f681ef0a11 0x1bb60f681eb0dda 0x159e1c085410acd)) (q (w 0x1bf62678325076d 0x9a237fc23d04b1 0x13c20f5c1ed03d6 0xa4437c470183a2) (w 0x132c15f86fe8e07 0x132c15f868c8e0b 0x1c2623982e48e0f 0xb54385c4df0a15))) (q (q (w 0x1c3e19284508e1b 0xffc20d83630a0d 0x1c4e16a82f48e23 0x1c0238ac0210011) (w 0xb6c17b470183a6 0x1c660d682668e2f 0x142a38dc4d30bfd 0x38c13b471d85a2)) (q (w 0x1c861ff850a8e3f 0x11a2391c4df0a11 0x120a392c55b0b06 0x11842f547278b16) (w 0x1c4e14887128e53 0x1cae10682110a8d 0x1cb6243819f08a5 0x1992397c2e9060d))))))) (q (q (q (q (q (q (w 0x189413247318516 0x1cce192833a8c4b 0x13e239ac2850581 0xfe42af473789c6) (w 0xdfc20e473987fe 0x1cf61ed84188e77 0x1cfe113821d0395 0x1d061e084c308ad)) (q (w 0xcf23a1c3210691 0xc5c19c47458626 0xb64312474786a2 0xcec00c83328c4b) (w 0xc5e18b83328033 0xee2345c68b04b1 0x223a4c32701ca 0x1cc03e474b874e))) (q (q (w 0xbbc35e407d843e 0x1d3601d81b88d7b 0xb5c3a7c18d04c5 0x1b940c782668ea3) (w 0x63e2a385430a42 0x13aa3a9c21305f1 0xd141f747558536 0x160423443ef87e6)) (q (w 0x10341c1842a87e7 0x4a410180768eaf 0x1de1a384070256 0x4a602a80ad01fd) (w 0x13da101c50f09ed 0x1cfc2c6475988d6 0x1aee35d82b30dbe 0x1aea367c4d10d9d)))) (q (q (q (w 0x12c00446bb8a22 0x33606680fc8eb7 0x3fa022c045029a 0x69207fc0f9005a) (w 0x10ea3aec1ff09a2 0x10ea3afc46f02fe 0x8141004761886a 0x69601981a48403)) (q (w 0x170a102c36906dd 0xe5c25043698dd6 0xa7c38082f886df 0x1c061cb842a8b87) (w 0x9923b1c0bf0761 0x4d420e476585b2 0x4d404d80ec8ecf 0x1dae0a080ec8ed3))) (q (q (w 0x1db614c813b0cb9 0xeea3b7c39d0851 0xc8c2284771816a 0x1dd60bc82548ee7) (w 0x1c3a13ec27d0de9 0x1c3e21a86f5899e 0x3ea3bbc2c509f9 0x133c1de477980be)) (q (w 0xc5e00c8316877b 0x1dee1b7839708e2 0x198a3bec1410831 0xc941a8414d829a) (w 0x1e060af84288eff 0x189a3c1c46b0875 0xb94182462787fa 0x1e1e19383508f0b))))) (q (q (q (q (w 0x1d623c4c4110c45 0x4cc17a47598992 0x188a3c6c2a10f17 0x12c066478f8816) (w 0x1e461c68424819b 0x1cda3c9c04301e5 0x1542bd473788d6 0x1e5e20684248f2b)) (q (w 0xbca35fc4c90d7d 0xc9422c479985b2 0x52c212479b899e 0x8cc3b2479d87d2) (w 0x92a3cfc0bf0ecb 0xe9c1de47a18536 0xe5403280808f47 0x12841b88498872b))) (q (q (w 0x1e9e119860e8f4b 0xeea3d4c4350871 0xcf23d5c3a5081e 0xe941dd47ad871e) (w 0x1ec61cb833c8f5f 0x34e069804b01f9 0x18ca30cc4c90c31 0x66c13947b38a1e)) (q (w 0x1ede118824c8f6b 0x96a3dcc3f50849 0x96a3ddc23d099a 0x1ef62668179014a) (w 0x23e1d4810b011d 0x99a085c29b05e9 0x2b400447bf8c0e 0xcb43a547c1814a)))) (q (q (q (w 0xcb626783b90776 0x1d2e05180a90011 0x1f0e0bc823f04ad 0x1262315c2190c55) (w 0x13f415c84870436 0x1f1e268826e8f8b 0x1f2616e82df0c6d 0x13f23e5c0210305)) (q (w 0x9923e6c2c50a22 0x72a3e7c0bf0c0e 0x13ec27b81e70502 0x15c62b8824c89ef) (w 0x135c330c2a70cc1 0x30c379816e8fa3 0x151c2a185210a6a 0x92c0eb84f08fa7))) (q (q (w 0xac1d847d5854a 0xc7a3ebc0c304ce 0xff432b47d986be 0x54407c465785b2) (w 0x1f7609980ec8fb7 0x1b223efc2e70c89 0x155c2c346c9864a 0x187630e83ae8fc3)) (q (w 0x1b0a3f1c14f0611 0x5c40db46c382f2 0x135c1fe85068fcb 0x1fa60a787848fcf) (w 0x1f0e26682af0f85 0x6fa3f5c0e90765 0x17c07a417382e6 0x1fbe1a583de8fdb)))))) (q (q (q (q (q (w 0x19aa3bec3fd0ef9 0x1fc6388835f0946 0x122a3f9c0cb0f45 0xdc624c84a106e2) (w 0x12823fac09101f1 0x19023fbc4710722 0x1af23fcc511058a 0x132439b46bd89a2)) (q (w 0x1b0e26686c28e6f 0x1dea352c4cb0d49 0x12e422c477b8a1e 0x9043de445588aa) (w 0xce400f874688b3 0x117c23085fa8f7b 0x1fee0b4862c8bf7 0x24a3fec1710e0d))) (q (q (w 0x5b412740938132 0x11cc11484a08133 0x8a62b4858282db 0x10a21aac35509f9) (w 0x9ec1314569872e 0x2fc077427b84f2 0x11cc16484fc8fff 0x200e05c83ae9003)) (q (w 0x2ce00380050165 0x201606580a501f1 0xe461c883e90851 0x1d4a1e3c3c70ac5) (w 0xc943574563827a 0x100428346af899e 0x1814284475389ba 0x201e2ac831e8c0b)))) (q (q (q (w 0xe261c983890691 0xd2e20d834b0831 0x14f6290853d0321 0x17662ec845d0bb5) (w 0x18da2a2c5450ae9 0x126a109c5670426 0x14da2bac1e503b6 0x1432404c16f0a42)) (q (w 0xe3c24b480b87fa 0x148c1a0480d88e2 0x204609d873c901f 0x6360c682df0cf1) (w 0xe9c26980dd0775 0xe5c23584a09027 0xd561a98354902b 0x6da40bc169049d))) (q (q (w 0x194a40cc1bd002e 0x26c2d846538982 0x15042b983dc9037 0x93400988088a83) (w 0xc06245738496 0x20760f78482818b 0x9923dac4d10f69 0x115240fc233017e)) (q (w 0x12f434548218632 0x35c139468b895a 0x9bc0d2827081af 0x17fc0d2826e9047) (w 0x141413441a5847a 0x209605f87be8a0b 0x201a413c0bf0765 0xc6434b48078a46))))) (q (q (q (q (w 0x12a43b1469784ee 0x1f2c21c482984ce 0xe8425547cb8876 0x2a605480f49057) (w 0x17fa416c0c1075d 0x3e2417c4d1019e 0x194413140c7818e 0x2fc37787629063)) (q (w 0x14e40ea853e8ddf 0x20d606786129067 0x152241bc23d04dd 0x9da41cc28d052e) (w 0xbda41dc2d1016a 0x12f412b483d8282 0xf54358483f895a 0x21060b182508d63))) (q (q (w 0x63a421c1690495 0x150a422c09d012a 0xff441348478dca 0x212611a824a904f) (w 0x212e1ff847f0a0d 0x14722c0c51b0b01 0x148a0c5c5430316 0x13aa426c0b9017a)) (q (w 0x42a427c4db052a 0x94414410b8282 0x14e2414c0bf004e 0x151a428c1910a7e) (w 0xc32429c2db05aa 0x1ac08e485585d2 0x144c1f5877690af 0x21660c382688eef)))) (q (q (q (w 0x150a39dc3d90e75 0x6ac125485b85a6 0x1a8a42ec2f30cf2 0x61c33c46a3848a) (w 0xf405e80ee90bf 0xbdc08a82f2807b 0x21861b3861a822b 0x2182431c403075a)) (q (w 0x74058436586ca 0x1a92058c7050e0e 0x15a2430c2bf0a26 0x21960af851307d6) (w 0x142226dc4db09d5 0x1534155486785b2 0x54428786308557 0x21a61cb83328a9b))) (q (q (w 0x136a32ac65508a9 0x144431944db8522 0xafc289830e8c67 0x21b60d0845690d7) (w 0x12dc26a871d04e1 0xb8c17381ca89ab 0x942437c2710e3b 0xd02438c165052e)) (q (w 0xb74385487389ba 0x8cc0b284428e17 0x1c401c444382d2 0x137c13c850a8073) (w 0x16b416285d084f3 0x212614a884890eb 0x94243bc2c50615 0x173a43cc1650546)))))))) (q (q (q (q (q (q (q (w 0xc43ae487b8a1e 0x41606081048063 0x1b42062c0830189 0xc4096475d8a2a) (w 0x33c174826d04e2 0x13342804031847a 0x184e02d86128a03 0x127a42ac22b10a9)) (q (w 0x1b9c36d487d88fa 0x16d243fc5150456 0x1a3a440c14902ae 0x11bc21d48838326) (w 0xb8c315446f82ea 0x1632442c30f0612 0x221415986df0c56 0x14b6256852c8b1b))) (q (q (w 0x92a442c39b0101 0xa5c2a34887894a 0xa5c31b4889851a 0x13340bc868c9117) (w 0xbbc17681ca911b 0xa5c0b5824a911f 0x1ce039807a9123 0x224e3da84c50afd)) (q (w 0x175a0f8c1f10321 0x18ac0df489582ae 0xb9244bc1790f86 0x1f8c18788998442) (w 0xacc31586da8fc7 0x144c3f1889b8586 0x36406f80088fc7 0x1f8e0a887e2913b)))) (q (q (q (w 0x227e28783870851 0x72a340c5150d01 0xbca342c88f0d0a 0x190c44948a18df6) (w 0xbb6176863c8c87 0xcda31ec0cf0fb5 0x121c229432f865e 0x1f6e206889e866f)) (q (w 0x1d6203bc10f00ed 0x11e40e5410f8a1e 0x2ac34882548eb3 0x142423e84528157) (w 0xf8c1f483489127 0x228e0f98508913f 0x229623683110879 0x229e1f083e70691))) (q (q (w 0x1152450c2db1141 0xd400448a988fa 0x22ae0fb81a6806b 0x9da2c0c58108d1) (w 0xe3c25042ef85de 0xc7418d880e915b 0x22a618c88a8901f 0x132408784bf0f05)) (q (w 0x90c19b81ca821f 0x13444478277098a 0x22be0078250866f 0x8ac239871d060d) (w 0x226644c83089163 0xc3a341c1490d06 0xc3e0ab889b1132 0x110a419c8330321))))) (q (q (q (q (w 0x77c172444382ce 0x1a1a435c86b0612 0x4fc3c94687827e 0xc2416185549133) (w 0x208a44dc2e902ae 0x15da459c26f0a3e 0x121422a48b590f2 0x1c2418348b78646)) (q (w 0x121424f48b989f2 0x2a602a80a89177 0x10fa45ec05f0c8d 0xb9245fc3150302) (w 0x1e941a448c18586 0x10e4270873f0622 0x1e0e26487828f4b 0x6f2461c2430f8d))) (q (q (w 0x65c02f88c58c56 0x1cdc25f87a4832f 0x1e9623584c90d7e 0x1c72463c4610b4d) (w 0x130426a47fd8ffa 0x22d60f488b489ab 0xd22464c7370e7d 0x1afc24c84e1090a)) (q (w 0x10e40f081db06aa 0x11ac21a843b0f96 0x117c2f185e50992 0x19da465c1a908c2) (w 0xe1445d46778622 0x233623981ca9177 0xd2210fc21f0d59 0x12143b946ad880e)))) (q (q (q (w 0x122624484968ee7 0x233e3188757114d 0x23463e581db0875 0x234e27083e509fd) (w 0x72a454c1871151 0x235625f84e30e5a 0x1d6246bc88f0aa9 0xae427d84fd09c6)) (q (w 0xbbe0cf82ee8eb3 0x92a46cc3eb0eb1 0x7421f48db82ca 0x7602a831501ee) (w 0x1fda177c4d105dd 0x133445f47f78a1e 0x20562878814917f 0x1d02396c4d10e59))) (q (q (w 0x57c3404741899e 0x1e00380768d03 0x236203bc4c90eb1 0x144c44d47598992) (w 0x22c628888b09137 0xc23bdc8150ef5 0x55c43f4031829e 0xc3e289830e90ff)) (q (w 0xb2e16583eb0d49 0x2332352c1510ead 0xae427d84fd09c6 0x95c0bf86d489c7) (w 0x1b5611e84cb0d7e 0xd223f0c7e10905 0x93a466c38d0706 0x52c21448d982ce)))))) (q (q (q (q (q (w 0x171422e85c691bb 0x117c2d445c58bf6 0x11842db45c78b42 0x117c2dc48df8b56) (w 0x231c2d048e18b56 0x20c4454850c8b43 0x109a463c3fd0cd6 0xe0c3cb48e3880e)) (q (w 0x239616c88c68f2f 0x239e25c84c504e1 0x10d43b081e10f95 0x44608883d091d3) (w 0x11f413b82d10a19 0x2d422b8455098a 0x134433583af0632 0x11742d448eb87fa))) (q (q (w 0x11742db45a78b4e 0x19c437881ca8b53 0x12c427d45b78996 0x100c40346f1897e) (w 0x141c388866c91db 0x2f41d7466d8c06 0x23c642982f491df 0x1ece23588e90f65)) (q (w 0xca406f80470071 0x8bc43b40398342 0x1cac42982f690ef 0x23ce29083fd0e1a) (w 0x23d617c81af04a1 0x23ca26ac3fd09a9 0x3b443880410172 0x235a47bc03d01e6)))) (q (q (q (w 0x165c05a839b02da 0x5b647b889901da 0xa3439587171111 0x23d405c852111ef) (w 0xf407980ed0082 0x5b62e0816d0b92 0x9c426a82c30b1d 0x2d426882e90aaa)) (q (w 0x1a741e988cb01da 0xe7c33544d582da 0x135626a85c08b1f 0xa2c43a88b50dbd) (w 0x226401e8599044a 0x13542e885bf0b92 0x504465416d82da 0x166c43b85b089ab))) (q (q (w 0x4bc26a85bf85d2 0x13562e08135027e 0x17442cc88750449 0x50409f813509aa) (w 0x21c4479416d82da 0x10401e85cd0bba 0x170407680b901e6 0x13563f8841a844b)) (q (w 0x8960b685110449 0x9da2ccc1410bb9 0x14442cc45c98462 0x17220b6c22502da) (w 0x1b7c126871d033e 0x896268828b0586 0x23d20b6c16d0b49 0x1042ee852111ee))))) (q (q (q (q (w 0x170407980bd0172 0x55443d88ce8173 0x173c07980430b2e 0x3b40b680b90b7a) (w 0xfac03b87288173 0x4cc46b85b1038a 0x17a203bc5e90bba 0x5b403b85998a1e)) (q (w 0x1ea2e4c0b50172 0x243b78061024a 0x16c406f80d907d6 0x166c099839900ee) (w 0x4bc0b685e90bba 0x3bc021803b0172 0x1af415c40778b92 0x181c47683b08173))) (q (q (w 0x1da092c4a9046e 0x1ea03bc16d0b32 0x48e08481230712 0x1de2e980770b81) (w 0x172620680750259 0x1fc607680b51135 0x101c1a482250c7d 0x144c2e488a70ede)) (q (w 0x13243d9476f85d2 0x16c41f584610bd6 0x2d43b7859b0262 0x4c609785c10b9a) (w 0x10409281b1049d 0xf43f8813101de 0x11142e685c10bd2 0x4c628988ce824b)))) (q (q (q (w 0x492013c027100d 0x16942e9807702da 0x4960fc81ca80ef 0x6da0b6c47d0c39) (w 0xbfc38e84f903ca 0x66c3da826d0982 0xb6c44541b18b1a 0xe7c301824d0e22)) (q (w 0x1c341a584a90946 0x7e60a083fd11d6 0x4cc3ee883b05e9 0x3cc105874c85ff) (w 0x7e42f444f985f2 0x13e642084f883f3 0xbfa0fcc19b03f1 0x19b217fc2990f6e))) (q (q (w 0xd2c47584a3073e 0x7e42e7814107fa 0x7e603b819b088a 0x11f422a85330d2d) (w 0x128c301850705a2 0x14ce26883fd11d6 0x1dc0cd81f90bc2 0x1f6c270834883f3)) (q (w 0xfac0a5864109f6 0xfac2d8466d8b62 0xa2c287866c87d7 0x13440cd82ff09f2) (w 0x1a5e471834889f3 0xb4444984bf09ed 0x66c268827705de 0x10a4248845485df))))))) (q (q (q (q (q (q (w 0xec1fa83190372 0x12a407786070762 0x6e405a82ee8373 0x94411884a502c6) (w 0xfac336828b049a 0x143c268819b05fe 0x17742e684f9025e 0x1a5a0dcc1f900ee)) (q (w 0x229c28787c508e2 0xdd417f85b10296 0x18d4229857f0bba 0x13440fc81b90962) (w 0x48a0dcc0770336 0x151a091c0610296 0xf220fcc28f053a 0xa76200839f09ba))) (q (q (w 0xa8e14982a30a8d 0x1ed411284b50361 0x163409780ed016a 0x14cc2e741b18a22) (w 0x6e4187819b0362 0x1de2d285d300ee 0x9320d8c19b0a65 0x13143e341b9846a)) (q (w 0xc6423e82d108b6 0xebc1d9861d0c06 0x1adc1d6422589a2 0xbbe286860308fa) (w 0xb7c16e88291065 0x99413387ff0cbe 0xbfe05f82330c5a 0x181423e88210ddd)))) (q (q (q (w 0xc3e05f8859017e 0xec62e5837585b2 0x1dc0d4844505fe 0x116e1d0853c8793) (w 0x1efc248c8a90c39 0x173c1fe84a5904e 0x2fc076812f0262 0x6a417f83c909ef)) (q (w 0xbfa1e4c44500ee 0x2fc119862d0e32 0xe643dc862489f3 0x1dac3ee85cf07d6) (w 0x15fe05f80ed025e 0x1ffc27c84f70b95 0x10c2cb857f088a 0xf243ff84f90b7a))) (q (q (w 0x116a03bc077088a 0x1f3c3df83af05be 0x73c17c43c9817e 0x129222dc29704a2) (w 0x1cfa252c3fd017e 0x180c47244f78566 0x231a27cc2d907fa 0xeca2bfc3fd0c06)) (q (w 0x30c13385978056 0x1de03b85a48b7b 0x2e2271c19f09c5 0x1a5c23886410ca6) (w 0x16c41f5814b0fb6 0x1dc04d85d30bd2 0x11c627185328173 0x11cc0e5888f020d))))) (q (q (q (q (w 0x12d435e82b909fa 0x10641e98471095e 0x174c2ee85b10282 0x1dc04d80b907fa) (w 0xd9c01340b98b32 0x27407583b30c3a 0x1fba013c3fd012a 0x15642bc87d90b1e)) (q (w 0x9c07880bd109a 0x17440a0841b0efa 0x26c22284e70362 0x23ca075c3fd013a) (w 0x2d405e88d7039a 0x17040a0802701e2 0x2e407585d30bba 0x1dc04a809d088a))) (q (q (w 0xdcc1bb8450804f 0x4741e783590692 0x1ddc43286f10236 0x16c416283eb02be) (w 0x139c23086108173 0x4bc09f85be81d7 0x3ac3e683d30832 0x17a41fe86830b82)) (q (w 0x16c426882c50172 0x1dc04d80910ba6 0x17340138511004e 0x2fc3b285dc804f) (w 0x3ae05f86568173 0x2e601380b90761 0x17a428983eb084d 0x209c1d9812f07ea)))) (q (q (q (w 0x14f4012802b01e2 0x8cc05f82670352 0x1f4a015c81f05be 0x16ac0d8c16902ca) (w 0x8cc14582c50496 0xc24252888086b3 0xb4416f82dd06b2 0x9c222802b103e)) (q (w 0x1dc04a809d0136 0xf22015c0b90a22 0x1de05f87bf0b2e 0x173a098c1570261) (w 0x2e40158131094a 0xb543954027804e 0x6c2015c2f905ea 0xe7c1d740b98466))) (q (q (w 0x6421acc4010363 0x45412586ed0356 0x14a429c80a10532 0xb6411985170006) (w 0x14a405040038cfe 0xe8441641158a2e 0x9e01385a48357 0x45406283a1075d)) (q (w 0xb7c0c48678818b 0x1ee038807a86e7 0x190a1bbc0c30de5 0x152439343b18d72) (w 0x92c00980028793 0x1482001c2330cbe 0xd221e7c097013e 0xfac31844278212)))))) (q (q (q (q (q (w 0x2052238c50f0532 0x17ac264843511a2 0xec42e084610c22 0x17a401384e7019e) (w 0x30c23880028763 0x174c16c8765020a 0x9c07384450762 0xa8a001c5e90b9a)) (q (w 0x109c08d42a3879e 0xfac2d887db0ff2 0xec614580910546 0x17ac1e7c4c90ec1) (w 0x1fec213c1630c22 0x92a238c4e70c5a 0x11c41d88843084e 0x174c119837306ee))) (q (q (w 0x17743f185c10d76 0x17a401384e70006 0x17a401381510b9a 0x1284239871c8007) (w 0x11ac47443b1860e 0x13040b88256884f 0x8ac1b688b905ca 0x12fc35f4473857e)) (q (w 0x8ac1c283b0896b 0x13061c2833a8763 0x1aea271c53b0b0d 0x20042db453382c2) (w 0xd2427082028a77 0x1fdc2508387114e 0x80e264846b0456 0xbda250c2dd0a8d)))) (q (q (q (w 0x1f8418f420d841a 0x19ac22781f306ce 0x180c286865104c6 0xff432b82d90186) (w 0x7ce16d820c8187 0xf7a106c1ab0229 0x10434f42638a8a 0xf7e1fe84d48083)) (q (w 0x120e28381f50905 0x14fa26ac4a30c06 0x254291450785a6 0x1444239450d813a) (w 0x1ff4288836c88e7 0x30c2d1453d857e 0x1d4c223866a8187 0x112c1d94447873e))) (q (q (w 0x2022225c3fd0f7e 0x116c1288237017a 0xa6404d824d01da 0x151e45780f28a8b) (w 0x151614c809b0a8a 0x163e46282e31185 0x7e200dc01b0305 0x55c31840938126)) (q (w 0xe141c7834883f3 0x2f418e83b28b2f 0xe861d08802863b 0x1a622a2c1330a89) (w 0x72429d459985c6 0x66c26888368393 0x45604181148a77 0x168e10b851b0a95))))) (q (q (q (q (w 0x164e09d81430b25 0x1b8a2d5c4b711a9 0x14543c045b7890a 0x172e07183b88b7f) (w 0xd0c1c7848b0ae9 0x6240c541c5838a 0x62e28a88548313 0x2740c486e504cd)) (q (w 0x68a0c4c233012a 0xde2298451006e 0x15d625b84bd020d 0x1b9c35986cb0db5) (w 0x10141f086168b9f 0x17d622e85f48ba3 0x117c2e046078be6 0x9c328c5ed0c4b))) (q (q (w 0xf8428981f88ca7 0x19b623085c08caf 0x170212fc58d04bd 0x144c2c686838e52) (w 0x144c2c686248d2f 0xc2234cc0270bda 0x1c1c15f817f0e3a 0x1a5e28986970d32)) (q (w 0x17b234cc45f0bd9 0x14f433646b788ba 0x9c35b453d8bd6 0x80a29ec5eb0a7a) (w 0x80e329853d0a26 0x2c415f80870da9 0x57c29e82030e0a 0xc1a0afc5130d2e)))) (q (q (q (w 0x144c0bf871d1192 0x2c2101c707057e 0x218421085e71026 0x144c101825f0596) (w 0x6400440b182be 0xc843a488130407 0x229c12fc4090706 0x1104161801a8597)) (q (w 0xc4423b835b09fa 0x108a00dc513071a 0x6c1a4838d8812 0x179c32b82cb0a26) (w 0x6e341815f0162 0x144c1aa83b10691 0x15c00440b18cae 0xe0c19083350e92))) (q (q (w 0x13f2165c4091026 0x2c416588a71162 0x206400440b18a26 0x64c32280e501ba) (w 0x2c417e83010dbe 0x6c2f385130b1a 0x191436f401b82be 0x14cc00d40b185fa)) (q (w 0x39406e80088037 0xb2e15387a682bf 0x36078800d01d9 0xbf626783230b6d) (w 0x31219ac2a511b5 0x83c2b340c5841a 0x7ae0f582f6841b 0x3c411c80250cdd))))))))) (q (q (q (q (q (q (q (q (w 0x7ac1328269001a 0x90c39f400d8476 0x83e411830d03d7 0x2211cc13d0d4d) (w 0x55c0c5435581b2 0xe0e02980088317 0x18821d8c46b079d 0xd3c2a043cf88fa)) (q (w 0x108e16c86048843 0x1c8a220c3e90f21 0x55c35a447785ba 0x14ce232867c89fb) (w 0x23ba29ec13d0f25 0xf74290839f0802 0x15b404e809b012a 0x159e068864a8a83))) (q (q (w 0x1ea1c1c0490705 0x19ec4374047808e 0x7640e982f88b6f 0x15f621a857c8c97) (w 0x194e04d82a704a1 0x20232bc2330f41 0x4dc17c467b80b2 0x1eba353c2a10d2f)) (q (w 0xc944344405880a 0x1ade23a88ac8d6b 0xcb407080db0011 0x7ae0f5830681c3) (w 0x2322196c3fd0c01 0x1ea235cc21d0dbe 0x134c1e046bf88da 0x4407946cb81c6)))) (q (q (q (w 0x13ea008c03f00f2 0xd2203cc4ff091a 0x1ae2246c40f0822 0x1543ad44fb8a22) (w 0x1d603a83488d73 0x19e189806706b5 0xb82241c4830a15 0x7d413c8637053e)) (q (w 0x154426b850b0c36 0xac418242798ab6 0x185606886148aa3 0x49236ac45d0bd5) (w 0x18b2092c28103ba 0x77634f809d001e 0xca6268832910d9 0x1d7a1d4c3a90799))) (q (q (w 0x1bfa1e6c4cd086a 0x23436b42818502 0x22e266808b0502 0xa1c37f80870dad) (w 0x134404584c7050a 0x22e266823d086a 0x2362ee82a10b61 0x5fc21d81e70d19)) (q (w 0x133421a819f0396 0x21c13942818116 0x21e2688281047a 0x5fc21d81e704b9) (w 0x8040e54285899a 0xa042298087050a 0x8f421a84d10116 0x115c01986ce810f))))) (q (q (q (q (w 0x134445f80350012 0xce043823d086a 0x157201ac4cd0ebd 0x14240f7836b078a) (w 0x1d541a782f30a16 0x21e14d866509ae 0x18da045c2150d4d 0xbd427881ed069a)) (q (w 0x7be2e1870305f2 0x55c15f851310d5 0xa160a783048503 0x7c613281f104cd) (w 0xa7c17981d309d5 0x18040fa861a84cb 0xb6415082f283eb 0xbce2648676850f))) (q (q (w 0x1cd21e2c1550b91 0x134c38f44af895e 0x13c628887a4898f 0x173a213c4c9084d) (w 0x83410945098a2a 0x1c7431587e4841b 0x84e0cd853b05c6 0x144e28a81610e01)) (q (w 0xda29dc3110d7d 0xde24d845303ee 0x18c2047c245011d 0xf2e0b085130796) (w 0x101c46e44538a2a 0xa7c2b145c387c6 0xdee1c3837a8ac7 0x120a080c1010539)))) (q (q (q (w 0x21cc2c583410802 0x199c0eb8672853b 0xc441a4458b854a 0x172635a82fd0d5e) (w 0x1a6034847506b5 0x9521adc2a70c1d 0x164424d45cf815a 0x183e26985da8b23)) (q (w 0xd8e1b183610c35 0xcce1998353062d 0x1d0a1a9c42d0f61 0xf8c1e846778882) (w 0x18ac0db43d18212 0x1872315c1790f86 0x15c0b9469f889e 0x1a9e0bd81be82e7))) (q (q (w 0x196228fc6e10a3d 0x66c2c74659847a 0x1ad61fe81f48b1f 0xcf2100c2011045) (w 0x1d1219ec31500ae 0xd242cb86bf80ae 0x1b5e32586668d9f 0x220fcc51503f1)) (q (w 0xf6c3b346db8146 0x14ce1e985328dc7 0xf6c15081ef0839 0x105c1a684e883df) (w 0xe6c36946e787b2 0x15c35346d3845e 0x1bc616b851a8d4f 0x20403f806500e9)))))) (q (q (q (q (q (w 0x1fe09d81ee80eb 0x20607b80a90db5 0x3de05f85051049 0x1cfa0f7c3030d1d) (w 0xafc26584fb0582 0x65c2fa42c18456 0x17c32387e9055e 0xe0c0df41978456)) (q (w 0x65c2f9845902f2 0x13ec40a41978456 0xc0e34785cc855f 0x63a1c1c2bf0b99) (w 0x12ec2924459816e 0xb5c42d44cb8966 0x14d429580a1020a 0x416009816f0a6e))) (q (q (w 0xbd2062c5bd0189 0x5be16c828b0282 0x6ca27dc44f104d 0x101c1e841b38492) (w 0xf4616f874e8493 0xef2203c2950df1 0x32c3bc450581a2 0x220c31540cb814a)) (q (w 0xf6c3504525911a 0x1b2a295c35b054e 0xd3c1f944118822 0x21e433381690a2e) (w 0xa9c329803d0cca 0x8dc0b385cd0136 0x20aa1f9c35b0ca6 0xc9400c4517846e)))) (q (q (q (w 0x1afc0b9847a8a6b 0x6c115836f0d4e 0x16da0b9c3970a2a 0x134c38d826d0a3e) (w 0xa0c411451f8e3a 0x22ca141c6e1059e 0xed400c41eb83d6 0x1454340851f072e)) (q (w 0xd5c23d42cf8036 0x1454180836e86af 0x97c245849e876b 0xfc41c6447b872e) (w 0x12742458343068e 0x1c7417382fb03ce 0xbee1cb85150036 0x83e10e8301041d))) (q (q (w 0xc0628a83b50619 0x79c1ab82cf0c2d 0xc02167c01b0a2a 0x134c28a82fb041e) (w 0x543dd420f8d02 0xb3c14181810af6 0x6c0f5820f03ce 0xe5c29a868109a6)) (q (w 0x11ea0b9c51502e6 0x5cc17182e70e7e 0x5ce1cb85350a2a 0x1ada0f3c6530b61) (w 0x58c0f341eb844e 0x79c452868283cf 0x15c2c7832e83cf 0x161898343000a))))) (q (q (q (q (w 0xe5c002868103cd 0x1600d81730bde 0x5ce18980550f61 0x142e681570eb9) (w 0x1ab2002c1730b4a 0x14540ab842b0eae 0x1a12002c005072e 0xc2c10e8227113a)) (q (w 0x16fc1e984ed0516 0x55c1748349081a 0x17bc26b85150b86 0x16c20b9c3970036) (w 0x5cc2f385c107e6 0x17340c5801b0bde 0x5ce28a81570da2 0x1a041e583f10c61))) (q (q (w 0x6c0ab81730b4a 0xb413641738a2a 0x140b9402d805e 0x62e202834882e7) (w 0x5cc269825f02be 0x22942e2415f800a 0x5ce28a81eb0306 0x190c3ef848b0d8d)) (q (w 0x79e1a185150456 0xde430d822f10f9 0x434095812707ea 0x67c0d081cb0012) (w 0xe5c28a81eb066e 0xba400d85ef0686 0x1b440b9889d02ae 0x227428a81e702ae)))) (q (q (q (w 0xc12002c00502be 0xba406788d7044e 0x199c0eb82508037 0xff4303410d854a) (w 0x4ae10985250dd6 0xd341c0822908d1 0x24433e841d1132 0x133414582a90dfe)) (q (w 0xda439484ed086e 0x4d434a83ff0256 0x1462095c4d70b9a 0x16e20afc2bd0292) (w 0x84c292815f0b52 0x6862e681738456 0x87439f85750349 0x238417482bd02be))) (q (q (w 0x75e2e681a58066 0x12bc08341e78b8a 0xba411e815f0e7e 0x1af434788df020f) (w 0x4ac0d081d703ce 0x237a095c5cd047a 0x41a0afc12b07b6 0x6942e6815f057a)) (q (w 0x173409583db02e6 0x84c2d341078bde 0x14942e3412b8b42 0x173409585cd0066) (w 0x57e0be85ce8257 0x140415e87ed03c5 0xf6c31d85b102b2 0xa120b9c5cd07a6))))))) (q (q (q (q (q (q (w 0x8bc1cd805b03de 0x117c2cf417d829e 0x6140eb81390b2a 0x20fc34582270456) (w 0xba42ff8731060a 0x5f441784190b9a 0xba40b9814f0da2 0x5ce2e6823d0256)) (q (w 0xfd41fe81970061 0x173409586eb02e6 0x5ce1ed85b08063 0x17bc09580cf0061) (w 0xc600285e9020e 0x144415f82c10e5d 0x98a018c5cd0062 0xdb42e241078696))) (q (q (w 0x4ae278851105d2 0x1cfc2aa811f0b31 0x144435d8307044e 0x1dcc0f58348823f) (w 0x47c25f84e10b56 0x1444174812b09a2 0x8240908276823f 0x1cb4243819f098a)) (q (w 0x171410e86bb09a2 0x48608f86df05d2 0x126425c84c50401 0x132423584270f96) (w 0x144401882470242 0x1b7c10e82c305d2 0x1341aa4121823e 0x2c40c988c51032)))) (q (q (q (w 0xacc10e81210b1a 0x2c6288811f0dbe 0xb8208fc3d90d61 0xaa090c53f0a9e) (w 0x1522015c1f31112 0x4e439e412b853e 0x6161cb835282fb 0xd220cbc8110b59)) (q (w 0x11520cfc3e507da 0x1ba20d0c4850656 0x6c20d2c5b1015e 0x61c3a041b187ee) (w 0x75e3b2867f016a 0x21720f1c3250acd 0x1bda0f3c29b0466 0xb640f341eb81a2))) (q (q (w 0x7be21a82f283cf 0xeda100c8cd0031 0xb4c3784209881e 0xe942078110841f) (w 0x84e15e85cc8223 0x14742b984670abd 0x136404b809f0fae 0x13b432f84ef0946)) (q (w 0x25e11982a70faa 0x25c276835f0d51 0xe5c27e409f854e 0xc840f5421d8a2a) (w 0xc3427b830883d7 0x18043e48278844f 0x94636b88528453 0x1062120c2410b99))))) (q (q (q (q (w 0xa04001426387aa 0x113c07b42778bd2 0x125c23e842281ef 0x3ac2f4850f072e) (w 0x112c2f44279817e 0x184413c85dd055e 0x139c2f6845d0bd6 0x129413b4279817e)) (q (w 0xdd42ee427784f2 0x19aa13bc27904ee 0x9e64058603089e 0xa06099809b08b5) (w 0xbe43aa81cf110d 0xae2141c2970c96 0xd24320806500fa 0xe7428787db0b86))) (q (q (w 0x19608983eb02aa 0x17320aac2c70b99 0x95c2e6417182e2 0x96e12d85cc84af) (w 0x173213ac2750b99 0x9642e642a78bfe 0xaa615d85cc84b3 0x173212ec25d0b99)) (q (w 0x182c2e6425584aa 0x2be05785cc855f 0x1732052c0a50b99 0x13342e640ad815a) (w 0x5de0bb85cc8567 0x173211ec23d0b99 0xad42e6423f847e 0xade15b85cc856b)))) (q (q (q (w 0x17320bcc1790b99 0x6042e6417f82fe 0x60e12381828303 0x1732129c2530b99) (w 0x1a342e642bb8592 0xafe34885cc857b 0x1732144c2890b99 0x1a4c2e641df83be)) (q (w 0xb0e33885cc8583 0x17320fec1fd0b99 0x1b142e642c78d82 0x29e05385cc8593) (w 0x1732167c6eb0b99 0x1dd42e641298252 0xb8e3e085cc85a7 0x1732173c6c30b99))) (q (q (w 0x20142e642f38f76 0x2ce12380b285f7 0x1732180c8970b99 0x21fc2e64307911a) (w 0xc4e29685cc861b 0x1732055c0ab0b99 0x91c001432b917e 0xcbe23985cc8007)) (q (w 0x17320e4c1c90b99 0x91c01343438a12 0xd601a85cc804f 0x1732019c0330b99) (w 0x18ac2e642478cb2 0xd4e2e785cc868f 0x17321abc4cb0b99 0x6942e6415f82be)))))) (q (q (q (q (q (w 0x32e06585cc834b 0x17321afc8bd0b99 0xf4c0fc4369879a 0xa2c0ab86b283f3) (w 0x135c28a81f909da 0x3ba098c1310bde 0xdcc42341f98dca 0x110a133c23304ce)) (q (w 0x27446c436d85ba 0x19e416e826686f3 0x25a0b2c16702ca 0x27c20b409787b6) (w 0x25e1ed809707f6 0x27e11f82b504b9 0xdba095c2910255 0x1d0a133c5150456))) (q (q (w 0x1772148c3e107ce 0x1e2a15ac2d9061a 0xc3617885b1011a 0x241f186770031) (w 0x52c3c780a70d56 0x179c07b86ee8033 0x18041fa830d0032 0x6615a8621072e)) (q (w 0x19dc1dc80db0405 0x102c0a5842507c6 0x17aa07bc78f072e 0x12b425c845d0dba) (w 0x1b3c00483a70776 0xc942f683bf0e86 0x19ec2d242038772 0x4bc099820b000e)))) (q (q (q (w 0x11bc036865d050e 0x80c25684b9068a 0x241d380db0776 0x3dc19e85b1011a) (w 0x19442f583970f1e 0x1114178840b08ba 0x187422785ec81ef 0x2fc3df84a50766)) (q (w 0xeca101c5e707fa 0xc22143c7bf0922 0x10a41e984ed0516 0x14540ab828707ea) (w 0xc3c1ba82d10bba 0x17bc26b8397017e 0x17a42f3869904ee 0x22ec1a4430d8406))) (q (q (w 0x16c41c885c3067b 0xb2c28a81570456 0xa1c15a85dd07ea 0x17bc05f830f06ea) (w 0x17a41cb85e704ee 0x14cc2b442b58406 0x62133c51504ce 0xfd40b642cb8f3e)) (q (w 0x55c11582670d8e 0x17b416585dd0a2a 0x2fc10185e9056a 0x17042f382770bde) (w 0x18d4197416d861a 0xe0c27887288407 0x13c2101c2030b82 0x47c2f442678706))))) (q (q (q (q (w 0x6443384db053e 0x6633e84d709d6 0x5412b80890011 0xd1c18082d3005e) (w 0xb9c23280190bba 0x1c3a00cc1790566 0x36c3d14089879e 0xc943a3804d0012)) (q (w 0x17b404485ed02da 0x82206dc16d05b2 0x15c19d8597074a 0x5b419284cf01b6) (w 0x2242f5866d0bda 0x22616c816d0bda 0x42c17a828b0031 0x117c2f485c10282))) (q (q (w 0x22416c816d01ee 0x172a00cc0890daa 0x96a044c40b064a 0x4206dc4ad097a) (w 0x148c10b806f06fe 0x15942a585270e72 0x11a2008c3a30ac2 0x1c4431b406f869e)) (q (w 0x89c46086b281ef 0x5a4037410b8a22 0x1be0e08849109e 0x1da0abc1570685) (w 0x2fc41288270d3e 0xb0a03bc09d07fa 0xbe20b4c4f30912 0xff430e41c1841a)))) (q (q (q (w 0x83612882f48413 0x154c1d780bf05c1 0x89e2ae829d073e 0x3da128c17f04b9) (w 0xf641ea81d30e26 0x1d540a088a105f2 0x3de26b829b0cca 0x20420e9c3f904c5)) (q (w 0x136420e807f06c2 0x6e203fc3db09da 0x73c3394263851a 0xe9c06e83c0839f) (w 0xa430440dd89a6 0xf9c31f429d8cf2 0xad640d85a4853f 0x182429c82d70a0d))) (q (q (w 0x8cc000808303e2 0xb7c45186788003 0x104290802a8107 0x11fc20182048083) (w 0xc1c2e041f186c6 0xb2e16c8086840b 0xb4e16f858b0941 0x1a9216bc1730bdd)) (q (w 0x229c2a642e18a1e 0x1bec38b42e185c2 0x156c1a0820d0256 0x135c0a1873b03a6) (w 0x50e0df85c08257 0x6fe25884c504b1 0x220bcc1790b81 0x220e9c14f05f6)))))))) (q (q (q (q (q (q (q (w 0x90412d420d8fe6 0x241598259814a 0x154025820d0b8a 0x5c02581d284b7) (w 0x57a0e9c5e704b6 0x18542f3415f8552 0x6041a941d383a6 0x5dc30f874684b7)) (q (w 0x32c02f86490602 0x22065c1d30bce 0x1fa207fc14f01fe 0x5de12a81710456) (w 0x31e0a780c701fd 0x123c24980370b89 0x33c0a78309092a 0xa2417287e901ea))) (q (q (w 0x53c063815f04b6 0xde0bb81bf0626 0x17bc10981730e61 0x55c2f480370706) (w 0x192412987e8806f 0x17c01b835f0456 0x1242e040c78c4a 0x166c09c869c8093)) (q (w 0x80c16b814f0da6 0xb8c2f6856f0bd2 0xdc31c80cb0c76 0x6ec2e04037818e) (w 0x32e32d85c0818f 0x152207fc40f0691 0xbd417c82d50422 0xf2209cc1f31072)))) (q (q (q (w 0x7b42b8415786d6 0xbe401182f50502 0x26c14c80f301da 0xa74009811482bf) (w 0x4bc06941158c12 0x34c171863c81a7 0x9cc25682c081a7 0x8f4016802f111e)) (q (w 0x167409b85b482ef 0x36c0fe80ab0b26 0x2b407a804f002e 0x13e06780d3025e) (w 0x2b60bb86a30011 0x5de31c80f506ae 0x16d409b86630b39 0x4bc067804f02ee))) (q (q (w 0x11400441bb81a6 0x4dc2ce81bb014a 0x34c09781770b6a 0x18ea022c04f019e) (w 0x16c2c940d38276 0x114069812f01ea 0x3d41ab80ad019e 0x33c097804501a6)) (q (w 0x5c0394045809e 0x242cd838900c2 0x11409785a5027a 0x189200bc0d901be) (w 0xafc44780170c8a 0x8f418980db0582 0x12ec25b8249095a 0x1ea00bc4d10bda))))) (q (q (q (q (w 0x49c1a481170726 0x924135802f078a 0x13e03884bb096e 0x223c0318399008d) (w 0x4f42cd804f04da 0x2bc44e81a50b4a 0x44c022812f002e 0x37c366807a802f)) (q (w 0x55403182af0012 0x462023c23d04ea 0x13e03082890246 0x184027807d057d) (w 0x37c06c81a50012 0x44c023888f054e 0x5c097859b0732 0x5e02285a5027a))) (q (q (w 0x5c2d281410bd1 0x4cc2d84017808a 0x5e02285a5002e 0x442022c50f053d) (w 0x54c369404789ca 0x6e0a7801a809f 0x5a202dc4d71141 0xc6c0f8406389ea)) (q (w 0x1ce0b380b880e3 0x170203dc2210b81 0x5c42e0407d8446 0x2be10c85c0815b) (w 0x170205cc22b0b81 0x86c2e040d3845a 0x16602c85c081b3 0x170202ec05d0b81)))) (q (q (q (w 0x14c2e0405f80be 0x13602685c080a7 0x170206dc1930b81 0x6742e040df832a) (w 0x4460cd85c081eb 0x1702089c1750b81 0x15c2e0411782f6 0x4660cc85c080af)) (q (w 0x1702091c1b70b81 0x6f42e04127836a 0x5a60d481a282cf 0x320b8c1a90305) (w 0x5d617b82f503a2 0x10fc21c81e502e1 0x5ee088845682ef 0x15420c1c05f0671))) (q (q (w 0x5ea0acc1590e3a 0x444136417b89a2 0x36c158419385d2 0x38c174826d060a) (w 0x4f42b188f0832b 0x66e08681208333 0x89a0cec6fb0b45 0x209c373870b06ce)) (q (w 0x189c19686b50fce 0x1b620d1c4d707fa 0x18603080d302ba 0x274077800f049d) (w 0x72c1218272801f 0x3be0b380d900fa 0x1cca0aec05f018d 0x134c06b41a9872e)))))) (q (q (q (q (q (w 0xa642a3815e81af 0x72a0afc1330136 0x197a0dac07d01b2 0x17c19d41b78536) (w 0x6f620585e68377 0x2fc3b1844d0d35 0x9c2f641bf894e 0xb4426282ee83a7)) (q (w 0x89405a826d04e6 0x93a0f2c4d10222 0x5c20f6c095046e 0x90c0da41c5838a) (w 0x1eb206bc0d702ce 0x1d0c26041f18622 0x22ac06341f38692 0x5e417942118286))) (q (q (w 0x86e08881668433 0x18b432f829500e5 0x6e614a81b88443 0x1882111c1110af9) (w 0xc72112c2db0902 0x10d430c422b87fa 0x72c0568142845b 0x177206fc0df005e)) (q (w 0x12d43c142438262 0x94e0bc843c8493 0x10ea06fc0df0245 0x96e26484790226) (w 0x124135c0530011 0x2b415e4281848a 0x46407282468513 0x18d415d828881cb)))) (q (q (q (w 0x34c02c8142848f 0x37c135814280b3 0x18e4055809f01b2 0x27e0bc82b304b2) (w 0x1aaa055c1a504a9 0x10543ea426b872e 0x8cc08280c50506 0x4160db86570026)) (q (w 0x50a141c03b0285 0x614314428981b2 0x8320c2c05f02c2 0x3d41928183062a) (w 0x83c29440f58d92 0x400980a1022a 0x6b4316400182d6 0xacc0aa82508143))) (q (q (w 0x55611f8668822b 0x13a20b5c1db02e1 0x150a0c1c4ed03b2 0x19c0b841db83f2) (w 0x1fe150807e80cf 0x45e02b81170285 0x1a6a03fc13b00fd 0x4ac0ce41f98dca)) (q (w 0x51c03a412b8e26 0x6760a7810a80eb 0xe5403a838b0691 0x44c0a1407581a6) (w 0xcd44218580841f 0x51406880fc847f 0x1d60a3807484a3 0x19a0a3c88f0d11))))) (q (q (q (q (w 0x234c1a4406780d2 0x2292034c46b0a76 0x51a033c31100ce 0x239c136825b01b6) (w 0x524175830a84b7 0x6560a48194853f 0x38c03d80af028d 0xc1203dc4d3032a)) (q (w 0xa942a140af8172 0x1eac1a44195852a 0x42e0a4810a8543 0x1dea0c5c3bf0315) (w 0x143c2e887f70e86 0xaa61488332854b 0x126a157c05f0c29 0x51c245847500fa))) (q (q (w 0x34402f80d701b6 0x71203ec4d303d6 0x35e0f888a500aa 0x7161c283210375) (w 0x10d400d872d0561 0x38c447825a8037 0x176c0f385fc84b7 0x63e28b818e8563)) (q (w 0x13aa15dc1490aa1 0xaf626b86650842 0x92a15fc111066d 0x8cc060870b00e6) (w 0x9cc14080ee80e7 0x612060c4d10222 0x17c41a41858a2a 0x92c151824e8503)))) (q (q (q (w 0xa8e118835a849f 0x101a083c1070831 0x6c440742c187aa 0x8cc05f8827001e) (w 0x220d8c3fd0742 0x1efa026c057009a 0x15e1fe820909f6 0x69e093821f034d)) (q (w 0xbfa104c05b0aed 0x21440fc407780ee 0xa7442841f98a86 0xb6433f862f0dda) (w 0x1b94297421f8282 0x9fc1fc86090206 0x4c26f870b05ba 0x93404a809b0ce6))) (q (q (w 0x38c0c941038466 0x9fe267860e8327 0x1962d880650b35 0x64e2dc81930b59) (w 0x160a0edc1b903b5 0x213c037834f0a82 0xf1c19f84d480df 0x1ce4241429d8ac2)) (q (w 0x55c30042d58b0e 0x4340dc81210c42 0x44415187c68243 0x1ad415d85f90b6a) (w 0x17a20abc2e903d2 0xa5408141e981ee 0xa8e1198844852b 0xaee2e986810b61))))))) (q (q (q (q (q (q (w 0x1162032c0650bdd 0x1e6216dc2330ea2 0x16220e7c297039e 0xa4c126429788fa) (w 0x90c2f44235846a 0xb9608885d28527 0x1d2032c0650bd1 0x67c03c407580ba)) (q (w 0x1e6c25f84b1059a 0x5ec07182bf0342 0xc942e985b10222 0x5ee287870080f3) (w 0x11440684870571 0xb7c42f40458a1e 0x88c2e94127824e 0x7e405c8126833f))) (q (q (w 0x2ec2ee81630076 0x1da431681dd01e6 0x49e04d8135046a 0x14443fc86750679) (w 0x6862ee85b10172 0x2c42e94127824e 0x17bc09382238bba 0xa3408141278bda)) (q (w 0x67c2f54103843e 0x40c03c85ee833f 0x1e62f6812702be 0x75c0c383f50ca9) (w 0xd22081c2d90cfe 0x174c357825f008a 0x40c2f785e90b62 0x1e4192829302be)))) (q (q (q (w 0x17ba022c5e70bda 0x197a022c04503a6 0x68203cc62d03aa 0xc9403c809b0206) (w 0x16ba093c0450bda 0x223c26341938326 0x174c17288910462 0xc940e68223033e)) (q (w 0x17bc09380450bda 0x17b401385e6808b 0x1162f78045004f 0x11c415a810b0bb9) (w 0x40a085c0450bda 0x40e2f6810b064a 0x1062014c0290365 0x1374281841b0fde))) (q (q (w 0x6bc219883d0956 0x8dc0f68085102e 0x3b407980230082 0xac2b6813902be) (w 0xbf403440238282 0x235c16687290992 0x174c01182b501c6 0x40c2f680450446)) (q (w 0x57c29e80648047 0x3c4014804080d3 0x10c09e82150472 0x8c034809500ca) (w 0x40c022822302be 0x8e2f780270bde 0x2fc34d80a10ffd 0x2dc0ee866e804f))))) (q (q (q (q (w 0x4d411a80790176 0xdc2014c09b0ed2 0x52414f830b0e12 0x177428880b9058a) (w 0xf4422280290b62 0x174a014c0230466 0xa4111404180f6 0xb6a014c02308be)) (q (w 0x1d940e782f5051a 0x10e0a081dd05b2 0x130c1a487430821 0x96a022c783114a) (w 0x134c33a80450226 0x11742f585d30b62 0x8c014804302be 0xf7c22381068087))) (q (q (w 0x5040af85e707fa 0xa602180230052 0xa6014845f0045 0x10e014815f0525) (w 0xa94022c0d90eb1 0x143c02185b10bd6 0x8c22e80290bd2 0x143c02288148087)) (q (w 0x17ac2f385450b62 0xa4c22e80430bd2 0x8c22f80230052 0x14400440238bde) (w 0xa60a9822f009e 0x76c37280250d35 0x197c0ca81b903f2 0x15ac04c8462804b)))) (q (q (q (w 0x197c0418195004a 0x8c08684d70466 0x10e0c985b2804b 0x1062ee80410bcd) (w 0x14ac01280438086 0xa7425540258046 0x1a6c0c38457085e 0x133c19280bb0b0a)) (q (w 0x7e429f81c30a86 0xa5404185ed0bce 0x8c26b82330b16 0x10c0128095013a) (w 0x66a012c0230a56 0x1fac1ef40438372 0x89a022c3fd06ca 0x10c022855d0582))) (q (q (w 0x1ad43f386010dce 0x135c012807707fa 0x9601180f70046 0x1460ee86e501d9) (w 0x69a014c39b0051 0x2e402e804f0736 0x4bc09f85dd0b36 0x150c316805102c6)) (q (w 0xf4413084450546 0x13e14a858b0466 0x13c020852b0b61 0x8c07b80250046) (w 0x6541ea86648083 0x274286851d0682 0x180437381b10086 0x1ad41fe80f70742)))))) (q (q (q (q (q (w 0x10e26b822b1096 0x9601180250082 0x177a020c20101c1 0x1462f8804f8262) (w 0x1442f4821d0bb9 0x2e40ab4051804a 0x1c02032c5e10bae 0x17740028515112a)) (q (w 0x4840fa83f500ca 0xeac0b6406585fe 0x17a415d85dc80d3 0x8c032809b00d2) (w 0x63a032c051004a 0x6342c582dd001e 0x8cc40f80bf037e 0x142e9400f89ae))) (q (q (w 0x3c2f480698bba 0x94011805100ca 0xeb405e831e801f 0xcfc200839f06b2) (w 0x1841aa82be80a3 0x166c0e6805d0072 0x21c2a0819910a6 0x1e7c2d885ed0ba6)) (q (w 0xa6c3328667069e 0x15e402883dc8073 0x98c08685490ab2 0x199c1a7805b0072) (w 0x7a40af829b0cca 0xe60118025001e 0xf0c0cc80750b35 0x1c42d882bd0a82)))) (q (q (q (w 0xa6c3328667069e 0x11742c0405d8136 0xd3c1128263021a 0x17414d86650cce) (w 0x8c00780250072 0x38c220818a8073 0x6f42e984d30296 0x57c00c85b10bce)) (q (w 0x8c007803900bb 0x179a007c0250bd2 0x9602e85dd043a 0xe60ed81ad02c9) (w 0x18b2012c0250045 0xde42c583730072 0xa410340398466 0x186c1fa812d01ba))) (q (q (w 0x10d4387832908fa 0xba40a480e3064a 0x16c42ee85eb0d32 0x14ac23085e70ba6) (w 0x8c00785e901ee 0x62401c405d804a 0x162c2f482950a86 0x94007805d06e6)) (q (w 0xa6c10440258046 0xaf201cc03d021a 0x3a4254835910c6 0x1504037802b047e) (w 0x16c0af834f0072 0x1a414d86650eaa 0xeac0b6841309ae 0xae012800f0046))))) (q (q (q (q (w 0x17a435a80430241 0x142013c0270072 0x1b9c16a855d0aae 0x1f9c1fe8043008a) (w 0x9c2f484d70d6a 0x3c01180250056 0xc94020400f8b4a 0x1ec2011c40b0d5e)) (q (w 0x3bc2f480c90042 0x1344088805f02ba 0x13a010c5ed001e 0x962f485d50596) (w 0x17c01281a90bd1 0x17da010c021001e 0x1bf2012c5e905c2 0xd440f983a5091a))) (q (q (w 0x17c0108025064a 0x302010c5ed001e 0x9600785d3019e 0x8416580030bdd) (w 0xc0c285dc8007 0xe00785e9004a 0x6da010c151001d 0xc2f640278fea)) (q (w 0x39c04b81048007 0x25c0db8001001e 0xc00780e70cae 0x3c07380c48003) (w 0x8cc126824b0026 0xb4414580ae8027 0x25c3008013029e 0x1772015c00f07fa)))) (q (q (q (w 0x15fc2f340398596 0x111400185dd05b2 0x165c1d28504807b 0x3d402f8351062e) (w 0xf601e800f064a 0x19e414582d10509 0x59c0b181870ce6 0x17c00780b90286)) (q (w 0x96012803d001e 0xf606881eb0541 0x1792020c32506a2 0x601285fd0002) (w 0x47c11485310201 0x4c38582d31096 0x1f9c000858b0356 0x61fe84d70a16))) (q (q (w 0x4e2ed82cb0bc9 0x198437380010ba5 0x626b84e707fa 0x17ac18a860d004d) (w 0x1774010845d0f62 0x400185e90ba6 0x20c2000c00f00be 0xb641fe800384f2)) (q (w 0x1ec421681ba804f 0x17a4010850f072e 0x17b42e985dd004e 0x17c01280010bde) (w 0xac2e94001801e 0x6142f440218002 0x86000800f0042 0x4010819d0bdd)))))))))) (q (q (q (q (q (w 0xa042f44001801e 0x31c17681668043 0x514040402784da 0x106c1a581c08057) (w 0x4ec1eb829907be 0x9c08c802b0b62 0xff4067870d00be 0x842ee800f0002)) (q (w 0x17b2010c00f0002 0x22142cd4027804a 0x1cf40be806d025e 0x239c2d884ad0dba) (w 0x32438e81590b6e 0x11742f58117041e 0x2e402f80cb01b6 0x9c007800107fa))) (q (q (w 0x1400040278042 0x9e01385e90042 0x8401380b10bdd 0xd22000c5e70002) (w 0x17ac33a81eb03e2 0x117402f85ef0b62 0x86000876d001e 0xd24051861f06a1)) (q (w 0x17c0f580a901f2 0x16e406881450cea 0x3c3b680210bfa 0x9aa010c001004a) (w 0x5440bd40278522 0x17bc2f483ab037a 0x174c0108001001e 0x112431040218bba)))) (q (q (q (w 0x9433f801305b2 0x4e2ee85d30042 0x4c00082af001d 0xf41c7807c8027) (w 0x4007802509a6 0x12c00740018026 0x3ec0a280b28027 0x3c06a801301fa)) (q (w 0x422f82b08043 0x176c3b685b8804b 0x154106402b8bf2 0x5440a2802b0087) (w 0x3c06880fb01f2 0x116000802108be 0x94401584cf0081 0x106000845f001e))) (q (q (w 0x10c00480a30055 0x117c0078041002a 0x9200ac0210002 0x5442b381e3004e) (w 0x560078045002a 0x17ea009c0130f0d 0x86000800f01ae 0x4c01080430efd)) (q (w 0x5400784d3007a 0xef425986dc8027 0x10d426780d1007a 0x4c2f185e5002b) (w 0x4007846108be 0x5dc19886148027 0x12e4207801d0772 0x35c01e8349095a))))) (q (q (q (q (w 0x4c0a780d10002 0x42fd800f03d6 0xf435c83508027 0x4c26787f3064a) (w 0x186a009c5e7001e 0x1d5c1fa8349052e 0x145400784530a26 0x93c0e682aa803b)) (q (w 0xdb418a817100e6 0x6ac385828705b2 0x15fc1bb822d0762 0x17b41b9801307fa) (w 0x8cc2f7800108be 0xec40b588148043 0x174c01085e90f2a 0x117c00785ef0bda))) (q (q (w 0x1a6400040218002 0x11b41c78066804b 0x46c08480278692 0xa2c33e85b107a6) (w 0x1cc2c0835d0122 0xa1c37383c90442 0xe40a781ab0e16 0xdcc3e883fd0fce)) (q (w 0x3c2e984d70b16 0x94000845f08c2 0x72012c0210026 0x174c0f385dd02c2) (w 0x3c01080250bd2 0x423085eb0002 0x13841d484fe803b 0x1c541a481e1048a)))) (q (w 0xec43b9831502e2 0x13242308611045a 0xca426885ef03de 0x117c2f6801d086a) (w 0x218002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,434216),(1,3800466180030908055607),(2,15101075639),(3,8302021209458690121872),(6,19647332212725034982252566),(7,1245237),(8,72592695986024219626166087660869588009295613979148294),(9,704565),(10,127008962699417),(11,100609676443681),(12,68723839262745),(13,8523427192483634978969),(14,1490997),(16,15368945717),(17,15503990999),(19,69219120722227931455594537),(20,106113409368209),(22,104465886683271),(24,12953509940),(25,127008962437172),(26,125909249400884),(27,12953264180),(35,120960977658043),(36,84121834545192),(38,9799016488),(41,84121834528808),(43,3800466176180469571606),(44,90170222321704),(47,10268778536),(49,9335047911177784369204),(52,15100018742),(63,68725986828317),(68,127008694263991),(69,562985690300915729),(70,105563586273341),(71,8080498149338322731155),(73,19647295278696244109811718),(79,1031410636598706216),(82,84122639949876),(83,118208037281844),(85,846766898892144668),(86,95118829191208),(92,12953460776),(97,6715299443305790054424),(99,91270472073256),(100,100615582834820),(102,10738671751),(105,11879456808),(108,11879702568),(109,100617059360808),(111,6862981519123384008744),(114,968374534258720808),(117,436896996973273113),(127,122609976590540),(135,1139536614907412644),(136,127005875298344),(138,8449410521610939695156),(140,100616522227752),(145,96768164659240),(146,12819341489),(148,87971198967860),(149,2535603287145373546271654740820000),(161,96768030212136),(163,1107986125325435030),(166,84122707067025),(170,74357940935341591244529716),(180,819750800901324841),(182,14361747481),(183,851233660249497625),(185,85770296369245),(186,2398355982997856133142),(188,125905154768936),(191,125905692565556),(192,125905155432500),(193,68727664771117),(203,55011880739619910873260086),(209,4612145438921532563481),(210,81922609283100),(218,12483698728),(226,118211392774184),(228,1153060607593242676),(239,1153060604707446836),(242,1040432125545472040),(254,1107986125392363572),(257,16980123700),(258,1031427681042202664),(264,8486322019207656554536),(265,106115556941876),(268,1031424929914322984),(269,1040432131048800296),(273,16979066934),(285,34088551653395),(286,12282388532),(287,2535571094356827459098052686889001),(288,12013690932),(289,1843264),(291,1139511322648936488),(292,1153060608197230756),(297,1062975419294580776),(298,103365100077108),(299,1098981675118133300),(300,1098968479300739124),(302,9002857882567748780084),(306,563017027993190445),(307,139103590424628),(309,123709823836320),(314,95118292983860),(315,139094059835417),(317,33539064520742),(318,441397847553171511),(319,135804115271734),(321,96768029425673),(324,96218274398248),(338,139103322169520),(339,1107989974219931700),(340,9335079445721964536016),(342,37478951172067865758367772),(345,16443547700),(347,139100906020916),(353,139100905914420),(355,124807187562548),(356,124805576818740),(359,118210453495860),(363,138548934877277),(369,84122639843380),(382,127008962699471),(385,106115557081140),(395,125358285881542),(404,127008761110663),(405,125909249073204),(436,127008962355252),(442,1040379347040919577),(445,8781663611061588770958),(449,139101174472756),(472,139103724937380),(491,53332421115933),(503,138553499295900),(571,7382458423),(625,3006759),(636,1040384846075535415),(653,213858904293420),(669,134155922612429),(673,217707194990636),(687,217709342736460),(695,127008693756039),(701,125909181988997),(703,1040384846075510839),(712,1062963873080885310),(740,127008962781399),(748,126459139506230),(770,60477300727830),(774,10268893316),(776,15905816676),(777,123705327009937),(779,140752589668572),(785,14899929223),(787,563003285574262839),(791,35737819283488),(793,1139536614571647164),(806,6510305342),(807,139104194699489),(818,8389361724),(821,53332153090118),(830,8389492828),(835,436871705521209361),(843,292766964349378577),(844,1884201),(854,123710025089228),(858,68725987008559),(874,1867879),(878,134155788370125),(881,563003285104205849),(882,1787959290313760772),(883,563017030140936269),(886,3691388975),(887,391851654649405465),(890,130857387704535),(901,6308716599),(902,6308765755),(903,130857387729111),(904,67076719501344),(912,67076719501374),(914,4021840617514677665836),(916,1867817),(923,1153060608197230779),(933,86321931657350),(938,563017030878896181),(952,1108007568553951255),(953,135255434215631),(961,139103590695076),(962,869298093988085920),(964,14430101639),(965,292768064666312729),(966,562985691710201881),(967,15101255815),(970,125909182128261),(971,123709823770784),(974,1013431975909367965),(990,125357614342280),(996,3320765255824324354092),(1000,68725986730013),(1011,68726859505751),(1034,139103590686896),(1038,1648378493358686257),(1054,436884902143983641),(1067,4462635249165255850931743397904516),(1095,12819292332),(1100,436871705521192977),(1103,123709890871453),(1106,15369609380),(1107,139103322218702),(1115,15503843494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2673120,get4 s2673120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2673120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xa6c3aa870d047d 0x19ac254801b0bba 0x1b9c23e84510632 0x1f9c21a84d10b62) (w 0x135c3e883fd0d6a 0x7422f800f0bda 0x4e00980010042 0x1d2c44f808f004d)) (q (w 0x2406484d10ee6 0x7421a83290f2a 0x3c00985e90bda 0x166a00dc00108be) (w 0x177400d85b10116 0x84000801d000a 0x32430980130bd2 0x3c00985e90f2a))) (q (q (w 0x423085eb003a 0x160e581550003 0x3e0008179021d 0x4e00082b70e6d) (w 0xa2c23282c70875 0x20f200dc6650cfa 0x50413287210256 0x68a00ec4d705b2)) (q (w 0x1c92010c0bf00ae 0x4940164025869a 0x9e08c8123018e 0x37c00480a50b49) (w 0xb0c15b801f01b2 0x1e0c12982c70592 0x7e000817908d6 0x50c1a480470369)))) (q (q (q (w 0x5e40e2805f114a 0x14c108402b8002 0xfbc015402d8012 0x16940008413013e) (w 0x1a6200fc5e7003e 0x16942f3801f002a 0x12414482c2802b 0xec43c1802d058e)) (q (w 0x40bc82b304b2 0xff43138196803f 0x5404f801f0bde 0x15fc2f6402b8002) (w 0xac2e982d908be 0x5600a80c3002a 0x401a84c50229 0x401b85dc8057))) (q (q (w 0x3b200ac0150b4a 0xf4c20c83f50ee2 0x5bc12e84ff0122 0x12e425f84c50986) (w 0x642f786110f06 0x50415984370bce 0x542e9800102f2 0xe607585d2806b)) (q (w 0xd42f382fd0d31 0xd2201ec0150072 0x1c3c29d8487000a 0x17b421a84cf06d2) (w 0xacc2f3803d08be 0x400a8039006a 0xf6c10980aa800b 0xbc00d800102e6))))) (q (q (q (q (w 0x99c09181430bde 0x415981790172 0x2c01588568037 0x1a1c44c86e50122) (w 0x84c45280290b36 0x1a62005c0010292 0x24408e806b0a76 0x166c0bf81811132)) (q (w 0x1c442af80290016 0x84c26b801b0566 0x42f380a70292 0x4fc014859a8017) (w 0xf641ea80a70016 0x179c2ee85ef05ae 0x18ca005c00107a6 0x17741e9800b0706))) (q (q (w 0xfe4012400b8002 0x6e3888419083a 0x166c2d880a70051 0x76400d813f026a) (w 0x10dc26b86650cfa 0x4101401b8002 0x84005801a804b 0x177401285ef02da)) (q (w 0x162e98015000a 0x24311878901fd 0x415986dd0656 0x169422f809e8017) (w 0x1a5c2cd40158002 0x2340a1820b01a6 0x96401685ef0092 0x11141598179003e)))) (q (q (q (w 0x16c42d280370bba 0x5622f8001002a 0xbd409b80590b35 0x27c2f785b1011a) (w 0xdc2ee8179003e 0x193a00dc0010b4a 0x143c00981cb090e 0x7e00083690bde)) (q (w 0x14ec21287970d59 0x17a40ad82b3072e 0xa600285ed0002 0x7dc1bd841f093d) (w 0xc8c45b816903fe 0xd2424283870ade 0x17a401483e907c6 0x1e5a014c5ed000a))) (q (q (w 0x534003834907e2 0xb8c004860d02a2 0xa43ca856f0a76 0x17b400d801f09ce) (w 0xdc2ee801505b2 0x1415985a50bd2 0x412b40078002 0x6e0008274802b)) (q (w 0x95200fc001054d 0x405240298002 0xb600082408057 0x8f2017c0010565) (w 0x418140358002 0xf600081de8073 0x29a020c00103f9 0x415640438002)))))) (q (q (q (q (q (w 0x11e0008128808b 0xca024c0010391 0x401840338002 0x12e00081a48063) (w 0xb3a027c00105c5 0x410940518002 0x156000806280a7 0xda02bc00102f1)) (q (w 0x400b40378002 0x16600080ac802f 0x86202dc0010409 0x4123405d8002) (w 0x18e00080de80c3 0x2a000c00101c9 0x3e2005c4c5005a 0x11c30680090056))) (q (q (w 0x17a2015c151019a 0x15ec0044005800a 0xb6021878f009a 0x16ec3c5828b0029) (w 0xb402b800b005e 0x92402a88a68017 0xe5c005850f001e 0x1400382d900ae)) (q (w 0x2c00c80068017 0xf40fd81ca8017 0x143c009864f102a 0x6422f85c90bfa) (w 0x2e00380050016 0x90c005816d000d 0x13a002c5d3000a 0x16c02b85a5004e)))) (q (q (q (w 0x3ca003c00500ba 0x15c17c820b0506 0x174048805b0516 0x1e0038005002e) (w 0x2e401c80db0245 0x1402d80570bba 0xcc2f6845f000e 0x1e3948005800a)) (q (w 0x3ec3de8327009d 0x344003800500be 0x3ca005c5e70b4a 0x152c0498217007e) (w 0x150c28d80bb0dca 0x1bb40e8828f001a 0x3616c862f05ea 0x140a087290021))) (q (q (w 0x10c437a85ec801f 0x11f4007827d085e 0x137c23b870b0e22 0x193405d81d1008a) (w 0x5d417a823b0dda 0xb6400c883d001a 0x50439485eb0ba6 0x2072008c0050016)) (q (w 0x9f4218819109c6 0x11dc3858711001e 0x74402284df04f6 0x8ec376864d0176) (w 0x20f4006817505ea 0x17542f982d9003a 0x2c39481410022 0x3e2f485dd000a))))) (q (q (q (q (w 0xa42f7807f0095 0xbd402c80610516 0x104138814705a2 0xd407187290002) (w 0x3c00284d3002e 0x3e2ee85e90bce 0x9c4004801b111d 0x134c01a80e30086)) (q (w 0x5243c240018002 0xdc2d2401180a6 0x3c01285ee8027 0x6c0318008802b) (w 0x10c00881c700b2 0x1f242c840098172 0xf5c1be834d08ca 0x1b8c33e81830e22))) (q (q (w 0x242d88173026a 0x135c02885d30172 0x17a40078013002a 0xa004c5e7000e) (w 0x241fe85dd05b2 0x177427c85ec8007 0x1b52001c0030012 0x7942f6400f800a)) (q (w 0xc1fe85d3001e 0xe00287290012 0x169411182770bdd 0xc01b82f10bde) (w 0xc42e940118012 0x2400880130042 0x142f540038006 0xe00185e88013)))) (q (q (q (w 0x143c1cb82a90c2d 0x229c0244011800a 0xa9400881b50812 0xc5c190889e8027) (w 0xe5c0a5879d04d6 0x4cc0064015800a 0x4400a85ba801b 0x2c001800d0816)) (q (w 0x2c00c800908c2 0x17bc2878012801b 0x46004800308c2 0x1600280230bb1) (w 0x7c2dc82d10f19 0x1404480e30002 0x1184008800b0006 0x34004845d04fe))) (q (q (w 0x412180028003 0x82c10d40018bce 0x5c07882f70076 0x9bc1688273016a) (w 0x1601a84d10222 0x262d2802b0005 0x1bbc22783750bd9 0x2fc16c860504d2)) (q (w 0x3c2f6400b8ba6 0x16000800b000a 0xc002816d00d1 0x1c00480010756) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h42 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h106 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2673120 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),(R u63 Z2394 63),(R u1 Z9 1)⟩,⟨Z405,(R u85 Z1475 85),(R u63 Z2824 63),Z405⟩,⟨(R (R Z639 u5 5) u15 15),Z1646,Z3210,(R (R Z639 u5 5) u15 15)⟩,⟨Z929,(R (R Z2034 u36 36) u56 56),Z3810,Z929⟩⟩,⟨⟨(R u65 Z71 65),Z1219,Z2465,(R u65 Z71 65)⟩,⟨(R Z481 u42 42),Z1516,(R u120 (R Z2911 u116 116) 120),(R Z481 u42 42)⟩,⟨(R u79 Z755 79),(R u100 Z1796 100),Z3325,(R u79 Z755 79)⟩,⟨Z982,(R u57 Z2080 57),Z3922,Z982⟩⟩,⟨⟨Z155,(R u121 Z1271 121),Z2592,Z155⟩,⟨Z528,Z1540,(R u121 Z2941 121),Z528⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3519,Z796⟩,⟨(R u21 Z1046 21),Z2222,(R (R Z4023 u42 42) u106 106),(R u21 Z1046 21)⟩⟩,⟨⟨Z284,Z1341,(R u60 (R u52 Z2662 52) 60),Z284⟩,⟨(R u79 Z556 79),(R Z1574 u15 15),(R u121 Z3137 121),(R u79 Z556 79)⟩,⟨Z822,(R u37 Z1960 37),Z3666,Z822⟩,⟨(R u85 Z1107 85),Z2358,Z4070,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1180,Z2413,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z440 65),Z1496,(R u120 Z2842 120),(R u65 Z440 65)⟩,⟨(R u79 Z648 79),(R Z1655 u92 92),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u79 Z648 79)⟩,⟨Z941,Z2046,Z3823,Z941⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1224 120),Z2485,(R u1 Z102 1)⟩,⟨Z496,Z1520,(R u57 Z2928 57),Z496⟩,⟨(R u79 Z772 79),(R u100 Z1801 100),Z3412,(R u79 Z772 79)⟩,⟨Z989,(R u121 Z2109 121),Z3933,Z989⟩⟩,⟨⟨Z175,Z1305,(R u52 Z2601 52),Z175⟩,⟨Z541,Z1544,(R u121 Z2977 121),Z541⟩,⟨(R u79 Z806 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3525,(R u79 Z806 79)⟩,⟨(R u85 Z1066 85),(R Z2299 u173 173),Z4034,(R u85 Z1066 85)⟩⟩,⟨⟨Z293,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2776 u53 53) u56 56),Z293⟩,⟨Z566,(R u79 Z1585 79),(R (R (R Z3179 u58 58) u64 64) u190 190),Z566⟩,⟨Z898,(R u37 Z1971 37),Z3694,Z898⟩,⟨Z1129,Z2370,(R (R Z4115 u42 42) u106 106),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1193,(R u79 Z2426 79),(R u1 Z40 1)⟩,⟨Z459,Z1504,(R u120 Z2895 120),Z459⟩,⟨(R u79 Z660 79),(R u100 Z1750 100),(R u120 Z3305 120),(R u79 Z660 79)⟩,⟨(R Z959 u17 17),(R u120 Z2051 120),Z3868,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R u57 Z2490 57),(R u65 Z126 65)⟩,⟨(R Z507 u106 106),Z1529,(R u121 Z2932 121),(R Z507 u106 106)⟩,⟨Z788,(R u100 Z1848 100),Z3447,Z788⟩,⟨(R u52 Z1005 52),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3950 u42 42) u106 106),(R u52 Z1005 52)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2641 u116 116),(R u100 Z180 100)⟩,⟨(R u79 Z545 79),Z1553,(R u121 Z3040 121),(R u79 Z545 79)⟩,⟨(R u79 Z810 79),(R u101 Z1932 101),Z3611,(R u79 Z810 79)⟩,⟨(R u21 Z1078 21),Z2325,Z4050,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1390 u92 92),(R u120 Z2793 120),(R u79 Z331 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1606,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z920,(R u101 Z1987 101),Z3706,Z920⟩,⟨(R u21 Z1140 21),(R Z2380 u106 106),Z4124,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1213,(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z65 65)⟩,⟨Z470,Z1512,(R u120 (R Z2907 u116 116) 120),Z470⟩,⟨Z718,Z1765,Z3318,Z718⟩,⟨Z970,(R u100 Z2055 100),Z3902,Z970⟩⟩,⟨⟨Z139,(R u57 Z1248 57),(R Z2588 u116 116),Z139⟩,⟨Z516,Z1536,(R u121 Z2936 121),Z516⟩,⟨Z792,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3500,Z792⟩,⟨(R Z1038 u116 116),(R Z2218 u108 108),Z3954,(R Z1038 u116 116)⟩⟩,⟨⟨Z184,(R Z1337 u92 92),(R Z2645 u116 116),Z184⟩,⟨(R u79 Z550 79),(R u63 Z1560 63),(R u57 Z3111 57),(R u79 Z550 79)⟩,⟨Z815,(R u101 Z1941 101),Z3651,Z815⟩,⟨(R u21 Z1085 21),Z2343,Z4057,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z375 u136 136),(R u21 Z1449 21),Z2797,(R Z375 u136 136)⟩,⟨(R (R Z614 u92 92) u108 108),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3206,(R (R Z614 u92 92) u108 108)⟩,⟨Z924,(R u101 Z2000 101),Z3749,Z924⟩,⟨(R u85 Z1157 85),(R u63 Z2385 63),Z4134,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1169 85),(R u63 Z2399 63),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z408 1),(R u85 Z1478 85),(R (R Z2829 u53 53) u56 56),(R u1 Z408 1)⟩,⟨(R (R Z640 u5 5) u15 15),Z1647,(R u63 Z3227 63),(R (R Z640 u5 5) u15 15)⟩,⟨(R Z930 u81 81),(R u100 Z2042 100),Z3816,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1221 120),(R Z2482 u108 108),(R u1 Z90 1)⟩,⟨Z486,Z1517,(R u57 Z2924 57),Z486⟩,⟨(R u79 Z761 79),(R u100 Z1797 100),Z3327,(R u79 Z761 79)⟩,⟨(R Z983 u81 81),(R (R Z2086 u33 33) u42 42),Z3924,(R Z983 u81 81)⟩⟩,⟨⟨Z158,(R u121 Z1274 121),(R Z2593 u116 116),Z158⟩,⟨Z532,Z1541,(R u121 Z2942 121),Z532⟩,⟨Z797,(R u101 Z1889 101),Z3521,Z797⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2276,Z4024,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z287,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R u52 (R Z2670 u36 36) 52) u56 56),Z287⟩,⟨(R u79 Z557 79),Z1580,(R u121 Z3138 121),(R u79 Z557 79)⟩,⟨Z883,(R u37 Z1961 37),Z3668,Z883⟩,⟨(R u85 Z1108 85),Z2359,Z4071,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,Z1182,(R u79 Z2415 79),Z35⟩,⟨(R u65 Z441 65),Z1500,(R (R Z2858 u117 117) u127 127),(R u65 Z441 65)⟩,⟨Z651,Z1656,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z651⟩,⟨Z944,(R u120 Z2047 120),Z3825,Z944⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1226 120),(R Z2486 u108 108),(R u1 Z104 1)⟩,⟨Z497,Z1524,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z497⟩,⟨(R u79 Z773 79),Z1808,Z3418,(R u79 Z773 79)⟩,⟨Z990,Z2170,Z3943,Z990⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u52 Z2604 52),(R u100 Z176 100)⟩,⟨Z542,Z1545,(R u121 Z2979 121),Z542⟩,⟨(R u79 Z807 79),(R u37 Z1907 37),Z3545,(R u79 Z807 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2304 101),Z4035,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z296 u69 69),Z1385,(R u120 Z2790 120),(R Z296 u69 69)⟩,⟨Z567,(R u79 Z1587 79),(R (R (R Z3180 u58 58) u64 64) u190 190),Z567⟩,⟨Z901,(R u37 Z1972 37),Z3697,Z901⟩,⟨(R u21 Z1130 21),Z2371,(R (R Z4116 u42 42) u106 106),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1196,Z2435,(R u1 Z43 1)⟩,⟨Z460,Z1506,(R u120 Z2900 120),Z460⟩,⟨Z671,(R u100 Z1751 100),Z3306,Z671⟩,⟨Z967,Z2052,Z3896,Z967⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u65 Z128 65)⟩,⟨(R Z510 u106 106),Z1530,(R u121 Z2933 121),(R Z510 u106 106)⟩,⟨Z789,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3488,Z789⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3951,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z181,Z1331,(R Z2642 u116 116),Z181⟩,⟨Z546,Z1554,(R u121 Z3041 121),Z546⟩,⟨(R u79 Z811 79),(R u101 Z1936 101),Z3612,(R u79 Z811 79)⟩,⟨(R u21 Z1080 21),Z2329,(R (R Z4054 u42 42) u106 106),(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1391 u92 92),(R u120 Z2794 120),(R u79 Z334 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3200,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z921,(R u101 Z1995 101),Z3742,Z921⟩,⟨(R u21 Z1142 21),(R Z2381 u106 106),Z4125,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1215 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z67 65)⟩,⟨Z471,Z1513,(R u120 (R Z2908 u116 116) 120),Z471⟩,⟨Z720,Z1782,Z3319,Z720⟩,⟨Z971,(R u120 (R u100 Z2056 100) 120),(R (R Z3907 u42 42) u106 106),Z971⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R Z2589 u116 116),Z141⟩,⟨Z520,Z1537,(R u121 Z2937 121),Z520⟩,⟨Z793,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3501,Z793⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z2219 u108 108),Z3959,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z185 100),(R Z1338 u92 92),Z2646,(R u100 Z185 100)⟩,⟨(R u79 Z551 79),(R u63 Z1562 63),(R u57 Z3112 57),(R u79 Z551 79)⟩,⟨Z816,Z1957,Z3661,Z816⟩,⟨(R u85 Z1103 85),Z2345,Z4058,(R u85 Z1103 85)⟩⟩,⟨⟨Z401,(R u21 Z1452 21),(R Z2804 u117 117),Z401⟩,⟨(R (R Z615 u92 92) u108 108),Z1634,Z3207,(R (R Z615 u92 92) u108 108)⟩,⟨Z925,Z2009,Z3756,Z925⟩,⟨(R u85 Z1159 85),Z2387,Z4141,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2409,(R u65 Z19 65)⟩,⟨(R u1 Z421 1),(R u85 Z1482 85),(R u120 Z2838 120),(R u1 Z421 1)⟩,⟨(R u79 Z645 79),(R Z1653 u92 92),(R u63 Z3231 63),(R u79 Z645 79)⟩,⟨(R Z932 u81 81),(R u120 (R u100 Z2043 100) 120),Z3820,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),Z1222,(R Z2483 u108 108),(R u1 Z91 1)⟩,⟨Z488,Z1518,(R u57 Z2925 57),Z488⟩,⟨(R u79 Z768 79),(R u100 Z1799 100),Z3328,(R u79 Z768 79)⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),(R (R Z3929 u42 42) u106 106),(R Z985 u81 81)⟩⟩,⟨⟨Z172,(R u121 Z1277 121),Z2594,Z172⟩,⟨(R Z533 u15 15),Z1542,(R u121 Z2943 121),(R Z533 u15 15)⟩,⟨(R u79 Z804 79),(R u101 Z1891 101),Z3522,(R u79 Z804 79)⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z4026,(R u85 Z1060 85)⟩⟩,⟨⟨Z288,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2753,Z288⟩,⟨Z558,(R u79 Z1582 79),(R u121 Z3150 121),Z558⟩,⟨Z894,(R u37 Z1969 37),Z3670,Z894⟩,⟨(R u85 Z1109 85),Z2365,Z4072,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1187,(R u79 Z2417 79),(R u1 Z37 1)⟩,⟨(R u65 Z447 65),Z1501,(R u120 Z2887 120),(R u65 Z447 65)⟩,⟨(R u79 Z656 79),(R Z1657 u92 92),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u79 Z656 79)⟩,⟨Z954,(R u100 Z2048 100),Z3854,Z954⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1227 120),(R Z2487 u108 108),(R u65 Z116 65)⟩,⟨Z499,Z1525,(R u121 Z2930 121),Z499⟩,⟨(R u79 Z775 79),Z1811,Z3424,(R u79 Z775 79)⟩,⟨Z992,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3945,Z992⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2610,(R u100 Z177 100)⟩,⟨(R u79 Z543 79),Z1546,(R u121 Z2981 121),(R u79 Z543 79)⟩,⟨(R u79 Z808 79),(R u37 Z1908 37),Z3602,(R u79 Z808 79)⟩,⟨Z1076,(R u101 Z2310 101),(R (R Z4039 u42 42) u106 106),Z1076⟩⟩,⟨⟨(R Z298 u69 69),(R Z1388 u92 92),(R u120 Z2791 120),(R Z298 u69 69)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1591 79),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z903,(R u37 Z1974 37),Z3701,Z903⟩,⟨(R u21 Z1131 21),Z2375,(R (R Z4117 u42 42) u106 106),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1199,Z2439,(R u65 Z63 65)⟩,⟨Z462,Z1507,(R u120 Z2905 120),Z462⟩,⟨Z683,(R u100 Z1754 100),(R u120 Z3310 120),Z683⟩,⟨Z968,(R u120 Z2053 120),Z3900,Z968⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R u121 Z2516 121),(R u65 Z129 65)⟩,⟨Z512,Z1532,(R u121 Z2934 121),Z512⟩,⟨Z790,(R (R u100 Z1866 100) u108 108),Z3491,Z790⟩,⟨(R Z1036 u92 92),Z2214,Z3952,(R Z1036 u92 92)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1335 u92 92),(R Z2643 u116 116),(R u100 Z182 100)⟩,⟨Z547,(R u63 Z1557 63),Z3105,Z547⟩,⟨(R u79 Z812 79),(R u101 Z1937 101),Z3613,(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),Z2332,Z4055,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1392 u92 92),(R u120 Z2795 120),(R u79 Z335 79)⟩,⟨(R Z612 u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3204,(R Z612 u92 92)⟩,⟨Z922,(R u101 Z1996 101),Z3746,Z922⟩,⟨(R u21 Z1144 21),Z2382,Z4126,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z1217 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z69 65)⟩,⟨Z473,Z1514,(R u120 Z2909 120),Z473⟩,⟨Z723,Z1785,Z3321,Z723⟩,⟨Z972,(R u120 Z2057 120),Z3909,Z972⟩⟩,⟨⟨Z149,(R u121 Z1265 121),(R Z2590 u116 116),Z149⟩,⟨Z521,Z1538,(R u121 Z2938 121),Z521⟩,⟨Z794,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3505,Z794⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z2220 u108 108),Z4017,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z186 100),Z1339,(R u60 (R u52 Z2649 52) 60),(R u100 Z186 100)⟩,⟨Z554,(R u63 Z1566 63),(R u63 (R u57 Z3117 57) 63),Z554⟩,⟨Z818,Z1958,Z3663,Z818⟩,⟨(R u85 Z1104 85),(R Z2351 u42 42),(R (R Z4068 u42 42) u106 106),(R u85 Z1104 85)⟩⟩,⟨⟨Z403,(R u21 Z1456 21),Z2806,Z403⟩,⟨(R (R Z616 u92 92) u108 108),Z1635,Z3208,(R (R Z616 u92 92) u108 108)⟩,⟨Z926,Z2011,Z3774,Z926⟩,⟨(R u85 Z1166 85),(R u63 Z2388 63),Z4152,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R u79 Z2412 79),(R u65 Z25 65)⟩,⟨(R u65 Z434 65),(R u85 Z1488 85),(R u120 Z2839 120),(R u65 Z434 65)⟩,⟨(R u79 Z647 79),(R Z1654 u92 92),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u79 Z647 79)⟩,⟨Z936,(R u120 Z2045 120),Z3821,Z936⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1223 120),(R Z2484 u108 108),(R u1 Z92 1)⟩,⟨Z491,Z1519,(R u57 Z2926 57),Z491⟩,⟨(R u79 Z771 79),(R u100 Z1800 100),Z3385,(R u79 Z771 79)⟩,⟨(R Z988 u81 81),(R u121 Z2106 121),Z3932,(R Z988 u81 81)⟩⟩,⟨⟨(R u100 Z174 100),Z1288,(R u52 Z2600 52),(R u100 Z174 100)⟩,⟨(R u79 Z539 79),Z1543,(R u121 Z2945 121),(R u79 Z539 79)⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),Z3524,(R u79 Z805 79)⟩,⟨(R u85 Z1062 85),(R u37 Z2287 37),Z4027,(R u85 Z1062 85)⟩⟩,⟨⟨Z291,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2770,Z291⟩,⟨Z565,Z1584,Z3158,Z565⟩,⟨Z897,(R u37 Z1970 37),Z3689,Z897⟩,⟨(R u85 Z1111 85),Z2369,(R (R Z4114 u42 42) u106 106),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1190,(R u79 Z2421 79),(R u1 Z38 1)⟩,⟨Z455,Z1503,(R u120 Z2894 120),Z455⟩,⟨(R u79 Z657 79),(R Z1658 u92 92),(R u120 Z3304 120),(R u79 Z657 79)⟩,⟨Z956,(R u120 (R u100 Z2049 100) 120),Z3866,Z956⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1228 120),Z2488,(R u65 Z117 65)⟩,⟨Z502,Z1527,(R u121 Z2931 121),Z502⟩,⟨Z777,(R Z1817 u97 97),Z3445,Z777⟩,⟨Z1001,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3946,Z1001⟩⟩,⟨⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2613,Z178⟩,⟨(R u79 Z544 79),Z1551,(R u121 Z3039 121),(R u79 Z544 79)⟩,⟨(R u79 Z809 79),(R u37 Z1913 37),Z3608,(R u79 Z809 79)⟩,⟨(R u21 Z1077 21),(R u101 Z2317 101),Z4041,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1389 u92 92),(R u120 Z2792 120),(R (R Z326 u5 5) u15 15)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1596 79),(R (R Z3182 u64 64) u190 190),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z906 u17 17),(R Z1983 u167 167),Z3703,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),(R Z2378 u106 106),(R (R Z4122 u42 42) u106 106),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1205 u56 56),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u65 Z64 65)⟩,⟨Z465,Z1511,(R u120 (R Z2906 u116 116) 120),Z465⟩,⟨Z702,(R (R Z1763 u97 97) u106 106),Z3317,Z702⟩,⟨Z969,(R u120 (R u100 Z2054 100) 120),Z3901,Z969⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2541,(R u65 Z130 65)⟩,⟨Z515,Z1533,(R u121 Z2935 121),Z515⟩,⟨Z791,(R (R u100 Z1867 100) u116 116),Z3495,Z791⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z2217 u108 108),Z3953,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1336 u92 92),(R Z2644 u116 116),(R u100 Z183 100)⟩,⟨Z548,Z1558,(R u63 (R u57 Z3106 57) 63),Z548⟩,⟨(R u79 Z813 79),(R u101 Z1939 101),Z3645,(R u79 Z813 79)⟩,⟨(R u21 Z1083 21),Z2333,Z4056,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1393,Z2796,(R Z349 u69 69)⟩,⟨(R Z613 u108 108),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3205,(R Z613 u108 108)⟩,⟨Z923,(R u101 Z1998 101),Z3747,Z923⟩,⟨(R u85 Z1156 85),Z2383,Z4131,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z1218 120),Z2464,(R u65 Z70 65)⟩,⟨Z476,Z1515,(R u120 (R Z2910 u116 116) 120),Z476⟩,⟨(R u79 Z751 79),(R (R Z1788 u33 33) u36 36),Z3322,(R u79 Z751 79)⟩,⟨Z980,(R u57 Z2076 57),Z3911,Z980⟩⟩,⟨⟨Z152,(R u121 Z1268 121),(R Z2591 u116 116),Z152⟩,⟨Z522,Z1539,(R u121 Z2939 121),Z522⟩,⟨Z795,(R u37 Z1879 37),Z3517,Z795⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z2221 u108 108),Z4018,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1340 u92 92),(R u60 (R u52 Z2656 52) 60),(R u100 Z187 100)⟩,⟨(R u79 Z555 79),(R u63 Z1571 63),(R u63 (R u57 Z3118 57) 63),(R u79 Z555 79)⟩,⟨Z819,(R u37 Z1959 37),Z3665,Z819⟩,⟨(R u85 Z1106 85),(R Z2354 u42 42),Z4069,(R u85 Z1106 85)⟩⟩,⟨⟨Z404,(R Z1470 u157 157),(R u63 Z2823 63),Z404⟩,⟨(R (R Z617 u92 92) u108 108),Z1640,Z3209,(R (R Z617 u92 92) u108 108)⟩,⟨Z927,Z2026,Z3795,Z927⟩,⟨(R u85 Z1167 85),(R u63 Z2390 63),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
